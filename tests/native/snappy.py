#!/usr/bin/env python3
"""Differential Snappy block tests: Go, Lean model, GNU and encoded RV64 QEMU.

Requires Lean/Lake, Go >= 1.26, riscv64-unknown-elf-binutils and qemu-riscv64.
Run from any directory; output is .lake/build/native/snappy/report.json.
"""
import argparse
import json
import os
import shutil
from collections import defaultdict

from snappy_cases import Case, encode, explicit_blocks, geometry_cases, malformed_blocks, messages
from snappy_native import BUILD, ROOT, run, run_case


def oracle(cases):
    import subprocess
    requests = list(cases)
    text = "".join(f"{op} {data.hex()}\n" for op, data in requests)
    result = subprocess.run([str(BUILD / "oracle")], input=text, text=True,
                            capture_output=True, check=False, timeout=120)
    if result.returncode:
        raise RuntimeError(f"Go oracle failed: {result.stderr}")
    lines = result.stdout.splitlines()
    assert len(lines) == len(requests), "Go oracle dropped cases"
    output = []
    for line, (op, _) in zip(lines, requests):
        prefix, _, value = line.partition(" ")
        assert prefix == op, "Go oracle operation mismatch"
        output.append(value)
    return output


def fixtures():
    payloads = messages()
    compressed = oracle(("enc", data) for data in payloads)
    cases = []
    for i, (data, block) in enumerate(zip(payloads, compressed)):
        cases.append(Case(f"go-{i}", "decode", bytes.fromhex(block), data, capacity=len(data)))
        encoded = encode(data)
        cases.append(Case(f"literal-{i}", "encode", data, encoded, capacity=len(encoded)))
        cases.append(Case(f"self-{i}", "decode", encoded, data, capacity=len(data)))
    cases.extend(explicit_blocks())
    cases.extend(malformed_blocks())
    cases.extend(geometry_cases())
    # A larger caller capacity must preserve all unwritten bytes.
    cases.append(Case("spare-capacity", "decode", b"\x01\x00A", b"A", capacity=512))
    cases.append(Case("spare-capacity", "encode", b"A", b"\x01\x00A", capacity=512))
    return cases


def check_oracles(cases):
    decoded = [c for c in cases if c.kind == "decode" and c.status not in (4, 5)]
    results = oracle(("dec", c.data) for c in decoded)
    for case, result in zip(decoded, results):
        if case.status:
            assert result.startswith("err "), f"Go accepted {case.label}"
        else:
            assert result == case.output.hex(), f"Go disagrees: {case.label}"


def summary(results):
    groups = defaultdict(set)
    sizes = {}
    for result in results:
        coverage = result.pop("coverage")
        groups[result["kind"]].update(coverage["visited"])
        sizes[result["kind"]] = coverage["instructions"]
    coverage = {kind: {"visited": len(pcs), "instructions": sizes[kind],
                       "percent": round(100 * len(pcs) / sizes[kind], 2)}
                for kind, pcs in groups.items()}
    return {"cases": len(results), "qemu_runs": 2 * len(results), "coverage": coverage,
            "oracle": "github.com/golang/snappy v0.0.4", "results": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qemu", default=os.environ.get("QEMU_RISCV64", "qemu-riscv64"))
    parser.add_argument("--prefix", default="riscv64-unknown-elf-")
    parser.add_argument("--filter", default="", help="Run labels containing this text")
    args = parser.parse_args()
    for command in ("lake", "go", args.qemu, args.prefix + "as", args.prefix + "ld",
                    args.prefix + "objcopy"):
        if not shutil.which(command):
            parser.error(f"required executable is not on PATH: {command}")
    BUILD.mkdir(parents=True, exist_ok=True)
    run(["lake", "build", "codec-asm-snappy-probe"], timeout=900)
    run(["go", "build", "-o", str(BUILD / "oracle"), "."], cwd=ROOT / "tests/native/go-snappy")
    cases = [c for c in fixtures() if args.filter in c.label]
    assert cases, "filter selected no cases"
    check_oracles(cases)
    results, actual_encodings = [], []
    for index, case in enumerate(cases):
        result, output = run_case(args, case, index)
        results.append(result)
        if case.kind == "encode" and case.status == 0:
            actual_encodings.append((case.data, output))
        print(f"PASS {case.kind}/{case.label}: status={case.status}", flush=True)
    decoded = oracle(("dec", output) for _, output in actual_encodings)
    assert decoded == [data.hex() for data, _ in actual_encodings], "Go rejected actual ASM output"
    report = summary(results)
    (BUILD / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    if not args.filter:
        assert all(c["percent"] >= 80 for c in report["coverage"].values()), "instruction coverage below 80%"
    print(json.dumps({key: value for key, value in report.items() if key != "results"}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
