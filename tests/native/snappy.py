#!/usr/bin/env python3
"""Snappy block-format differential: Lean model vs QEMU (GNU + encoded vs Go).

Region map (shared with the Lean probe): r0 meta (three LE64 words
[status, written, consumed]), r1 input payload, r2 output buffer, r3
stack, r4 read-only filler, r5 dump scratch; each payload is guarded by
eight bytes on both sides. Registers: x1 return sentinel 0x80000,
x2 = 0x400f80 (the 112-byte enter/leave frame sits at x2-112), gp =
0x600000 (the register dumper), x10/x11 meta, x12/x13 input, x14/x15
output pointer/length pairs. Leaves clear their own temps and spill
only 0xCC-covered stack bytes; the frame keeps the save seeds except the
zeroed last slot.
"""

import argparse
import os
import subprocess
import struct
import random
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
REGIONS = [(i + 1) * 0x100000 for i in range(6)]
META_CAP = 256
DUMP_CAP = 1040
STACK_CAP = 4096
SP = 0x400F80
SENTINEL = 0x80000
SAVE = [8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 1]
PERMITTED = [1, 2, 3, 4, 8, 9, *range(18, 28)]


def run(command, *, binary=False, timeout=900):
    result = subprocess.run(command, cwd=ROOT, check=False, capture_output=True,
                            text=not binary, timeout=timeout)
    if not binary and "ld" in str(command[0]):
        import sys as _s
        print("RUN:", command, file=_s.stderr, flush=True)
    if result.returncode:
        raise RuntimeError(f"{command[0]} failed: {result.stderr[-4000:]}")
    return result.stdout


def go_oracle(*cases):
    lines = [f"{op} {data.hex()}" for op, data in cases]
    result = subprocess.run(["go", "run", "./oracle.go"], cwd=ROOT / "tests/native/go-snappy",
                            input="\n".join(lines) + "\n", check=False,
                            capture_output=True, text=True, timeout=600)
    if result.returncode:
        raise RuntimeError(f"go oracle failed: {result.stderr[-2000:]} stdout={result.stdout[-500:]}")
    outs = []
    for line, (op, _) in zip(result.stdout.splitlines(), cases):
        head, rest = line.split(" ", 1)
        assert head == op, (line, op)
        outs.append(rest)
    return outs


def guarded(payload):
    return b"\xa7" * 8 + payload + b"\xb9" * 8


def naive_encode(data):
    n = len(data)
    if n == 0:
        return b""
    varint = b""
    v = n
    while v >= 128:
        varint += bytes([(v & 127) | 128])
        v >>= 7
    varint += bytes([v])
    if n <= 60:
        tag = bytes([(n - 1) << 2])
    elif n <= 256:
        tag = bytes([240, (n - 1) & 255])
    else:
        tag = bytes([248]) + struct.pack("<I", n - 1)[:3]
    return varint + tag + data


def seed_regs(index, in_len, out_cap):
    regs = [0] * 32
    regs[1] = SENTINEL
    regs[2] = SP
    regs[3] = REGIONS[5]
    for i in [8, 9, *range(18, 28)]:
        regs[i] = 0x8192a3b4c5d6e700 + 7 * index + i
    regs[10] = REGIONS[0] + 8
    regs[11] = META_CAP - 16
    regs[12] = REGIONS[1] + 8
    regs[13] = in_len
    regs[14] = REGIONS[2] + 8
    regs[15] = out_cap
    return regs


def case_payloads(regs, data, out_content):
    meta = METADATA_SEED
    stack = bytearray(b"\xCC" * STACK_CAP)
    return [guarded(meta), guarded(data), guarded(out_content),
            guarded(bytes(stack)), guarded(bytes(range(64))),
            guarded(bytes(DUMP_CAP))]


METADATA_SEED = (bytes(24) + bytes(216)).ljust(240, b"\x5a")


def expected_after(regs, payloads, status, written, consumed, out):
    frame = bytearray(b"\x00" * 8)
    expected_regs = list(regs)
    for i in range(2, 32):
        if i not in PERMITTED and i != 3 and i != 10:
            expected_regs[i] = 0
    stack = bytearray(b"\xCC" * STACK_CAP)
    spill = SP - REGIONS[3]
    saved = []
    for r in SAVE:
        saved.append(0 if r == 1 else regs_expected(r, expected_regs))
    stack[spill:spill + 104] = struct.pack("<13Q", *saved)
    dump = bytearray(DUMP_CAP)
    dump[:256] = struct.pack("<32Q", *expected_regs)
    meta = struct.pack("<3Q", status, written, consumed)
    return {
        "regs": struct.pack("<32Q", *expected_regs),
        "regions": [guarded(meta), payloads[1], guarded(out),
                    guarded(bytes(stack)), payloads[4], guarded(bytes(dump))],
    }


def regs_expected(reg, expected_regs):
    return expected_regs[reg]


def regions_bytes(regions_list):
    return b"".join(regions_list)


def snapshot_wire(expected):
    return expected["regs"] + b"".join(expected["regions"])


def driver_text(regs, payloads, sizes):
    code = ['.option norvc', '.option norelax',
            '.section .text.return, "ax", @progbits', 'returned:']
    code += [f"sd x{i}, {8 * i}(gp)" for i in range(32)]
    for i in range(6):
        code += ['li a0, 1', f"li a1, {REGIONS[i]}", f"li a2, {sizes[i]}",
                 'li a7, 64', 'ecall']
    code += ['li a0, 0', 'li a7, 93', 'ecall',
             '.section .text.start, "ax", @progbits', '.global _start', '_start:']
    for i in range(1, 32):
        code.append(f"li x{i}, {regs[i]}")
    code += ["la x1, returned", "jal x0, protocol_entry"]
    offset = 256
    for i, payload in enumerate(payloads):
        code += [f'.section .data.r{i}, "{("aw" if i in (0, 2, 3, 5) else "a")}", @progbits',
                 f'.incbin "{_SEED_PATH}", {offset}, {len(payload)}']
        offset += len(payload)
    assert offset == _SEED_SIZE
    return "\n".join(code) + "\n"


def link_file(sizes):
    headers = ['text PT_LOAD FLAGS(5);', 'return PT_LOAD FLAGS(5);']
    sections = ['. = 0x10000; .text.protocol : { *(.text.protocol) } :text',
                '. = 0x80000; .text.return : { *(.text.return) } :return',
                '.text.start : { *(.text.start) }']
    for i in range(6):
        headers.append(f'r{i} PT_LOAD FLAGS({6 if i in (0, 2, 3, 5) else 4});')
        sections.append(f'. = {REGIONS[i]}; .data.r{i} : {{ *(.data.r{i}) }} :r{i}')
    return ('ENTRY(_start)\nPHDRS {\n' + '\n'.join(headers) +
            '\n}\nSECTIONS {\n' + '\n'.join(sections) + '}\n')


_SEED_PATH = ROOT / ".lake/build/native/snappy/seed.bin"
_SEED_SIZE = 0


def write_case(directory, regs, payloads, sizes):
    global _SEED_SIZE
    directory.mkdir(parents=True, exist_ok=True)
    seed = struct.pack("<32Q", *regs) + b"".join(payloads)
    _SEED_SIZE = len(seed)
    (ROOT / ".lake/build/native/snappy").mkdir(parents=True, exist_ok=True)
    _SEED_PATH.write_bytes(seed)
    cs = directory / "case-0"
    cs.mkdir(exist_ok=True)
    (cs / "before.bin").write_bytes(seed)
    (cs / "sizes.bin").write_bytes(struct.pack("<6Q", *sizes))
    (cs / "meta.bin").write_bytes(bytes(24))


def run_case(args, kind, label, index, data, status, out, written, consumed):
    root = ROOT / ".lake/build/native/snappy" / kind
    directory = root / f"{index:03}-{label}"
    out_cap = (len(out) if out is not None else 0) + 64
    out_cap = max(out_cap, 256)
    out_content = ((out or b"") + bytes(out_cap))[:out_cap]
    regs = seed_regs(index, len(data), out_cap)
    payloads = case_payloads(regs, data, out_content)
    sizes = [META_CAP, 16 + len(data), 16 + out_cap, 16 + STACK_CAP,
             16 + 64, 16 + DUMP_CAP]
    write_case(directory, regs, payloads, sizes)
    run(["lake", "build", "codec-asm-snappy-probe"])
    probe = ROOT / ".lake/build/bin/codec-asm-snappy-probe"
    run([str(probe), f"snappy-{kind}", str(str(directory))])
    model = (directory / "case-0" / "after.bin").read_bytes()

    expected_regs = list(regs)
    for i in range(2, 32):
        if i not in PERMITTED and i != 3 and i != 10:
            expected_regs[i] = 0
    # the leaf's `leave` wipes its full 112-byte frame to zero
    stack = bytearray(b"\xCC" * STACK_CAP)
    frame_at = SP - REGIONS[3] - 8 - 112
    stack[frame_at:frame_at + 112] = bytes(112)
    dump = bytearray(DUMP_CAP)
    dump[:256] = struct.pack("<32Q", *expected_regs)
    meta = struct.pack("<3Q", status, written, consumed) + bytes(216)
    regions = [guarded(meta[:240])]
    regions.append(payloads[1])
    regions.append(guarded(((out or b"") + bytes(out_cap))[:out_cap]))
    regions.append(guarded(bytes(stack)))
    regions.append(payloads[4])
    # the model never touches r5; the QEMU driver leaves its register dump there
    regions.append(guarded(bytes(DUMP_CAP)))
    model_reference = struct.pack("<32Q", *expected_regs) + b"".join(regions)
    qemu_dump = bytes(DUMP_CAP)
    qemu_r5 = struct.pack("<32Q", *expected_regs) + bytes(DUMP_CAP - 256 + 8) + b"\xb9" * 8
    regions[5] = qemu_r5
    # the driver prints the region payloads only (the register dump rides inside r5)
    qemu_reference = b"".join(regions)

    if status == 0:
        if model != model_reference:
            import struct as _s
            diffs = [(i, model[i], model_reference[i])
                     for i in range(min(len(model), len(model_reference)))
                     if model[i] != model_reference[i]]
            print(f"{kind}/{label}: lens {len(model)}/{len(model_reference)} diffs {len(diffs)}",
                  diffs[:10], file=__import__('sys').stderr, flush=True)
            for a, b2, r2 in diffs[:6]:
                print(f"  at {a} model {b2:#x} ref {r2:#x}",
                      file=__import__('sys').stderr, flush=True)
            raise AssertionError(f"{kind}/{label}: model != reference")
        pass
    else:
        assert model[:256] == reference[:256], f"{kind}/{label}: model regs differ"
        meta_block = model[256 + 8:256 + 8 + 24]
        got = struct.unpack("<3Q", meta_block)
        assert got[0] == status and got[1] == 0 and got[2] == 0, \
            f"{kind}/{label}: meta {got} != [{status}, 0, 0]"

    assert (directory / "encoded.bin").exists()
    (directory / "link.ld").write_text(link_file(sizes))
    run([args.prefix + "as", "-march=rv64im", "-mabi=lp64",
         "-o", str(directory / "protocol.o"), str(directory / "protocol.S")])
    (directory / "driver.S").write_text(driver_text(regs, payloads, sizes))
    run([args.prefix + "as", "-march=rv64im", "-mabi=lp64",
         "-o", str(directory / "driver.o"), str(directory / "driver.S")])
    run([args.prefix + "ld", "--no-relax", "-T", str(directory / "link.ld"),
         "-o", str(directory / "gnu.elf"), str(directory / "protocol.o"),
         str(directory / "driver.o")])
    run([args.prefix + "objcopy", "-O", "binary", "--only-section=.text.protocol",
         str(directory / "gnu.elf"), str(directory / "gnu.bin")])
    assert (directory / "gnu.bin").read_bytes() == (directory / "encoded.bin").read_bytes(), \
        f"{kind}/{label}: GNU bytes != Lean emission"
    (directory / "encoded.S").write_text(
        '.option norvc\n.section .text.protocol, "ax", @progbits\n'
        '.global protocol_entry\nprotocol_entry:\n'
        f'.incbin "{directory / "encoded.bin"}"\n')
    run([args.prefix + "as", "-march=rv64im", "-mabi=lp64",
         "-o", str(directory / "encoded.o"), str(directory / "encoded.S")])
    outputs = {}
    for variant, obj in (("protocol", directory / "protocol.o"),
                         ("encoded", directory / "encoded.o")):
        elf = directory / f"{variant}.elf"
        run([args.prefix + "ld", "--no-relax", "-T", str(directory / "link.ld"),
             "-o", str(elf), str(obj), str(directory / "driver.o")])
        outputs[variant] = run([args.qemu, str(elf)], binary=True)
    if status == 0:
        for variant, raw in outputs.items():
            if raw != qemu_reference:
                diffs = [(i, raw[i], qemu_reference[i]) for i in range(min(len(raw), len(qemu_reference)))
                         if raw[i] != qemu_reference[i]]
                print(f"{kind}/{label}: qemu[{variant}] lens {len(raw)}/{len(qemu_reference)} {diffs[:6]}",
                      file=__import__('sys').stderr, flush=True)
                raise AssertionError(f"{kind}/{label}: qemu[{variant}] != reference")
    else:
        for variant, raw in outputs.items():
            assert raw[:256] == reference[:256], f"{kind}/{label}: qemu[{variant}] regs"
            qmeta = struct.unpack("<3Q", raw[256 + 8:256 + 8 + 24])
            assert qmeta[0] == status, f"{kind}/{label}: qemu status {qmeta[0]}"
            assert raw == bytes(qemu_reference), f"{kind}/{label}: qemu[{variant}] != reference"
    print(f"PASS {kind}/{label}", flush=True)
    return 1


def fixtures():
    rng = random.Random(2404)
    cases = ["", "A", "AB", "ABABAB", "A" * 64, "A" * 65, "A" * 200,
             "HelloHelloHelloHelloHello" * 40, "\x00" * 300,
             (bytes(range(256)) * 1).hex()] if False else []
    cases += ["", "A", "AB", "ABABAB", "A" * 64, "A" * 65, "A" * 200,
              "HelloHelloHelloHelloHello" * 40, "\x00" * 300, (bytes(range(256)) * 2)]
    for seed in range(12):
        length = rng.choice([2, 59, 60, 61, 62, 63, 255, 256, 257, 1000, 4096, 65540])
        cases.append(bytes(rng.getrandbits(8) for _ in range(length)).hex())
    return [bytes.fromhex(c) if isinstance(c, str) and all(
        ch in "0123456789abcdef" for ch in c) and len(c) % 2 == 0 else c.encode() if isinstance(c, str) else c for c in cases]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qemu", default=os.environ.get("QEMU_RISCV64", "qemu-riscv64"))
    parser.add_argument("--prefix", default="riscv64-unknown-elf-")
    args = parser.parse_args()
    import shutil
    shutil.rmtree(ROOT / ".lake/build/native/snappy", ignore_errors=True)
    run(["lake", "build", "codec-asm-snappy-probe"])
    total = 0

    messages = fixtures()
    oracle = go_oracle(*[("enc", m) for m in messages])
    compressed = bytes.fromhex if False else [bytes.fromhex(o) for o in oracle]

    # --- decode: golang-compressed blocks, model+GNU+QEMU agree, oracle re-checks
    index = 0
    for message, block in zip(messages, compressed):
        if message:
            assert go_oracle(("dec", block))[0] == message.hex(), "golang roundtrip"
        total += run_case(args, "decode", f"go-{index}", index, block, 0,
                          message, len(message), len(block))
        index += 1
    # self-encoded roundtrip through golang
    for message in messages[:8]:
        if not message: continue
        mine = naive_encode(message)
        assert go_oracle(("dec", mine))[0] == message.hex(), "golang decode of ours"
        total += run_case(args, "decode", f"self-{index}", index, mine, 0,
                          message, len(message), len(mine))
        index += 1
    # hand-written blocks: copies and literal length forms
    hand = [
        ("copy1", bytes([0x0C, 0x21, 0x00]), b"A" * 16),
        ("copy2", bytes([0x08, 0x26, 0x01, 0x00]), b"X" * 14),
        ("lit60", bytes([240, 199]) + b"B" * 200, b"B" * 200),
        ("lit62", bytes([248]) + struct.pack("<I", 699)[:3] + b"C" * 700, b"C" * 700),
        ("lit63", bytes([252]) + struct.pack("<I", 69999) + b"D" * 70000, b"D" * 70000),
    ]
    for i, (label, block, want) in enumerate(hand):
        got = go_oracle(("dec", block))[0]
        assert got == want.hex(), f"hand {label}: golang decoded {got[:40]} != {want[:40].hex()}"
        total += run_case(args, "decode", label, index, block, 0, want,
                          len(want), len(block))
        index += 1
    # decode error paths
    errors = [
        ("empty", b"", 1),
        ("trunc-header", b"\xac", 1),
        ("zero-offset", bytes([241, 0, 85]), 3),
        ("overrun", bytes([0x0B]) + b"\x00" * 4, 7),
    ]
    for label, block, status in errors:
        detail = go_oracle(("dec", block))[0]
        assert detail.startswith("err"), f"error case {label}: golang accepted {detail[:30]}"
        total += run_case(args, "decode", label, index, block, status, None, None, None)
        index += 1

    # --- encode: exact naive bytes; oracle decodes ours back to the input
    for i, message in enumerate(messages):
        mine = naive_encode(message)
        total += run_case(args, "encode", f"n-{i}", i, message, 0, mine,
                          len(mine), len(message))
        if message:
            got = go_oracle(("dec", mine))[0]
            if got != message.hex():
                print(f"encode/{i}: len {len(message)} mine {len(mine)} got {len(bytes.fromhex(got)) if got else 0}",
                      file=__import__('sys').stderr, flush=True)
            assert got == message.hex(), f"encode/{i}: oracle"

    print(f"PASS snappy: {total} cases on the Lean model, GNU-byte equality"
          f" and both QEMU paths, with golang oracles", flush=True)
    return 0


if __name__ == "__main__":
    import sys
    sys.exit(main())
