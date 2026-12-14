"""Guarded RV64 model/GNU/QEMU runner for the Snappy ABI."""
import json
import struct
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BUILD = ROOT / ".lake/build/native/snappy"
BASES = tuple((i + 1) * 0x100000 for i in range(6))
SP = 0x400F80
PRESERVED = {1, 2, 3, 4, 8, 9, 10, *range(18, 28)}
PROBE = ROOT / ".lake/build/bin/codec-asm-snappy-probe"


def run(command, cwd=ROOT, binary=False, timeout=120):
    result = subprocess.run(command, cwd=cwd, capture_output=True,
                            text=not binary, timeout=timeout, check=False)
    if result.returncode:
        raise RuntimeError(f"{command[0]} exited {result.returncode}: "
                           f"{result.stdout[-2000:]} {result.stderr[-2000:]}")
    return result.stdout


def guarded(payload):
    return b"\xa7" * 8 + payload + b"\xb9" * 8


def seed(case, index):
    regs = [0x1020304050607000 + index * 32 + i for i in range(32)]
    regs[0:4] = [0, 0x80000, SP, BASES[5]]
    regs[10:16] = [BASES[0] + 8, 240, BASES[1] + 8, len(case.data),
                   BASES[2] + 8, case.capacity]
    for reg, value in case.registers:
        regs[reg] = value
    regions = [guarded(b"\x5a" * 240), guarded(case.data),
               guarded(b"\xcd" * case.capacity), guarded(b"\xcc" * 4096),
               guarded(bytes(range(64))), guarded(bytes(1040))]
    return regs, regions


def expected(case, regs, regions):
    after = [v if i in PRESERVED else 0 for i, v in enumerate(regs)]
    outputs = list(regions)
    if case.no_metadata:
        after[10] = 4
    else:
        counts = (0, 0) if case.status else (len(case.output), len(case.data))
        outputs[0] = guarded(struct.pack("<3Q", case.status, *counts) + b"\x5a" * 216)
    outputs[2] = guarded(case.output + b"\xcd" * (case.capacity - len(case.output)))
    stack = bytearray(regions[3])
    offset = SP - BASES[3] - 112
    stack[offset:offset + 112] = bytes(112)
    outputs[3] = bytes(stack)
    registers = struct.pack("<32Q", *after)
    model = registers + b"".join(outputs)
    outputs[5] = registers + outputs[5][256:]
    return model, b"".join(outputs)


def linker():
    headers = ['text PT_LOAD FLAGS(5);', 'return PT_LOAD FLAGS(5);']
    sections = ['. = 0x10000; .text.protocol : { *(.text.protocol) } :text',
                '. = 0x80000; .text.return : { *(.text.return) } :return',
                '.text.start : { *(.text.start) } :return']
    for i, base in enumerate(BASES):
        headers.append(f'r{i} PT_LOAD FLAGS({6 if i in (0, 2, 3, 5) else 4});')
        sections.append(f'. = {base}; .data.r{i} : {{ *(.data.r{i}) }} :r{i}')
    return 'ENTRY(_start)\nPHDRS {\n' + '\n'.join(headers) + '\n}\nSECTIONS {\n' + '\n'.join(sections) + '\n}\n'


def driver(regs, regions, directory):
    lines = ['.option norvc', '.option norelax',
             '.section .text.return, "ax", @progbits', 'returned:']
    lines.extend(f'sd x{i}, {8 * i}(gp)' for i in range(32))
    for base, region in zip(BASES, regions):
        lines.extend(['li a0, 1', f'li a1, {base}', f'li a2, {len(region)}',
                      'li a7, 64', 'ecall'])
    lines.extend(['li a0, 0', 'li a7, 93', 'ecall',
                  '.section .text.start, "ax", @progbits', '.global _start', '_start:'])
    lines.extend(f'li x{i}, {regs[i]}' for i in range(1, 32))
    lines.extend(['jal x0, protocol_entry'])
    offset = 256
    for i, region in enumerate(regions):
        flags = "aw" if i in (0, 2, 3, 5) else "a"
        lines.extend([f'.section .data.r{i}, "{flags}", @progbits',
                      f'.incbin "{directory / "case-0/before.bin"}", {offset}, {len(region)}'])
        offset += len(region)
    return "\n".join(lines) + "\n"


def assert_bytes(actual, wanted, label):
    if actual == wanted:
        return
    at = next((i for i, (a, b) in enumerate(zip(actual, wanted)) if a != b), None)
    raise AssertionError(f"{label}: length {len(actual)}/{len(wanted)}, first mismatch {at}")


def qemu_paths(args, directory, regs, regions, reference):
    (directory / "driver.S").write_text(driver(regs, regions, directory))
    (directory / "link.ld").write_text(linker())
    (directory / "encoded.S").write_text(
        '.option norvc\n.section .text.protocol, "ax", @progbits\n'
        '.global protocol_entry\nprotocol_entry:\n'
        f'.incbin "{directory / "encoded.bin"}"\n')
    for name in ("driver", "protocol", "encoded"):
        run([args.prefix + "as", "-march=rv64im", "-mabi=lp64", "-o",
             str(directory / f"{name}.o"), str(directory / f"{name}.S")])
    for name in ("protocol", "encoded"):
        elf = directory / f"{name}.elf"
        run([args.prefix + "ld", "--no-relax", "-T", str(directory / "link.ld"),
             "-o", str(elf), str(directory / f"{name}.o"), str(directory / "driver.o")])
        assert_bytes(run([args.qemu, str(elf)], binary=True), reference, f"{name} QEMU")
    run([args.prefix + "objcopy", "-O", "binary", "--only-section=.text.protocol",
         str(directory / "protocol.elf"), str(directory / "gnu.bin")])
    assert_bytes((directory / "gnu.bin").read_bytes(),
                 (directory / "encoded.bin").read_bytes(), "GNU encoding")


def run_case(args, case, index):
    directory = BUILD / case.kind / f"{index:04}-{case.label}"
    (directory / "case-0").mkdir(parents=True, exist_ok=True)
    regs, regions = seed(case, index)
    before = struct.pack("<32Q", *regs) + b"".join(regions)
    (directory / "case-0/before.bin").write_bytes(before)
    (directory / "case-0/sizes.bin").write_bytes(struct.pack("<6Q", *(len(r) for r in regions)))
    run([str(PROBE), "snappy-" + case.kind, str(directory)])
    model = (directory / "case-0/after.bin").read_bytes()
    model_reference, native_reference = expected(case, regs, regions)
    assert_bytes(model, model_reference, case.label + " model")
    qemu_paths(args, directory, regs, regions, native_reference)
    coverage = json.loads((directory / "case-0/coverage.json").read_text())
    output_start = 256 + len(regions[0]) + len(regions[1]) + 8
    actual_output = model[output_start:output_start + len(case.output)]
    return {"kind": case.kind, "label": case.label, "status": case.status,
            "steps": int((directory / "case-0/steps.txt").read_text()),
            "coverage": coverage}, actual_output
