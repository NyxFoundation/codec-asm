"""Snappy wire cases, including forms not normally emitted by Go."""
from dataclasses import dataclass, replace
import random


@dataclass(frozen=True)
class Case:
    label: str
    kind: str
    data: bytes
    output: bytes = b""
    status: int = 0
    capacity: int = 256
    registers: tuple = ()
    no_metadata: bool = False


def varint(value):
    result = bytearray()
    while value >= 128:
        result.append((value & 127) | 128)
        value >>= 7
    return bytes(result) + bytes([value])


def literal(data, width=None):
    n = len(data) - 1
    if width is None and n < 60:
        return bytes([n << 2]) + data
    width = width or (n.bit_length() + 7) // 8
    return bytes([(59 + width) << 2]) + n.to_bytes(width, "little") + data


def encode(data):
    return varint(len(data)) + (literal(data) if data else b"")


def messages():
    rng = random.Random(2404)
    base = [b"", b"A", b"AB", b"ABABAB", b"A" * 200,
            b"Hello" * 200, bytes(range(256)) * 2]
    lengths = (2, 59, 60, 61, 62, 63, 64, 65, 127, 128, 255, 256, 257,
               4096, 65535, 65536, 65537, 70000)
    return base + [rng.randbytes(n) for n in lengths]


def valid_case(label, block, output):
    return Case(label, "decode", block, output, capacity=len(output))


def explicit_blocks():
    cases = [valid_case(f"literal-width-{width}", varint(4) + literal(b"test", width), b"test")
             for width in range(1, 5)]
    cases.append(valid_case("nonminimal-header", b"\x81\x80\x80\x80\x00\x00A", b"A"))
    cases.extend(valid_case(f"nonminimal-header-{n}", b"\x81" + b"\x80" * (n - 2)
                            + b"\x00\x00A", b"A") for n in range(6, 11))
    cases.append(valid_case("adjacent-literals", b"\x02\x00A\x00B", b"AB"))
    for operation, width in ((1, 1), (2, 2), (3, 4)):
        for offset in (1, 2, 5, 257):
            prefix = bytes(i % 256 for i in range(offset))
            length = 11 if operation == 1 else 64
            tag = (((length - 4) << 2) | ((offset >> 8) << 5) | 1
                   if operation == 1 else ((length - 1) << 2) | operation)
            operand = bytes([offset & 255]) if width == 1 else offset.to_bytes(width, "little")
            output = prefix + bytes(prefix[i % offset] for i in range(length))
            block = varint(len(output)) + literal(prefix) + bytes([tag]) + operand
            cases.append(valid_case(f"copy-{width}-offset-{offset}", block, output))
    return cases


def malformed_blocks():
    cases = [
        Case("empty-input", "decode", b"", status=1),
        Case("missing-tag", "decode", b"\x01", status=1),
        Case("header-overflow", "decode", b"\xff\xff\xff\xff\x10", status=2),
        Case("header-too-long", "decode", b"\x80" * 10 + b"\x00", status=2),
        Case("uint32-max-capacity", "decode", b"\xff\xff\xff\xff\x0f", status=5),
        Case("literal-overrun", "decode", b"\x01\x04AB", status=7),
        Case("literal-underflow", "decode", b"\x02\x04A", status=1),
        Case("trailing-empty", "decode", b"\x00\x00", status=9),
        Case("trailing-after-literal", "decode", b"\x01\x00Ax", b"A", status=9),
        Case("declared-mismatch", "decode", b"\x02\x00A", b"A", status=1),
        Case("copy-overrun", "decode", b"\x02\x00A\x01\x01", b"A", status=7),
    ]
    cases += [Case(f"header-truncated-{n}", "decode", b"\x80" * n, status=1)
              for n in range(1, 10)]
    cases += [Case(f"header-upper-bits-{n}", "decode", b"\x80" * n + b"\x01", status=2)
              for n in range(5, 10)]
    for width in range(1, 5):
        for count in range(width):
            block = b"\x01" + bytes([(59 + width) << 2]) + bytes(count)
            cases.append(Case(f"literal-truncated-{width}-{count}", "decode", block, status=1))
    for op, width in ((1, 1), (2, 2), (3, 4)):
        for count in range(width):
            block = b"\x05\x00A" + bytes([op]) + b"\x01" * count
            cases.append(Case(f"copy-truncated-{width}-{count}", "decode", block, b"A", status=1))
        for offset in (0, 2):
            block = b"\x05\x00A" + bytes([op]) + offset.to_bytes(width, "little")
            cases.append(Case(f"copy-invalid-{width}-{offset}", "decode", block, b"A", status=3))
    return cases


def geometry_cases():
    cases = []
    for kind in ("decode", "encode"):
        valid = Case("capacity-short", kind, b"\x01\x00A" if kind == "decode" else b"A",
                     status=5, capacity=0)
        cases.append(valid)
        for reg in (12, 14):
            cases.append(replace(valid, label=f"wrap-x{reg}", capacity=256, status=4,
                                 registers=((reg, (1 << 64) - 1),)))
        cases.append(replace(valid, label="short-metadata", status=4, no_metadata=True,
                             registers=((11, 23),)))
        cases.append(replace(valid, label="wrapping-metadata", status=4, no_metadata=True,
                             registers=((10, (1 << 64) - 8),)))
    cases.append(Case("encode-uint32-overflow", "encode", b"", status=2,
                      registers=((13, 1 << 32),)))
    return cases
