# codec-asm

Verified Lean 4 codec layer of the asm family: the M1 leaf codecs (QUIC varint,
multiformats unsigned varint, protobuf uint64, buffer resolver), the ASM encode
helpers, and the frozen RV64 proof base (machine model, SAsm vocabulary, buffer
and protobuf contracts) that the sibling repositories refine against.

## Layout

| Path | Contents |
| --- | --- |
| `lean/CodecAsm/` | Executable specs (`Spec`), proof assets (`Refinement`), the `Rv64` machine model, `Codegen` emission/probes and `Tests` |
| `asm/rv64/CodecAsm/Asm/` | LeanAsm-based ASM leaves: instruction arithmetic, buffer resolver, codec leaves, shared frame helpers (`Asm.Crypto.{Util,Link,Sha2}`) and span descriptors |
| `asm/x86-64/` | Kraken-verified x86-64 track (first family application target; placeholder until the leaf port unit) |
| `platform/` | Host adapter glue (deferred unit) |
| `tests/` | Python differential harnesses (native instruction/codec/buffer/ISA checks) |
| `bench/` | Instruction-count and resource measurements (deferred unit) |

## Dependencies

| Dependency | Pin |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.35.0` |
| [LeanAsm](https://github.com/NyxFoundation/LeanAsm) | `f8be877a3018dd4338589a00f41d76d1b36a1876` (frozen RV64 base) |
| [Kraken](https://github.com/AeneasVerif/kraken) | `58b530af382b0739e72531ff0a153f284b792873` (family pin, goldilocks-asm pattern) |

Provenance: assets extracted from [NyxFoundation/p2p-asm](https://github.com/NyxFoundation/p2p-asm)
(see `LICENSES/` for upstream licenses). Family standard:
[`NyxFoundation/verity@d67f082/docs/asm-standard/ARCHITECTURE.md`](https://github.com/NyxFoundation/verity/blob/d67f082ae2f85d1c557bab1e9ed39f13aea9a5f7/docs/asm-standard/ARCHITECTURE.md) (README updates once placed).

## Build

### Snappy block codec

`CodecAsm.Asm.Snappy.snappyDecode` and `snappyEncode` emit RV64IM leaves
for Snappy blocks. Encoding uses one literal; decoding supports all copy
and literal forms, overlapping copies and Go-compatible length headers.
These new leaves have differential tests; their proofs are deferred.

Install Lean/Lake using `lean-toolchain`, Go 1.26 or newer,
`riscv64-unknown-elf-{as,ld,objcopy}` and `qemu-riscv64`, all on `PATH`.
From a clean checkout, run:

```sh
python3 tests/native/snappy.py
```

The harness builds its probe and the pinned `github.com/golang/snappy`
v0.0.4 oracle, compares complete registers and guarded memory snapshots,
checks GNU instruction bytes and executes both GNU and Lean encodings in
QEMU. It also decodes actual ASM encoder output with Go. Results, step
counts and instruction coverage are in `.lake/build/native/snappy/report.json`.
Use `--filter go-1` for the original one-byte decode regression.

The six argument registers carry metadata, input and output pointer/length
pairs. Metadata stores three LE64 words: status, written, consumed.
Buffers and the 112-byte stack frame must be mapped and disjoint. On an
error, counts are zero; output may contain a decoded prefix and must be
discarded. A short or wrapping metadata region is never written and
returns 4 in a0. The full ABI and status codes are documented in
`asm/rv64/CodecAsm/Asm/Snappy.lean`.

### Existing codec and proof checks

```sh
lake build
lake exe codec-asm-tests
lake exe codec-asm-kraken-smoke
lake env lean lean/CodecAsm/Tests/Axioms.lean
```
