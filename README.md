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

```sh
lake build
lake exe codec-asm-tests
lake exe codec-asm-kraken-smoke
lake env lean lean/CodecAsm/Tests/Axioms.lean
```
