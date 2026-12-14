import CodecAsm.Asm.Basic
import CodecAsm.Asm.Crypto.Util

/-! Snappy block format leaves (RV64IM), the wire compression of the
`ssz_snappy` topics. `snappyDecode` accepts the full block grammar: a
LEB128 uint32 uncompressed-length header, literal runs in all four
length forms, and 1/2/4-byte copies with byte-wise forward semantics for
the overlapping offsets. `snappyEncode` is the naive sender: the header
varint plus one literal run in bounded long forms — valid snappy bytes,
not byte-equal to the Go encoder's output, so the differential checks
roundtrips in both directions.

Leaf ABI: a0/a1 meta pointer / length (≥ 24 bytes, three LE64 slots),
a2/a3 input pointer / length, a4/a5 output pointer / capacity. The meta
region receives the LE64 result triple `[status, bytesWritten,
bytesConsumed]`; a nonzero status carries the error code. Errors:
1 truncated input, 2 bad literal, 3 copy offset beyond the written
prefix, 4 bad region geometry, 5 capacity, 7 output overrun,
8 declared-length mismatch, 9 trailing bytes after the block.
Callee-saved registers and ra/sp/gp/tp are preserved; the other temps
are zeroed. -/

namespace CodecAsm.Asm.Snappy

open CodecAsm.Asm
open CodecAsm.Asm.Crypto.Util
open Rv64

abbrev imm (n : Nat) : BitVec 12 := BitVec.ofNat 12 n
abbrev shift (n : Nat) : BitVec 6 := BitVec.ofNat 6 n

/-- Poison the error code into `x29` and starve the loop counters `x6`/`x7`
and the flags so every loop exits at its next evaluation. -/
private def poison (code : Nat) : SAsm.Stmt :=
  .block [.ADDI .x29 .x0 (imm code), .ANDI .x7 .x0 0, .ANDI .x6 .x0 0, .ANDI .x31 .x0 0]


/-- Poison path usable before the loops exist: sets the error and stops.
Runs the same starvation so enclosing guards exit immediately. -/
private def poisonIf (c : SAsm.Cond) (code : Nat) : SAsm.Stmt :=
  .ite c (poison code) empty


/-- Validate the leaf regions: the input range must be addressable, the
output pointer 8-aligned, and the meta region at least 24 bytes. -/
private def validate : SAsm.Stmt :=
  sequence [
    .block [.ADDI .x5 .x10 (imm 4095), .ADDI .x6 .x11 (imm 4095),
            .ADDI .x30 .x0 24],
    poisonIf (.ltu .x5 .x6) 4,
    .block [.ADDI .x5 .x14 (imm 4095), .ADDI .x6 .x15 (imm 4095)],
    poisonIf (.ltu .x5 .x6) 4,
    poisonIf (.ltu .x11 .x30) 4]

/-- Store `r` into the eight little-endian bytes of `base + offset`. -/
private def storeLE (base r : Reg) (offset : Nat) : SAsm.Stmt := .block <|
  (List.range 8).flatMap fun i =>
    [.SRLI .x7 r (shift (8 * i)), .ANDI .x7 .x7 255, .SB base .x7 (imm (offset + i))]

/-- Leaf exit: `[status, written, consumed]` from `x29` and the cursors
(`x26` over output base `x14`, `x24` over input base `x12`). -/
private def finish : SAsm.Stmt :=
  sequence [
    storeLE .x10 .x29 0,
    .block [.SUB .x30 .x26 .x14], storeLE .x10 .x30 8,
    .block [.SUB .x30 .x24 .x12], storeLE .x10 .x30 16,
    .block [.ADDI .x29 .x0 0, .ADDI .x30 .x0 0, .ADDI .x31 .x0 0],
    leave]

/-- Rejected paths: the status keeps `x29`, written and consumed read 0. -/
private def finishFailed : SAsm.Stmt :=
  sequence [
    storeLE .x10 .x29 0,
    .block [.ADDI .x30 .x0 0], storeLE .x10 .x30 8,
    .block [.ADDI .x30 .x0 0], storeLE .x10 .x30 16,
    .block [.ADDI .x29 .x0 0, .ADDI .x30 .x0 0, .ADDI .x31 .x0 0],
    leave]

/-! Inner registers: `x24` input cursor, `x25` input end, `x26` output
cursor, `x6` output budget, `x7` pending run length, `x28` value or
offset scratch, `x29` error code, `x30` tag, `x31` operation or
continuation flag, `x5` loaded bytes. Cursor bases `x12`/`x14` and the
meta pointer `x10` come from the caller. -/

-- snappyDecode ---------------------------------------------------------------

/-- One unrolled LEB128 stage (shift `7 * k`): while `x31` marks a
continuation, take the next guarded byte into `x28` and refresh the flag
from its high bit. -/
private def headerStage (k : Nat) : SAsm.Stmt :=
  .ite (.ne .x31 .x0)
    (.ite (.geu .x24 .x25) (poison 1)
      (.block [.LBU .x5 .x24 0, .ADDI .x24 .x24 1, .SRLI .x31 .x5 7,
               .ANDI .x5 .x5 127, .SLLI .x5 .x5 (shift (7 * k)), .OR .x28 .x28 .x5]))
    empty

/-- The bounded header reader: the LEB128 uint32 uncompressed length in
`x28`; error 1 on exhaustion or a sixth continuation byte. -/
private def readHeader : SAsm.Stmt :=
  sequence [
    .block [.ADDI .x24 .x12 0, .ADD .x25 .x12 .x13, .ADDI .x26 .x14 0,
            .ANDI .x28 .x0 0, .ANDI .x29 .x0 0, .ANDI .x31 .x0 0],
    .ite (.geu .x24 .x25) (poison 1) empty,
    .ite (.ne .x29 .x0) empty
      (sequence [
        .block [.LBU .x5 .x24 0, .ADDI .x24 .x24 1, .SRLI .x31 .x5 7, .ANDI .x28 .x5 127],
        sequence ((List.range 4).map (fun k => headerStage (k + 1))),
        .ite (.ne .x31 .x0) (poison 1) empty])]

/-- Literal extended-length stage `k`: guarded read of byte `k` into
`x28` at shift `8 * k` (length bytes are little-endian). -/
private def literalStage (k : Nat) : SAsm.Stmt :=
  .ite (.geu .x24 .x25) (poison 2)
    (.block [.LBU .x5 .x24 0, .ADDI .x24 .x24 1,
             .SLLI .x5 .x5 (shift (8 * k)), .OR .x28 .x28 .x5])

/-- Literal forms 60..63: read 1..4 little-endian length bytes into
`x28`, then `x27 = x28 + 1`. -/
private def literalForm (form : Nat) (count : Nat) : SAsm.Stmt :=
  sequence [
    .block [.ADDI .x30 .x0 (imm form)],
    .ite (.eq .x7 .x30)
      (.ite (.geu .x24 .x25) (poison 2)
        (sequence [.block [.ANDI .x28 .x0 0],
                   sequence ((List.range count).map (fun k => literalStage k)),
                   .block [.ADDI .x27 .x28 1]]))
      empty]

/-- Literal length from tag `x30`: form `< 60` gives length `form + 1`,
forms 60..63 read 1..4 length bytes and give `value + 1`. Errors 2/7.
Result on `x27`. -/
private def decodeLiteralLength : SAsm.Stmt :=
  sequence [
    .block [.SRLI .x7 .x30 2, .ADDI .x30 .x0 59],
    .ite (.ltu .x7 .x30)
      (sequence [.block [.ADDI .x27 .x7 1],
                 .ite (.ltu .x6 .x27) (poison 7) empty])
      empty,
    (literalForm 60 1),
    (literalForm 61 2),
    (literalForm 62 3),
    (literalForm 63 4),
    .ite (.ne .x29 .x0) empty (.ite (.ltu .x6 .x27) (poison 7) empty)]

/-- Copy operand resolution for operations 1/2/3: `x27` = run length,
`x28` = back reference (the stored value carries `offset - 1`). Error 1
on operand underflow; every branch re-checks its operand bytes against
the remaining input. -/
private def decodeCopyLength : SAsm.Stmt :=
  sequence [
    .block [.SRLI .x7 .x30 2, .ADDI .x28 .x0 1, .ADDI .x30 .x0 2],
    .ite (.eq .x31 .x28)
      (sequence [
        .block [.SUB .x5 .x25 .x24, .ADDI .x30 .x0 1],
        .ite (.ltu .x5 .x30) (poison 1) empty,
        .ite (.ne .x29 .x0) empty
          (sequence [.block [.ANDI .x27 .x7 7, .ADDI .x27 .x27 4,
                             .SRLI .x28 .x7 5, .SLLI .x28 .x28 8,
                             .LBU .x5 .x24 0, .ADD .x28 .x28 .x5,
                             .ADDI .x28 .x28 1, .ADDI .x24 .x24 1]])])
      empty,
    .ite (.eq .x31 .x30)
      (sequence [
        .block [.SUB .x5 .x25 .x24, .ADDI .x30 .x0 2],
        .ite (.ltu .x5 .x30) (poison 1) empty,
        .ite (.ne .x29 .x0) empty
          (sequence [.block [.ANDI .x27 .x7 63, .ADDI .x27 .x27 1,
                             .LBU .x5 .x24 0, .LBU .x30 .x24 1,
                             .SLLI .x30 .x30 8, .OR .x30 .x30 .x5,
                             .ADDI .x30 .x30 1, .ADDI .x28 .x30 0,
                             .ADDI .x24 .x24 2]])])
      empty,
    .block [.ADDI .x30 .x0 3],
    .ite (.eq .x31 .x30)
      (sequence [
        .block [.SUB .x5 .x25 .x24, .ADDI .x30 .x0 4],
        .ite (.ltu .x5 .x30) (poison 1) empty,
        .ite (.ne .x29 .x0) empty
          (sequence [.block [.ANDI .x27 .x7 63, .ADDI .x27 .x27 1,
                             .LBU .x5 .x24 0, .LBU .x30 .x24 1,
                             .SLLI .x30 .x30 8, .OR .x30 .x30 .x5,
                             .LBU .x5 .x24 2, .SLLI .x5 .x5 16, .OR .x30 .x30 .x5,
                             .LBU .x5 .x24 3, .SLLI .x5 .x5 24, .OR .x30 .x30 .x5,
                             .ADDI .x30 .x30 1, .ADDI .x28 .x30 0,
                             .ADDI .x24 .x24 4]])])
      empty]

/-- The literal-input copy loop: budget `x6` and run length `x7` both
walk to zero. -/
private def literalLoop : SAsm.Stmt :=
  .loop (.ne .x7 .x0)
    (.block [.LBU .x5 .x24 0, .SB .x26 .x5 0,
             .ADDI .x26 .x26 1, .ADDI .x24 .x24 1,
             .ADDI .x7 .x7 (imm 4095), .ADDI .x6 .x6 (imm 4095)])

/-- The output-copy loop: byte-wise forward copies give overlapping
offsets their well-defined semantics; `x28` carries the back reference. -/
private def backLoop : SAsm.Stmt :=
  .loop (.ne .x7 .x0)
    (.block [.SUB .x5 .x26 .x28, .LBU .x5 .x5 0, .SB .x26 .x5 0,
             .ADDI .x26 .x26 1,
             .ADDI .x7 .x7 (imm 4095), .ADDI .x6 .x6 (imm 4095)])

/-- The shared copy section: the literal branch checks the input bound,
the copy branch checks the back reference against the written prefix and
the output budget. -/
private def copySection : SAsm.Stmt :=
  .ite (.eq .x31 .x0)
    (sequence [.block [.SUB .x5 .x25 .x24],
               .ite (.ltu .x5 .x27) (poison 2) empty,
               .ite (.ne .x29 .x0) empty literalLoop])
    (sequence [.ite (.eq .x28 .x0) (poison 3) empty,
               .ite (.ne .x29 .x0) empty
                 (sequence [.block [.SUB .x30 .x26 .x14],
                            .ite (.ltu .x30 .x28) (poison 3) empty,
                            .ite (.ne .x29 .x0) empty
                              (.ite (.ltu .x6 .x27) (poison 7) empty),
                            .ite (.ne .x29 .x0) empty backLoop])])

/-- One snappy element: tag classification, length resolution and the
shared copy section. -/
private def decodeBody : SAsm.Stmt :=
  sequence [
    .ite (.geu .x24 .x25) (poison 1) empty,
    .ite (.ne .x29 .x0) empty
      (sequence [
        .block [.LBU .x30 .x24 0, .ADDI .x24 .x24 1, .ANDI .x31 .x30 3],
        .ite (.eq .x31 .x0) decodeLiteralLength empty,
        .ite (.ne .x31 .x0) decodeCopyLength empty,
        .ite (.ne .x29 .x0) empty copySection])]

/-- `snappyDecode`: the full block-format decoder. -/
def snappyDecode : SAsm.Stmt :=
  sequence [
    enter,
    validate,
    readHeader,
    .ite (.ne .x29 .x0) empty (.ite (.ltu .x15 .x28) (poison 6) empty),
    .ite (.ne .x29 .x0) empty
      (sequence [.block [.ADDI .x6 .x28 0], .loop (.ne .x6 .x0) decodeBody]),
    .ite (.ne .x29 .x0)
      finishFailed
      (.ite (.ne .x24 .x25)
        (sequence [.block [.ADDI .x29 .x0 9], finishFailed])
        finish)]

-- snappyEncode ---------------------------------------------------------------

/-- Emit the LEB128 of `x28` (uint32, at most five bytes). -/
private def emitVarint : SAsm.Stmt :=
  sequence [
    .block [.ADDI .x31 .x0 128],
    .loop (.geu .x28 .x31)
      (.block [.ANDI .x5 .x28 127, .ORI .x5 .x5 128, .SB .x26 .x5 0,
               .ADDI .x26 .x26 1, .SRLI .x28 .x28 7]),
    .block [.SB .x26 .x28 0, .ADDI .x26 .x26 1]]

/-- The naive literal writer: the tag in the fitting length form and the
input bytes verbatim. -/
private def encodeLiteral : SAsm.Stmt :=
  sequence [
    .block [.ADDI .x30 .x0 61],
    .ite (.ltu .x13 .x30)
      (sequence [.block [.ADDI .x5 .x13 (imm 4095), .SLLI .x5 .x5 2,
                         .SB .x26 .x5 0, .ADDI .x26 .x26 1]])
      empty,
    .block [.ADDI .x28 .x0 257],
    .ite (.ltu .x13 .x28)
      (sequence [.block [.ADDI .x5 .x0 240, .SB .x26 .x5 0,
                         .ADDI .x26 .x26 1,
                         .ADDI .x5 .x13 (imm 4095), .ANDI .x5 .x5 255,
                         .SB .x26 .x5 0, .ADDI .x26 .x26 1]])
      empty,
    .block [.ADDI .x5 .x0 248, .SB .x26 .x5 0,
            .ADDI .x26 .x26 1,
            .ADDI .x5 .x13 (imm 4095),
            .ANDI .x31 .x5 255, .SB .x26 .x31 0,
            .ADDI .x26 .x26 1,
            .SRLI .x31 .x5 8, .ANDI .x31 .x31 255,
            .SB .x26 .x31 0, .ADDI .x26 .x26 1,
            .SRLI .x31 .x5 16, .ANDI .x31 .x31 255,
            .SB .x26 .x31 0, .ADDI .x26 .x26 1],
    .block [.ADDI .x6 .x13 0],
    .loop (.ne .x6 .x0)
      (.block [.LBU .x5 .x24 0, .SB .x26 .x5 0,
               .ADDI .x26 .x26 1, .ADDI .x24 .x24 1,
               .ADDI .x6 .x6 (imm 4095)])]

/-- `snappyEncode`: the naive single-literal writer — the header varint
of the input length, a literal tag in the fitting length form and the
input bytes verbatim (an empty input encodes to an empty output). -/
def snappyEncode : SAsm.Stmt :=
  sequence [
    enter,
    validate,
    .block [.ADDI .x24 .x12 0, .ADD .x25 .x12 .x13, .ADDI .x26 .x14 0,
            .ANDI .x29 .x0 0, .ANDI .x31 .x0 0],
    .block [.ADDI .x5 .x13 10],
    poisonIf (.ltu .x15 .x5) 5,
    .ite (.ne .x29 .x0) empty
      (.ite (.eq .x13 .x0) empty
        (sequence [.block [.ADDI .x28 .x13 0], emitVarint, encodeLiteral])),
    .ite (.ne .x29 .x0) finishFailed finish]

end CodecAsm.Asm.Snappy
