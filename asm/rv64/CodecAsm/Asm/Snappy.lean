import CodecAsm.Asm.Basic
import CodecAsm.Asm.Crypto.Util
import CodecAsm.Rv64.SAsm

/-! Snappy block-format RV64IM leaves; no framed-stream header or checksum.

ABI: a0/a1 metadata pointer/capacity, a2/a3 input pointer/length, a4/a5
output pointer/capacity. Metadata is three LE64 words [status, written,
consumed]. Success keeps a0; failure reports zero counts and may leave a
decoded prefix in output. The input, output, metadata and 112-byte stack
frame must be mapped with the appropriate permissions and mutually disjoint.
Byte buffers need no alignment; sp must be 16-byte aligned. Callee-saved
registers, ra/sp/gp/tp are preserved, other temporaries cleared.

Status: 1 truncated input, 2 invalid uint32 length, 3 invalid copy offset,
4 wrapping region, 5 output capacity, 7 run exceeds declared output length,
9 trailing bytes. If metadata is shorter than 24 bytes or wraps, no metadata
is written and a0 returns 4. Addressability and disjointness are caller
preconditions; integer ranges are checked before input/output access.

The encoder emits one literal with the smallest length form. Empty input
encodes as [0]. The decoder accepts every literal and copy form, including
overlapping copies and non-minimal length encodings accepted by Go Snappy.
-/

namespace CodecAsm.Asm.Snappy

open CodecAsm.Asm CodecAsm.Asm.Crypto.Util Rv64

private def poison (code : Nat) : SAsm.Stmt :=
  .block [.ADDI .x29 .x0 (imm code), .ADDI .x6 .x0 0,
    .ADDI .x7 .x0 0, .ADDI .x31 .x0 0]

private def success (body : SAsm.Stmt) : SAsm.Stmt :=
  .ite (.eq .x29 .x0) body empty

private def check (condition : SAsm.Cond) (code : Nat) : SAsm.Stmt :=
  success (.ite condition (poison code) empty)

private def storeLE (base value : Reg) (offset : Nat) : SAsm.Stmt :=
  .block <| (List.range 8).flatMap fun i =>
    [.SRLI .x7 value (BitVec.ofNat 6 (8 * i)), .SB base .x7 (imm (offset + i))]

private def finishSuccess : SAsm.Stmt := sequence [
  storeLE .x10 .x29 0,
  .block [.SUB .x30 .x26 .x14], storeLE .x10 .x30 8,
  .block [.SUB .x30 .x24 .x12], storeLE .x10 .x30 16, leave]

private def finishFailed : SAsm.Stmt := sequence [
  storeLE .x10 .x29 0, storeLE .x10 .x0 8, storeLE .x10 .x0 16, leave]

private def finish : SAsm.Stmt :=
  .ite (.eq .x29 .x0) finishSuccess finishFailed

private def validateRegions : SAsm.Stmt := sequence [
  .block [.ADDI .x29 .x0 0, .ADDI .x24 .x12 0,
    .ADD .x25 .x12 .x13, .ADDI .x26 .x14 0],
  check (.ltu .x25 .x12) 4,
  .block [.ADD .x5 .x14 .x15], check (.ltu .x5 .x14) 4]

private def withMetadata (body : SAsm.Stmt) : SAsm.Stmt := sequence [
  enter, .block [.ADDI .x5 .x0 24, .ADD .x6 .x10 .x5],
  .ite (.ltu .x11 .x5) (sequence [.block [.ADDI .x10 .x0 4], leave])
    (.ite (.ltu .x6 .x10) (sequence [.block [.ADDI .x10 .x0 4], leave])
      body)]

/-! Inner registers: x24 input cursor, x25 input end, x26 output cursor,
x6 remaining output, x27 run length, x28 value/offset, x29 status,
x30 scratch, x31 tag operation/continuation, x5/x7 scratch. -/

private def headerValue (index : Nat) : SAsm.Stmt := sequence [
  .block [.SRLI .x31 .x5 7, .ANDI .x5 .x5 127],
  if index == 4 then sequence [
    .block [.ADDI .x30 .x0 16], check (.geu .x5 .x30) 2]
  else if index > 4 then check (.ne .x5 .x0) 2 else empty,
  if index == 9 then check (.ne .x31 .x0) 2 else empty,
  if index < 5 then success (.block [
    .SLLI .x5 .x5 (BitVec.ofNat 6 (7 * index)), .OR .x28 .x28 .x5]) else empty]

private def headerStage (index : Nat) : SAsm.Stmt :=
  success (.ite (.ne .x31 .x0)
    (.ite (.eq .x24 .x25) (poison 1) (sequence [
      .block [.LBU .x5 .x24 0, .ADDI .x24 .x24 1],
      headerValue index]))
    empty)

private def readHeader : SAsm.Stmt := sequence [
  .block [.ADDI .x28 .x0 0, .ADDI .x31 .x0 1],
  sequence ((List.range 10).map headerStage),
  check (.ltu .x15 .x28) 5]

private def readLiteralLength : SAsm.Stmt := sequence [
  .block [.SRLI .x27 .x30 2, .ADDI .x5 .x0 60],
  .ite (.ltu .x27 .x5) (.block [.ADDI .x27 .x27 1])
    (sequence [
      .block [.ADDI .x7 .x27 (-59), .SUB .x5 .x25 .x24],
      check (.ltu .x5 .x7) 1,
      success (sequence [
        .block [.ADDI .x28 .x0 0, .ADDI .x30 .x0 0],
        .loop (.ne .x7 .x0) (.block [
          .LBU .x5 .x24 0, .SLL .x5 .x5 .x30, .OR .x28 .x28 .x5,
          .ADDI .x24 .x24 1, .ADDI .x30 .x30 8, .ADDI .x7 .x7 (-1)]),
        .block [.ADDI .x27 .x28 1]])])]

private def readCopyOffset (width : Nat) : SAsm.Stmt := sequence [
  .block [.SUB .x5 .x25 .x24, .ADDI .x7 .x0 (imm width)],
  check (.ltu .x5 .x7) 1,
  success (sequence [
    if width == 1 then .block [
      .SRLI .x27 .x30 2, .ANDI .x27 .x27 7, .ADDI .x27 .x27 4,
      .SRLI .x28 .x30 5, .SLLI .x28 .x28 8]
    else .block [.SRLI .x27 .x30 2, .ADDI .x27 .x27 1, .ADDI .x28 .x0 0],
    .block <| (List.range width).flatMap fun i =>
      [.LBU .x5 .x24 (imm i), .SLLI .x5 .x5 (BitVec.ofNat 6 (8 * i)),
        .OR .x28 .x28 .x5],
    .block [.ADDI .x24 .x24 (imm width)]])]

private def readCopy : SAsm.Stmt := sequence [
  .block [.ADDI .x5 .x0 1],
  .ite (.eq .x31 .x5) (readCopyOffset 1) (sequence [
    .block [.ADDI .x5 .x0 2],
    .ite (.eq .x31 .x5) (readCopyOffset 2) (readCopyOffset 4)]),
  check (.eq .x28 .x0) 3,
  .block [.SUB .x5 .x26 .x14], check (.ltu .x5 .x28) 3]

private def literalLoop : SAsm.Stmt :=
  .loop (.ne .x7 .x0) (.block [
    .LBU .x5 .x24 0, .SB .x26 .x5 0,
    .ADDI .x24 .x24 1, .ADDI .x26 .x26 1, .ADDI .x7 .x7 (-1)])

private def copyLoop : SAsm.Stmt :=
  .loop (.ne .x7 .x0) (.block [
    .SUB .x5 .x26 .x28, .LBU .x5 .x5 0, .SB .x26 .x5 0,
    .ADDI .x26 .x26 1, .ADDI .x7 .x7 (-1)])

private def copyRun : SAsm.Stmt := sequence [
  check (.ltu .x6 .x27) 7,
  success (.ite (.eq .x31 .x0) (sequence [
    .block [.SUB .x5 .x25 .x24], check (.ltu .x5 .x27) 1,
    success (sequence [.block [.ADDI .x7 .x27 0], literalLoop])])
    (sequence [.block [.ADDI .x7 .x27 0], copyLoop])),
  success (.block [.SUB .x6 .x6 .x27])]

private def decodeBody : SAsm.Stmt :=
  .ite (.eq .x24 .x25) (poison 1) (sequence [
    .block [.LBU .x30 .x24 0, .ADDI .x24 .x24 1, .ANDI .x31 .x30 3],
    .ite (.eq .x31 .x0) readLiteralLength readCopy,
    success copyRun])

/-- Decode a complete block; one budget decrement per completed run. -/
def snappyDecode : SAsm.Stmt := withMetadata (sequence [
  validateRegions, success readHeader,
  success (sequence [.block [.ADDI .x6 .x28 0],
    .loop (.ne .x6 .x0) decodeBody]),
  check (.ne .x24 .x25) 9, finish])

private def emitVarint : SAsm.Stmt := sequence [
  .block [.ADDI .x28 .x13 0, .ADDI .x30 .x0 128],
  .loop (.geu .x28 .x30) (.block [
    .ANDI .x5 .x28 127, .ORI .x5 .x5 128, .SB .x26 .x5 0,
    .ADDI .x26 .x26 1, .SRLI .x28 .x28 7]),
  .block [.SB .x26 .x28 0, .ADDI .x26 .x26 1]]

/-- x27 = total encoded size; x7 = literal-length byte count (0..4). -/
private def encodedSize : SAsm.Stmt := sequence [
  .block [.SRLI .x5 .x13 32], check (.ne .x5 .x0) 2,
  .block [.ADDI .x27 .x13 1, .ADDI .x28 .x13 0, .ADDI .x30 .x0 128],
  .loop (.geu .x28 .x30) (.block [.ADDI .x27 .x27 1, .SRLI .x28 .x28 7]),
  .block [.ADDI .x7 .x0 0, .ADDI .x30 .x0 60],
  .ite (.ltu .x30 .x13) (sequence [
    .block [.ADDI .x28 .x13 (-1)],
    .loop (.ne .x28 .x0) (.block [.ADDI .x7 .x7 1, .SRLI .x28 .x28 8])]) empty,
  .ite (.ne .x13 .x0) (.block [.ADDI .x27 .x27 1, .ADD .x27 .x27 .x7]) empty,
  check (.ltu .x15 .x27) 5]

private def emitLiteral : SAsm.Stmt := sequence [
  .block [.ADDI .x28 .x13 (-1)],
  .ite (.eq .x7 .x0) (.block [.SLLI .x5 .x28 2])
    (.block [.ADDI .x5 .x7 59, .SLLI .x5 .x5 2]),
  .block [.SB .x26 .x5 0, .ADDI .x26 .x26 1],
  .loop (.ne .x7 .x0) (.block [
    .SB .x26 .x28 0, .ADDI .x26 .x26 1,
    .SRLI .x28 .x28 8, .ADDI .x7 .x7 (-1)]),
  .block [.ADDI .x7 .x13 0], literalLoop]

/-- A uint32 length followed by one literal, or [0] for empty input. -/
def snappyEncode : SAsm.Stmt := withMetadata (sequence [
  validateRegions, success encodedSize,
  success (sequence [emitVarint, .ite (.ne .x13 .x0) emitLiteral empty]), finish])

end CodecAsm.Asm.Snappy
