import CodecAsm.Asm.Arithmetic
import CodecAsm.Asm.Basic
import CodecAsm.Asm.Buffer
import CodecAsm.Codegen.Assembly
import CodecAsm.Codegen.Input
import CodecAsm.Codegen.CodecProbe
import CodecAsm.Spec.Codec.QuicVarint
import CodecAsm.Spec.Codec.UnsignedVarint
import CodecAsm.Spec.Codec.ProtobufVarint
import CodecAsm.Codegen.BufferProbe
import CodecAsm.Rv64.Execution
import CodecAsm.Rv64.SAsm

namespace CodecAsm.Codegen

open CodecAsm.Asm
open CodecAsm.Rv64

private def codecRoutineNames : List String := ["quic-encode", "quic-decode", "uvarint-encode", "uvarint-decode"]

private def usage : String :=
  "Usage: codec-asm-codegen (asm|hex) <routine>\n" ++
  "       codec-asm-codegen eval (add|min) <u64> <u64>\n" ++
  "       codec-asm-codegen eval-codec <routine> <value|hex> <capacity|length>\n" ++
  "       codec-asm-codegen eval-buffer <hex> <ref-offset> <slots> <write-flag>\n" ++
  "       codec-asm-codegen eval-clock <hex> <drift-ns> <sample-span-ns>\n" ++
  "Routines: add, min, quic-encode, quic-decode, uvarint-encode, uvarint-decode,\n" ++
  "          buffer-resolve, clock-check, sha256-compress, sha512-compress,\n" ++
  "          sha256, sha512, hmac-sha256, hkdf-extract, hkdf-expand, tls-label,\n" ++
  "          aes128-expand, aes128-block, aes128-hp, ghash, gcm-seal, gcm-open,\n" ++
  "          x25519-public, x25519-raw, x25519-shared, ed25519-public,\n" ++
  "          ed25519-sign, ed25519-verify, p256-public, p256-ecdh, p256-sign,\n" ++
  "          p256-verify, secp256k1-public, secp256k1-ecdh, secp256k1-sign,\n" ++
  "          secp256k1-verify, der-header, der-decode, protobuf-varint, public-key,\n" ++
  "          peer-id, time-decode, time-encode, quic-initial, quic-keys, quic-update,\n" ++
  "          quic-nonce, quic-number, quic-protect, quic-unprotect, quic-retry,\n" ++
  "          quic-retry-check, rsa-pkcs1-sha256, rsa-pss-rsae-sha256.\n" ++
  "Protocol leaves: " ++ String.intercalate ", " codecRoutineNames ++ "."

private def auxiliary (name : String) : Except String CodecAsm.Rv64.SAsm.Stmt :=
  match codecRoutine name with
  | some body => .ok body
  | none => .error "Unknown routine."

private def routine (name : String) : Except String CodecAsm.Rv64.SAsm.Stmt :=
  match name with
  | "add" => .ok CodecAsm.Asm.addWords
  | "min" => .ok CodecAsm.Asm.minWords
  | "buffer-resolve" => .ok CodecAsm.Asm.resolveBuffer
  | _ => auxiliary name

private def evalRoutine (name a b : String) : IO UInt32 := do
  unless name == "add" || name == "min" do return 2
  let .ok body := routine name | return 2
  let some lhs := CodecAsm.Codegen.parseWord a | return 2
  let some rhs := CodecAsm.Codegen.parseWord b | return 2
  let .ok code := body.lower | return 1
  let initial : _root_.CodecAsm.Rv64.State := { pc := 0x10000 }
  let state := ((initial.setReg .x10 lhs).setReg .x11 rhs).setReg .x8 0x11223344
  let .ok done := CodecAsm.Rv64.runUntil { base := 0x10000, code } 0 32 state | return 1
  let output := [done.state.getReg .x10, done.state.getReg .x11, done.state.getReg .x8]
  IO.println (CodecAsm.Codegen.hexBytes (CodecAsm.Codegen.wordBytes output))
  return 0

private def printProbe (result : Option ByteArray) : IO UInt32 := do
  let some bytes := result
    | (← IO.getStderr).putStrLn "Invalid probe input or execution."; return 2
  IO.println (CodecAsm.Codegen.hexBytes bytes)
  return 0

private def emit (format name : String) : IO UInt32 := do
  let .ok body := routine name
    | (← IO.getStderr).putStrLn "Unknown routine or invalid routine layout."; return 2
  let .ok code := body.lower
    | (← IO.getStderr).putStrLn "Assembly layout validation failed."; return 1
  let .ok bytes := CodecAsm.Rv64.encodeProgram code
    | (← IO.getStderr).putStrLn "Instruction encoding failed."; return 1
  match format with
  | "asm" => IO.print (CodecAsm.Codegen.assembly code); return 0
  | "hex" => IO.println (CodecAsm.Codegen.hexBytes bytes); return 0
  | _ => (← IO.getStderr).putStrLn usage; return 2

def main (args : List String) : IO UInt32 :=
  match args with
  | ["--help"] => do IO.println usage; return 0
  | ["eval", name, a, b] => evalRoutine name a b
  | ["eval-codec", name, argument, limit] => printProbe (CodecAsm.Codegen.evalCodec name argument limit)
  | ["eval-buffer", hex, offset, count, write] =>
    printProbe (CodecAsm.Codegen.evalBuffer hex offset count write)
  | [format, name] => emit format name
  | _ => do (← IO.getStderr).putStrLn usage; return 2

end CodecAsm.Codegen

-- Lake executables resolve the entry point at the root of the root module;
-- a namespaced `main` would leave the CLI as the bare Lean frontend.
def main (args : List String) : IO UInt32 := CodecAsm.Codegen.main args
