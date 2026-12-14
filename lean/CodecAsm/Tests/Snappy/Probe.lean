import CodecAsm.Asm.Snappy
import CodecAsm.Codegen.Assembly
import CodecAsm.Rv64.Execution
import CodecAsm.Tests.Snappy.Support

/-! The snappy probe: `snappy-probe (snappy-decode|snappy-encode)
case-directory` runs one prepared case, writes its after-snapshot with a
step count and the emitted protocol for the GNU/QEMU harness. Execution
stops at the `x1` return sentinel 0x80000 outside the code image. -/

namespace CodecAsm.Tests.Snappy

open CodecAsm.Asm.Snappy CodecAsm.Asm CodecAsm.Rv64
open LeanAsm.Rv64 (Image runUntil)

def code : String → SAsm.Stmt
  | "snappy-decode" => snappyDecode
  | "snappy-encode" => snappyEncode
  | _ => .block []

def probe (kind : String) (dir : System.FilePath) : IO Unit := do
  let c ← loadCase dir
  let stmt := code kind
  let .ok lowered := stmt.lower | throw (IO.userError "SAsm validation")
  let .ok bytes := encodeProgram lowered
    | throw (IO.userError "encode failed")
  IO.FS.writeFile (dir / "protocol.S") (CodecAsm.Codegen.assembly lowered)
  IO.FS.writeBinFile (dir / "encoded.bin") bytes
  let image : Image := { base := 0x10000, code := lowered }
  match runUntil image 0x80000 (100000000) c.start with
  | .ok done =>
    IO.FS.writeBinFile (dir / "case-0" / "after.bin") (snapshot done.state)
    IO.FS.writeFile (dir / "case-0" / "steps.txt") s!"{done.steps}\n"
    IO.println s!"{kind}: {lowered.size} ins, {done.steps} steps x8 {done.state.regs[8]}"
  | .error err => throw (IO.userError s!"execution: {repr err}")

def traceRun (kind : String) (dir : System.FilePath) : IO Unit := do
  let c ← loadCase dir
  let stmt := code kind
  let .ok lowered := stmt.lower | throw (IO.userError "SAsm validation")
  let image : Image := { base := 0x10000, code := lowered }
  let rec walk : Nat → LeanAsm.Rv64.State → IO Unit
    | 0, s => throw (IO.userError s!"trace exhausted at {repr s.pc}")
    | fuel + 1, s => do
      IO.println s!"pc {repr s.pc} x24 {s.regs[24]} x27 {s.regs[27]} x29 {s.regs[29]} x31 {s.regs[31]} x28 {s.regs[28]} x30 {s.regs[30]} x26 {s.regs[26]} x6 {s.regs[6]}"
      if s.pc == 0x80000 then
        let stackRegion := s.memory.regions.toList.foldr (fun r acc =>
          if r.base.toNat == 0x400000 then r else acc)
          (LeanAsm.Rv64.Region.mk 0 #[] false)
        IO.println s!"FINAL meta {repr (stackRegion.bytes[3744:3768])} frame {repr (stackRegion.bytes[3848:3976])}"
      else match step image s with
        | .ok s' => walk fuel s'
        | .error err => throw (IO.userError s!"trace failed at pc {repr s.pc}: {repr err}")

  walk 800 (c.start)

def main (args : List String) : IO Unit := do
  match args with
  | ["--trace", kind, dir] => traceRun kind dir
  | [kind, dir] => probe kind dir
  | _ => throw (IO.userError "usage: snappy-probe routine case-directory")

end CodecAsm.Tests.Snappy

-- Lake binds the executable entry to a root-level main of the root module.
def main (args : List String) : IO Unit := do
  match args with
  | ["--trace", kind, dir] => CodecAsm.Tests.Snappy.traceRun kind dir
  | _ => CodecAsm.Tests.Snappy.main args
