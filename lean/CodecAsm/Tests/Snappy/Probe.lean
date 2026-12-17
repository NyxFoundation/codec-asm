import Lean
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
open LeanAsm.Rv64 (Image)

def code : String → IO SAsm.Stmt
  | "snappy-decode" => pure snappyDecode
  | "snappy-encode" => pure snappyEncode
  | _ => throw (IO.userError "unknown Snappy routine")

private def runCovered (image : Image) (initial : State) :
    IO (State × Nat × Array Nat) := do
  unless image.valid initial.memory do
    throw (IO.userError "invalid Snappy program image")
  let rec loop (fuel steps : Nat) (state : State) (visited : Array Bool) :
      IO (State × Nat × Array Nat) := do
    if state.pc == 0x80000 then
      return (state, steps, (List.range visited.size).filterMap
        (fun i => if visited[i]! then some i else none) |>.toArray)
    match fuel with
    | 0 => throw (IO.userError "Snappy execution budget exhausted")
    | fuel + 1 =>
      let index := (state.pc.toNat - image.base.toNat) / 4
      let .ok next := step image state
        | throw (IO.userError "Snappy model trapped")
      loop fuel (steps + 1) next (visited.set! index true)
  loop 100000000 0 initial (Array.replicate image.code.size false)

def probe (kind : String) (dir : System.FilePath) : IO Unit := do
  let c ← loadCase dir
  let stmt ← code kind
  let .ok lowered := stmt.lower | throw (IO.userError "SAsm validation")
  let .ok bytes := encodeProgram lowered
    | throw (IO.userError "encode failed")
  IO.FS.writeFile (dir / "protocol.S") (CodecAsm.Codegen.assembly lowered)
  IO.FS.writeBinFile (dir / "encoded.bin") bytes
  let image : Image := { base := 0x10000, code := lowered }
  let (state, steps, visited) ← runCovered image c.start
  IO.FS.writeBinFile (dir / "case-0" / "after.bin") (snapshot state)
  IO.FS.writeFile (dir / "case-0" / "steps.txt") s!"{steps}\n"
  let coverage := Lean.Json.mkObj [
    ("instructions", Lean.toJson lowered.size), ("visited", Lean.toJson visited)]
  IO.FS.writeFile (dir / "case-0" / "coverage.json") coverage.compress
  IO.println s!"{kind}: {lowered.size} instructions, {steps} steps"

def traceRun (kind : String) (dir : System.FilePath) : IO Unit := do
  let c ← loadCase dir
  let stmt ← code kind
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
