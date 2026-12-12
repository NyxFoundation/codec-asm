import Kraken.Tactics
import Kraken.X64.PrintATT
import Kraken.X64.Semantics
import Kraken.X64.Sep

/-- Kraken dependency smoke check. The import set mirrors the goldilocks-asm
family surface: only modules that build with Lean v4.35.0 are imported. -/
def CodecAsm.Tests.KrakenSmoke.wired : Nat := 1

def main : IO Unit :=
  IO.println s!"kraken smoke: CodecAsm wired = {CodecAsm.Tests.KrakenSmoke.wired}"
