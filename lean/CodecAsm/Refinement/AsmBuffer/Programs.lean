import CodecAsm.Asm.Buffer
import CodecAsm.Rv64.Logic.RelocationTrace
import CodecAsm.Rv64.Logic.WordMemory
import CodecAsm.Rv64.Logic.Complete

namespace CodecAsm.Refinement.AsmBuffer

open Rv64 Rv64.Logic

set_option maxRecDepth 8192

def program : Program := ⟨65536, Asm.resolveBuffer.flatten.toArray⟩

theorem lowered : Asm.resolveBuffer.lower = .ok program.code := by rfl

theorem leaf_layout : LeafLayout program := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_stores : ∀ i ∈ program.code, writesMemory i = false := by decide

theorem callee_saved {stop n s t} (h : Trace program stop n s t) : PreservesCallee s t := by
  intro r hr
  apply h.register_frame
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end CodecAsm.Refinement.AsmBuffer
