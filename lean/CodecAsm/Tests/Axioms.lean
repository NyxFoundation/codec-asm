import CodecAsm.Spec.Codec.QuicVarint
import CodecAsm.Spec.Codec.UnsignedVarint
import CodecAsm.Rv64.SAsm
import CodecAsm.Rv64.State
import CodecAsm.Refinement.Arithmetic
import CodecAsm.Refinement.Buffer
import CodecAsm.Tests.AsmCodecProof.Axioms
import Lean
import Lean.Util.CollectAxioms
import Lean.Elab.Command

-- Fail the build if any theorem in this package acquires a nonstandard dependency.
run_cmd do
  let env ← Lean.getEnv
    let allowed := [`propext, `Quot.sound, `Classical.choice]
  for (name, info) in env.constants.toList do
    if (`CodecAsm).isPrefixOf name && info.isTheorem then
      for dependency in ← Lean.collectAxioms name do
        unless allowed.contains dependency do
          throwError "Unexpected proof dependency in {name}: {dependency}"

#print axioms CodecAsm.Refinement.addWords_sequence_correct
#print axioms CodecAsm.Refinement.addWords_run_correct
#print axioms CodecAsm.Refinement.buffer_bounds
#print axioms CodecAsm.Refinement.resolveBuffer_sound
#print axioms CodecAsm.Rv64.SAsm.Cond.neg_neg
#print axioms CodecAsm.Rv64.SAsm.Stmt.flatten_length
#print axioms CodecAsm.Rv64.State.getReg_setReg_same
#print axioms CodecAsm.Rv64.State.getReg_setReg_other
#print axioms CodecAsm.Spec.Codec.QuicVarint.decode_cons
#print axioms CodecAsm.Spec.Codec.QuicVarint.encode_overflow
#print axioms CodecAsm.Spec.Codec.UnsignedVarint.decode_empty
#print axioms CodecAsm.Spec.Codec.UnsignedVarint.encode_overflow
