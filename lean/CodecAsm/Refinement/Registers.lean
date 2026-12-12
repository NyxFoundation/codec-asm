import CodecAsm.Rv64.State

namespace CodecAsm.Rv64

@[simp] theorem State.getReg_zero (s : State) : s.getReg .x0 = 0 := by
  simp [LeanAsm.Rv64.State.getReg]

@[simp] theorem State.setReg_zero (s : State) (value : Word) :
    s.setReg .x0 value = s := by
  simp [LeanAsm.Rv64.State.setReg]

theorem State.getReg_setReg_same (s : State) (r : Reg) (value : Word) (h : r ≠ .x0) :
    (s.setReg r value).getReg r = value := by
  simp [LeanAsm.Rv64.State.getReg, LeanAsm.Rv64.State.setReg, h]

theorem State.getReg_setReg_other (s : State) (written read : Reg) (value : Word)
    (h : read.toNat ≠ written.toNat) :
    (s.setReg written value).getReg read = s.getReg read := by
  by_cases hw : written = .x0
  · simp [LeanAsm.Rv64.State.setReg, hw]
  by_cases hr : read = .x0
  · simp [hr]
  simp [LeanAsm.Rv64.State.getReg, LeanAsm.Rv64.State.setReg, hw, hr, Ne.symm h]

@[simp] theorem State.getReg_advance (s : State) (r : Reg) :
    s.advance.getReg r = s.getReg r := rfl

@[simp] theorem State.memory_setReg (s : State) (r : Reg) (value : Word) :
    (s.setReg r value).memory = s.memory := by
  by_cases h : r = .x0 <;> simp [LeanAsm.Rv64.State.setReg, h]

@[simp] theorem State.pc_setReg (s : State) (r : Reg) (value : Word) :
    (s.setReg r value).pc = s.pc := by
  by_cases h : r = .x0 <;> simp [LeanAsm.Rv64.State.setReg, h]

end CodecAsm.Rv64
