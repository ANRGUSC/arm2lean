import Arm2Lean
import Arm.Insts.DPR.Conditional_select
import Arm.Insts.BR.Uncond_branch_reg

namespace Compare

def bits (n z c v : BitVec 1) : Arm2Lean.Flags :=
  ⟨n == 1, z == 1, c == 1, v == 1⟩

set_option maxHeartbeats 4000000

private theorem table : ∀ (n z c v : BitVec 1) (k : BitVec 4),
    Arm2Lean.holds (bits n z c v) k =
      ConditionHolds k (write_pstate ⟨n,z,c,v⟩ ArmState.default) := by
  decide +kernel

def flags (s : ArmState) := bits (read_flag .N s) (read_flag .Z s)
  (read_flag .C s) (read_flag .V s)

theorem conditions (s : ArmState) (k : BitVec 4) :
    Arm2Lean.holds (flags s) k = ConditionHolds k s :=
  by
  unfold flags
  have h := table (read_flag .N s) (read_flag .Z s) (read_flag .C s) (read_flag .V s) k
  simp (disch := decide) only [ConditionHolds, state_simp_rules, r_of_w_same, r_of_w_different] at h ⊢
  exact h

def step (w : BitVec 32) (s : ArmState) : Option ArmState :=
  match decode_raw_inst w with
  | some (.DPR (.Conditional_select inst)) => some (DPR.exec_conditional_select inst s)
  | some (.BR (.Uncond_branch_reg inst)) => some (BR.exec_uncond_branch_reg inst s)
  | _ => none

#print axioms conditions

def project (s : ArmState) : Arm2Lean.State where
  x i := read_gpr 64 (BitVec.ofNat 5 i.val) s
  flags := flags s
  sp := read_gpr 64 31 s
  mem := s.mem
  pc := read_pc s

def armStep (w : BitVec 32) (s : Arm2Lean.State) :=
  (Arm2Lean.decode w).map (fun i => Arm2Lean.exec i s)

theorem ret_pc (s : ArmState) :
    (armStep 0xd65f03c0 (project s)).map Arm2Lean.State.pc =
    (step 0xd65f03c0 s).map read_pc := by
  change some (read_gpr 64 30 s) = some (read_pc (write_pc (read_gpr 64 30 s) s))
  simp only [state_simp_rules]

theorem csel_w0 (s : ArmState) :
    (armStep 0x1a818000 (project s)).map (fun t => t.x 0) =
    (step 0x1a818000 s).map (read_gpr 64 0) := by
  change some ((if Arm2Lean.holds (flags s) 8 then Arm2Lean.readW (project s) 0
    else Arm2Lean.readW (project s) 1).zeroExtend 64) =
    some (read_gpr 64 0 (write_gpr_zr 32 0
      (if ConditionHolds 8 s then read_gpr_zr 32 0 s else read_gpr_zr 32 1 s)
      (write_pc (read_pc s + 4) s)))
  rw [conditions]
  simp +decide only [ite_true, dite_true, read_gpr_zr, write_gpr_zr, read_gpr, write_gpr, r_of_w_same,
    BitVec.setWidth_eq, Arm2Lean.readW, Arm2Lean.readX, project]
  rfl

#print axioms ret_pc
#print axioms csel_w0
end Compare
