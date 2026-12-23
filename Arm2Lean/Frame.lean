import Arm2Lean.Exec

namespace Arm2Lean

theorem Frame.trans {s u t : State} (hu : Frame s u) (ht : Frame u t) : Frame s t :=
  ⟨ht.1.trans hu.1, ht.2.1.trans hu.2.1, fun i h => (ht.2.2 i h).trans (hu.2.2 i h)⟩

/-- Check the register write footprint of a single instruction. -/
def Instr.frameSafe : Instr → Bool
  | .arith _ _ _ rd _ _ | .csel _ rd _ _ _ | .lsr _ rd _ _ | .bic _ rd _ _ =>
    rd == 0 || rd == 31
  | .ret _ => true

/-- A syntactic sufficient condition for single-result leaf routines.
    Each non-return instruction may target X0/W0 or the zero register only. -/
def leafBody : List Word → Bool
  | [] => false
  | w :: ws =>
    match decode w with
    | none => false
    | some (.ret rn) => ws.isEmpty && rn == 30
    | some i => i.frameSafe && leafBody ws

private theorem frame_writeX (s : State) (r : Reg) (x : BitVec 64)
    (hr : r = 0 ∨ r = 31) : Frame s (writeX s r x) := by
  rcases hr with rfl | rfl
  · refine ⟨rfl, rfl, ?_⟩
    intro i hi
    change (if i = 0 then x else _) = _
    exact ite_eq_right hi
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩

theorem frame_exec (i : Instr) (s : State) (h : i.frameSafe = true) : Frame s (exec i s) := by
  cases i with
  | ret _ => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | arith wide _ _ rd _ _ =>
    simp [Instr.frameSafe] at h
    cases wide <;> simp only [exec, arith, Frame] <;> exact frame_writeX s rd _ h
  | csel _ rd _ _ _ | lsr _ rd _ _ | bic _ rd _ _ =>
    simp [Instr.frameSafe] at h
    exact frame_writeX { s with pc := s.pc + 4 } rd _ h

/-- Every statically accepted body executes for all input values, preserves
    the frame, and returns through the *entry* link register. -/
theorem leafBody_correct (ws : List Word) (h : leafBody ws = true) (s : State) :
    ∃ t, run ws s = some t ∧ t.pc = s.x 30 ∧ Frame s t := by
  induction ws generalizing s with
  | nil => contradiction
  | cons w ws ih =>
    simp only [leafBody] at h
    simp only [run]
    cases hd : decode w with
    | none => simp [hd] at h
    | some i =>
      have step (hs : (i.frameSafe && leafBody ws) = true) :
          ∃ t, run ws (exec i s) = some t ∧ t.pc = s.x 30 ∧ Frame s t := by
        obtain ⟨hi, hw⟩ := (Bool.and_eq_true _ _).mp hs
        have hf := frame_exec i s hi
        obtain ⟨t, ht, hp, hf'⟩ := ih hw (exec i s)
        exact ⟨t, ht, hp.trans (hf.2.2 30 (by decide)), hf.trans hf'⟩
      rw [hd] at h
      cases i with
      | ret rn =>
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
      | _ => exact step h

end Arm2Lean
