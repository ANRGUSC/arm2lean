import Arm2Lean.Exec

namespace Arm2Lean

theorem Frame.trans {s u t : State} (hu : Frame s u) (ht : Frame u t) : Frame s t :=
  ⟨ht.1.trans hu.1, ht.2.1.trans hu.2.1, fun i h => (ht.2.2 i h).trans (hu.2.2 i h)⟩

/-- A syntactic sufficient condition for single-result leaf routines.
    Each non-return instruction may target X0/W0 or the zero register only. -/
def leafBody : List Word → Bool
  | [] => false
  | w :: ws =>
    match decode w with
    | none => false
    | some (.ret rn) => ws.isEmpty && rn == 30
    | some (.arith _ _ _ rd _ _) | some (.csel _ rd _ _ _)
    | some (.lsr _ rd _ _) | some (.bic _ rd _ _) =>
      (rd == 0 || rd == 31) && leafBody ws

private theorem frame_writeX (s : State) (r : Reg) (x : BitVec 64)
    (hr : r = 0 ∨ r = 31) : Frame s (writeX s r x) := by
  rcases hr with rfl | rfl
  · refine ⟨rfl, rfl, ?_⟩
    intro i hi
    change (if i = 0 then x else _) = _
    exact ite_eq_right hi
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem frame_arith (s : State) (wide sub setFlags : Bool) (rd rn rm : Reg)
    (hr : rd = 0 ∨ rd = 31) : Frame s (exec (.arith wide sub setFlags rd rn rm) s) := by
  cases wide <;> simp only [exec, arith, Frame] <;> exact frame_writeX s rd _ hr

private theorem frame_csel (s : State) (wide : Bool) (rd rn rm : Reg) (cond : BitVec 4)
    (hr : rd = 0 ∨ rd = 31) : Frame s (exec (.csel wide rd rn rm cond) s) := by
  exact frame_writeX { s with pc := s.pc + 4 } rd _ hr

private theorem frame_lsr (s : State) (wide : Bool) (rd rn : Reg) (amount : BitVec 6)
    (hr : rd = 0 ∨ rd = 31) : Frame s (exec (.lsr wide rd rn amount) s) := by
  exact frame_writeX { s with pc := s.pc + 4 } rd _ hr

private theorem frame_bic (s : State) (wide : Bool) (rd rn rm : Reg)
    (hr : rd = 0 ∨ rd = 31) : Frame s (exec (.bic wide rd rn rm) s) := by
  exact frame_writeX { s with pc := s.pc + 4 } rd _ hr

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
      cases i with
      | ret rn =>
        simp [hd] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
      | arith wide sub sf rd rn rm =>
        simp [hd] at h
        have hf := frame_arith s wide sub sf rd rn rm h.1
        obtain ⟨t, ht, hp, hf'⟩ := ih h.2 (exec (.arith wide sub sf rd rn rm) s)
        exact ⟨t, ht, hp.trans (hf.2.2 30 (by decide)), hf.trans hf'⟩
      | csel wide rd rn rm cond =>
        simp [hd] at h
        have hf := frame_csel s wide rd rn rm cond h.1
        obtain ⟨t, ht, hp, hf'⟩ := ih h.2 (exec (.csel wide rd rn rm cond) s)
        exact ⟨t, ht, hp.trans (hf.2.2 30 (by decide)), hf.trans hf'⟩

      | lsr wide rd rn amount =>
        simp [hd] at h
        have hf := frame_lsr s wide rd rn amount h.1
        obtain ⟨t, ht, hp, hf'⟩ := ih h.2 (exec (.lsr wide rd rn amount) s)
        exact ⟨t, ht, hp.trans (hf.2.2 30 (by decide)), hf.trans hf'⟩
      | bic wide rd rn rm =>
        simp [hd] at h
        have hf := frame_bic s wide rd rn rm h.1
        obtain ⟨t, ht, hp, hf'⟩ := ih h.2 (exec (.bic wide rd rn rm) s)
        exact ⟨t, ht, hp.trans (hf.2.2 30 (by decide)), hf.trans hf'⟩

end Arm2Lean
