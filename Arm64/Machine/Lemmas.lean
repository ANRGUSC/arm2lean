import Arm64.Machine.Exec

/-!
Lemmas that proofs over compiled code start from: a step at a ROM address without fetch or
decoding, conditions after a comparison, and composition of runs.
-/
namespace Arm64.Machine

/-! ### Steps from ROM -/

/-- The instruction at a ROM address. Depends only on the configuration, so `by decide +kernel` computes it. -/
def instrAt (cfg : Config) (a : Word) : Option Instr := (fetch cfg a).bind decode

theorem step_eq {cfg : Config} {s : State} {i : Instr} (h : instrAt cfg s.pc = some i) :
    step cfg s = exec cfg i s := by
  unfold instrAt at h; unfold step
  cases hf : fetch cfg s.pc with
  | none => rw [hf] at h; cases h
  | some w => rw [hf] at h; simp only [Option.bind_some] at h; simp only [h]

/-- The usual case: known address. -/
theorem step_at {cfg : Config} {s : State} {a : Word} {i : Instr} (h : instrAt cfg a = some i) (hp : s.pc = a) :
    step cfg s = exec cfg i s := step_eq (hp ▸ h)

/-! ### Runs -/

theorem run_stop (cfg : Config) (stop : Word) (n : Nat) {s : State} (h : s.pc = stop) :
    run cfg stop n s = .done s := by cases n <;> simp [run, h]

theorem run_step {cfg : Config} {stop : Word} {n : Nat} {s t : State} (h : s.pc ≠ stop)
    (hs : step cfg s = .next t) : run cfg stop (n + 1) s = run cfg stop n t := by
  simp [run, h, hs]

/-- `n` steps, none of them from the address `stop`. -/
inductive Steps (cfg : Config) (stop : Word) : Nat → State → State → Prop
  | refl (s) : Steps cfg stop 0 s s
  | step {n s t u} : s.pc ≠ stop → step cfg s = .next t → Steps cfg stop n t u →
      Steps cfg stop (n + 1) s u

theorem Steps.trans {cfg stop m n s t u} (h : Steps cfg stop m s t) (h' : Steps cfg stop n t u) :
    Steps cfg stop (m + n) s u := by
  induction h with
  | refl => simpa using h'
  | step a b _ ih => rw [Nat.add_right_comm]; exact .step a b (ih h')

theorem Steps.run {cfg stop n s t} (h : Steps cfg stop n s t) (k : Nat) :
    Machine.run cfg stop (n + k) s = Machine.run cfg stop k t := by
  induction h with
  | refl => simp
  | step a b _ ih => rw [Nat.add_right_comm, run_step a b, ih]

/-- More fuel does not change a finished run. -/
theorem run_mono {cfg stop} : ∀ {n s t}, run cfg stop n s = .done t → ∀ k,
    run cfg stop (n + k) s = .done t := by
  intro n
  induction n with
  | zero =>
    intro s t h k
    simp only [run] at h
    split at h
    · rename_i hp; cases h; exact run_stop _ _ _ hp
    · cases h
  | succ n ih =>
    intro s t h k
    rw [Nat.add_right_comm]
    simp only [run] at h ⊢
    split
    · rename_i hp; simpa [hp] using h
    · rename_i hp
      simp only [hp] at h
      cases hs : step cfg s <;> simp_all

/-! ### Conditions after CMP `a, b`, for both widths -/

variable {n : Nat}

theorem sub_toNat (a b : BitVec n) :
    (a - b).toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat else 2 ^ n - b.toNat + a.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.toNat_sub]
  split
  · rw [show 2 ^ n - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

@[simp] theorem sub_z (a b : BitVec n) : (subFlags a b (a - b)).z = decide (a = b) := by
  simp only [subFlags]
  by_cases h : a = b
  · simp [h]
  · have : ¬ a - b = 0#n := by
      intro e; apply h
      have := congrArg (· + b) e
      simpa [BitVec.sub_add_cancel] using this
    simpa [h] using this

theorem cmp_eq (a b : BitVec n) : Cond.eq.holds (subFlags a b (a - b)) = decide (a = b) := by simp [Cond.holds]
theorem cmp_ne (a b : BitVec n) : Cond.ne.holds (subFlags a b (a - b)) = !decide (a = b) := by simp [Cond.holds]
theorem cmp_cs (a b : BitVec n) : Cond.cs.holds (subFlags a b (a - b)) = decide (b ≤ a) := rfl
theorem cmp_cc (a b : BitVec n) : Cond.cc.holds (subFlags a b (a - b)) = decide (a < b) := by
  simp only [Cond.holds, subFlags, BitVec.le_def, BitVec.lt_def]
  by_cases h : b.toNat ≤ a.toNat <;> simp [h] <;> omega
theorem cmp_hi (a b : BitVec n) : Cond.hi.holds (subFlags a b (a - b)) = decide (b < a) := by
  simp only [Cond.holds, sub_z]
  simp only [subFlags, BitVec.le_def, BitVec.lt_def, ← BitVec.toNat_inj]
  by_cases h : b.toNat ≤ a.toNat <;> by_cases h' : a.toNat = b.toNat <;> simp [h, h'] <;> omega
theorem cmp_ls (a b : BitVec n) : Cond.ls.holds (subFlags a b (a - b)) = decide (a ≤ b) := by
  simp only [Cond.holds, sub_z]
  simp only [subFlags, BitVec.le_def, ← BitVec.toNat_inj]
  by_cases h : b.toNat ≤ a.toNat <;> by_cases h' : a.toNat = b.toNat <;> simp [h, h'] <;> omega

theorem sub_n_ne_v (a b : BitVec n) :
    ((subFlags a b (a - b)).n != (subFlags a b (a - b)).v) = a.slt b := by
  cases n with
  | zero => rw [BitVec.eq_nil a, BitVec.eq_nil b]; rfl
  | succ n =>
    have ha := a.isLt; have hb := b.isLt; have hp := Nat.pow_succ (n := 2) (m := n)
    simp only [subFlags, BitVec.slt, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, sub_toNat, Nat.add_sub_cancel]
    generalize 2 ^ (n + 1) = p at *
    generalize 2 ^ n = q at *
    subst hp
    by_cases h1 : q ≤ a.toNat <;> by_cases h2 : q ≤ b.toNat <;> by_cases h4 : b.toNat ≤ a.toNat <;>
      simp only [h1, h2, h4, ite_true, ite_false, decide_true, decide_false] <;>
      by_cases h3 : q ≤ a.toNat - b.toNat <;> by_cases h5 : q ≤ q * 2 - b.toNat + a.toNat <;> simp [h3, h5] <;> omega

theorem cmp_lt (a b : BitVec n) : Cond.lt.holds (subFlags a b (a - b)) = a.slt b := sub_n_ne_v a b
theorem cmp_ge (a b : BitVec n) : Cond.ge.holds (subFlags a b (a - b)) = !a.slt b := by
  rw [← sub_n_ne_v]; simp [Cond.holds, bne]
theorem cmp_le (a b : BitVec n) : Cond.le.holds (subFlags a b (a - b)) = a.sle b := by
  simp only [Cond.holds, sub_n_ne_v, sub_z]
  simp only [BitVec.slt, BitVec.sle, ← BitVec.toInt_inj]
  by_cases h : a.toInt = b.toInt <;> simp [h]; omega
theorem cmp_gt (a b : BitVec n) : Cond.gt.holds (subFlags a b (a - b)) = b.slt a := by
  have : Cond.gt.holds (subFlags a b (a - b)) = !Cond.le.holds (subFlags a b (a - b)) := by
    simp only [Cond.holds]
    cases (subFlags a b (a - b)).z <;> cases (subFlags a b (a - b)).n <;>
      cases (subFlags a b (a - b)).v <;> rfl
  rw [this, cmp_le]; simp only [BitVec.slt, BitVec.sle]
  by_cases h : a.toInt ≤ b.toInt <;> simp [h] <;> omega

/-! ### Conditions after TST, ANDS and BICS with result `r` -/

theorem tst_eq (r : BitVec n) : Cond.eq.holds (logicFlags r) = decide (r = 0) := by
  simp only [Cond.holds, logicFlags]; rfl
theorem tst_ne (r : BitVec n) : Cond.ne.holds (logicFlags r) = !decide (r = 0) := by
  simp only [Cond.holds, logicFlags]; rfl
theorem tst_mi (r : BitVec n) : Cond.mi.holds (logicFlags r) = r.msb := rfl
theorem tst_pl (r : BitVec n) : Cond.pl.holds (logicFlags r) = !r.msb := rfl

/-! ### Addresses as numbers -/

theorem Disj.of_nat {a b : Word} {n k : Nat} (ha : a.toNat + n ≤ 2 ^ 64) (hb : b.toNat + k ≤ 2 ^ 64)
    (hn : 0 < n) (hk : 0 < k) (h : a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat) :
    Disj a n b k := by
  unfold Disj; rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt; omega

/-! ### Example: how one instruction unfolds

`adds x0, x1, x2` at 0x100, for any ROM that holds it. -/

example (cfg : Config) (s : State) (h : instrAt cfg 0x100 = some (.alu .add true true 0 1 (.sh 2 .lsl 0)))
    (hp : s.pc = 0x100) :
    step cfg s = .next { s with
      r := upd s.r 0 (s.r 1 + s.r 2)
      f := addFlags (s.r 1) (s.r 2) false (s.r 1 + s.r 2)
      pc := 0x104 } := by
  rw [step_at h hp]
  simp [exec, State.get, State.set, State.adv, Opnd.val, Sh.val, Alu.val, Alu.flags, hp]

end Arm64.Machine
