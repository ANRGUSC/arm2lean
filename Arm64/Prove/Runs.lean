import Arm64.Prove.Blocks
/-!
Sorted runs: a number that is given by a list of runs `(first input, value)`, where a run lasts until the next one starts.

`L.foldl (fun k p => if lo p ≤ c then v p else k) k0` is the value of the last run that starts at or before `c`. For a list
with increasing starts that is a step function of `c`. Its truth table over all inputs needs no table of any comparison: on
the inputs of one run every bit plane is constant, which one shift and one mask of the plane show. The runs are checked a
stretch of the list at a time, against a slice of the planes, so that the numbers that the kernel keeps stay small.

Also here: the largest entry of a table at the entries that an index with a stride can reach, and the step from a goal about
a value of a table and a number of the contract to one about a single small number (`cut_value`).
-/
namespace Arm64.Prove
open Arm64.Machine

/-- One step of the fold: a run that starts at or before `c` replaces the value. -/
def runStep {α : Type} (lo v : α → Nat) (c k : Nat) (p : α) : Nat := if lo p ≤ c then v p else k

theorem runStep_flip {α : Type} (lo v : α → Nat) (c k : Nat) (p : α) [Decidable (c < lo p)] :
    (if c < lo p then k else v p) = runStep lo v c k p := by
  unfold runStep
  by_cases h : c < lo p
  · simp [h, Nat.not_le.2 h]
  · simp [h, Nat.le_of_not_lt h]
theorem runStep_ite {α : Type} (lo v : α → Nat) (c k : Nat) (p : α) [Decidable (lo p ≤ c)] :
    (if lo p ≤ c then v p else k) = runStep lo v c k p := by
  unfold runStep
  by_cases h : lo p ≤ c <;> simp [h]

theorem foldl_flat {α β : Type} (g : β → α → β) : ∀ (Ls : List (List α)) (k : β),
    Ls.foldl (fun k r => r.foldl g k) k = Ls.flatten.foldl g k
  | [], _ => rfl
  | r :: rs, k => by
    rw [List.flatten_cons, List.foldl_append, List.foldl_cons]; exact foldl_flat g rs _

theorem foldl_step {α : Type} {f : Nat → α → Nat} {lo v : α → Nat} {c : Nat} (h : ∀ k p, f k p = runStep lo v c k p) (L : List α) (k : Nat) :
    L.foldl f k = L.foldl (runStep lo v c) k := by
  rw [show f = runStep lo v c from funext fun k => funext fun p => h k p]

theorem foldl_skip {α : Type} {lo v : α → Nat} {c : Nat} : ∀ (L : List α) (k : Nat), (∀ p, p ∈ L → c < lo p) → L.foldl (runStep lo v c) k = k
  | [], _, _ => rfl
  | p :: ps, k, h => by
    have h1 := h p (List.mem_cons_self ..)
    rw [List.foldl_cons, show runStep lo v c k p = k from ite_eq_right (Nat.not_le.2 h1)]
    exact foldl_skip ps k fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Where the first run of a list starts; `hi` for the empty list. -/
def nextLo {α : Type} (lo : α → Nat) (hi : Nat) : List α → Nat
  | [] => hi
  | p :: _ => lo p

/-- On the inputs that the mask `M` selects from bit `o` on, the planes are constant and hold the number `v`. -/
def eqConst (v o M : Nat) : List Nat → Bool
  | [] => Nat.beq v 0
  | z :: zs => Nat.beq (Nat.land (Nat.shiftRight z o) M) (Nat.mul (v % 2) M) && eqConst (v / 2) o M zs

theorem eqConst_val {n : Nat} : ∀ (Z : List Nat) (v o : Nat), eqConst v o (2 ^ n - 1) Z = true → ∀ l, l < n → val (o + l) Z = v
  | [], v, _, h, _, _ => (Nat.eq_of_beq_eq_true h).symm
  | z :: zs, v, o, h, l, hl => by
    simp only [eqConst, Bool.and_eq_true] at h
    have h1 := congrArg (fun x => Nat.testBit x l) (Nat.eq_of_beq_eq_true h.1)
    have h2 := eqConst_val zs _ _ h.2 l hl
    simp only [tland, tshr, Nat.testBit_two_pow_sub_one, decide_eq_true hl, Bool.and_true] at h1
    have h3 : (z.testBit (o + l)).toNat = v % 2 := by
      rw [h1]
      show (((v % 2) * (2 ^ n - 1)).testBit l).toNat = _
      rcases Nat.mod_two_eq_zero_or_one v with e | e
      · rw [e]; simp
      · rw [e, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hl]; rfl
    simp only [val, h2, h3]; omega

/-- The runs of a list start in order, the last one ends at `hi`, and on each run the planes hold its value. The planes `zs` begin
at the input `a`. -/
def eatRuns {α : Type} (lo v : α → Nat) (a hi : Nat) (zs : List Nat) : List α → Bool
  | [] => true
  | p :: ps => (Nat.ble a (lo p) && Nat.ble (lo p) (nextLo lo hi ps)) &&
      (eqConst (v p) (lo p - a) (2 ^ (nextLo lo hi ps - lo p) - 1) zs && eatRuns lo v a hi zs ps)

/-- `zs` are the bits that the mask `M` selects from bit `a` on of the planes `Z`. -/
def slOk (a M : Nat) : List Nat → List Nat → Bool
  | z :: Z, s :: S => Nat.beq (Nat.land (Nat.shiftRight z a) M) s && slOk a M Z S
  | [], [] => true
  | _, _ => false

theorem slOk_val {a n : Nat} : ∀ (Z S : List Nat), slOk a (2 ^ n - 1) Z S = true → ∀ l, l < n → val (a + l) Z = val l S
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp [slOk] at h
  | _ :: _, [], h, _, _ => by simp [slOk] at h
  | z :: Z, s :: S, h, l, hl => by
    simp only [slOk, Bool.and_eq_true] at h
    have h1 := congrArg (fun x => Nat.testBit x l) (Nat.eq_of_beq_eq_true h.1)
    simp only [tland, tshr, Nat.testBit_two_pow_sub_one, decide_eq_true hl, Bool.and_true] at h1
    simp only [val, slOk_val Z S h.2 l hl, h1]

theorem eatRuns_ge {α : Type} {lo v : α → Nat} {a hi : Nat} {zs : List Nat} : ∀ {L : List α}, eatRuns lo v a hi zs L = true →
    nextLo lo hi L ≤ hi ∧ ∀ p, p ∈ L → nextLo lo hi L ≤ lo p
  | [], _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | p :: ps, h => by
    simp only [eatRuns, Bool.and_eq_true] at h
    obtain ⟨i1, i2⟩ := eatRuns_ge h.2.2
    have h2 := Nat.le_of_ble_eq_true h.1.2
    refine ⟨Nat.le_trans h2 i1, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with e | e
    · subst e; exact Nat.le_refl _
    · exact Nat.le_trans h2 (i2 q e)

theorem eatRuns_val {α : Type} {lo v : α → Nat} {a hi c : Nat} {zs : List Nat} (hc : c < hi) : ∀ {L : List α} (k : Nat),
    eatRuns lo v a hi zs L = true → nextLo lo hi L ≤ c → L.foldl (runStep lo v c) k = val (c - a) zs
  | [], _, _, h => absurd hc (Nat.not_lt.2 h)
  | p :: ps, k, h, hle => by
    simp only [eatRuns, Bool.and_eq_true] at h
    have hle : lo p ≤ c := hle
    have ha := Nat.le_of_ble_eq_true h.1.1
    rw [List.foldl_cons, show runStep lo v c k p = v p from ite_eq_left hle]
    by_cases hn : c < nextLo lo hi ps
    · rw [foldl_skip ps _ fun q hq => Nat.lt_of_lt_of_le hn ((eatRuns_ge h.2.2).2 q hq)]
      have := eqConst_val zs _ _ h.2.1 (c - lo p) (by omega)
      rw [show lo p - a + (c - lo p) = c - a by omega] at this
      exact this.symm
    · exact eatRuns_val hc _ h.2.2 (Nat.le_of_not_lt hn)

/-- From the input `a` on the fold over the runs `L` is the number that the planes `Z` hold, whatever came before. -/
structure RunsAt {α : Type} (lo v : α → Nat) (Z : List Nat) (H a : Nat) (L : List α) : Prop where
  ge : ∀ p, p ∈ L → a ≤ lo p
  eq : ∀ c k, a ≤ c → c < H → L.foldl (runStep lo v c) k = val c Z

theorem RunsAt.nil {α : Type} {lo v : α → Nat} {Z : List Nat} {H : Nat} : RunsAt lo v Z H H [] :=
  ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ h h' => absurd h' (Nat.not_lt.2 h)⟩

/-- What the kernel checks for one stretch of the list. -/
def runsOk {α : Type} (lo v : α → Nat) (Z S : List Nat) (a hi : Nat) (C : List α) : Bool :=
  Nat.beq (nextLo lo hi C) a && (slOk a (2 ^ (hi - a) - 1) Z S && eatRuns lo v a hi S C)

theorem RunsAt.more {α : Type} {lo v : α → Nat} {Z : List Nat} {H a hi : Nat} {C R : List α} (S : List Nat)
    (h : runsOk lo v Z S a hi C = true) (hR : RunsAt lo v Z H hi R) : RunsAt lo v Z H a (C ++ R) := by
  simp only [runsOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  obtain ⟨g1, g2⟩ := eatRuns_ge h3
  rw [h1] at g1 g2
  constructor
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact g2 p hp
    · exact Nat.le_trans g1 (hR.ge p hp)
  · intro c k hac hcH
    rw [List.foldl_append]
    by_cases hc : c < hi
    · rw [foldl_skip R _ fun q hq => Nat.lt_of_lt_of_le hc (hR.ge q hq), eatRuns_val hc k h3 (by rw [h1]; exact hac)]
      have := slOk_val Z S h2 (c - a) (by omega)
      rw [show a + (c - a) = c by omega] at this
      exact this.symm
    · exact hR.eq c _ (Nat.le_of_not_lt hc) hcH

/-- The tables of a fold over sorted runs at the whole assignment. Before the first run the value is `k0`. -/
theorem TV.runs {α : Type} {a N a0 c k0 e : Nat} {X Z : List Nat} {lo v : α → Nat} {L : List α} (ha : a < 2 ^ N) (hX : TV a X c)
    (hid : eqLits (varL N 0 N) X = true) (hR : RunsAt lo v Z (2 ^ N) a0 L)
    (h0 : (Nat.beq a0 0 || eqConst k0 0 (2 ^ a0 - 1) Z) = true) (he : e = L.foldl (runStep lo v c) k0) : TV a Z e := by
  have hc : c = a := by
    have h1 : val a X = c := hX
    rw [← h1, ← eqLits_eq hid, val_varL ha N 0 (by omega), Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt ha]
  subst hc
  show val c Z = _
  rw [he]
  by_cases h : a0 ≤ c
  · exact (hR.eq c k0 h ha).symm
  · have h : c < a0 := Nat.lt_of_not_le h
    rw [foldl_skip L _ fun q hq => Nat.lt_of_lt_of_le h (hR.ge q hq)]
    rcases Bool.or_eq_true _ _ ▸ h0 with h0 | h0
    · have := Nat.eq_of_beq_eq_true h0; omega
    · have := eqConst_val Z _ _ h0 c h
      rwa [Nat.zero_add] at this

/-- The runs of a list as one number, start and value 64 bits each: for the search, not for a proof. -/
def packRuns {α : Type} (lo v : α → Nat) : List α → Nat
  | [] => 0
  | p :: ps => lo p % 2 ^ 64 + 2 ^ 64 * (v p % 2 ^ 64 + 2 ^ 64 * packRuns lo v ps)

/-! ### The largest entry that an index with a stride can reach -/

theorem packed_le_step {img : Image} {k : Word} {len T : Nat} (h : Packed img k len T) (sz : Size) {i : Word} {n g r cnt B : Nat}
    (hi : i.toNat < n) (hs : i.toNat % g = r) (hn : Nat.ble n (g * cnt) = true) (hlen : Nat.ble (g * cnt + r + sz.bytes) (len + g) = true)
    (hB : ∀ e, e < cnt → Nat.ble (rdP T (g * e + r) sz.bytes) B = true) : (img.rom.read sz (i + k)).toNat ≤ B := by
  have hn := Nat.le_of_ble_eq_true hn
  have hlen := Nat.le_of_ble_eq_true hlen
  have hd := Nat.div_add_mod i.toNat g
  rw [hs] at hd
  have he : i.toNat / g < cnt := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hi hn)
  have h1 := Nat.le_of_ble_eq_true (hB _ he)
  have hm : g * (i.toNat / g) + g ≤ g * cnt := by
    have := Nat.mul_le_mul_left g he
    rwa [Nat.mul_succ] at this
  rw [hd] at h1
  have h2 := read_packed h sz i.toNat (by omega)
  rw [show BitVec.ofNat 64 i.toNat = i by simp] at h2
  rw [h2]; exact h1

/-! Upper bounds through a conditional value, as a sign extension is. -/
theorem ub_ite {c : Prop} [Decidable c] {a b n m : Nat} (ha : a ≤ n) (hb : b ≤ m) : (if c then a else b) ≤ max n m := by
  split
  · exact Nat.le_trans ha (Nat.le_max_left ..)
  · exact Nat.le_trans hb (Nat.le_max_right ..)
theorem ub_ite_no {c : Prop} [Decidable c] {a b n : Nat} (hc : ¬ c) (hb : b ≤ n) : (if c then a else b) ≤ n := by simp [hc, hb]
theorem no_and_l {p q : Prop} (h : ¬ p) : ¬ (p ∧ q) := fun x => h x.1
theorem no_and_r {p q : Prop} (h : ¬ q) : ¬ (p ∧ q) := fun x => h x.2

/-! ### From a value of a table and a number of the contract to one small number -/

/-- A Boolean term about a word `R` and a number `u` with `R.toNat = u < n` holds if it holds for each number below `n`. -/
theorem cut_value {Q : Word → Nat → Bool} {R : Word} {u n : Nat} (h : R.toNat = u ∧ R.toNat < n)
    (hQ : allB n (fun y => Q (BitVec.ofNat 64 y) y) = true) : Q R u = true := by
  have := allB_spec _ hQ R.toNat h.2
  rw [show BitVec.ofNat 64 R.toNat = R by simp, h.1] at this
  exact this
/-- A Boolean term about a number whose value is known. -/
theorem cut_number {Q : Nat → Bool} {u n : Nat} (h : u = n) (hQ : Q n = true) : Q u = true := h ▸ hQ

end Arm64.Prove
