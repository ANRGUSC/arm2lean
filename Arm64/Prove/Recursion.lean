import CC2Lean
/-!
Facts about recursive definitions of a contract. Nothing here is about a machine.

A precondition may describe linked data by a definition with fuel, `F .. fuel k = some l`: from record `k` on the data is well formed, and `l`
lists its records. A loop that follows the links is proved by induction on the fuel (`fuel_ind`). What one unfolding of `F` says about
the bytes of a record comes through `slice_elems`, and what a check of all neighbours in `l` says about the parts of `l` through `chain_split`.
-/
namespace Arm64.Prove
open CC2Lean

/-- What is known at the next arrival at `head`: the claim for one unit of fuel less. A definition of its own, so that nothing takes it
for a fact about the inputs. -/
def Below (_head : Nat) (p : Prop) : Prop := p

theorem fuel_ind {S : Nat → Prop} (head : Nat) (h0 : S 0) (h : ∀ n, Below head (S n) → S (n + 1)) : ∀ n, S n
  | 0 => h0
  | n + 1 => h n (fuel_ind head h0 h n)

/-- A pattern `[a, b, ..]` on `n` bytes of a region: the region has these bytes, and they are the elements. -/
theorem slice_elems {l : List (BitVec 8)} {o n : Nat} {xs : List (BitVec 8)} (h : slice l o n = xs) (hn : n = xs.length) (h0 : 0 < n) :
    o + n ≤ l.length ∧ ∀ i, i < n → l.getD (o + i) 0 = xs.getD i 0 := by
  subst h
  simp only [slice, List.length_take, List.length_drop] at hn
  refine ⟨by omega, fun i hi => ?_⟩
  simp only [slice, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hi, ite_true]

/-- A Boolean check `f` of all neighbours in a list against a transitive relation `R`, for a list with `x` inside: the parts pass the
check, and `x` is related to every element of both. -/
theorem chain_split {α} {f : List α → Bool} {R : α → α → Prop} (tr : ∀ a b c, R a b → R b c → R a c) (h0 : f [] = true) (h1 : ∀ a, f [a] = true)
    (h2 : ∀ a b l, f (a :: b :: l) = true ↔ R a b ∧ f (b :: l) = true) {a b : List α} {x : α} (h : f (a ++ x :: b) = true) :
    f a = true ∧ f b = true ∧ (∀ y ∈ a, R y x) ∧ (∀ y ∈ b, R x y) := by
  have key : ∀ l, f l = true ↔ l.Pairwise R := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a l ih =>
      cases l with
      | nil => simp [h1]
      | cons b l =>
        rw [h2, ih, List.pairwise_cons (a := a)]
        constructor
        · rintro ⟨h, h'⟩
          refine ⟨fun y hy => ?_, h'⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · exact h
          · exact tr _ _ _ h ((List.pairwise_cons.1 h').1 y hy)
        · rintro ⟨h, h'⟩; exact ⟨h b (by simp), h'⟩
  rw [key] at h
  rw [key, key]
  rw [List.pairwise_append, List.pairwise_cons] at h
  exact ⟨h.1, h.2.1.2, fun y hy => h.2.2 y hy x (by simp), h.2.1.1⟩
/-- The same with `x` in front. -/
theorem chain_split' {α} {f : List α → Bool} {R : α → α → Prop} (tr : ∀ a b c, R a b → R b c → R a c) (h0 : f [] = true) (h1 : ∀ a, f [a] = true)
    (h2 : ∀ a b l, f (a :: b :: l) = true ↔ R a b ∧ f (b :: l) = true) {b : List α} {x : α} (h : f (x :: b) = true) :
    f b = true ∧ (∀ y ∈ b, R x y) := by
  have := chain_split tr h0 h1 h2 (a := []) h
  exact ⟨this.2.1, this.2.2.2⟩

/-! What a postcondition may ask about a list, for a part without an element of the kind it looks for. -/
section
variable {α : Type _} {p : α → Bool} {l : List α}
theorem find_none (h : ∀ y ∈ l, ¬ p y = true) : l.find? p = none := List.find?_eq_none.2 h
theorem any_none (h : ∀ y ∈ l, ¬ p y = true) : l.any p = false := by simpa using h
theorem filter_none (h : ∀ y ∈ l, ¬ p y = true) : l.filter p = [] := List.filter_eq_nil_iff.2 h
theorem count_none (h : ∀ y ∈ l, ¬ p y = true) : l.countP p = 0 := List.countP_eq_zero.2 h
end
end Arm64.Prove
