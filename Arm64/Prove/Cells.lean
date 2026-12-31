import Arm64.Prove.Loop
/-!
A place in memory that a loop writes again in every iteration, such as a counter that is kept there: after `i` iterations the contents are
those before the loop with one store of `v i` on top. `cell_start` holds before the first iteration, `cell_store` after each one.
-/
namespace Arm64.Prove
open Arm64.Machine

/-- Before the first iteration: the place already holds the value for 0 iterations. -/
theorem cell_start {m : Mm} {o : Nat} {sz : Size} {x : Word} (h : ∀ k < sz.bytes, m.get (o + k) = x.extractLsb' (8 * k) 8) (j : Nat) :
    m.get j = (Mm.wr o sz x m).get j := by
  simp only [Mm.get]
  split
  · rename_i hj
    have := h (j - o) (by omega)
    rwa [show o + (j - o) = j by omega] at this
  · rfl

theorem cell_start_b {m : Mm} {o : Nat} {x : Word} (h : m.get o = x.extractLsb' 0 8) (j : Nat) : m.get j = (Mm.wr o .b x m).get j :=
  cell_start (fun k hk => by
    have : k = 0 := by simp only [Size.bytes] at hk; omega
    subst this; simpa using h) j
theorem cell_start_w {m : Mm} {o : Nat} {x : Word} (h0 : m.get o = x.extractLsb' 0 8) (h1 : m.get (o + 1) = x.extractLsb' 8 8)
    (h2 : m.get (o + 2) = x.extractLsb' 16 8) (h3 : m.get (o + 3) = x.extractLsb' 24 8) (j : Nat) : m.get j = (Mm.wr o .w x m).get j :=
  cell_start (fun k hk => by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp only [Size.bytes] at hk; omega
    rcases this with rfl | rfl | rfl | rfl
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3) j

/-- The store of an iteration replaces the one before. -/
theorem cell_store {m : Mm} {o : Nat} {sz : Size} {x y z : Word} (h : y = z) (j : Nat) :
    (Mm.wr o sz y (.wr o sz x m)).get j = (Mm.wr o sz z m).get j := by
  subst h
  simp only [Mm.get]
  split <;> rfl

end Arm64.Prove
