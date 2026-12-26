import Arm64.Prove.Basic
/-!
Linear arithmetic on words, checked by evaluation: two sums of the same atoms with the same
coefficients modulo 2^w are equal.
-/
namespace Arm64.Prove
open Arm64.Machine

inductive Lin where
  | atom (i : Nat)
  | lit (n : Nat)
  | add (a b : Lin)
  | sub (a b : Lin)
  | neg (a : Lin)
  | not (a : Lin)
  | mul (a : Lin) (n : Nat)
  | shl (a : Lin) (n : Nat)

variable {w : Nat}

def Lin.eval (w : Nat) (ρ : List (BitVec w)) : Lin → BitVec w
  | .atom i => ρ.getD i 0
  | .lit n => BitVec.ofNat w n
  | .add a b => a.eval w ρ + b.eval w ρ
  | .sub a b => a.eval w ρ - b.eval w ρ
  | .neg a => - a.eval w ρ
  | .not a => ~~~ a.eval w ρ
  | .mul a n => BitVec.ofNat w n * a.eval w ρ
  | .shl a n => a.eval w ρ <<< n

/-- Constant first, then the coefficients of the atoms. -/
def padd (M : Nat) : List Nat → List Nat → List Nat
  | [], q => q
  | a :: p, q => match q with
    | [] => a :: p
    | b :: q => (a + b) % M :: padd M p q

def pmul (M k : Nat) : List Nat → List Nat
  | [] => []
  | a :: p => (k * a) % M :: pmul M k p

def punit : Nat → List Nat
  | 0 => [1]
  | i + 1 => 0 :: punit i

/-- `M` is `2 ^ w`. -/
def Lin.poly (M : Nat) : Lin → List Nat
  | .atom i => 0 :: punit i
  | .lit n => [n % M]
  | .add a b => padd M (a.poly M) (b.poly M)
  | .sub a b => padd M (a.poly M) (pmul M (M - 1) (b.poly M))
  | .neg a => pmul M (M - 1) (a.poly M)
  | .not a => padd M [M - 1] (pmul M (M - 1) (a.poly M))
  | .mul a n => pmul M (n % M) (a.poly M)
  | .shl a n => pmul M (2 ^ n % M) (a.poly M)

def pev : List (BitVec w) → List Nat → BitVec w
  | _, [] => 0
  | [], _ => 0
  | x :: ρ, a :: p => BitVec.ofNat w a * x + pev ρ p

theorem ofNat_mod (n : Nat) : BitVec.ofNat w (n % 2 ^ w) = BitVec.ofNat w n := by
  apply BitVec.eq_of_toNat_eq; simp

theorem pev_nil (ρ : List (BitVec w)) : pev ρ [] = 0 := by cases ρ <;> rfl

theorem pev_add (ρ : List (BitVec w)) (p q) : pev ρ (padd (2 ^ w) p q) = pev ρ p + pev ρ q := by
  induction ρ generalizing p q with
  | nil => cases p <;> cases q <;> simp [padd, pev]
  | cons x ρ ih =>
    cases p with
    | nil => simp [padd, pev]
    | cons a p =>
      cases q with
      | nil => simp [padd, pev]
      | cons b q =>
        simp only [padd, pev, ofNat_mod, BitVec.ofNat_add, BitVec.add_mul, ih]
        ac_rfl

theorem pev_mul (ρ : List (BitVec w)) (k p) : pev ρ (pmul (2 ^ w) k p) = BitVec.ofNat w k * pev ρ p := by
  induction ρ generalizing p with
  | nil => cases p <;> simp [pmul, pev]
  | cons x ρ ih =>
    cases p with
    | nil => simp [pmul, pev]
    | cons a p =>
      simp only [pmul, pev, ofNat_mod, BitVec.ofNat_mul, BitVec.mul_add, ih, BitVec.mul_assoc]

theorem pev_unit (ρ : List (BitVec w)) (i) : pev ρ (punit i) = ρ.getD i 0 := by
  induction ρ generalizing i with
  | nil => cases i <;> simp [punit, pev]
  | cons x ρ ih => cases i <;> simp [punit, pev, ih, pev_nil]

theorem Lin.poly_eval (ρ : List (BitVec w)) (e : Lin) : pev (1#w :: ρ) (e.poly (2 ^ w)) = e.eval w ρ := by
  have m1 : ∀ x : BitVec w, BitVec.ofNat w (2 ^ w - 1) * x = -x := by
    intro x
    have h : BitVec.ofNat w (2 ^ w - 1) = -1#w := by
      rw [BitVec.neg_one_eq_allOnes]; apply BitVec.eq_of_toNat_eq; simp
    rw [h, BitVec.neg_mul, BitVec.one_mul]
  induction e with
  | atom i => simp [poly, pev, pev_unit, eval]
  | lit n => simp only [poly, pev, pev_nil, ofNat_mod, eval]; simp
  | add a b iha ihb => rw [poly, pev_add, iha, ihb, eval]
  | sub a b iha ihb =>
    rw [poly, pev_add, pev_mul, iha, ihb, eval, m1, BitVec.sub_eq_add_neg]
  | neg a ih => rw [poly, pev_mul, ih, eval, m1]
  | not a ih =>
    rw [poly, pev_add, pev_mul, ih, eval, m1, BitVec.not_eq_neg_add]
    simp only [pev, m1, pev_nil]
    rw [BitVec.add_comm, BitVec.sub_eq_add_neg]; simp
  | mul a n ih => rw [poly, pev_mul, ih, eval, ofNat_mod]
  | shl a n ih =>
    rw [poly, pev_mul, ih, eval, ofNat_mod, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_twoPow]

def allz : List Nat → Bool
  | [] => true
  | b :: q => Nat.beq b 0 && allz q

def peq : List Nat → List Nat → Bool
  | [], q => allz q
  | a :: p, q => match q with
    | [] => Nat.beq a 0 && peq p []
    | b :: q => Nat.beq a b && peq p q

theorem allz_ev : ∀ (ρ : List (BitVec w)) (q), allz q = true → pev ρ q = 0
  | [], q, _ => by cases q <;> rfl
  | _ :: _, [], _ => rfl
  | x :: ρ, b :: q, h => by
    simp only [allz, Bool.and_eq_true, Nat.beq_eq] at h
    simp [pev, h.1, allz_ev ρ q h.2]

theorem peq_ev : ∀ (ρ : List (BitVec w)) (p q), peq p q = true → pev ρ p = pev ρ q
  | [], p, q, _ => by cases p <;> cases q <;> rfl
  | ρ, [], q, h => by rw [allz_ev ρ q h, pev_nil]
  | x :: ρ, a :: p, [], h => by
    simp only [peq, Bool.and_eq_true, Nat.beq_eq] at h
    simp [pev, h.1, peq_ev ρ p [] h.2, pev_nil]
  | x :: ρ, a :: p, b :: q, h => by
    simp only [peq, Bool.and_eq_true, Nat.beq_eq] at h
    simp [pev, h.1, peq_ev ρ p q h.2]

theorem Lin.eq (w M : Nat) (ρ : List (BitVec w)) (a b : Lin) (hM : Nat.beq M (2 ^ w) = true) (h : peq (a.poly M) (b.poly M) = true) :
    a.eval w ρ = b.eval w ρ := by
  rw [Nat.eq_of_beq_eq_true hM] at h
  rw [← poly_eval, ← poly_eval, peq_ev _ _ _ h]

end Arm64.Prove
