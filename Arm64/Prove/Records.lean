import Arm64.Prove.Loop
/-!
Contents that a loop leaves which fills one record per iteration: several stores at fixed places in a record of fixed size.

`recs off s n F f`: from `off` on `n` records of `s` bytes. Record `i` holds, for each field of `F`, the value `v i` at its place; a byte that
no field covers, and everything outside, is as in `f`. If two fields cover a byte, the first one in `F` counts, which is the newest store.
-/
namespace Arm64.Prove
open Arm64.Machine

structure Fld where
  d : Nat
  sz : Size
  v : Word → Word

def Fld.has (t : Fld) (r : Nat) : Bool := Nat.ble t.d r && Nat.blt r (t.d + t.sz.bytes)

def recs (off s n : Nat) (F : List Fld) (f : Nat → Byte) (j : Nat) : Byte :=
  if off ≤ j ∧ j < off + s * n then
    match F.find? (·.has ((j - off) % s)) with
    | some t => (t.v (BitVec.ofNat 64 ((j - off) / s))).extractLsb' (8 * ((j - off) % s - t.d)) 8
    | none => f j
  else f j

/-- The stores of one iteration into the record at `o`, the newest first. -/
def wrs (o : Nat) (i : Word) : List Fld → Mm → Mm
  | [], m => m
  | t :: F, m => .wr (o + t.d) t.sz (t.v i) (wrs o i F m)

theorem has_iff {t : Fld} {r : Nat} : t.has r = true ↔ t.d ≤ r ∧ r < t.d + t.sz.bytes := by
  simp [Fld.has]

theorem wrs_in {o : Nat} {i : Word} {m : Mm} {j : Nat} (h : o ≤ j) : ∀ F : List Fld, (wrs o i F m).get j =
    match F.find? (·.has (j - o)) with
    | some t => (t.v i).extractLsb' (8 * (j - o - t.d)) 8
    | none => m.get j
  | [] => rfl
  | t :: F => by
    simp only [wrs, Mm.get, List.find?_cons]
    by_cases c : t.has (j - o) = true
    · have := has_iff.1 c
      simp only [c]
      rw [ite_eq_left (by omega)]; congr 2; omega
    · have c' : ¬ (t.d ≤ j - o ∧ j - o < t.d + t.sz.bytes) := fun x => c (has_iff.2 x)
      simp only [Bool.not_eq_true] at c
      simp only [c]
      rw [ite_eq_right (by omega), wrs_in h F]
theorem wrs_out {o s : Nat} {i : Word} {m : Mm} {j : Nat} (h : j < o ∨ o + s ≤ j) : ∀ F : List Fld, F.all (fun t => Nat.ble (t.d + t.sz.bytes) s) = true →
    (wrs o i F m).get j = m.get j
  | [], _ => rfl
  | t :: F, hF => by
    simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hF
    simp only [wrs, Mm.get]
    rw [ite_eq_right (by omega), wrs_out h F hF.2]

/-- The stores of iteration `i` make one more record. -/
theorem recs_next {off s : Nat} {i : Word} {F : List Fld} {f : Nat → Byte} (hF : F.all (fun t => Nat.ble (t.d + t.sz.bytes) s) = true)
    (hs : Nat.ble 1 s = true) (hi : i.toNat + 1 < 18446744073709551616) (j : Nat) :
    (wrs (off + s * i.toNat) i F (.base (recs off s i.toNat F f))).get j = (Mm.base (recs off s (i + 1#64).toNat F f)).get j := by
  have hs := Nat.le_of_ble_eq_true hs
  have e : (i + 1#64).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hi
  have hm : s * (i.toNat + 1) = s * i.toNat + s := by rw [Nat.mul_add, Nat.mul_one]
  simp only [e]
  by_cases c : off + s * i.toNat ≤ j ∧ j < off + s * i.toNat + s
  · rw [wrs_in c.1]
    simp only [Mm.get, recs]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have h1 : (j - off) = s * i.toNat + (j - (off + s * i.toNat)) := by omega
    have h2 : (j - off) % s = j - (off + s * i.toNat) := by rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h3 : (j - off) / s = i.toNat := by rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    simp only [h2, h3, ofNat_toNat]
  · rw [wrs_out (s := s) (by omega) F hF]
    simp only [Mm.get, recs]
    by_cases c2 : off ≤ j ∧ j < off + s * i.toNat
    · rw [ite_eq_left c2, ite_eq_left (by omega)]
    · rw [ite_eq_right c2, ite_eq_right (by omega)]

theorem recs_zero {off s n : Nat} {F : List Fld} {f : Nat → Byte} (h : n = 0) (j : Nat) : f j = recs off s n F f j := by
  subst h; exact (ite_eq_right (by omega)).symm

/-- The field `k` of a list of fields is the one that counts for each of its bytes. -/
def fieldAt (F : List Fld) (k : Nat) (t : Fld) : Bool := (List.range t.sz.bytes).all fun b => F.findIdx? (·.has (t.d + b)) == some k

theorem recs_load {off s n o k : Nat} {i : Word} {F : List Fld} {f : Nat → Byte} {t : Fld} (hk : F[k]? = some t) (h : fieldAt F k t = true)
    (hs : Nat.ble (t.d + t.sz.bytes) s = true) (ho : o = off + s * i.toNat + t.d) (hn : i.toNat + 1 ≤ n) :
    (Mm.base (recs off s n F f)).load t.sz o = t.sz.trunc (t.v i) := by
  have hs := Nat.le_of_ble_eq_true hs
  have hm : s * i.toNat + s ≤ s * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hn
  have e : ∀ b < t.sz.bytes, (Mm.base (recs off s n F f)).get (o + b) = (Mm.wr o t.sz (t.v i) (.base f)).get (o + b) := by
    intro b hb
    have h1 : (o + b - off) = s * i.toNat + (t.d + b) := by omega
    have h2 : (o + b - off) % s = t.d + b := by rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h3 : (o + b - off) / s = i.toNat := by rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hf : F.find? (·.has (t.d + b)) = some t := by
      have := List.all_eq_true.1 h b (List.mem_range.2 hb)
      simp only [beq_iff_eq] at this
      have h4 := List.findIdx?_eq_some_iff_getElem.1 this
      obtain ⟨hl, h5, h6⟩ := h4
      have h7 : F[k] = t := by
        have := List.getElem?_eq_getElem hl; rw [hk] at this; exact (Option.some.inj this).symm
      rw [List.find?_eq_some_iff_getElem]
      exact ⟨by rw [h7] at h5; exact h5, k, hl, h7, fun j hj => by simpa using h6 j hj⟩
    simp only [Mm.get, recs]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [h2, h3, hf, ofNat_toNat]
    congr 2; omega
  rw [Mm.load_eq, rdf_congr e, rdf_wr_same]
theorem recs_skip {off s n o : Nat} {F : List Fld} {m : Mm} {sz : Size} {x : Word} (h : off + s * n ≤ o ∨ o + sz.bytes ≤ off) (hx : m.load sz o = x) :
    (Mm.base (recs off s n F m.get)).load sz o = x :=
  load_same_get (fun j hj => ite_eq_right (by omega)) hx
end Arm64.Prove
