import RV2Lean.Rules
import Arm2Lean.Sum

open Machine.RiscV RV2Lean
namespace SumRV

def image : Image where
  base := 0x110d4
  entry := 0x110d4
  text := [
    (19, 6, 0, 0), (99, 140, 5, 0), (131, 38, 5, 0),
    (147, 133, 245, 255), (51, 134, 198, 0), (19, 5, 69, 0),
    (227, 152, 5, 254), (19, 5, 6, 0), (103, 128, 0, 0) ]

def ops : List Instr := [
  .addi 12 0 0, .beq 11 0 24,
  .lw 13 10 0, .addi 11 11 (-1), .add 12 13 12, .addi 10 10 4, .bne 11 0 (-16),
  .addi 10 12 0, .jalr 0 1 0 ]

theorem checked : Valid image (ops.map exec) := by
  apply validate ops
  · decide +kernel
  · rfl

open Arm2Lean.Sum (Mem Addr load sum)

/-- The two arrays may start at different addresses. Only input bytes need
    agree, and every RV byte read must exist in its finite RAM. -/
def SameBytes (ram : List Byte) (p : Nat) (m : Mem) (q : Addr) (n : Nat) :=
  ∀ j, j < 4*n → ram[mask (p+j)]? = some (m (q + BitVec.ofNat 64 j)).toFin

theorem SameBytes.tail {ram p m q n} (h : SameBytes ram p m q (n+1)) :
    SameBytes ram (mask (p+4)) m (q+4) n := by
  intro j hj
  have eq : mask (mask (p+4) + j) = mask (p+(4+j)) := by
    unfold mask
    rw [Nat.mod_add_mod, Nat.add_assoc]
  rw [eq, h (4+j) (by omega), BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

private theorem pack (x a b c d : Nat) :
    [a * x^0, b * x^1, c * x^2, d * x^3].sum =
    ((d * x + c) * x + b) * x + a := by
  simp only [List.sum_cons, List.sum_nil]
  rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  ac_rfl

private theorem packed (a b c d : BitVec 8) :
    [a.toFin.val * 256^0, b.toFin.val * 256^1, c.toFin.val * 256^2,
      d.toFin.val * 256^3].sum = (d ++ c ++ b ++ a).toNat := by
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add]
  exact pack 256 a.toNat b.toNat c.toNat d.toNat

theorem SameBytes.head {s : State} {p m q n} (h : SameBytes s.memory p m q (n+1)) :
    loadLE s p 4 = some (load m q).toNat := by
  have ok : (List.range 4).all (fun j => decide (mask (p+j) < s.memory.length)) = true := by
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    exact decide_eq_true (List.getElem?_eq_some_iff.mp (h j (by omega))).choose
  unfold loadLE
  rw [ok, ite_eq_left rfl]
  simp only [show List.range 4 = [0,1,2,3] from rfl, List.map_cons, List.map_nil,
    h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
    Option.getD_some, BitVec.add_zero]
  exact congrArg some (packed (m q) (m (q+1)) (m (q+2)) (m (q+3)))

def trace (p : Nat) : Nat → List Event
  | 0 => []
  | n+1 => .load p 4 :: trace (mask (p+4)) n

private def startPC (n : Nat) := if n = 0 then 0x110f0 else 0x110dc

private theorem inc (p : Nat) : addImm p 4 = mask (p+4) := by
  unfold addImm signed32 unsigned sext mask modulus
  simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
  split <;> omega

private theorem loop (n : Nat) (s : State) (p : Nat) (m : Mem) (q : Addr) (a : BitVec 32)
    (ra : read s 1 = 0) (ptr : read s 10 = p) (len : read s 11 = n)
    (acc : read s 12 = a.toNat) (bytes : SameBytes s.memory p m q n) :
    observe (drive (dispatch image.base (ops.map exec)) 0 (5*n+2) (resume s (startPC n))) =
      some ((a + sum m q n).toNat, frame s, s.memory, s.events ++ trace p n) := by
  induction n generalizing s p q a with
  | zero =>
    let t := resume s (startPC 0)
    let u := next (write t 10 (addImm (read t 12) 0))
    rw [advance 0x110f0 7 u rfl rfl (by decide) rfl rfl]
    rw [advance 0x110f4 8 {u with pc := 0} rfl rfl (by decide) (by rfl) (by exact ret_zero u ra)]
    have ret : read u 10 = a.toNat := by
      change mask (mask (addImm (read s 12) 0)) = _
      rw [add_zero, mask_mask, mask_mask, read_mask, acc]
    rw [sum, show a + (0 : Arm2Lean.Word) = a from BitVec.add_zero a, trace, List.append_nil]
    rw [← ret]
    rfl
  | succ n ih =>
    let t := resume s (startPC (n+1))
    let v := load m q
    let u := {next (write t 13 v.toNat) with events := s.events ++ [Event.load p 4]}
    let w := next (write u 11 n)
    let x := next (write w 12 (v.toNat + a.toNat))
    let y := next (write x 10 (mask (p+4)))
    have bound : n+1 < modulus := len ▸ read_lt s 11
    have count : read y 11 = n := by
      change mask (mask n) = n
      rw [mask_mask]
      exact Nat.mod_eq_of_lt (by omega)
    have accum : read y 12 = (v+a).toNat := by
      change mask (mask (v.toNat + a.toNat)) = _
      rw [mask_mask]
      rfl
    have loc : read y 10 = mask (p+4) := by
      change mask (mask (mask (p+4))) = _
      rw [mask_mask, mask_mask]
    have run := ih y _ (q+4) (v+a) ra loc count accum bytes.tail
    rw [show 5*(n+1)+2 = 5*n+2+1+1+1+1+1 by omega]
    rw [advance 0x110dc 2 u rfl rfl (by decide) rfl ?step]
    case step =>
      change loadResult t (addr t 10 0) 4 (fun b => next (write t 13 b)) = _
      rw [addr_zero, show read t 10 = p from ptr]
      unfold loadResult
      rw [SameBytes.head (s := t) bytes]
      rfl
    rw [advance 0x110e0 3 w rfl rfl (by decide) rfl ?step]
    case step =>
      change setReg u 11 (addImm (read s 11) (-1)) = _
      rw [len, decrement bound]
      rfl
    rw [advance 0x110e4 4 x rfl rfl (by decide) rfl ?step]
    case step =>
      change setReg w 12 (mask (mask v.toNat) + read s 12) = _
      rw [mask_mask, show mask v.toNat = v.toNat from Nat.mod_eq_of_lt v.isLt, acc]
      rfl
    rw [advance 0x110e8 5 y rfl rfl (by decide) rfl ?step]
    case step =>
      change setReg x 10 (addImm (read s 10) 4) = _
      rw [ptr, inc]
      rfl
    rw [advance 0x110ec 6 (resume y (startPC n)) rfl rfl (by decide) rfl ?step]
    case step =>
      change some (if read y 11 ≠ 0 then branchOrTrap y (-16) else next y) = _
      rw [count]
      by_cases e : n = 0
      · rw [ite_eq_right (by simp [e]), startPC, ite_eq_left e]
        rfl
      · rw [ite_eq_left e, startPC, ite_eq_right e, taken y 0x110ec (-16) 0x110dc rfl rfl rfl]
        rfl
    rw [run, trace, sum.eq_2 m q]
    change some (_, frame s, s.memory, (s.events ++ [Event.load p 4]) ++ _) = _
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      v, BitVec.add_assoc, BitVec.add_comm]

/-- The reference fetch/decode/execute transition reaches the continuation
    within 5*n+4 steps, including both the zero-length and nonempty paths. -/
theorem correct (s : State) (p n : BitVec 32) (m : Mem) (q : Addr)
    (bytes : SameBytes s.memory p.toNat m q n.toNat) :
    ∃ t, let initial := enter image.entry p.toNat n.toNat (s.regs 12) s
         drive (machine image) 0 (5*n.toNat+4) initial = .returned t ∧
         Returns image 0 initial t ∧ read t 10 = (sum m q n.toNat).toNat ∧
         frame t = frame s ∧ t.memory = s.memory ∧
         t.events = s.events ++ trace p.toNat n.toNat := by
  let initial := enter image.entry p.toNat n.toNat (s.regs 12) s
  let u := next (write initial 12 0)
  have len : read u 11 = n.toNat := Nat.mod_eq_of_lt n.isLt
  have ptr : read u 10 = p.toNat := Nat.mod_eq_of_lt p.isLt
  have spec : observe (drive (machine image) 0 (5*n.toNat+4) initial) =
      some ((sum m q n.toNat).toNat, frame s, s.memory, s.events ++ trace p.toNat n.toNat) := by
    rw [specialize checked, advance 0x110d4 0 u rfl rfl (by decide) rfl rfl]
    rw [advance 0x110d8 1 (resume u (startPC n.toNat)) rfl rfl (by decide) rfl ?step]
    case step =>
      change some (if read u 11 = 0 then branchOrTrap u 24 else next u) = _
      rw [len, taken u 0x110d8 24 0x110f0 rfl rfl rfl, startPC]
      split <;> rfl
    have run := loop n.toNat u p.toNat m q 0 rfl ptr len rfl bytes
    rw [show (0 : BitVec 32) + sum m q n.toNat = sum m q n.toNat from BitVec.zero_add _] at run
    exact run
  cases h : drive (machine image) 0 (5*n.toNat+4) initial with
  | returned t =>
    simp only [h, observe, Option.some.injEq, Prod.mk.injEq] at spec
    exact ⟨t, h, returns_of_drive h, spec⟩
  | _ => simp [h, observe] at spec

end SumRV

namespace Portable

/-- Linked C/AArch64 and Rust/RV32IM sum agree for any 32-bit count.
    Both initial states are arbitrary outside the agreed input range.
    The ARM call returns through x30 and the RV call through ra set to 0. -/
theorem sum (a : Arm2Lean.State) (s : State) (p : BitVec 32)
    (bytes : SumRV.SameBytes s.memory p.toNat a.mem (a.x 0) (Arm2Lean.readW a 1).toNat) :
    let n := (Arm2Lean.readW a 1).toNat
    let initial := enter SumRV.image.entry p.toNat n (s.regs 12) s
    ∃ b t,
      Arm2Lean.Sum.Returns a 0 (Arm2Lean.Sum.init a) (4*n+5) b ∧
      Arm2Lean.Sum.frame a b ∧
      b.x 0 = (Arm2Lean.Sum.sum a.mem (a.x 0) n).zeroExtend 64 ∧
      drive (machine SumRV.image) 0 (5*n+4) initial = .returned t ∧
      Returns SumRV.image 0 initial t ∧ read t 10 = (b.x 0).toNat ∧
      frame t = frame s ∧ t.memory = s.memory ∧
      t.events = s.events ++ SumRV.trace p.toNat n := by
  obtain ⟨b, arm, out, fr⟩ := Arm2Lean.Sum.correct a
  obtain ⟨t, run, rv, val, rest⟩ := SumRV.correct s p (Arm2Lean.readW a 1) a.mem (a.x 0) bytes
  refine ⟨b, t, arm, fr, out, run, rv, ?_, rest⟩
  rw [val, out]
  simp
  have := (Arm2Lean.Sum.sum a.mem (a.x 0) (Arm2Lean.readW a 1).toNat).isLt
  exact (Nat.mod_eq_of_lt (Nat.lt_trans this (by decide))).symm

#print axioms sum
end Portable
