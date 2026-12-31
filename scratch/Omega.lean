import Arm64.Prove.Blocks
open Arm64.Prove

-- the arithmetic alone
example (T X Y x0n : Nat) (ti : Int)
    (h1 : T = if 2 * X < 2 ^ 32 then X else 0) (h2 : X = Y % 2 ^ 32) (h3 : Y = x0n % 2 ^ 64) (h4 : x0n < 2 ^ 32)
    (h8 : 17 ≤ x0n / 2 ^ 16) (h9 : ti = if 2 * x0n < 2 ^ 32 then (x0n : Int) else (x0n : Int) - ((2 ^ 32 : Nat) : Int)) (h10 : 0 ≤ ti) :
    1114112 ≤ T := by omega

-- with the terms of a word
example (x0 : BitVec 32)
    (h1 : (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toInt.toNat =
      if 2 * (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toNat < 2 ^ 32 then (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toNat else 0)
    (h2 : (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toNat = (BitVec.setWidth 64 x0).toNat % 2 ^ 32)
    (h3 : (BitVec.setWidth 64 x0).toNat = x0.toNat % 2 ^ 64) (h4 : x0.toNat < 2 ^ 32)
    (h8 : 17 ≤ x0.toNat / 2 ^ 16)
    (h9 : x0.toInt = if 2 * x0.toNat < 2 ^ 32 then (x0.toNat : Int) else (x0.toNat : Int) - ((2 ^ 32 : Nat) : Int)) (h10 : 0 ≤ x0.toInt) :
    1114112 ≤ (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toInt.toNat := by omega

-- without the fact about the signed value: must fail
example (x0 : BitVec 32)
    (h1 : (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toInt.toNat =
      if 2 * (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toNat < 2 ^ 32 then (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toNat else 0)
    (h2 : (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toNat = (BitVec.setWidth 64 x0).toNat % 2 ^ 32)
    (h3 : (BitVec.setWidth 64 x0).toNat = x0.toNat % 2 ^ 64) (h4 : x0.toNat < 2 ^ 32)
    (h8 : 17 ≤ x0.toNat / 2 ^ 16) :
    1114112 ≤ (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toInt.toNat := by omega

-- the cases of the conditional values as implications
example (x0 : BitVec 32)
    (h1 : (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toInt.toNat =
      if 2 * (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toNat < 2 ^ 32 then (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toNat else 0)
    (h2 : (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toNat = (BitVec.setWidth 64 x0).toNat % 2 ^ 32)
    (h3 : (BitVec.setWidth 64 x0).toNat = x0.toNat % 2 ^ 64) (h4 : x0.toNat < 2 ^ 32)
    (h8 : 17 ≤ x0.toNat / 2 ^ 16)
    (h10 : 0 ≤ x0.toInt) :
    1114112 ≤ (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toInt.toNat := by
  have a1 := ite_imp_pos (c := 2 * (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toNat < 2 ^ 32) (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toNat 0
  have a2 := ite_imp_neg (c := 2 * (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toNat < 2 ^ 32) (BitVec.setWidth 32 (BitVec.setWidth 64 x0)).toNat 0
  have a3 := eq_ite_pos (BitVec.toInt_eq_toNat_cond x0)
  have a4 := eq_ite_neg (BitVec.toInt_eq_toNat_cond x0)
  omega
