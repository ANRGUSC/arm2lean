import Arm64.Prove.Drive
/-! One element of a list that a contract builds, at a literal index, with a proof by lemmas instead of a simplifier. -/
namespace Arm64.Prove
open Lean Meta Arm64.Machine CC2Lean

theorem el_left {a b : List Byte} {n o : Nat} {v : Byte} (h : a.length = n) (ho : Nat.ble (o + 1) n = true) (hv : a.getD o 0 = v) : (a ++ b).getD o 0 = v := by
  have := Nat.le_of_ble_eq_true ho
  rw [getD_append, ite_eq_left (by omega), hv]
theorem el_right {a b : List Byte} {n o k : Nat} {v : Byte} (h : a.length = n) (ho : Nat.beq (n + k) o = true) (hv : b.getD k 0 = v) : (a ++ b).getD o 0 = v := by
  have := Nat.eq_of_beq_eq_true ho
  rw [getD_append, ite_eq_right (by omega), show o - a.length = k by omega, hv]
theorem el_take {l : List Byte} {n o : Nat} {v : Byte} (ho : Nat.ble (o + 1) n = true) (hv : l.getD o 0 = v) : (l.take n).getD o 0 = v := by
  rw [getD_take, ite_eq_left (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true ho)), hv]
theorem el_drop {l : List Byte} {n o k : Nat} {v : Byte} (ho : Nat.beq (n + o) k = true) (hv : l.getD k 0 = v) : (l.drop n).getD o 0 = v := by
  rw [getD_drop, Nat.eq_of_beq_eq_true ho, hv]
theorem el_slice {l : List Byte} {f n o k : Nat} {v : Byte} (h : Nat.ble (o + 1) n = true) (ho : Nat.beq (f + o) k = true) (hv : l.getD k 0 = v) :
    (slice l f n).getD o 0 = v := by
  rw [getD_slice, ite_eq_left (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)), Nat.eq_of_beq_eq_true ho, hv]
theorem el_bytes {n x o p : Nat} (ho : Nat.ble (o + 1) n = true) (hp : Nat.beq (256 ^ o) p = true) : (bytes n x).getD o 0 = BitVec.ofNat 8 (x / p) := by
  rw [getD_bytes, ite_eq_left (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true ho)), Nat.eq_of_beq_eq_true hp]
theorem el_bytes0 {n x : Nat} (ho : Nat.ble 1 n = true) : (bytes n x).getD 0 0 = BitVec.ofNat 8 x := by
  rw [getD_bytes, ite_eq_left (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true ho)), Nat.pow_zero, Nat.div_one]
theorem el_rep {n o : Nat} {b : Byte} (ho : Nat.ble (o + 1) n = true) : (List.replicate n b).getD o 0 = b := by
  rw [getD_replicate, ite_eq_left (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true ho))]
theorem el_map {n o : Nat} {f : Nat → Byte} (ho : Nat.ble (o + 1) n = true) : ((List.range n).map f).getD o 0 = f o := by
  rw [getD_map_range, ite_eq_left (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true ho))]
theorem el_in {l new : List Byte} {f n m o k : Nat} {v : Byte} (hn : new.length = n) (hl : l.length = m) (hf : Nat.ble (f + n) m = true)
    (hk : Nat.beq (f + k) o = true) (ho : Nat.ble (k + 1) n = true) (hv : new.getD k 0 = v) : (splice l f new).getD o 0 = v := by
  have h1 := Nat.le_of_ble_eq_true hf; have h2 := Nat.eq_of_beq_eq_true hk; have h3 := Nat.le_of_ble_eq_true ho
  rw [getD_splice (by omega), ite_eq_left (by omega), show o - f = k by omega, hv]
theorem el_out {l new : List Byte} {f n m o : Nat} {v : Byte} (hn : new.length = n) (hl : l.length = m) (hf : Nat.ble (f + n) m = true)
    (ho : (Nat.ble (o + 1) f || Nat.ble (f + n) o) = true) (hv : l.getD o 0 = v) : (splice l f new).getD o 0 = v := by
  have h1 := Nat.le_of_ble_eq_true hf
  have h2 : o < f ∨ f + n ≤ o := by
    rcases Bool.or_eq_true _ _ ▸ ho with h | h
    · exact .inl (Nat.le_of_ble_eq_true h)
    · exact .inr (Nat.le_of_ble_eq_true h)
  rw [getD_splice (by omega), ite_eq_right (by omega), hv]
theorem el_zero (a : Byte) (l : List Byte) : (a :: l).getD 0 0 = a := rfl
theorem el_succ {a : Byte} {l : List Byte} {o : Nat} {v : Byte} (hv : l.getD o 0 = v) : (a :: l).getD (o + 1) 0 = v := hv

theorem ln_app {a b : List Byte} {n m k : Nat} (h : a.length = n) (h' : b.length = m) (hk : Nat.beq (n + m) k = true) : (a ++ b).length = k := by
  rw [List.length_append, h, h', Nat.eq_of_beq_eq_true hk]
theorem ln_take {l : List Byte} {n m : Nat} (h : l.length = m) (hk : Nat.ble n m = true) : (l.take n).length = n := by
  have := Nat.le_of_ble_eq_true hk; rw [List.length_take]; omega
theorem ln_drop {l : List Byte} {n m k : Nat} (h : l.length = m) (hk : Nat.beq (m - n) k = true) : (l.drop n).length = k := by
  rw [List.length_drop, h, Nat.eq_of_beq_eq_true hk]
theorem ln_slice {l : List Byte} {f n m : Nat} (h : l.length = m) (hk : Nat.ble (f + n) m = true) : (slice l f n).length = n := by
  have := Nat.le_of_ble_eq_true hk; exact slice_length (by omega)
theorem ln_splice {l new : List Byte} {f n m : Nat} (hn : new.length = n) (h : l.length = m) (hk : Nat.ble (f + n) m = true) : (splice l f new).length = m := by
  have := Nat.le_of_ble_eq_true hk; rw [splice_length (by omega), h]
theorem ln_cons {a : Byte} {l : List Byte} {n : Nat} (h : l.length = n) : (a :: l).length = n + 1 := by rw [List.length_cons, h]

/-- Lengths that the facts state as literals. -/
def knownLengths : MetaM (Std.HashMap Expr (Nat × Expr)) := do
  let mut out := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    if a.isAppOfArity ``List.length 2 then if let some n := natLit? b then out := out.insert a.appArg! (n, d.toExpr)
  return out

private def tr : Expr := boolRfl
/-- `l.length = n` for a literal `n`. The proof has this type up to evaluation. -/
partial def lenOf (known : Std.HashMap Expr (Nat × Expr)) (l : Expr) : Option (Nat × Expr) := do
  if let some r := known[l]? then return r
  let nl := mkNatLit
  match l.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) =>
    let (n, h) ← lenOf known a; let (m, h') ← lenOf known b
    return (n + m, mkAppN (mkConst ``ln_app) #[a, b, nl n, nl m, nl (n + m), h, h', tr])
  | (``bytes, #[n, x]) => return (← natLit? n, mkApp2 (mkConst ``bytes_length) n x)
  | (``List.replicate, #[t, n, x]) => return (← natLit? n, mkApp3 (mkConst ``List.length_replicate [0]) t n x)
  | (``List.take, #[_, n, a]) =>
    let k ← natLit? n; let (m, h) ← lenOf known a
    guard (k ≤ m); return (k, mkAppN (mkConst ``ln_take) #[a, n, nl m, h, tr])
  | (``List.drop, #[_, n, a]) =>
    let k ← natLit? n; let (m, h) ← lenOf known a
    return (m - k, mkAppN (mkConst ``ln_drop) #[a, n, nl m, nl (m - k), h, tr])
  | (``slice, #[a, f, n]) =>
    let k ← natLit? n; let o ← natLit? f; let (m, h) ← lenOf known a
    guard (o + k ≤ m); return (k, mkAppN (mkConst ``ln_slice) #[a, f, n, nl m, h, tr])
  | (``splice, #[a, f, new]) =>
    let o ← natLit? f; let (m, h) ← lenOf known a; let (n, h') ← lenOf known new
    guard (o + n ≤ m); return (m, mkAppN (mkConst ``ln_splice) #[a, new, f, nl n, nl m, h', h, tr])
  | (``List.nil, #[t]) => return (0, mkApp (mkConst ``List.length_nil [0]) t)
  | (``List.cons, #[_, x, a]) => do
    let (n, h) ← lenOf known a
    return (n + 1, mkAppN (mkConst ``ln_cons) #[x, a, nl n, h])
  | (``List.map, #[_, _, f, r]) =>
    let (``List.range, #[n]) := r.getAppFnArgs | none
    return (← natLit? n, mkApp3 (mkConst ``range_map_length [0]) (mkApp (mkConst ``BitVec) (nl 8)) n f)
  | _ => none

/-- The byte `l.getD o 0` and the proof of this equation. -/
partial def elemOf (known : Std.HashMap Expr (Nat × Expr)) (l : Expr) (o : Nat) : Option (Expr × Expr) := do
  let nl := mkNatLit
  let byteT := mkApp (mkConst ``BitVec) (nl 8)
  let self : Expr × Expr :=
    let v := mkApp4 (mkConst ``List.getD [0]) byteT l (nl o) (mkApp2 (mkConst ``BitVec.ofNat) (nl 8) (nl 0))
    (v, mkApp2 (mkConst ``Eq.refl [1]) byteT v)
  match l.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) =>
    let (n, h) ← lenOf known a
    if o < n then
      let (v, hv) ← elemOf known a o
      return (v, mkAppN (mkConst ``el_left) #[a, b, nl n, nl o, v, h, tr, hv])
    else
      let (v, hv) ← elemOf known b (o - n)
      return (v, mkAppN (mkConst ``el_right) #[a, b, nl n, nl o, nl (o - n), v, h, tr, hv])
  | (``bytes, #[n, x]) =>
    guard (o < (← natLit? n))
    let p := 256 ^ o
    if o == 0 then
      -- without the division by 1
      return (mkApp2 (mkConst ``BitVec.ofNat) (nl 8) x, mkAppN (mkConst ``el_bytes0) #[n, x, tr])
    else
    let v := mkApp2 (mkConst ``BitVec.ofNat) (nl 8) (mkApp6 (mkConst ``HDiv.hDiv [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
      (mkApp2 (mkConst ``instHDiv [0]) (mkConst ``Nat) (mkConst ``Nat.instDiv)) x (nl p))
    return (v, mkAppN (mkConst ``el_bytes) #[n, x, nl o, nl p, tr, tr])
  | (``List.replicate, #[_, n, b]) => guard (o < (← natLit? n)); return (b, mkAppN (mkConst ``el_rep) #[n, nl o, b, tr])
  | (``List.take, #[_, n, a]) =>
    guard (o < (← natLit? n)); let (v, hv) ← elemOf known a o
    return (v, mkAppN (mkConst ``el_take) #[a, n, nl o, v, tr, hv])
  | (``List.drop, #[_, n, a]) =>
    let k := (← natLit? n) + o; let (v, hv) ← elemOf known a k
    return (v, mkAppN (mkConst ``el_drop) #[a, n, nl o, nl k, v, tr, hv])
  | (``slice, #[a, f, n]) =>
    guard (o < (← natLit? n)); let k := (← natLit? f) + o; let (v, hv) ← elemOf known a k
    return (v, mkAppN (mkConst ``el_slice) #[a, f, n, nl o, nl k, v, tr, tr, hv])
  | (``splice, #[a, f, new]) =>
    let q ← natLit? f; let (m, h) ← lenOf known a; let (n, h') ← lenOf known new
    guard (q + n ≤ m)
    if q ≤ o && o < q + n then
      let (v, hv) ← elemOf known new (o - q)
      return (v, mkAppN (mkConst ``el_in) #[a, new, f, nl n, nl m, nl o, nl (o - q), v, h', h, tr, tr, tr, hv])
    else
      let (v, hv) ← elemOf known a o
      return (v, mkAppN (mkConst ``el_out) #[a, new, f, nl n, nl m, nl o, v, h', h, tr, tr, hv])
  | (``List.map, #[_, _, f, r]) =>
    let (``List.range, #[n]) := r.getAppFnArgs | none
    guard (o < (← natLit? n))
    return ((mkApp f (nl o)).headBeta, mkAppN (mkConst ``el_map) #[n, nl o, f, tr])
  | (``List.cons, #[_, x, a]) =>
    if o == 0 then return (x, mkApp2 (mkConst ``el_zero) x a)
    let (v, hv) ← elemOf known a (o - 1)
    return (v, mkAppN (mkConst ``el_succ) #[x, a, nl (o - 1), v, hv])
  | _ => if l.isFVar then return self else none
end Arm64.Prove
