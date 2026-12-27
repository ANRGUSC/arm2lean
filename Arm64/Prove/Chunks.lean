import Arm64.Prove.Refute
import Arm64.Prove.Exec
/-!
A long run on one input, in pieces that the kernel evaluates one by one. Between two pieces the state is written out: numbers for the
registers and a list of the bytes written so far. So neither memory nor time of a piece depends on the steps before it.
-/
namespace Arm64.Prove
open Arm64.Machine CC2Lean

/-- The bytes an instruction may write: start and length. -/
def wrRange (i : Instr) (s : State) : Option (Word × Nat) :=
  match i with
  | .str sz _ a => some (a.ea s, sz.bytes)
  | .stp sz _ _ a => some (a.ea s, 2 * sz.bytes)
  | .stlr sz _ rn | .stxr sz _ _ rn => some (s.r rn, sz.bytes)
  | .stxp sz _ _ _ rn => some (s.r rn, 2 * sz.bytes)
  | _ => none
def outside (o : Option (Word × Nat)) (x : Word) : Prop := match o with | none => True | some (a, n) => n ≤ (x - a).toNat

theorem set_mem (s : State) (i v) : (s.set i v).mem = s.mem := by unfold State.set; split <;> rfl
theorem wb_mem (a : Addr) (s t : State) : (a.wb s t).mem = t.mem := by cases a <;> rfl
theorem store_mem {cfg s sz a v t} (h : State.store cfg s sz a v = .ok t) : t.mem = s.mem.write sz a v ∧ t.r = s.r := by
  unfold State.store at h; split at h
  · injection h with h; subst h; exact ⟨rfl, rfl⟩
  · cases h
theorem two_out {x a : Word} {sz : Size} (h : 2 * sz.bytes ≤ (x - a).toNat) :
    sz.bytes ≤ (x - a).toNat ∧ sz.bytes ≤ (x - (a + BitVec.ofNat 64 sz.bytes)).toNat := by
  refine ⟨by omega, ?_⟩
  cases sz <;> simp only [Size.bytes, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢ <;> omega

/-- An instruction changes no byte outside its range. -/
theorem exec_frame {cfg i s t} (h : exec cfg i s = .next t) (x : Word) (hx : outside (wrRange i s) x) : t.mem x = s.mem x := by
  cases i <;> simp only [exec, State.put, State.adv, wrRange, outside] at h hx
  case str =>
    split at h; · cases h
    split at h; · cases h
    rename_i u hu
    injection h with h; subst h
    show (Addr.wb _ _ _).mem x = _
    rw [wb_mem, (store_mem hu).1, write_frame _ _ _ _ _ hx]
  case stp =>
    split at h; · cases h
    split at h; · cases h
    rename_i u hu
    split at h; · cases h
    rename_i v hv
    injection h with h; subst h
    show (Addr.wb _ _ _).mem x = _
    rw [wb_mem, (store_mem hv).1, write_frame _ _ _ _ _ (two_out hx).2, (store_mem hu).1, write_frame _ _ _ _ _ (two_out hx).1]
  case stlr =>
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    rename_i u hu
    injection h with h; subst h
    show u.mem x = _
    rw [(store_mem hu).1, write_frame _ _ _ _ _ hx]
  case stxr =>
    split at h; · cases h
    split at h; · cases h
    split at h
    · injection h with h; subst h; show (State.set _ _ _).mem x = _; rw [set_mem]
    split at h; · cases h
    split at h; · cases h
    rename_i u hu
    injection h with h; subst h
    show (State.set _ _ _).mem x = _
    rw [set_mem, (store_mem hu).1, write_frame _ _ _ _ _ hx]
  case stxp =>
    split at h; · cases h
    split at h; · cases h
    split at h
    · injection h with h; subst h; show (State.set _ _ _).mem x = _; rw [set_mem]
    split at h; · cases h
    split at h; · cases h
    rename_i u hu
    split at h; · cases h
    rename_i v hv
    injection h with h; subst h
    show (State.set _ _ _).mem x = _
    rw [set_mem, (store_mem hv).1, write_frame _ _ _ _ _ (two_out hx).2, (store_mem hu).1, write_frame _ _ _ _ _ (two_out hx).1]
  all_goals first
    | (cases h; done)
    | (repeat' split at h) <;> first
      | (cases h; done)
      | (injection h with h; subst h; first | rfl | (dsimp only; simp only [set_mem, wb_mem]))

def baseReg : Addr → List Nat
  | .pre rn _ | .post rn _ => [rn.val]
  | _ => []
/-- The registers an instruction may write. -/
def wrRegs : Instr → List Nat
  | .adr _ rd _ | .alu _ _ _ rd _ _ | .movi rd _ | .movk _ rd _ _ | .bf _ _ rd .. | .extr _ rd .. | .shv _ _ rd .. | .div _ _ rd .. | .un _ _ rd _
  | .csel _ _ rd .. | .madd _ _ rd .. | .maddl _ _ rd .. | .mulh _ rd .. => [rd.val]
  | .bl _ | .blr _ => [30]
  | .ldr _ _ rt a => rt.val :: baseReg a
  | .ldp _ _ rt rt2 a => rt.val :: rt2.val :: baseReg a
  | .str _ _ a | .stp _ _ _ a => baseReg a
  | .ldar _ _ rt _ => [rt.val]
  | .stxr _ rs .. | .stxp _ rs .. => [rs.val]
  | .ldxp _ rt rt2 _ => [rt.val, rt2.val]
  | _ => []
theorem set_r {s : State} {i v} {k : Reg} (h : k.val ≠ i.val) : (s.set i v).r k = s.r k := by
  unfold State.set; split
  · rfl
  · simp only [upd_apply, ite_eq_right (show ¬k = i from fun e => h (congrArg _ e))]
theorem wb_r {a : Addr} {s t : State} {k : Reg} (h : k.val ∉ baseReg a) : (a.wb s t).r k = t.r k := by
  cases a <;> simp only [baseReg, List.mem_singleton] at h <;> simp only [Addr.wb, upd_apply]
  all_goals rw [ite_eq_right (fun e => h (congrArg _ e))]

/-- An instruction changes no register but these. -/
theorem exec_regs {cfg i s t} (h : exec cfg i s = .next t) (k : Reg) (hk : k.val ∉ wrRegs i) : t.r k = s.r k := by
  cases i <;> simp only [exec, State.put, State.adv, wrRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h hk
  case str =>
    split at h; · cases h
    split at h; · cases h
    rename_i u hu
    injection h with h; subst h
    show (Addr.wb _ _ _).r k = _
    rw [wb_r hk, (store_mem hu).2]
  case stp =>
    split at h; · cases h
    split at h; · cases h
    rename_i u hu
    split at h; · cases h
    rename_i v hv
    injection h with h; subst h
    show (Addr.wb _ _ _).r k = _
    rw [wb_r hk, (store_mem hv).2, (store_mem hu).2]
  case stlr =>
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    rename_i u hu
    injection h with h; subst h
    show u.r k = _
    rw [(store_mem hu).2]
  case stxr =>
    split at h; · cases h
    split at h; · cases h
    split at h
    · injection h with h; subst h; show (State.set _ _ _).r k = _; rw [set_r hk]
    split at h; · cases h
    split at h; · cases h
    rename_i u hu
    injection h with h; subst h
    show (State.set _ _ _).r k = _
    rw [set_r hk, (store_mem hu).2]
  case stxp =>
    split at h; · cases h
    split at h; · cases h
    split at h
    · injection h with h; subst h; show (State.set _ _ _).r k = _; rw [set_r hk]
    split at h; · cases h
    split at h; · cases h
    rename_i u hu
    split at h; · cases h
    rename_i v hv
    injection h with h; subst h
    show (State.set _ _ _).r k = _
    rw [set_r hk, (store_mem hv).2, (store_mem hu).2]
  case bl => injection h with h; subst h; simp only [upd_apply]; rw [ite_eq_right (fun e => hk (congrArg _ e))]
  case blr => injection h with h; subst h; simp only [upd_apply]; rw [ite_eq_right (fun e => hk (congrArg _ e))]
  case ldr =>
    split at h; · cases h
    split at h; · cases h
    injection h with h; subst h
    show (State.set _ _ _).r k = _
    rw [set_r hk.1, wb_r hk.2]
  case ldp =>
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    injection h with h; subst h
    show (State.set _ _ _).r k = _
    rw [set_r hk.2.1, set_r hk.1, wb_r hk.2.2]
  all_goals first
    | (cases h; done)
    | (repeat' split at h) <;> first
      | (cases h; done)
      | (injection h with h; subst h; first
        | rfl
        | (show (State.set _ _ _).r k = _; rw [set_r hk])
        | (show (State.set _ _ _).r k = _; rw [set_r hk.2, set_r hk.1])
        | (dsimp only; rw [set_r hk]))

/-! Values that the kernel evaluates before it goes on -/
def force {α} (n : Nat) (k : Nat → α) : α := match n with | 0 => k 0 | m + 1 => k (Nat.succ m)
theorem force_eq {α} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl
def forceB {α} (b : Bool) (k : Bool → α) : α := match b with | true => k true | false => k false
theorem forceB_eq {α} (b : Bool) (k : Bool → α) : forceB b k = k b := by cases b <;> rfl
def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, k + 1 => nth l k
/-- The first `n` registers in front of `acc`. -/
def collect {α} (r : Reg → Word) : Nat → List Nat → (List Nat → α) → α
  | 0, acc, k => k acc
  | n + 1, acc, k => force (r (Fin.ofNat 33 n)).toNat fun v => collect r n (v :: acc) k
theorem collect_eq {α} (r : Reg → Word) : ∀ n acc, ∃ l, (∀ k : List Nat → α, collect r n acc k = k l) ∧
    (∀ i, i < n → nth l i = (r (Fin.ofNat 33 i)).toNat) ∧ ∀ i, nth l (n + i) = nth acc i
  | 0, acc => ⟨acc, fun _ => rfl, by omega, fun i => by rw [Nat.zero_add]⟩
  | n + 1, acc => by
    obtain ⟨l, h1, h2, h3⟩ := collect_eq (α := α) r n ((r (Fin.ofNat 33 n)).toNat :: acc)
    refine ⟨l, fun k => by rw [collect, force_eq, h1], fun i hi => ?_, fun i => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h2 i h
      · exact h3 0
    · rw [show n + 1 + i = n + (i + 1) by omega, h3]; rfl

/-- `l` with `v` at position `n`. -/
def setN {α} : List Nat → Nat → Nat → (List Nat → α) → α
  | [], 0, v, k => k [v]
  | [], n + 1, v, k => setN [] n v fun l => k (0 :: l)
  | _ :: l, 0, v, k => k (v :: l)
  | a :: l, n + 1, v, k => setN l n v fun l => k (a :: l)
theorem setN_eq {α} : ∀ (l : List Nat) n v, ∃ l', (∀ k : List Nat → α, setN l n v k = k l') ∧ ∀ i, nth l' i = if i = n then v else nth l i
  | [], 0, v => ⟨_, fun _ => rfl, fun i => by cases i <;> simp [nth]⟩
  | [], n + 1, v => by
    obtain ⟨l', h1, h2⟩ := setN_eq (α := α) [] n v
    exact ⟨0 :: l', fun k => by rw [setN, h1], fun i => by cases i <;> simp [nth, h2]⟩
  | a :: l, 0, v => ⟨_, fun _ => rfl, fun i => by cases i <;> simp [nth]⟩
  | a :: l, n + 1, v => by
    obtain ⟨l', h1, h2⟩ := setN_eq (α := α) l n v
    exact ⟨a :: l', fun k => by rw [setN, h1], fun i => by cases i <;> simp [nth, h2]⟩
/-- `l` with the values that `r` has at the positions `ds`. -/
def update {α} (r : Reg → Word) : List Nat → List Nat → (List Nat → α) → α
  | [], l, k => k l
  | d :: ds, l, k => force (r (Fin.ofNat 33 d)).toNat fun v => setN l d v fun l => update r ds l k
theorem update_eq {α} (r : Reg → Word) : ∀ ds l, ∃ l', (∀ k : List Nat → α, update r ds l k = k l') ∧
    ∀ i, nth l' i = if i ∈ ds then (r (Fin.ofNat 33 i)).toNat else nth l i
  | [], l => ⟨l, fun _ => rfl, fun i => by simp⟩
  | d :: ds, l => by
    obtain ⟨l1, h1, h2⟩ := setN_eq (α := α) l d (r (Fin.ofNat 33 d)).toNat
    obtain ⟨l2, h3, h4⟩ := update_eq (α := α) r ds l1
    refine ⟨l2, fun k => by rw [update, force_eq, h1, h3], fun i => ?_⟩
    rw [h4, h2]
    by_cases e : i ∈ ds
    · simp [e]
    · by_cases e' : i = d <;> simp [e, e']

/-- The bytes written so far, the last first, in blocks of 64 addresses. -/
abbrev Written := List (Nat × List (Nat × Nat))

/-- A state written out: registers, PC, flags, and the bytes written so far. -/
structure CS where
  r : List Nat
  pc : Nat
  f : Flags
  w : Written

/-- For evaluation. The kernel unfolds the recursors in `find` faster. -/
def findFast {α β} : List (Nat × α) → Nat → β → (α → β) → β
  | [], _, d, _ => d
  | (a, v) :: l, x, d, f => if a = x then f v else findFast l x d f
@[implemented_by findFast] def find {α β} (l : List (Nat × α)) (x : Nat) (d : β) (f : α → β) : β :=
  List.rec (motive := fun _ => β) d (fun p _ ih => Bool.rec (motive := fun _ => β) ih (f p.2) (Nat.beq p.1 x)) l
theorem find_cons {α β} (a : Nat) (v : α) (l x) (d : β) (f) : find ((a, v) :: l) x d f = if a = x then f v else find l x d f := by
  have e : find ((a, v) :: l) x d f = Bool.rec (motive := fun _ => β) (find l x d f) (f v) (Nat.beq a x) := rfl
  rw [e]
  by_cases h : a = x
  · subst h; rw [ite_eq_left rfl, Nat.beq_refl]
  · rw [ite_eq_right h, show Nat.beq a x = false by rw [Bool.eq_false_iff]; intro h'; exact h (Nat.eq_of_beq_eq_true h')]
def look (w : Written) (x : Nat) (d : Byte) : Byte := find w (x / 64) d fun l => find l x d (BitVec.ofNat 8)
/-- `w` with the byte `v` at `a`. -/
def addB {α} (a v : Nat) (p : Nat) : Written → (Written → α) → α
  | [], k => k [(p, [(a, v)])]
  | (q, l) :: w, k => match Nat.beq q p with | true => k ((q, (a, v) :: l) :: w) | false => addB a v p w fun w => k ((q, l) :: w)
theorem addB_eq {α} (a v : Nat) : ∀ w : Written, ∃ w', (∀ k : Written → α, addB a v (a / 64) w k = k w') ∧
    ∀ x d, look w' x d = if a = x then BitVec.ofNat 8 v else look w x d
  | [] => ⟨_, fun _ => rfl, fun x d => by
      simp only [look, find_cons]
      by_cases h : a = x
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right h]; split <;> rfl⟩
  | (q, l) :: w => by
    unfold addB
    by_cases h : q = a / 64
    · refine ⟨(q, (a, v) :: l) :: w, fun k => by rw [h, Nat.beq_refl], fun x d => ?_⟩
      simp only [look, find_cons]
      by_cases e : a = x
      · subst e; simp [h]
      · rw [ite_eq_right e, ite_eq_right e]
    · obtain ⟨w', h1, h2⟩ := addB_eq (α := α) a v w
      refine ⟨(q, l) :: w', fun k => ?_, fun x d => ?_⟩
      · rw [show Nat.beq q (a / 64) = false by rw [Bool.eq_false_iff]; intro h'; exact h (Nat.eq_of_beq_eq_true h')]; exact h1 _
      · have := h2 x d
        simp only [look, find_cons] at this ⊢
        by_cases e : q = x / 64
        · rw [ite_eq_left e, ite_eq_left e, ite_eq_right (by intro e'; subst e'; exact h e)]
        · rw [ite_eq_right e, ite_eq_right e]; exact this
def CS.st (base : Mem) (c : CS) : State :=
  { r := fun i => BitVec.ofNat 64 (nth c.r i.val), pc := BitVec.ofNat 64 c.pc, f := c.f, mem := fun x => look c.w x.toNat (base x), excl := none }

/-- `w` with the `n` bytes from `a` on. -/
def bytesOf {α} (m : Mem) (a : Nat) : Nat → Written → (Written → α) → α
  | 0, w, k => k w
  | n + 1, w, k => force ((a + n) % 2 ^ 64) fun x => force (m (BitVec.ofNat 64 x)).toNat fun v => force (x / 64) fun p =>
    addB x v p w fun w => bytesOf m a n w k
theorem bytesOf_eq {α} (m : Mem) (a : Nat) : ∀ n w, ∃ w', (∀ k : Written → α, bytesOf m a n w k = k w') ∧
    ∀ (x : Word) d, look w' x.toNat d = if (x - BitVec.ofNat 64 a).toNat < n then m x else look w x.toNat d
  | 0, w => ⟨w, fun _ => rfl, fun x d => by simp⟩
  | n + 1, w => by
    obtain ⟨w1, g1, g2⟩ := addB_eq (α := α) ((a + n) % 2 ^ 64) (m (BitVec.ofNat 64 ((a + n) % 2 ^ 64))).toNat w
    obtain ⟨w', h1, h2⟩ := bytesOf_eq (α := α) m a n w1
    refine ⟨w', fun k => by rw [bytesOf, force_eq, force_eq, force_eq, g1, h1], fun x d => ?_⟩
    rw [h2, g2]
    have hx := x.isLt
    have hs : (x - BitVec.ofNat 64 a).toNat = (2 ^ 64 - a % 2 ^ 64 + x.toNat) % 2 ^ 64 := by simp [BitVec.toNat_sub]
    by_cases h : (x - BitVec.ofNat 64 a).toNat < n
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h]
      by_cases e : (a + n) % 2 ^ 64 = x.toNat
      · rw [ite_eq_left e, e]
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [ite_eq_left (by omega)]
      · rw [ite_eq_right e, ite_eq_right (by omega)]

/-- The instructions of a run, decoded once. -/
def Decoded (cfg : Config) : List (Nat × Instr) → Prop
  | [] => True
  | (p, i) :: l => (fetch cfg (BitVec.ofNat 64 p)).bind decode = some i ∧ Decoded cfg l
def getI (T : List (Nat × Instr)) (x : Nat) : Option Instr := find T x none some
theorem getI_eq {cfg} : ∀ {T p i}, Decoded cfg T → getI T p = some i → (fetch cfg (BitVec.ofNat 64 p)).bind decode = some i
  | [], _, _, _, h => by cases h
  | (q, j) :: l, p, i, hT, h => by
    unfold getI at h; rw [find_cons] at h; split at h
    · rename_i e; cases h; rw [← e]; exact hT.1
    · exact getI_eq hT.2 h

/-- One step from a state that is written out to the next one, or `bad`. -/
def nextC {α} (T : List (Nat × Instr)) (cfg : Config) (base : Mem) (c : CS) (bad : α) (k : CS → α) : α :=
    match getI T c.pc with
    | none => bad
    | some i => match exec cfg i (c.st base) with
      | .next t =>
        match t.excl with
        | some _ => bad
        | none =>
          update t.r (wrRegs i) c.r fun l => force t.pc.toNat fun p => forceB t.f.n fun n => forceB t.f.z fun z => forceB t.f.c fun cc => forceB t.f.v fun v =>
            match wrRange i (c.st base) with
            | none => k ⟨l, p, ⟨n, z, cc, v⟩, c.w⟩
            | some (a, len) => force a.toNat fun a => bytesOf t.mem a len c.w fun w => k ⟨l, p, ⟨n, z, cc, v⟩, w⟩
      | _ => bad

theorem nextC_eq {α} {T} {cfg : Config} {base : Mem} {c : CS} {bad : α} (hT : Decoded cfg T) :
    (∀ k : CS → α, nextC T cfg base c bad k = bad) ∨
      ∃ c', (∀ k : CS → α, nextC T cfg base c bad k = k c') ∧ step cfg (c.st base) = .next (c'.st base) ∧ c'.pc < 2 ^ 64 := by
  unfold nextC
  cases hi : getI T c.pc with
    | none => exact .inl fun _ => rfl
    | some i =>
      dsimp only
      have hst : step cfg (c.st base) = exec cfg i (c.st base) := by
        have h := getI_eq hT hi
        unfold step
        rw [show (c.st base).pc = BitVec.ofNat 64 c.pc from rfl]
        cases hw : fetch cfg (BitVec.ofNat 64 c.pc) with
        | none => rw [hw] at h; cases h
        | some w => rw [hw] at h; simp only [Option.bind_some] at h; simp only [h]
      rw [hst]
      cases he : exec cfg i (c.st base) with
      | next t =>
        dsimp only
        cases hx : t.excl with
        | some _ => exact .inl fun _ => rfl
        | none =>
          right
          obtain ⟨l, h1, h2⟩ := update_eq (α := α) t.r (wrRegs i) c.r
          have hr : (fun i : Reg => BitVec.ofNat 64 (nth l i.val)) = t.r := by
            funext j
            rw [h2]
            split
            · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
              congr 1; ext; simp [Fin.ofNat, Nat.mod_eq_of_lt j.isLt]
            · rename_i hj; rw [exec_regs he j hj]; rfl
          have hf := exec_frame he
          have fin (w' : Written) (h : ∀ x, look w' x.toNat (base x) = t.mem x) :
              (CS.mk l t.pc.toNat ⟨t.f.n, t.f.z, t.f.c, t.f.v⟩ w').st base = t := by
            simp only [CS.st, hr, BitVec.ofNat_toNat, BitVec.setWidth_eq, h, ← hx]
          cases hw : wrRange i (c.st base) with
          | none =>
            refine ⟨⟨l, t.pc.toNat, ⟨t.f.n, t.f.z, t.f.c, t.f.v⟩, c.w⟩, fun k => by rw [h1]; simp only [force_eq, forceB_eq], ?_⟩
            refine ⟨?_, t.pc.isLt⟩
            rw [fin]; intro x; rw [hf x (by rw [hw]; trivial)]; rfl
          | some p =>
            obtain ⟨a, n⟩ := p
            obtain ⟨w', g1, g2⟩ := bytesOf_eq (α := α) t.mem a.toNat n c.w
            refine ⟨⟨l, t.pc.toNat, ⟨t.f.n, t.f.z, t.f.c, t.f.v⟩, w'⟩, fun k => by rw [h1]; simp only [force_eq, forceB_eq, g1], ?_⟩
            refine ⟨?_, t.pc.isLt⟩
            rw [fin]; intro x; rw [g2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            split
            · rfl
            · rw [hf x (by rw [hw]; simp only [outside]; omega)]; rfl
      | _ => exact .inl fun _ => rfl

/-- `n` steps, none of them from `stop`. -/
def runC (T : List (Nat × Instr)) (cfg : Config) (base : Mem) (stop : Nat) : Nat → CS → (CS → Bool) → Bool
  | 0, c, k => k c
  | n + 1, c, k => match Nat.beq c.pc stop with
    | true => false
    | false => nextC T cfg base c false fun c' => runC T cfg base stop n c' k

theorem runC_eq {T cfg base} {stop : Word} (hT : Decoded cfg T) : ∀ {n c k}, c.pc < 2 ^ 64 → runC T cfg base stop.toNat n c k = true →
    ∃ c', c'.pc < 2 ^ 64 ∧ k c' = true ∧ ∀ m, run cfg stop (n + m) (c.st base) = run cfg stop m (c'.st base)
  | 0, c, k, hp, h => ⟨c, hp, h, fun m => by rw [Nat.zero_add]⟩
  | n + 1, c, k, hp, h => by
    unfold runC at h
    split at h
    · cases h
    · rename_i hb
      have hne : (c.st base).pc ≠ stop := by
        intro e
        have : (BitVec.ofNat 64 c.pc).toNat = stop.toNat := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp] at this
        rw [this, Nat.beq_refl] at hb; cases hb
      rcases nextC_eq (base := base) (c := c) (bad := false) hT with hb | ⟨c', h1, h2, hp'⟩
      · rw [hb] at h; cases h
      · rw [h1] at h
        obtain ⟨d, h3, h4, h5⟩ := runC_eq hT hp' h
        refine ⟨d, h3, h4, fun m => ?_⟩
        rw [show n + 1 + m = (n + m) + 1 by omega, run_step hne h2, h5]

def sameNats : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: m => match Nat.beq a b with | true => sameNats l m | false => false
  | _, _ => false
theorem sameNats_eq : ∀ {l m}, sameNats l m = true → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    unfold sameNats at h; split at h
    · rename_i e; rw [Nat.eq_of_beq_eq_true e, sameNats_eq h]
    · cases h
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
def samePairs : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (a, x) :: l, (b, y) :: m => match Nat.beq a b with
    | true => match Nat.beq x y with | true => samePairs l m | false => false
    | false => false
  | _, _ => false
theorem samePairs_eq : ∀ {l m}, samePairs l m = true → l = m
  | [], [], _ => rfl
  | (a, x) :: l, (b, y) :: m, h => by
    unfold samePairs at h; split at h
    · rename_i e; split at h
      · rename_i e'; rw [Nat.eq_of_beq_eq_true e, Nat.eq_of_beq_eq_true e', samePairs_eq h]
      · cases h
    · cases h
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
def sameW : Written → Written → Bool
  | [], [] => true
  | (a, x) :: l, (b, y) :: m => match Nat.beq a b with
    | true => match samePairs x y with | true => sameW l m | false => false
    | false => false
  | _, _ => false
theorem sameW_eq : ∀ {l m}, sameW l m = true → l = m
  | [], [], _ => rfl
  | (a, x) :: l, (b, y) :: m, h => by
    unfold sameW at h; split at h
    · rename_i e; split at h
      · rename_i e'; rw [Nat.eq_of_beq_eq_true e, samePairs_eq e', sameW_eq h]
      · cases h
    · cases h
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
def CS.same (c d : CS) : Bool := match sameNats c.r d.r with
  | false => false
  | true => match Nat.beq c.pc d.pc with
    | false => false
    | true => match decide (c.f = d.f) with | false => false | true => sameW c.w d.w
theorem CS.same_eq {c d : CS} (h : c.same d = true) : c = d := by
  unfold same at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  cases c; cases d
  simp only [CS.mk.injEq]
  exact ⟨sameNats_eq h1, Nat.eq_of_beq_eq_true h2, of_decide_eq_true h3, sameW_eq h⟩

/-- The run from `c` reaches `d`. -/
def Reach (cfg : Config) (stop : Word) (base : Mem) (c d : CS) : Prop :=
  ∃ n, ∀ m, run cfg stop (n + m) (c.st base) = run cfg stop m (d.st base)
theorem Reach.piece {T cfg stop base} (hT : Decoded cfg T) (n : Nat) (c d : CS) (hp : Nat.blt c.pc (2 ^ 64) = true)
    (h : runC T cfg base stop.toNat n c (fun x => x.same d) = true) : Reach cfg stop base c d := by
  obtain ⟨x, _, h1, h2⟩ := runC_eq hT (Nat.le_of_ble_eq_true hp) h
  rw [CS.same_eq h1] at h2
  exact ⟨n, h2⟩
theorem Reach.trans {cfg stop base c d e} (h : Reach cfg stop base c d) (h' : Reach cfg stop base d e) : Reach cfg stop base c e := by
  obtain ⟨n, h1⟩ := h; obtain ⟨m, h2⟩ := h'
  exact ⟨n + m, fun k => by rw [Nat.add_assoc, h1, h2]⟩

/-- The entry state written out, before anything is stored. -/
def startC (s : State) (c : CS) : Bool :=
  match s.excl with
  | some _ => false
  | none => collect s.r 33 [] fun l => force s.pc.toNat fun p => (CS.mk l p s.f []).same c
theorem startC_eq {s : State} {c : CS} (h : startC s c = true) : c.st s.mem = s := by
  unfold startC at h
  split at h; · cases h
  rename_i hx
  obtain ⟨l, h1, h2, _⟩ := collect_eq (α := Bool) s.r 33 []
  rw [h1, force_eq] at h
  rw [← CS.same_eq h]
  have hr : (fun i : Reg => BitVec.ofNat 64 (nth l i.val)) = s.r := by
    funext i
    rw [h2 i.val i.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    congr 1; ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
  simp only [CS.st, hr, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hx]; rfl

theorem refute_pieces {img : Image} {g : Signature} {c : Contract} (i : In) (l : Layout) (a b : CS) (hp : c.pre i = true) (hf : Fits img g i l)
    (hs : startC (plainEntry img g i l) a = true) (hr : Reach (callConfig img g i l) l.ret (plainEntry img g i l).mem a b)
    (he : BitVec.ofNat 64 b.pc = l.ret) (hb : (!c.post i (outcome g i l (b.st (plainEntry img g i l).mem))) = true) : ¬ MeetsContract img g c := by
  obtain ⟨n, h⟩ := hr
  refine refute i l n hp hf ?_
  have h1 := h 0
  rw [startC_eq hs, run_stop _ _ _ (show (b.st (plainEntry img g i l).mem).pc = l.ret from he)] at h1
  unfold badRun; rw [show n = n + 0 from rfl, h1]; exact hb


/-- The instructions of the run. -/
partial def sites (cfg : Config) (stop : Word) (most : Nat) (s : State) (T : Std.HashMap Nat (Instr × Nat)) : Option (List (Nat × Instr)) :=
  if s.pc == stop then some ((T.toList.mergeSort fun a b => a.2.2 ≥ b.2.2).map fun x => (x.1, x.2.1)) else
  if most == 0 then none else
  let i? := match T[s.pc.toNat]? with | some (i, k) => some (i, k + 1) | none => ((fetch cfg s.pc).bind decode).map (·, 1)
  match i? with
  | none => none
  | some (i, k) => match exec cfg i s with
    | .next t => let l := collect t.r 33 [] id; sites cfg stop (most - 1) { t with r := fun i => BitVec.ofNat 64 (nth l i.val) } (T.insert s.pc.toNat (i, k))
    | _ => none

/-- The states after every `len` steps up to the return address, and the instructions. -/
partial def pieces (img : Image) (g : Signature) (i : In) (len most : Nat) : Option (List (Nat × CS) × List (Nat × Instr)) := do
  let l := plainLayout g i
  let s := plainEntry img g i l
  let cfg := callConfig img g i l
  let T ← sites cfg l.ret most s {}
  let rec go (c : CS) (n : Nat) (out : List (Nat × CS)) : Option (List (Nat × CS)) :=
    if c.pc == l.ret.toNat then some ((n, c) :: out).reverse else
    let (n, out) := if n == len then (0, (n, c) :: out) else (n, out)
    match nextC T cfg s.mem c none some with
    | some c' => go c' (n + 1) out
    | none => none
  let ps ← collect s.r 33 [] fun r => go ⟨r, s.pc.toNat, s.f, []⟩ 0 [(0, ⟨r, s.pc.toNat, s.f, []⟩)]
  return (ps, T)

open Lean Meta Elab Tactic
instance : ToExpr CS where
  toTypeExpr := mkConst ``CS
  toExpr c := mkAppN (mkConst ``CS.mk) #[toExpr c.r, toExpr c.pc,
    mkAppN (mkConst ``Flags.mk) #[toExpr c.f.n, toExpr c.f.z, toExpr c.f.c, toExpr c.f.v], toExpr c.w]
unsafe def evalPieces (e : Expr) : MetaM (Option (List (Nat × CS) × List (Nat × Instr))) := do evalExpr _ (← inferType e) e
@[implemented_by evalPieces] opaque evalPiecesI (e : Expr) : MetaM (Option (List (Nat × CS) × List (Nat × Instr)))

/-- Proof of `¬ MeetsContract ..` by a given input: scalars, then the bytes of each region. Every piece of the run is a lemma. -/
elab "refute_contract_with " vs:term:max rs:term:max : tactic => do
  let goal ← getMainGoal
  let_expr Not p := ← instantiateMVars (← goal.getType) | throwError "not a refutation"
  let_expr MeetsContract img g c := p | throwError "not a MeetsContract goal"
  let i ← Term.elabTermEnsuringType (← `((⟨List.map ofNat64 ($vs : List Nat), List.map ofBytes ($rs : List (List Nat))⟩ : In))) (mkConst ``In)
  Term.synthesizeSyntheticMVarsNoPostponing
  let i ← instantiateMVars i
  let l ← mkAppM ``plainLayout #[g, i]
  let entry ← mkAppM ``plainEntry #[img, g, i, l]
  let base ← mkAppM ``State.mem #[entry]
  let cfg ← mkAppM ``callConfig #[img, g, i, l]
  let stop ← mkAppM ``Layout.ret #[l]
  let some (ps, T) ← evalPiecesI (← mkAppM ``pieces #[img, g, i, mkNatLit 250, mkNatLit 100000]) | throwError "the input does not lead to a return"
  let lemma (p pf : Expr) : MetaM Expr := return mkConst (← mkAuxLemma [] p pf)
  let isTrue (b : Expr) : MetaM Expr := do lemma (← mkEq b (mkConst ``true)) (← mkEqRefl (mkConst ``true))
  let tbl ← mkAuxDeclName `code
  let tblTy ← inferType (toExpr T)
  addDecl (.defnDecl { name := tbl, levelParams := [], type := tblTy, value := toExpr T, hints := .abbrev, safety := .safe })
  let mut hT := mkConst ``True.intro
  let mut tl := toExpr ([] : List (Nat × Instr))
  let mut done : List (Nat × Instr) := []
  for (p, i) in T.reverse do
    let x ← mkAppM ``Option.bind #[← mkAppM ``fetch #[cfg, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit p]], mkConst ``decode]
    let r := toExpr (some i)
    let h ← lemma (← mkEq x r) (← mkEqRefl r)
    hT := mkApp4 (mkConst ``And.intro) (← mkEq x r) (← mkAppM ``Decoded #[cfg, tl]) h hT
    done := (p, i) :: done
    tl := toExpr done
  let hT' ← lemma (← mkAppM ``Decoded #[cfg, mkConst tbl]) hT
  let (_, a) :: rest := ps | throwError "no state"
  let some (_, z) := ps.getLast? | throwError "no state"
  let mut prev := toExpr a
  let mut h? : Option Expr := none
  for (n, d) in rest do
    let next := toExpr d
    let k := mkLambda `x .default (mkConst ``CS) (mkApp2 (mkConst ``CS.same) (mkBVar 0) next)
    let h ← isTrue (← mkAppM ``runC #[mkConst tbl, cfg, base, ← mkAppM ``BitVec.toNat #[stop], mkNatLit n, prev, k])
    let h ← mkAppM ``Reach.piece #[hT', mkNatLit n, prev, next, ← mkEqRefl (mkConst ``true), h]
    h? := some (← match h? with | some h0 => mkAppM ``Reach.trans #[h0, h] | none => pure h)
    prev := next
  let some hr := h? | throwError "no step"
  let first := toExpr a; let last := toExpr z
  let hp ← isTrue (← mkAppM ``Contract.pre #[c, i])
  let fits ← mkAppM ``Fits #[img, g, i, l]
  let hf ← mkDecideProof fits
  let hs ← isTrue (← mkAppM ``startC #[entry, first])
  let he ← mkEqRefl stop
  let out ← mkAppM ``outcome #[g, i, l, ← mkAppM ``CS.st #[base, last]]
  let hb ← isTrue (← mkAppM ``not #[← mkAppM ``Contract.post #[c, i, out]])
  goal.assign (← mkAppM ``refute_pieces #[i, l, first, last, hp, hf, hs, hr, he, hb])
  replaceMainGoal []

end Arm64.Prove
