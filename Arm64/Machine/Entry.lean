import Arm64.Machine.Aapcs
import Arm64.Machine.Lemmas
/-!
`entryState` meets `Entry` whenever the addresses fit. So for every input of a `Callable` function
there is a state to which its `MeetsContract` applies.
-/
namespace Arm64.Machine
open CC2Lean

/-! ### Addresses as numbers -/

theorem sub_lt_iff {x a : Word} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (x - a).toNat < n ↔ a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  rw [BitVec.toNat_sub]; have := x.isLt; have := a.isLt; omega

theorem add_ofNat_toNat {a : Word} {j n : Nat} (h : a.toNat + n < 2 ^ 64) (hj : j < n) :
    (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := a.isLt; omega

theorem add_ofNat_sub {a : Word} {j : Nat} (hj : j < 2 ^ 64) :
    (a + BitVec.ofNat 64 j - a).toNat = j := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; have := a.isLt; omega

/-! ### Slots -/

theorem place_key (ps vs as k) : ∀ w ∈ place ps vs as k, k ≤ w.idx ∧ w.idx < k + ps.length := by
  fun_induction place ps vs as k with
  | case1 n sg ps' v vs as k ih =>
    intro w hw
    simp only [List.mem_cons] at hw; simp only [List.length_cons]
    rcases hw with rfl | hw
    · simp only; omega
    · have := ih w hw; omega
  | case2 b ps' vs a as k ih =>
    intro w hw
    simp only [List.mem_cons] at hw; simp only [List.length_cons]
    rcases hw with rfl | hw
    · simp only; omega
    · have := ih w hw; omega
  | case3 => intro w hw; cases hw

theorem place_nodup (ps vs as k) : (place ps vs as k).Pairwise fun a b => a.idx < b.idx := by
  fun_induction place ps vs as k with
  | case1 n sg ps' v vs as k ih =>
    refine .cons ?_ ih; intro w hw; have := (place_key _ _ _ _ w hw).1; simp only; omega
  | case2 b ps' vs a as k ih =>
    refine .cons ?_ ih; intro w hw; have := (place_key _ _ _ _ w hw).1; simp only; omega
  | case3 => exact .nil

/-- Bit `i` of the low bytes. -/
theorem low_bit (n : Nat) (w : Word) (i : Nat) : (low n w).getLsbD i = (decide (i < 8 * n) && w.getLsbD i) := by
  simp only [low, BitVec.getLsbD_setWidth]
  by_cases h : i < 64
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge w i (by omega)]

@[simp] theorem low_8 (w : Word) : low 8 w = w := by simp [low]

@[simp] theorem low_fill (n : Nat) (v old : Word) : low n (fill n v old) = low n v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [low_bit, fill, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 8 * n <;> simp [h]

theorem putRegs_high (ws r) (k : Reg) (hk : 8 ≤ k.val) : putRegs ws r k = r k := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [putRegs, List.foldr_cons]
    split
    · rw [upd_ne]; · exact ih
      intro e; rw [e] at hk; simp only at hk; omega
    · exact ih

theorem putRegs_slot (ws r) (hp : ws.Pairwise fun a b => a.idx < b.idx) (w) (hw : w ∈ ws) (h : w.idx < 8) :
    low w.bytes (putRegs ws r ⟨w.idx, by omega⟩) = low w.bytes w.val := by
  induction ws with
  | nil => cases hw
  | cons u ws ih =>
    cases hp with
    | cons h1 h2 =>
      simp only [putRegs, List.foldr_cons]
      cases hw with
      | head => simp only [h, dite_true, upd_same, low_fill]
      | tail _ hw =>
        have := h1 w hw
        split
        · rw [upd_ne]; · exact ih h2 hw
          intro e; injection e with e; omega
        · exact ih h2 hw

/-! ### Stack arguments -/

theorem putStack_frame (sp : Word) (ws m) (n : Nat) (hn : ∀ w ∈ ws, w.idx < 8 + n)
    (hb : sp.toNat + 8 * n < 2 ^ 64) (x : Word) (hx : ¬ (sp.toNat ≤ x.toNat ∧ x.toNat < sp.toNat + 8 * n)) :
    putStack sp ws m x = m x := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [putStack, List.foldr_cons]
    have ih := ih fun w hw => hn w (.tail _ hw)
    split
    · exact ih
    · rw [write_frame]; · exact ih
      have := hn w (.head _)
      simp only [Size.bytes, slotAddr]
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; have := x.isLt; have := sp.isLt; omega

theorem putStack_slot (sp : Word) (ws m) (n : Nat) (hn : ∀ w ∈ ws, w.idx < 8 + n)
    (hb : sp.toNat + 8 * n < 2 ^ 64) (hp : ws.Pairwise fun a b => a.idx < b.idx) (w) (hw : w ∈ ws) (h : ¬ w.idx < 8) :
    low w.bytes ((putStack sp ws m).read .x (slotAddr sp w.idx)) = low w.bytes w.val := by
  induction ws with
  | nil => cases hw
  | cons u ws ih =>
    cases hp with
    | cons h1 h2 =>
      simp only [putStack, List.foldr_cons]
      cases hw with
      | head => simp [h, Size.trunc]
      | tail _ hw =>
        have h3 := h1 w hw
        have ih := ih (fun w hw => hn w (.tail _ hw)) h2 hw
        split
        · exact ih
        · rw [read_write_disj]; · exact ih
          have h4 := hn w (.tail _ hw)
          have := sp.isLt
          apply Disj.of_nat <;> simp only [slotAddr, Size.bytes, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

/-! ### Regions and image data -/

theorem putRegions_frame (xs : List (Word × List Byte)) (m) (hb : ∀ x ∈ xs, x.1.toNat + x.2.length < 2 ^ 64) (a : Word)
    (h : ∀ x ∈ xs, ¬ Range.has (x.1.toNat, x.2.length) a.toNat) :
    xs.foldr (fun x m => putBytes x.1 x.2 m) m a = m a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, putBytes]
    rw [dite_eq_right]
    · exact ih (fun x hx => hb x (.tail _ hx)) fun x hx => h x (.tail _ hx)
    · rw [sub_lt_iff (hb x (.head _))]; exact h x (.head _)

theorem putRegions_get (xs : List (Word × List Byte)) (m) (hb : ∀ x ∈ xs, x.1.toNat + x.2.length < 2 ^ 64)
    (hp : xs.Pairwise fun x y => Range.apart (x.1.toNat, x.2.length) (y.1.toNat, y.2.length)) :
    ∀ x ∈ xs, bytesAt (xs.foldr (fun x m => putBytes x.1 x.2 m) m) x.1 x.2 := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx j hj
    simp only [List.foldr_cons, putBytes]
    have hbx := hb x hx
    have hx32 : j < 2 ^ 64 := by omega
    cases hp with
    | cons h1 h2 =>
      cases hx with
      | head =>
        rw [dite_eq_left (by rw [add_ofNat_sub hx32]; exact hj)]
        simp only [add_ofNat_sub hx32]
      | tail _ hx =>
        rw [dite_eq_right]
        · exact ih (fun x hx => hb x (.tail _ hx)) h2 x hx j hj
        · rw [sub_lt_iff (hb y (.head _)), add_ofNat_toNat hbx hj]
          have := h1 x hx; simp only [Range.apart] at this; omega

theorem chunkMem_get (cs : List Chunk) (m) (hb : ∀ c ∈ cs, c.base.toNat + c.size < 2 ^ 64)
    (hp : cs.Pairwise fun c d => c.range.apart d.range) :
    ∀ c ∈ cs, ∀ j < c.size, chunkMem cs m (c.base + BitVec.ofNat 64 j) = c.byte j := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons d ds ih =>
    intro c hc j hj
    have e := add_ofNat_toNat (hb c hc) hj
    simp only [chunkMem, e]
    cases hp with
    | cons h1 h2 =>
      cases hc with
      | head =>
        rw [ite_eq_left (by omega)]; congr 1; omega
      | tail _ hc =>
        rw [ite_eq_right]
        · exact ih (fun c hc => hb c (.tail _ hc)) h2 c hc j hj
        · have := h1 c hc; simp only [Range.apart, Chunk.range] at this; omega

/-! ### The entry state -/

theorem entryState_entry {img g i l} (h : Fits img g i l) (r f m) :
    Entry img g i l (entryState img g i l r f m) := by
  have hz : ∀ (as : List Word) (rs : List (List Byte)),
      List.zipWith (fun a bs => (a.toNat, bs.length)) as rs = (as.zip rs).map fun x => (x.1.toNat, x.2.length) := by
    intro as rs; simp [List.zip, List.map_zipWith]
  have hr : l.regions i = (l.addrs.zip i.regions).map fun x => (x.1.toNat, x.2.length) := hz _ _
  have hb := h.bounded
  have hp := h.apart
  simp only [ranges, hr, List.pairwise_append, List.pairwise_cons, List.pairwise_map] at hp
  obtain ⟨⟨-, hdd, -⟩, ⟨hsr, hrr⟩, hcs⟩ := hp
  have hbr : ∀ x ∈ l.addrs.zip i.regions, x.1.toNat + x.2.length < 2 ^ 64 := fun x hx =>
    hb (x.1.toNat, x.2.length) (by simp only [ranges, hr, List.mem_append, List.mem_cons, List.mem_map]; exact .inr (.inr ⟨x, hx, rfl⟩))
  have hbd : ∀ c ∈ img.data, c.base.toNat + c.size < 2 ^ 64 := fun c hc =>
    hb c.range (by simp only [ranges, List.mem_append, List.mem_map]; exact .inl (.inr ⟨c, hc, rfl⟩))
  have hbs : l.sp.toNat + 8 * (g.params.length - 8) < 2 ^ 64 := by
    have := hb (l.stack g) (by simp [ranges])
    have := h.room; simp only [Layout.stack, Signature.argBytes] at *; omega
  have hn : ∀ w ∈ place g.params i.scalars l.addrs 0, w.idx < 8 + (g.params.length - 8) := fun w hw => by
    have := (place_key _ _ _ _ w hw).2; omega
  have hq := place_nodup g.params i.scalars l.addrs 0
  refine ⟨rfl, ?_, ?_, ?_, putRegions_get _ _ hbr hrr, ?_⟩
  · simp only [entryState]; rw [putRegs_high _ _ _ (by decide), upd_ne _ _ (by decide), upd_same]
  · simp only [entryState]; rw [putRegs_high _ _ _ (by decide), upd_same]
  · intro w hw
    unfold holds
    by_cases h4 : w.idx < 8
    · rw [dite_eq_left h4]; exact putRegs_slot _ _ hq w hw h4
    · rw [dite_eq_right h4]
      refine Eq.trans (congrArg (low w.bytes) (read_congr fun j hj => ?_)) (putStack_slot l.sp _ (chunkMem img.data m) _ hn hbs hq w hw h4)
      apply putRegions_frame _ _ hbr
      intro x hx
      have h1 := hsr _ (List.mem_map_of_mem (f := fun x : Word × List Byte => (x.1.toNat, x.2.length)) hx)
      have h2 := hn w hw
      have := l.sp.isLt
      have := h.room
      simp only [Size.bytes] at hj
      simp only [Range.has, Range.apart, Layout.stack, Signature.argBytes, BitVec.toNat_add, BitVec.toNat_ofNat] at *
      omega
  · intro c hc j hj
    have e := add_ofNat_toNat (hbd c hc) hj
    have h1 := hcs c.range (List.mem_append_right _ (List.mem_map_of_mem hc))
    refine Eq.trans (putRegions_frame _ _ hbr _ ?_) (Eq.trans (putStack_frame l.sp _ _ _ hn hbs _ ?_)
      (chunkMem_get _ _ hbd hdd c hc j hj))
    · intro x hx
      have := h1 (x.1.toNat, x.2.length) (.tail _ (List.mem_map_of_mem (f := fun x : Word × List Byte => (x.1.toNat, x.2.length)) hx))
      simp only [Range.has, Range.apart, Chunk.range, e] at *; omega
    · have := h1 _ (.head _)
      have := h.room
      simp only [Range.apart, Chunk.range, Layout.stack, Signature.argBytes, e] at *; omega

/-- A callable function has an intended input with an entry state. -/
theorem Callable.entry {img g c} (h : Callable img g c) :
    ∃ i l s, c.pre i = true ∧ Fits img g i l ∧ Entry img g i l s := by
  obtain ⟨i, l, hc, hf⟩ := h
  exact ⟨i, l, _, hc, hf, entryState_entry hf (fun _ => 0) {} (fun _ => 0)⟩

end Arm64.Machine
