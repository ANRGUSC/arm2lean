import Arm64.Machine.Entry
import Arm64.Machine.Lemmas
import Lean.Elab.Command
/-!
Symbolic states for proofs of whole functions.

Memory of a call is a list of segments: writable data of the image, the stack, the regions of the
contract. `Rep` ties a machine memory to one symbolic content `Mm` per segment, so stores to one
segment never have to be compared with another one. `WP E G r pc f it C Q` says that the run from
such a state reaches the return address in a state that meets `Q`.
-/
namespace Arm64.Prove
open Arm64.Machine CC2Lean

/-! ### Contents of a segment -/

/-- Contents by offset: the initial bytes and the stores since. -/
inductive Mm where
  | base (f : Nat → Byte)
  | wr (off : Nat) (sz : Size) (v : Word) (m : Mm)

def Mm.get : Mm → Nat → Byte
  | .base f, j => f j
  | .wr off sz v m, j => if off ≤ j ∧ j < off + sz.bytes then v.extractLsb' (8 * (j - off)) 8 else m.get j

/-- Little-endian read by offset. -/
def rdf (f : Nat → Byte) (sz : Size) (off : Nat) : Word :=
  match sz with
  | .b => (f off).setWidth 64
  | .h => (f (off + 1) ++ f off).setWidth 64
  | .w => (f (off + 3) ++ f (off + 2) ++ f (off + 1) ++ f off).setWidth 64
  | .x => f (off + 7) ++ f (off + 6) ++ f (off + 5) ++ f (off + 4) ++ f (off + 3) ++ f (off + 2) ++ f (off + 1) ++ f off

/-- Read at a known offset. The kernel evaluates it. -/
def Mm.load (sz : Size) (off : Nat) : Mm → Word
  | .base f => rdf f sz off
  | .wr o s v m =>
    bif Nat.beq o off && Nat.beq s.bytes sz.bytes then sz.trunc v
    else bif Nat.ble (o + s.bytes) off || Nat.ble (off + sz.bytes) o then m.load sz off
    else rdf (Mm.wr o s v m).get sz off

theorem rdf_congr {f g : Nat → Byte} {sz : Size} {off : Nat}
    (h : ∀ j < sz.bytes, f (off + j) = g (off + j)) : rdf f sz off = rdf g sz off := by
  have h0 := h 0
  cases sz
  case x =>
    have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp only [rdf, Nat.add_zero, Size.bytes] at *
    rw [h0 (by omega), h1 (by omega), h2 (by omega), h3 (by omega), h4 (by omega), h5 (by omega), h6 (by omega), h7 (by omega)]
  · simp only [rdf, Nat.add_zero, Size.bytes] at *; rw [h0 (by omega)]
  · have h1 := h 1; simp only [rdf, Nat.add_zero, Size.bytes] at *; rw [h0 (by omega), h1 (by omega)]
  · have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [rdf, Nat.add_zero, Size.bytes] at *
    rw [h0 (by omega), h1 (by omega), h2 (by omega), h3 (by omega)]

private theorem bytes_inj {s t : Size} (h : s.bytes = t.bytes) : s = t := by
  cases s <;> cases t <;> simp_all

theorem rdf_wr_same (off : Nat) (sz : Size) (v : Word) (m : Mm) :
    rdf (Mm.wr off sz v m).get sz off = sz.trunc v := by
  have key := read_write_same (fun _ => 0) sz 0#64 v
  have e : ∀ k < sz.bytes, (Mm.wr off sz v m).get (off + k) = Mem.write (fun _ => 0) sz 0#64 v (BitVec.ofNat 64 k) := by
    intro k hk
    have : k < 8 := by cases sz <;> simp at hk <;> omega
    have e : (BitVec.ofNat 64 k - 0#64).toNat = k := by simp; omega
    simp only [Mm.get, Mem.write]
    rw [e, ite_eq_left (by omega), ite_eq_left hk, Nat.add_sub_cancel_left]
  rw [← key]
  have h0 : 0 < sz.bytes → _ := e 0
  cases sz
  case x =>
    have h1 := e 1; have h2 := e 2; have h3 := e 3; have h4 := e 4; have h5 := e 5; have h6 := e 6; have h7 := e 7
    simp only [Size.bytes, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [rdf, Mem.read]
    rw [h0 (by omega), h1 (by omega), h2 (by omega), h3 (by omega), h4 (by omega), h5 (by omega), h6 (by omega), h7 (by omega)]; rfl
  · simp only [Size.bytes, Nat.add_zero] at h0
    simp only [rdf, Mem.read]; rw [h0 (by omega)]
  · have h1 := e 1
    simp only [Size.bytes, Nat.add_zero] at h0 h1
    simp only [rdf, Mem.read]; rw [h0 (by omega), h1 (by omega)]; rfl
  · have h1 := e 1; have h2 := e 2; have h3 := e 3
    simp only [Size.bytes, Nat.add_zero] at h0 h1 h2 h3
    simp only [rdf, Mem.read]; rw [h0 (by omega), h1 (by omega), h2 (by omega), h3 (by omega)]; rfl

theorem rdf_wr_ne {o off : Nat} {s sz : Size} {v : Word} {m : Mm}
    (h : o + s.bytes ≤ off ∨ off + sz.bytes ≤ o) :
    rdf (Mm.wr o s v m).get sz off = rdf m.get sz off := by
  apply rdf_congr; intro j hj; simp only [Mm.get]; rw [ite_eq_right (by omega)]

theorem Mm.load_eq (m : Mm) (sz : Size) (off : Nat) : m.load sz off = rdf m.get sz off := by
  induction m with
  | base f => rfl
  | wr o s v m ih =>
    simp only [Mm.load]
    cases h : (Nat.beq o off && Nat.beq s.bytes sz.bytes)
    · cases h' : (Nat.ble (o + s.bytes) off || Nat.ble (off + sz.bytes) o)
      · rfl
      · simp only [Bool.cond_true, Bool.cond_false]; rw [ih, rdf_wr_ne]
        simpa [Nat.ble_eq] using h'
    · simp only [Bool.cond_true]
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨rfl, h2⟩ := h; cases bytes_inj h2; rw [rdf_wr_same]

/-! ### Segments and memory -/

/-- Address and size. -/
abbrev Seg := Word × Nat

def Seg.at (g : Seg) (j : Nat) : Word := g.1 + BitVec.ofNat 64 j

/-- What stays fixed during a call: configuration, return address, the state at entry. -/
structure Env where
  cfg : Config
  stop : Word
  σ : State
  m0 : Mem

/-- `m` holds the contents `C` in the segments and is as at entry elsewhere. -/
structure Rep (E : Env) (G : List Seg) (C : List Mm) (m : Mem) : Prop where
  len : C.length = G.length
  seg : ∀ k (h : k < G.length), ∀ j < G[k].2, m (G[k].at j) = (C[k]'(by omega)).get j
  rest : ∀ a : Word, (∀ g ∈ G, ¬ Range.has (g.1.toNat, g.2) a.toNat) → m a = E.m0 a

def codeHas (img : Image) (a : Word) (n : Nat) : Bool :=
  img.code.any fun c => Region.covers ⟨c.base, c.size, .rom⟩ a n

structure Env.Ok (E : Env) (img : Image) (G : List Seg) : Prop where
  rom : E.cfg.rom = img.rom
  code : ∀ a n, 0 < n → codeHas img a n = true → E.cfg.kindAt a n = some .rom
  ram : ∀ k (h : k < G.length), ∀ off n, 0 < n → off + n ≤ G[k].2 →
    E.cfg.kindAt (G[k].at off) n = some .ram
  bound : ∀ g ∈ G, g.1.toNat + g.2 < 2 ^ 64
  apart : ∀ j k (hj : j < G.length) (hk : k < G.length), j ≠ k → ∀ x < G[j].2, ∀ y < G[k].2,
    G[j].1.toNat + x ≠ G[k].1.toNat + y
  stop : ∀ a n, 0 < n → codeHas img a n = true → a ≠ E.stop

theorem Seg.at_toNat {g : Seg} {j : Nat} (h : g.1.toNat + g.2 < 2 ^ 64) (hj : j < g.2) :
    (g.at j).toNat = g.1.toNat + j := add_ofNat_toNat h hj

theorem read_rep {E : Env} {G} {C : List Mm} {m : Mem} (hm : Rep E G C m) {k : Nat} (hk : k < G.length)
    {sz : Size} {off : Nat} (h : off + sz.bytes ≤ G[k].2) :
    m.read sz (G[k].at off) = rdf (C[k]'(by rw [hm.len]; exact hk)).get sz off := by
  have e : ∀ j < sz.bytes, m (G[k].at off + BitVec.ofNat 64 j) = (C[k]'(by rw [hm.len]; exact hk)).get (off + j) := by
    intro j hj
    rw [← hm.seg k hk (off + j) (by omega)]; congr 1
    simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc]
  have h0 := e 0
  cases sz
  case x =>
    have h1 := e 1; have h2 := e 2; have h3 := e 3; have h4 := e 4; have h5 := e 5; have h6 := e 6; have h7 := e 7
    simp only [rdf, Mem.read, Size.bytes, BitVec.add_zero, Nat.add_zero] at *
    rw [h0 (by omega)]
    erw [h1 (by omega), h2 (by omega), h3 (by omega), h4 (by omega), h5 (by omega), h6 (by omega), h7 (by omega)]
  · simp only [rdf, Mem.read, Size.bytes, BitVec.add_zero, Nat.add_zero] at *; rw [h0 (by omega)]
  · have h1 := e 1
    simp only [rdf, Mem.read, Size.bytes, BitVec.add_zero, Nat.add_zero] at *
    rw [h0 (by omega)]; erw [h1 (by omega)]
  · have h1 := e 1; have h2 := e 2; have h3 := e 3
    simp only [rdf, Mem.read, Size.bytes, BitVec.add_zero, Nat.add_zero] at *
    rw [h0 (by omega)]; erw [h1 (by omega), h2 (by omega), h3 (by omega)]

theorem write_rep {E : Env} {img G} (hE : E.Ok img G) {C : List Mm} {m : Mem} (hm : Rep E G C m) {k : Nat} (hk : k < G.length)
    {sz : Size} {off : Nat} (h : off + sz.bytes ≤ G[k].2) (v : Word) :
    Rep E G (C.set k (.wr off sz v (C[k]'(by rw [hm.len]; exact hk)))) (m.write sz (G[k].at off) v) := by
  have hb := hE.bound _ (List.getElem_mem hk)
  have h4 : 0 < sz.bytes := by cases sz <;> decide
  have ea := Seg.at_toNat (j := off) hb (by omega)
  have hsub : ∀ x : Word, (x - G[k].at off).toNat < sz.bytes ↔
      G[k].1.toNat + off ≤ x.toNat ∧ x.toNat < G[k].1.toNat + off + sz.bytes := by
    intro x; rw [sub_lt_iff (by omega), ea]
  refine ⟨by simp [hm.len], ?_, ?_⟩
  · intro k' hk' j hj
    have hb' := hE.bound _ (List.getElem_mem hk')
    have ej := Seg.at_toNat hb' hj
    simp only [Mem.write]
    rw [List.getElem_set]
    by_cases e : k = k'
    · subst e
      simp only [↓reduceIte, Mm.get]
      by_cases hin : off ≤ j ∧ j < off + sz.bytes
      · rw [ite_eq_left ((hsub _).2 (by omega)), ite_eq_left hin]
        congr 2; rw [BitVec.toNat_sub, ej, ea]; have := G[k].1.isLt; omega
      · rw [ite_eq_right (fun h' => hin (by have := (hsub _).1 h'; omega)), ite_eq_right hin]
        exact hm.seg k hk j hj
    · rw [ite_eq_right e]
      rw [ite_eq_right]
      · exact hm.seg k' hk' j hj
      · intro h'
        have := (hsub _).1 h'
        have := hE.apart k k' hk hk' e (j + G[k'].1.toNat - G[k].1.toNat) (by omega) j hj
        omega
  · intro a ha
    have := ha _ (List.getElem_mem hk)
    simp only [Range.has] at this
    simp only [Mem.write]
    rw [ite_eq_right]
    · exact hm.rest a ha
    · intro h'; have := (hsub _).1 h'; omega

/-! ### Registers and states -/

/- `regs a0 .. a32`, and one rule `updK` per register for a write to it. Index 31 is SP, index 32 is not used.
The text is built here, because every rule lists all registers. -/
open Lean Elab Command in
run_cmd do
  let n := 33
  let cmd (s : String) : CommandElabM Unit := do
    match Parser.runParserCategory (← getEnv) `command s with
    | .ok stx => elabCommand stx
    | .error e => throwError e
  let as := (List.range n).map (s!"a{·}")
  let all := " ".intercalate as
  let alts := (List.range (n - 1)).map fun i => s!" | {i} => a{i}"
  cmd s!"def regs ({all} : Word) : Reg → Word := fun k => match k with{String.join alts} | _ => a32"
  let eqs := (List.range n).map (s!"k = {·}")
  cmd s!"theorem reg_cases : ∀ k : Reg, {" ∨ ".intercalate eqs} := by decide"
  let hs := " | ".intercalate (as.map fun _ => "h")
  let rs := (List.range n).map (s!"(r {·})")
  cmd s!"theorem regs_eta (r : Reg → Word) : r = regs {" ".intercalate rs} := by
    funext k; rcases reg_cases k with {hs} <;> subst h <;> rfl"
  for i in [0:n - 1] do
    cmd s!"theorem upd{i} ({all} v : Word) : upd (regs {all}) {i} v = regs {" ".intercalate (as.set i "v")} := by
      funext k; rcases reg_cases k with {hs} <;> subst h <;> rfl"

/-- The machine state with these registers, PC, flags and memory, and the rest as in `σ`. -/
def St (σ : State) (r : Reg → Word) (pc : Word) (f : Flags) (m : Mem) : State :=
  { σ with r := r, pc := pc, f := f, mem := m }

/-- `E` with this state of the exclusive monitor. -/
def Env.mon (E : Env) (x : Option (Word × Nat)) : Env := { E with σ := { E.σ with excl := x } }

/-- From this state the run reaches the return address with registers and memory that meet `Q`. The exclusive monitor may be left in any state. -/
def WP (E : Env) (G : List Seg) (r : Reg → Word) (pc : Word) (f : Flags) (C : List Mm)
    (Q : (Reg → Word) → List Mm → Prop) : Prop :=
  ∀ m, Rep E G C m → ∃ n r' f' m' C' x, run E.cfg E.stop n (St E.σ r pc f m) = .done (St (E.mon x).σ r' E.stop f' m') ∧
    Rep E G C' m' ∧ Q r' C'

theorem WP.done {E G r f C Q} (h : Q r C) : WP E G r E.stop f C Q :=
  fun m hm => ⟨0, r, f, m, C, E.σ.excl, run_stop _ _ _ rfl, hm, h⟩

/-- The instruction at an address of the image. Computed by the kernel. -/
def instr (img : Image) (a : Word) : Option Instr :=
  if a.toNat % 4 ≠ 0 then none else if !codeHas img a 4 then none else
  decode (img.rom (a + 3) ++ img.rom (a + 2) ++ img.rom (a + 1) ++ img.rom a)

theorem instr_at {E : Env} {img G} (hE : E.Ok img G) {a : Word} {x} (h : instr img a = some x) :
    instrAt E.cfg a = some x ∧ a ≠ E.stop := by
  unfold instr at h; unfold instrAt fetch
  split at h
  · cases h
  · rename_i h1
    cases h2 : codeHas img a 4 <;> simp only [h2, Bool.not_true, Bool.not_false, ↓reduceIte, reduceCtorEq, Bool.false_eq_true] at h
    refine ⟨?_, hE.stop a 4 (by omega) h2⟩
    rw [ite_eq_right h1, hE.code a 4 (by omega) h2, hE.rom]; exact h

/-- One instruction. All rules for single instructions are instances. -/
theorem WP.step {E : Env} {img G} (hE : E.Ok img G) {r pc f C Q i}
    (hi : instr img pc = some i)
    (h : ∀ m, Rep E G C m → ∃ r' pc' f' C' m', exec E.cfg i (St E.σ r pc f m) = .next (St E.σ r' pc' f' m') ∧
      Rep E G C' m' ∧ WP E G r' pc' f' C' Q) :
    WP E G r pc f C Q := by
  intro m hm
  obtain ⟨r', pc', f', C', m', hs, hm', hw⟩ := h m hm
  obtain ⟨n, r'', f'', m'', C'', x, hr, hR, hQ⟩ := hw m' hm'
  obtain ⟨h1, h2⟩ := instr_at hE hi
  exact ⟨n + 1, r'', f'', m'', C'', x, by rw [run_step h2 ((step_eq (s := St E.σ r pc f m) h1).trans hs)]; exact hr, hR, hQ⟩

theorem Env.Ok.mon {E : Env} {img G} (h : E.Ok img G) (x) : (E.mon x).Ok img G := ⟨h.rom, h.code, h.ram, h.bound, h.apart, h.stop⟩
theorem rep_mon {E : Env} {G C m} {x} (h : Rep E G C m) : Rep (E.mon x) G C m := ⟨h.len, h.seg, h.rest⟩
theorem mon_rep {E : Env} {G C m} {x} (h : Rep (E.mon x) G C m) : Rep E G C m := ⟨h.len, h.seg, h.rest⟩

/-- One instruction that changes the exclusive monitor. -/
theorem WP.stepMon {E : Env} {img G} (hE : E.Ok img G) {r pc f C Q i}
    (hi : instr img pc = some i)
    (h : ∀ m, Rep E G C m → ∃ x r' pc' f' C' m', exec E.cfg i (St E.σ r pc f m) = .next (St (E.mon x).σ r' pc' f' m') ∧
      Rep E G C' m' ∧ WP (E.mon x) G r' pc' f' C' Q) :
    WP E G r pc f C Q := by
  intro m hm
  obtain ⟨x, r', pc', f', C', m', hs, hm', hw⟩ := h m hm
  obtain ⟨n, r'', f'', m'', C'', y, hr, hR, hQ⟩ := hw m' (rep_mon hm')
  obtain ⟨h1, h2⟩ := instr_at hE hi
  exact ⟨n + 1, r'', f'', m'', C'', y, by rw [run_step h2 ((step_eq (s := St E.σ r pc f m) h1).trans hs)]; exact hr, mon_rep hR, hQ⟩

end Arm64.Prove
