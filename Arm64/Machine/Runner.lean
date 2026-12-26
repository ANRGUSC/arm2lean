import Arm64.Machine.Exec

/-!
Fast execution for tests, not for proofs. It calls the same `exec` and `step` as the proofs do,
keeps decoded ROM instructions in a table, and now and then replaces the chain of memory and
register updates by arrays.
-/
namespace Arm64.Machine

/-- The bytes an instruction may write: start and length. -/
def Instr.storeRange (i : Instr) (s : State) : Option (Word × Nat) :=
  match i with
  | .str sz _ a => some (a.ea s, sz.bytes)
  | .stp sz _ _ a => some (a.ea s, 2 * sz.bytes)
  | .stlr sz _ rn | .stxr sz _ _ rn => some (s.r rn, sz.bytes)
  | .stxp sz _ _ _ rn => some (s.r rn, 2 * sz.bytes)
  | _ => none

/-- An image of RAM in arrays, one per `ram` region. -/
structure Ram where
  parts : Array (Nat × ByteArray)

def Ram.get (m : Ram) (a : Word) : Byte :=
  let n := a.toNat
  match m.parts.find? fun p => p.1 ≤ n && n < p.1 + p.2.size with
  | some p => BitVec.ofNat 8 (p.2.get! (n - p.1)).toNat
  | none => 0

def Ram.set (m : Ram) (a : Nat) (v : Byte) : Ram := Id.run do
  let mut m := m
  for k in [0:m.parts.size] do
    let (b, d) := m.parts[k]!
    if b ≤ a && a < b + d.size then
      m := ⟨m.parts.set! k (0, .empty)⟩
      m := ⟨m.parts.set! k (b, d.set! (a - b) (UInt8.ofNat v.toNat))⟩
  return m

def Ram.ofMem (cfg : Config) (m : Mem) : Ram :=
  ⟨(cfg.regions.filterMap fun g => match g.kind with
    | .ram => some (g.base.toNat, Id.run do
        let mut d := ByteArray.emptyWithCapacity g.size
        for i in [0:g.size] do d := d.push (UInt8.ofNat (m (g.base + BitVec.ofNat 64 i)).toNat)
        return d)
    | _ => none).toArray⟩

structure Fast where
  cfg : Config
  /-- Decoded instruction per word of the first ROM region. -/
  base : Nat
  code : Array (Option Instr)
  ram : Ram
  dirty : Array (Nat × Nat) := #[]
  s : State
  steps : Nat := 0

def Fast.init (cfg : Config) (s : State) : Fast :=
  let (b, n) := match cfg.regions.find? (·.kind == .rom) with
    | some g => (g.base.toNat, g.size / 4)
    | none => (0, 0)
  let dec (k : Nat) : Option Instr := (fetch cfg (BitVec.ofNat 64 (b + 4 * k))).bind decode
  let ram := Ram.ofMem cfg s.mem
  { cfg, base := b, code := (Array.range n).map dec, ram, s := { s with mem := ram.get } }

/-- Replace update chains by arrays. -/
def Fast.flush (f : Fast) : Fast :=
  let regs := (Array.range 33).map fun i => f.s.r (Fin.ofNat 33 i)
  let r : Reg → Word := fun i => regs[i.val]!
  if f.dirty.isEmpty then { f with s := { f.s with r } } else
  let ram := f.dirty.foldl (init := f.ram) fun m (a, n) =>
    (List.range n).foldl (init := m) fun m i => m.set (a + i) (f.s.mem (BitVec.ofNat 64 (a + i)))
  { f with s := { f.s with r, mem := ram.get }, ram, dirty := #[] }

/-- One instruction, and the new machine if it went on. -/
@[inline] def Fast.step (f : Fast) : Except Result Fast :=
  let s := f.s
  let k := s.pc.toNat - f.base
  let (r, w) := match (if s.pc.toNat < f.base || k % 4 ≠ 0 then none else f.code[k / 4]?) with
    | some (some i) => (exec f.cfg i s, i.storeRange s)
    | _ => (Machine.step f.cfg s, none)
  match r with
  | .next t =>
    let f := { f with s := t, steps := f.steps + 1
                      dirty := match w with | some (a, n) => f.dirty.push (a.toNat, n) | none => f.dirty }
    .ok (if f.steps % 32 = 0 then f.flush else f)
  | r => .error r

/-- As `run`: the result of the instruction that did not go on, or `none` at `stop` or without fuel. -/
partial def Fast.run (f : Fast) (stop : Word) (fuel : Nat) : Fast × Option Result :=
  if fuel = 0 || f.s.pc == stop then (f.flush, none) else
  match f.step with
  | .ok f => f.run stop (fuel - 1)
  | .error r => (f.flush, some r)

end Arm64.Machine
