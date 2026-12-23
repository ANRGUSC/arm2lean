import Arm2Lean.Exec

/-! An instruction-level loop proof for Clang's size-optimized sum.
    An immutable instruction list is indexed by a word offset. Data reads
    use total byte memory and wrap modulo 2^64. There is no fault model. -/
namespace Arm2Lean.Sum

def image : List Word := [0xaa0003e8, 0x2a1f03e0, 0x2a0103e9, 0xb40000a9,
  0xb840450a, 0xd1000529, 0x0b000140, 0xb5ffffa9, 0xd65f03c0]

abbrev Addr := BitVec 64
abbrev Mem := Addr → BitVec 8

def load (m : Mem) (p : Addr) : Word :=
  m (p+3) ++ m (p+2) ++ m (p+1) ++ m p

def sum (m : Mem) (p : Addr) : Nat → Word
  | 0 => 0
  | n+1 => load m p + sum m (p+4) n

/-- Projection to registers used by the loop. All unmentioned registers, SP,
    flags and memory come from the same initial state. -/
structure Regs where
  x0 : Addr
  x8 : Addr
  x9 : Addr
  x10 : Addr

def init (s : State) : Regs := ⟨s.x 0, s.x 8, s.x 9, s.x 10⟩

def finish (s : State) (r : Regs) : State :=
  { s with pc := s.x 30, x := fun i =>
      if i = 0 then r.x0 else if i = 8 then r.x8 else
      if i = 9 then r.x9 else if i = 10 then r.x10 else s.x i }

/-- Only these exact instruction forms are defined. RET is a terminal step. -/
def step (s : State) (pc : Nat) (r : Regs) (w : Word) : Option (Nat × Regs) :=
  match w with
  | 0xaa0003e8 => some (pc+1, {r with x8 := r.x0})
  | 0x2a1f03e0 => some (pc+1, {r with x0 := 0})
  | 0x2a0103e9 => some (pc+1, {r with x9 := (readW s 1).zeroExtend 64})
  | 0xb40000a9 => some ((if r.x9 = 0 then pc+5 else pc+1), r)
  | 0xb840450a => some (pc+1, {r with x8 := r.x8+4, x10 := (load s.mem r.x8).zeroExtend 64})
  | 0xd1000529 => some (pc+1, {r with x9 := r.x9-1})
  | 0x0b000140 => some (pc+1, {r with x0 := (r.x10.setWidth 32 + r.x0.setWidth 32).zeroExtend 64})
  | 0xb5ffffa9 => some ((if r.x9 ≠ 0 then pc-3 else pc+1), r)
  | _ => none

inductive Returns (s : State) : Nat → Regs → Nat → State → Prop where
  | ret {pc r} (h : image[pc]? = some 0xd65f03c0) : Returns s pc r 1 (finish s r)
  | next {pc r k t pc' r'} (h : image[pc]?.bind (step s pc r) = some (pc',r'))
      (later : Returns s pc' r' k t) : Returns s pc r (k+1) t

def frame (s t : State) : Prop :=
  t.mem = s.mem ∧ t.sp = s.sp ∧ t.flags = s.flags ∧ t.pc = s.x 30 ∧
  ∀ i : Fin 31, i ≠ 0 → i ≠ 8 → i ≠ 9 → i ≠ 10 → t.x i = s.x i

private theorem done_frame (s : State) (r : Regs) : frame s (finish s r) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i a b c d
  simp [finish,a,b,c,d]

private theorem loop (s : State) (n : Nat) (p tmp : Addr) (a : Word)
    (h : n+1 < 2^64) :
    ∃ t, Returns s 4 ⟨a.zeroExtend 64,p,BitVec.ofNat 64 (n+1),tmp⟩ (4*(n+1)+1) t ∧
      t.x 0 = (a + sum s.mem p (n+1)).zeroExtend 64 ∧ frame s t := by
  induction n generalizing p tmp a with
  | zero =>
    refine ⟨_, .next rfl (.next rfl (.next rfl (.next ?_ (.ret (pc := 8) (r := ⟨(load s.mem p+a).zeroExtend 64,p+4,0, (load s.mem p).zeroExtend 64⟩) rfl)))), ?_, done_frame _ _⟩
    · simp [image, step]
    · simp [finish, sum, BitVec.add_comm]
  | succ n ih =>
    let v := load s.mem p
    obtain ⟨t,run,out,fr⟩ := ih (p+4) (v.zeroExtend 64) (v+a) (by omega)
    have dec : BitVec.ofNat 64 (n+1+1) - 1#64 = BitVec.ofNat 64 (n+1) := by
      rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    have nz : BitVec.ofNat 64 (n+1) ≠ 0#64 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp at this
      omega
    rw [show 4*(n+1+1)+1 = 4*(n+1)+1+1+1+1+1 by omega]
    refine ⟨t,.next rfl (.next rfl (.next rfl (.next ?_ run))),?_,fr⟩
    · simp [image, step, dec, nz, v]
    · rw [out, sum.eq_2 s.mem p]
      simp only [v, BitVec.add_assoc, BitVec.add_comm]

theorem correct (s : State) :
    ∃ t, Returns s 0 (init s) (4*(readW s 1).toNat+5) t ∧
      t.x 0 = (sum s.mem (s.x 0) (readW s 1).toNat).zeroExtend 64 ∧ frame s t := by
  have bound := (readW s 1).isLt
  cases hn : (readW s 1).toNat with
  | zero =>
    have hz : readW s 1 = 0 := BitVec.eq_of_toNat_eq hn
    refine ⟨_,.next rfl (.next rfl (.next rfl (.next ?_ (.ret (pc := 8) (r := ⟨0,s.x 0,0,s.x 10⟩) rfl)))),rfl,done_frame _ _⟩
    simp [image,step,hz,init]
  | succ n =>
    obtain ⟨t,run,out,fr⟩ := loop s n (s.x 0) (s.x 10) 0 (by omega)
    have hx : (readW s 1).zeroExtend 64 = BitVec.ofNat 64 (n+1) := by
      apply BitVec.eq_of_toNat_eq
      simp [hn]
    have nz : BitVec.ofNat 64 (n+1) ≠ 0#64 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp at this
      omega
    refine ⟨t,.next rfl (.next rfl (.next rfl (.next ?_ run))),?_,fr⟩
    · simp [image,step,hx,nz,init]
    · simpa using out

#print axioms correct
end Arm2Lean.Sum
