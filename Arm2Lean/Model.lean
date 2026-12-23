import Std

namespace Arm2Lean

structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Integer state of a leaf routine. Instruction words are supplied separately. -/
structure State where
  x : Fin 31 → BitVec 64
  pc : BitVec 64
  sp : BitVec 64
  mem : BitVec 64 → BitVec 8
  flags : Flags
  deriving Inhabited

abbrev Reg := Fin 32
abbrev Word := BitVec 32

/-- In the supported register forms, encoding 31 denotes ZR, never SP. -/
def readX (s : State) (r : Reg) : BitVec 64 :=
  if h : r.val < 31 then s.x ⟨r.val, h⟩ else 0

def readW (s : State) (r : Reg) : Word := (readX s r).setWidth 32

def writeX (s : State) (r : Reg) (value : BitVec 64) : State :=
  if h : r.val < 31 then
    { s with x := fun i => if i = ⟨r.val, h⟩ then value else s.x i }
  else s

/-- Preserve every general register other than the return value, SP and memory.
    The return PC and NZCV effects are specified separately. -/
def Frame (s t : State) : Prop :=
  t.mem = s.mem ∧ t.sp = s.sp ∧ ∀ r : Fin 31, r ≠ 0 → t.x r = s.x r

inductive Instr where
  | arith (wide sub setFlags : Bool) (rd rn rm : Reg)
  | csel (wide : Bool) (rd rn rm : Reg) (cond : BitVec 4)
  | lsr (wide : Bool) (rd rn : Reg) (amount : BitVec 6)
  | bic (wide : Bool) (rd rn rm : Reg)
  | ret (rn : Reg)
  deriving Repr, DecidableEq

def regAt (w : Word) (lsb : Nat) : Reg := (w.extractLsb' lsb 5).toFin

/-- Exact encoding masks. ADD/SUB(S) must use LSL #0. CSEL excludes
    CSINC, CSINV and CSNEG. BIC requires LSL #0. UBFM must encode LSR. RET accepts its optional register operand. -/
def decode (w : Word) : Option Instr :=
  let wide := w.getLsbD 31
  let rd := regAt w 0
  let rn := regAt w 5
  let rm := regAt w 16
  if w &&& 0x1fe0fc00 == 0x0b000000 then
    some (.arith wide (w.getLsbD 30) (w.getLsbD 29) rd rn rm)
  else if w &&& 0x7fe00c00 == 0x1a800000 then
    some (.csel wide rd rn rm (w.extractLsb' 12 4))
  else if w &&& 0x7fe0fc00 == 0x0a200000 then
    some (.bic wide rd rn rm)
  else if w &&& 0xffe0fc00 == 0x53007c00 || w &&& 0xffc0fc00 == 0xd340fc00 then
    some (.lsr wide rd rn (w.extractLsb' 16 6))
  else if w &&& 0xfffffc1f == 0xd65f0000 then
    some (.ret rn)
  else none

end Arm2Lean
