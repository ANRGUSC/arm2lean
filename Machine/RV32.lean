import Std

/-! Executable RV32IM subset for the linked scalar functions. The observed
result is a0 at the ABI return instruction. Fetch, decode, uninitialized
registers, invalid loads and fuel exhaustion all fail closed. -/
namespace RV32

abbrev Word := BitVec 32
abbrev Regs := Nat → Option Word

inductive Instr where
  | ret
  | jump (offset : Word)
  | branch (rs1 rs2 : Nat) (test : Word → Word → Bool) (invert : Bool) (offset : Word)
  | alu (rd rs1 rs2 : Nat) (f : Word → Word → Word)
  | lw (rd rs1 : Nat) (imm : Word)
  | invalid

def sext (width bits : Nat) : Word :=
  BitVec.ofNat 32 (if bits < 2^(width-1) then bits else 2^32 - 2^width + bits)

def decode (word : Word) : Instr :=
  let w := word.toNat
  let op := w % 128
  let rd := w / 128 % 32
  let f3 := w / 4096 % 8
  let rs1 := w / 32768 % 32
  let rs2 := w / 1048576 % 32
  let f7 := w / 33554432
  let imm := sext 12 (w / 1048576)
  if w == 0x8067 then .ret
  else if op == 0x6f && rd == 0 then
    .jump (sext 21 (w / 2^31 * 2^20 + w / 2^12 % 256 * 2^12 +
      w / 2^20 % 2 * 2^11 + w / 2^21 % 1024 * 2))
  else if op == 0x63 then
    let off := sext 13 (w / 2^31 * 2^12 + rd % 2 * 2^11 + f7 % 64 * 32 + rd / 2 * 2)
    let branch := fun test => Instr.branch rs1 rs2 test (f3 % 2 == 1) off
    match f3 / 2 with
    | 0 => branch (· == ·)
    | 2 => branch BitVec.slt
    | 3 => branch BitVec.ult
    | _ => .invalid
  else if op == 0x37 then .alu rd 0 0 fun _ _ => BitVec.ofNat 32 (w / 4096 * 4096)
  else if op == 3 && f3 == 2 then .lw rd rs1 imm
  else if op == 0x13 || op == 0x33 then
    let i := op == 0x13
    let reg := Instr.alu rd rs1 rs2
    let unary := fun f => Instr.alu rd rs1 0 fun a _ => f a
    let bin := fun f => if i then unary (fun a => f a imm) else reg f
    if !i && f7 == 1 then
      match f3 with
      | 0 => reg (· * ·)
      | 3 => reg fun a b => BitVec.extractLsb' 32 32 (a.zeroExtend 64 * b.zeroExtend 64)
      | 5 => reg fun a b => if b == 0 then 0xffffffff else a / b
      | _ => .invalid
    else if !i && f7 == 32 && f3 == 0 then reg (· - ·)
    else if f7 == 32 && f3 == 5 && i then unary (BitVec.sshiftRight · rs2)
    else if f7 != 0 && (!i || f3 == 1 || f3 == 5) then .invalid
    else
      match f3 with
      | 0 => bin (· + ·)
      | 1 => if i then unary (· <<< rs2) else reg fun a b => a <<< (b &&& 31)
      | 2 => bin fun a b => if a.slt b then 1 else 0
      | 3 => bin fun a b => if a.ult b then 1 else 0
      | 4 => bin (· ^^^ ·)
      | 5 => if i then unary (· >>> rs2) else reg fun a b => a >>> (b &&& 31)
      | 6 => bin (· ||| ·)
      | 7 => bin (· &&& ·)
      | _ => .invalid
  else .invalid

def enter (x y z : Word) : Regs
  | 0 => some 0
  | 10 => some x
  | 11 => some y
  | 12 => some z
  | _ => none

def write (r : Regs) (rd : Nat) (value : Word) : Regs :=
  fun n => if n == rd && rd != 0 then some value else r n

def load (addr base : Word) : List Word → Word × Bool
  | [] => (0, false)
  | w :: ws =>
    let rest := load addr (base + 4) ws
    (if addr == base then w else rest.1, addr == base || rest.2)

def fetch (base : Word) (words : List Word) (pc : Word) : Instr :=
  if pc.toNat % 4 != 0 || pc.toNat < base.toNat then .invalid
  else match words[(pc.toNat - base.toNat) / 4]? with
    | some word => decode word
    | none => .invalid

inductive Tree where
  | done (value : Option Word)
  | fork (test : Bool) (yes no : Tree)

def Tree.result : Tree → Option Word
  | .done value => value
  | .fork c a b => if c then a.result else b.result

def run (base : Word) (words : List Word) (poolBase : Word) (pool : List Word) :
    Nat → Word → Regs → Tree
  | 0, _, _ => .done none
  | n+1, pc, r =>
    let go := run base words poolBase pool n
    match fetch base words pc with
    | .invalid => .done none
    | .ret => .done (r 10)
    | .jump off => go (pc + off) r
    | .alu d a b f =>
      match r a, r b with
      | some x, some y => go (pc + 4) (write r d (f x y))
      | _, _ => .done none
    | .lw d a imm =>
      match r a with
      | some x =>
        let (v, ok) := load (x + imm) poolBase pool
        .fork ok (go (pc + 4) (write r d v)) (.done none)
      | none => .done none
    | .branch a b test inv off =>
      match r a, r b with
      | some x, some y =>
        let (yes, no) := if inv then (pc + 4, pc + off) else (pc + off, pc + 4)
        .fork (test x y) (go yes r) (go no r)
      | _, _ => .done none

def execute (base : Word) (words : List Word) (poolBase : Word) (pool : List Word)
    (x y z : Word) : Option Word :=
  (run base words poolBase pool words.length base (enter x y z)).result

def Returns (a : Tree) (x : Word) : Prop := a.result = some x

theorem finish {a : Tree} {x : Word} (h : Returns a x) : a.result = some x := h

theorem choose {c : Bool} {a b : Tree} {x y : Word}
    (ha : Returns a x) (hb : Returns b y) :
    Returns (.fork c a b) (if c then x else y) := by
  unfold Returns at *
  cases c <;> simp [Tree.result, ha, hb]

theorem valid {c : Bool} {a b : Tree} {x : Word}
    (hc : c = true) (ha : Returns a x) :
    Returns (.fork c a b) x := by
  unfold Returns at *
  simp [Tree.result, ha, hc]

end RV32
