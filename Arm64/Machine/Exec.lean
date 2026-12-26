import Arm64.Machine.Decode
/-!
Execution: one instruction, fetch, and a run with fuel.
-/
namespace Arm64.Machine

/-! ### Arithmetic for both widths -/

def Cond.holds (c : Cond) (f : Flags) : Bool :=
  match c with
  | .eq => f.z | .ne => !f.z
  | .cs => f.c | .cc => !f.c
  | .mi => f.n | .pl => !f.n
  | .vs => f.v | .vc => !f.v
  | .hi => f.c && !f.z | .ls => !f.c || f.z
  | .ge => f.n == f.v | .lt => f.n != f.v
  | .gt => !f.z && f.n == f.v | .le => f.z || f.n != f.v
  | .al => true

variable {n : Nat}

/-- Flags of `a + b + cin` with result `r`. -/
def addFlags (a b : BitVec n) (cin : Bool) (r : BitVec n) : Flags :=
  { n := r.msb, z := r == 0, c := decide (2 ^ n ≤ a.toNat + b.toNat + cin.toNat)
    v := a.msb == b.msb && r.msb != a.msb }

/-- Flags of `a - b` with result `r`. Carry means no borrow. -/
def subFlags (a b r : BitVec n) : Flags :=
  { n := r.msb, z := r == 0, c := decide (b ≤ a), v := a.msb != b.msb && r.msb != a.msb }

/-- Flags of `a - b - !cin` with result `r`. -/
def sbcFlags (a b : BitVec n) (cin : Bool) (r : BitVec n) : Flags :=
  { n := r.msb, z := r == 0, c := decide (b.toNat + (!cin).toNat ≤ a.toNat)
    v := a.msb != b.msb && r.msb != a.msb }

/-- N and Z from the result, C and V clear. -/
def logicFlags (r : BitVec n) : Flags := { n := r.msb, z := r == 0, c := false, v := false }

def Sh.val (t : Sh) (x : BitVec n) (k : Nat) : BitVec n :=
  match t with
  | .lsl => x <<< k
  | .lsr => x >>> k
  | .asr => x.sshiftRight k
  | .ror => x.rotateRight k

def Ext.val (e : Ext) (x : Word) : Word :=
  match e with
  | .uxtb => (x.setWidth 8).setWidth 64
  | .uxth => (x.setWidth 16).setWidth 64
  | .uxtw => (x.setWidth 32).setWidth 64
  | .sxtb => (x.setWidth 8).signExtend 64
  | .sxth => (x.setWidth 16).signExtend 64
  | .sxtw => (x.setWidth 32).signExtend 64
  | .uxtx | .sxtx => x

def Alu.val (op : Alu) (a b : BitVec n) (cin : Bool) : BitVec n :=
  match op with
  | .and => a &&& b
  | .orr => a ||| b
  | .eor => a ^^^ b
  | .bic => a &&& ~~~b
  | .orn => a ||| ~~~b
  | .eon => a ^^^ ~~~b
  | .add => a + b
  | .sub => a - b
  | .adc => a + b + (BitVec.ofBool cin).setWidth n
  | .sbc => a - b - (BitVec.ofBool (!cin)).setWidth n

def Alu.flags (op : Alu) (a b : BitVec n) (cin : Bool) : Flags :=
  match op with
  | .add => addFlags a b false (a + b)
  | .sub => subFlags a b (a - b)
  | .adc => addFlags a b cin (Alu.val .adc a b cin)
  | .sbc => sbcFlags a b cin (Alu.val .sbc a b cin)
  | op => logicFlags (op.val a b cin)

/-- Ones in the low `k` bits. -/
def ones (n k : Nat) : BitVec n := BitVec.ofNat n (2 ^ k - 1)

/-- `d` is the old destination. `w` is at least 1, and the field lies inside the source and the result. -/
def Fill.val (k : Fill) (d x : BitVec n) (src dst w : Nat) : BitVec n :=
  match k with
  | .zero => ((x >>> src) &&& ones n w) <<< dst
  | .sign => ((x <<< (n - src - w)).sshiftRight (n - w)) <<< dst
  | .keep => (d &&& ~~~(ones n w <<< dst)) ||| (((x >>> src) &&& ones n w) <<< dst)

/-- Quotient rounded toward zero, 0 for a divisor 0. The most negative number divided by -1 gives itself. -/
def divVal (sg : Bool) (a b : BitVec n) : BitVec n := if sg then a.sdiv b else a.udiv b

def clsVal (x : BitVec n) : BitVec n := (x ^^^ x.sshiftRight 1).clz - 1

def byte (x : Word) (i : Nat) : Byte := x.extractLsb' (8 * i) 8

def rev16Val (x : Word) : Word :=
  byte x 6 ++ byte x 7 ++ byte x 4 ++ byte x 5 ++ byte x 2 ++ byte x 3 ++ byte x 0 ++ byte x 1
def rev32Val (x : Word) : Word :=
  byte x 4 ++ byte x 5 ++ byte x 6 ++ byte x 7 ++ byte x 0 ++ byte x 1 ++ byte x 2 ++ byte x 3
def revVal (x : Word) : Word :=
  byte x 0 ++ byte x 1 ++ byte x 2 ++ byte x 3 ++ byte x 4 ++ byte x 5 ++ byte x 6 ++ byte x 7

def Sel.val (k : Sel) (x : BitVec n) : BitVec n :=
  match k with
  | .id => x | .inc => x + 1 | .inv => ~~~x | .neg => -x

/-- Low half. -/
abbrev lo (x : Word) : Half := x.setWidth 32
/-- A 32-bit result clears the upper half of the register. -/
abbrev up (x : Half) : Word := x.setWidth 64

/-! ### State helpers -/

def Opnd.val (o : Opnd) (sf : Bool) (s : State) : Word :=
  match o with
  | .imm v => v
  | .sh rm t k => if sf then t.val (s.get rm) k else up (t.val (lo (s.get rm)) k)
  | .ext rm e k => e.val (s.get rm) <<< k

/-- Next instruction. -/
def State.adv (s : State) : Result := .next { s with pc := s.pc + 4 }

def State.put (s : State) (rd : Reg) (v : Word) : Result := (s.set rd v).adv

def Addr.base : Addr → Option Reg
  | .lit _ => none
  | .off rn _ | .pre rn _ | .post rn _ | .reg rn .. => some rn

def Addr.ea (a : Addr) (s : State) : Word :=
  match a with
  | .lit d => s.pc + d
  | .off rn d | .pre rn d => s.r rn + d
  | .post rn _ => s.r rn
  | .reg rn rm e k => s.r rn + e.val (s.get rm) <<< k

/-- Write-back of the base register of `s` into `t`. -/
def Addr.wb (a : Addr) (s t : State) : State :=
  match a with
  | .pre rn d | .post rn d => { t with r := upd t.r rn (s.r rn + d) }
  | _ => t

/-- SP as a base must be a multiple of 16. -/
def spBad (rn : Reg) (s : State) : Bool := rn == 31 && (s.r 31).toNat % 16 != 0

def Addr.bad (a : Addr) (s : State) : Bool :=
  match a.base with
  | some rn => spBad rn s
  | none => false

def Ld.val (k : Ld) (sz : Size) (v : Word) : Word :=
  match k, sz with
  | .z, _ => v
  | .s64, .b => (v.setWidth 8).signExtend 64
  | .s64, .h => (v.setWidth 16).signExtend 64
  | .s64, .w => (v.setWidth 32).signExtend 64
  | .s64, .x => v
  | .s32, .b => up ((v.setWidth 8).signExtend 32)
  | .s32, .h => up ((v.setWidth 16).signExtend 32)
  | .s32, _ => v

/-! ### One instruction -/

def exec (cfg : Config) (i : Instr) (s : State) : Result :=
  match i with
  | .adr page rd d => s.put rd ((if page then s.pc &&& ~~~0xfff#64 else s.pc) + d)
  | .alu op setf sf rd rn o =>
    let a := s.get rn; let b := o.val sf s
    if sf then
      let t := s.set rd (op.val a b s.f.c)
      State.adv (if setf then { t with f := op.flags a b s.f.c } else t)
    else
      let t := s.set rd (up (op.val (lo a) (lo b) s.f.c))
      State.adv (if setf then { t with f := op.flags (lo a) (lo b) s.f.c } else t)
  | .movi rd v => s.put rd v
  | .movk sf rd v k =>
    let d := if sf then s.get rd else up (lo (s.get rd))
    s.put rd ((d &&& ~~~(0xffff#64 <<< k)) ||| (v.setWidth 64 <<< k))
  | .bf k sf rd rn src dst w =>
    s.put rd (if sf then k.val (s.get rd) (s.get rn) src dst w else up (k.val (lo (s.get rd)) (lo (s.get rn)) src dst w))
  | .extr sf rd rn rm k =>
    s.put rd (if sf then (s.get rm >>> k) ||| (s.get rn <<< (64 - k))
      else up ((lo (s.get rm) >>> k) ||| (lo (s.get rn) <<< (32 - k))))
  | .shv t sf rd rn rm =>
    s.put rd (if sf then t.val (s.get rn) ((s.get rm).toNat % 64) else up (t.val (lo (s.get rn)) ((s.get rm).toNat % 32)))
  | .div sg sf rd rn rm =>
    s.put rd (if sf then divVal sg (s.get rn) (s.get rm) else up (divVal sg (lo (s.get rn)) (lo (s.get rm))))
  | .un op sf rd rn =>
    let x := s.get rn; let z := if sf then x else up (lo x)
    s.put rd (match op with
      | .rbit => if sf then x.reverse else up (lo x).reverse
      | .clz => if sf then x.clz else up (lo x).clz
      | .cls => if sf then clsVal x else up (clsVal (lo x))
      | .rev16 => rev16Val z
      | .rev32 => rev32Val z
      | .rev => revVal z)
  | .ccmp sub sf rn o f c =>
    let a := s.get rn; let b := o.val sf s
    let op := if sub then Alu.sub else .add
    State.adv { s with f := if c.holds s.f then (if sf then op.flags a b false else op.flags (lo a) (lo b) false) else f }
  | .csel k sf rd rn rm c =>
    s.put rd (if sf then (if c.holds s.f then s.get rn else k.val (s.get rm))
      else up (if c.holds s.f then lo (s.get rn) else k.val (lo (s.get rm))))
  | .madd sub sf rd rn rm ra =>
    let a := s.get ra; let x := s.get rn; let y := s.get rm
    s.put rd (if sf then (if sub then a - x * y else a + x * y)
      else up (if sub then lo a - lo x * lo y else lo a + lo x * lo y))
  | .maddl sg sub rd rn rm ra =>
    let e (x : Word) : Word := if sg then (lo x).signExtend 64 else up (lo x)
    let p := e (s.get rn) * e (s.get rm)
    s.put rd (if sub then s.get ra - p else s.get ra + p)
  | .mulh sg rd rn rm =>
    let e (x : Word) : BitVec 128 := if sg then x.signExtend 128 else x.setWidth 128
    s.put rd ((e (s.get rn) * e (s.get rm)).extractLsb' 64 64)
  | .b d => .next { s with pc := s.pc + d }
  | .bl d => .next { s with r := upd s.r 30 (s.pc + 4), pc := s.pc + d }
  | .br rn | .ret rn => .next { s with pc := s.get rn }
  | .blr rn => .next { s with r := upd s.r 30 (s.pc + 4), pc := s.get rn }
  | .bcond c d => if c.holds s.f then .next { s with pc := s.pc + d } else s.adv
  | .cbz nz sf rt d =>
    if (if sf then s.get rt == 0 else lo (s.get rt) == 0) != nz then .next { s with pc := s.pc + d } else s.adv
  | .tbz nz rt k d => if (s.get rt).getLsbD k == nz then .next { s with pc := s.pc + d } else s.adv
  | .ldr sz k rt a =>
    if a.bad s then .fault .spAlign else
    match s.load cfg sz (a.ea s) with
    | .error e => .fault e
    | .ok v => ((a.wb s s).set rt (k.val sz v)).adv
  | .str sz rt a =>
    if a.bad s then .fault .spAlign else
    match s.store cfg sz (a.ea s) (s.get rt) with
    | .error e => .fault e
    | .ok t => (a.wb s t).adv
  | .ldp sz k rt rt2 a =>
    if a.bad s then .fault .spAlign else
    match s.load cfg sz (a.ea s) with
    | .error e => .fault e
    | .ok v =>
      match s.load cfg sz (a.ea s + BitVec.ofNat 64 sz.bytes) with
      | .error e => .fault e
      | .ok u => (((a.wb s s).set rt (k.val sz v)).set rt2 (k.val sz u)).adv
  | .stp sz rt rt2 a =>
    if a.bad s then .fault .spAlign else
    match s.store cfg sz (a.ea s) (s.get rt) with
    | .error e => .fault e
    | .ok t =>
      match t.store cfg sz (a.ea s + BitVec.ofNat 64 sz.bytes) (s.get rt2) with
      | .error e => .fault e
      | .ok t => (a.wb s t).adv
  | .ldar ex sz rt rn =>
    let a := s.r rn
    if spBad rn s then .fault .spAlign else
    if a.toNat % sz.bytes ≠ 0 then .fault (.unaligned a) else
    match s.load cfg sz a with
    | .error e => .fault e
    | .ok v => (if ex then { s.set rt v with excl := some (a, sz.bytes) } else s.set rt v).adv
  | .stlr sz rt rn =>
    let a := s.r rn
    if spBad rn s then .fault .spAlign else
    if a.toNat % sz.bytes ≠ 0 then .fault (.unaligned a) else
    match s.store cfg sz a (s.get rt) with
    | .error e => .fault e
    | .ok t => t.adv
  | .stxr sz rs rt rn =>
    let a := s.r rn
    if spBad rn s then .fault .spAlign else
    if a.toNat % sz.bytes ≠ 0 then .fault (.unaligned a) else
    match s.excl with
    | none => s.put rs 1
    | some e =>
      if e ≠ (a, sz.bytes) then .fault .unpredictable else
      match s.store cfg sz a (s.get rt) with
      | .error e => .fault e
      | .ok t => { t.set rs 0 with excl := none }.adv
  | .ldxp sz rt rt2 rn =>
    let a := s.r rn
    if spBad rn s then .fault .spAlign else
    if a.toNat % (2 * sz.bytes) ≠ 0 then .fault (.unaligned a) else
    match s.load cfg sz a with
    | .error e => .fault e
    | .ok v =>
      match s.load cfg sz (a + BitVec.ofNat 64 sz.bytes) with
      | .error e => .fault e
      | .ok u => { (s.set rt v).set rt2 u with excl := some (a, 2 * sz.bytes) }.adv
  | .stxp sz rs rt rt2 rn =>
    let a := s.r rn
    if spBad rn s then .fault .spAlign else
    if a.toNat % (2 * sz.bytes) ≠ 0 then .fault (.unaligned a) else
    match s.excl with
    | none => s.put rs 1
    | some e =>
      if e ≠ (a, 2 * sz.bytes) then .fault .unpredictable else
      match s.store cfg sz a (s.get rt) with
      | .error e => .fault e
      | .ok t =>
        match t.store cfg sz (a + BitVec.ofNat 64 sz.bytes) (s.get rt2) with
        | .error e => .fault e
        | .ok t => { t.set rs 0 with excl := none }.adv
  | .clrex => { s with excl := none }.adv
  | .nop => s.adv
  | .svc k => .svc k { s with pc := s.pc + 4 }
  | .brk k => .fault (.brk k)

/-- Fetch, decode, execute one instruction. -/
def step (cfg : Config) (s : State) : Result :=
  match fetch cfg s.pc with
  | none => .fault (.fetch s.pc)
  | some w =>
    match decode w with
    | none => .unsupported w
    | some i => exec cfg i s

/-! ### Runs -/

inductive Outcome where
  /-- PC reached the stop address. -/
  | done (s : State)
  /-- A step from `s` did not lead to a next state. -/
  | halted (r : Result) (s : State)
  | timeout (s : State)

/-- Run until PC is `stop`, at most `fuel` instructions. -/
def run (cfg : Config) (stop : Word) : Nat → State → Outcome
  | 0, s => if s.pc = stop then .done s else .timeout s
  | n + 1, s =>
    if s.pc = stop then .done s else
    match step cfg s with
    | .next t => run cfg stop n t
    | r => .halted r s

end Arm64.Machine
