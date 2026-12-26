import Arm64.Machine.State
/-!
Decoder: a 32-bit word to an instruction, or `none`.

Accepted: the 281 forms of the frozen profile `tests/machine/a64-base-integer.json`. Rejected: everything else,
also words of those forms that are UNDEFINED, reserved or CONSTRAINED UNPREDICTABLE.
Hints, barriers and prefetches decode to `nop`, because they have no effect in a model of one core without time.
-/
namespace Arm64.Machine

inductive Cond | eq | ne | cs | cc | mi | pl | vs | vc | hi | ls | ge | lt | gt | le | al
  deriving Repr, DecidableEq, Inhabited

/-- Shifts of an operand. -/
inductive Sh | lsl | lsr | asr | ror
  deriving Repr, DecidableEq, Inhabited

/-- Extension of a register operand from its low bits to 64 bits. -/
inductive Ext | uxtb | uxth | uxtw | uxtx | sxtb | sxth | sxtw | sxtx
  deriving Repr, DecidableEq, Inhabited

inductive Opnd where
  | imm (v : Word)
  | sh (rm : Reg) (t : Sh) (n : Nat)
  /-- Extended, then shifted left. -/
  | ext (rm : Reg) (e : Ext) (n : Nat)
  deriving Repr, DecidableEq, Inhabited

inductive Alu | and | orr | eor | bic | orn | eon | add | sub | adc | sbc
  deriving Repr, DecidableEq, Inhabited

/-- What a bit field move does with the bits around the field. -/
inductive Fill | zero | sign | keep
  deriving Repr, DecidableEq, Inhabited

inductive Un | rbit | rev16 | rev32 | rev | clz | cls
  deriving Repr, DecidableEq, Inhabited

/-- What CSEL, CSINC, CSINV and CSNEG do with the second register. -/
inductive Sel | id | inc | inv | neg
  deriving Repr, DecidableEq, Inhabited

/-- Address of a load or store. -/
inductive Addr where
  /-- PC-relative. -/
  | lit (d : Word)
  | off (rn : Reg) (d : Word)
  | pre (rn : Reg) (d : Word)
  | post (rn : Reg) (d : Word)
  | reg (rn rm : Reg) (e : Ext) (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- How a loaded value fills the register: zero-extended, sign-extended to 32 bits or to 64 bits. -/
inductive Ld | z | s32 | s64
  deriving Repr, DecidableEq, Inhabited

/-- `sf` is true for the 64-bit version. Offsets `d` of branches count from the instruction itself. -/
inductive Instr where
  | adr (page : Bool) (rd : Reg) (d : Word)
  | alu (op : Alu) (setf sf : Bool) (rd rn : Reg) (o : Opnd)
  /-- MOVZ and MOVN: the value is known. -/
  | movi (rd : Reg) (v : Word)
  | movk (sf : Bool) (rd : Reg) (v : BitVec 16) (sh : Nat)
  /-- Copy `width` bits from bit `src` of `rn` to bit `dst` of `rd`. SBFM, BFM and UBFM. -/
  | bf (k : Fill) (sf : Bool) (rd rn : Reg) (src dst width : Nat)
  | extr (sf : Bool) (rd rn rm : Reg) (lsb : Nat)
  | shv (t : Sh) (sf : Bool) (rd rn rm : Reg)
  | div (sg sf : Bool) (rd rn rm : Reg)
  | un (op : Un) (sf : Bool) (rd rn : Reg)
  /-- CCMP if `sub`, else CCMN. -/
  | ccmp (sub sf : Bool) (rn : Reg) (o : Opnd) (f : Flags) (c : Cond)
  | csel (k : Sel) (sf : Bool) (rd rn rm : Reg) (c : Cond)
  /-- MADD, or MSUB if `sub`. -/
  | madd (sub sf : Bool) (rd rn rm ra : Reg)
  /-- 32 x 32 to 64 bits. -/
  | maddl (sg sub : Bool) (rd rn rm ra : Reg)
  | mulh (sg : Bool) (rd rn rm : Reg)
  | b (d : Word)
  | bl (d : Word)
  | br (rn : Reg)
  | blr (rn : Reg)
  | ret (rn : Reg)
  | bcond (c : Cond) (d : Word)
  /-- CBZ, or CBNZ if `nz`. -/
  | cbz (nz sf : Bool) (rt : Reg) (d : Word)
  | tbz (nz : Bool) (rt : Reg) (bit : Nat) (d : Word)
  | ldr (sz : Size) (k : Ld) (rt : Reg) (a : Addr)
  | str (sz : Size) (rt : Reg) (a : Addr)
  | ldp (sz : Size) (k : Ld) (rt rt2 : Reg) (a : Addr)
  | stp (sz : Size) (rt rt2 : Reg) (a : Addr)
  /-- LDAR, and LDXR and LDAXR if `ex`. -/
  | ldar (ex : Bool) (sz : Size) (rt rn : Reg)
  | stlr (sz : Size) (rt rn : Reg)
  | stxr (sz : Size) (rs rt rn : Reg)
  | ldxp (sz : Size) (rt rt2 rn : Reg)
  | stxp (sz : Size) (rs rt rt2 rn : Reg)
  | clrex
  | nop
  | svc (imm : Nat)
  | brk (imm : Nat)
  deriving Repr, DecidableEq, Inhabited

/-! ### Fields -/

/-- `len` bits from bit `lo` on. -/
def fld (w lo len : Nat) : Nat := (w >>> lo) % 2 ^ len

/-- Register number 31 is the zero register. -/
def rz (n : Nat) : Reg := if n = 31 then 32 else Fin.ofNat 33 n
/-- Register number 31 is SP. -/
def rsp (n : Nat) : Reg := Fin.ofNat 33 n

/-- Sign extension of `len` bits, times `2 ^ sh`. -/
def sx (v len sh : Nat) : Word :=
  if v < 2 ^ (len - 1) then BitVec.ofNat 64 (v * 2 ^ sh) else BitVec.ofNat 64 (2 ^ 64 - (2 ^ len - v) * 2 ^ sh)

def condOf (n : Nat) : Cond :=
  match n with
  | 0 => .eq | 1 => .ne | 2 => .cs | 3 => .cc | 4 => .mi | 5 => .pl | 6 => .vs | 7 => .vc
  | 8 => .hi | 9 => .ls | 10 => .ge | 11 => .lt | 12 => .gt | 13 => .le | _ => .al

def shOf (n : Nat) : Sh := match n with | 0 => .lsl | 1 => .lsr | 2 => .asr | _ => .ror

def extOf (n : Nat) : Ext :=
  match n with
  | 0 => .uxtb | 1 => .uxth | 2 => .uxtw | 3 => .uxtx | 4 => .sxtb | 5 => .sxth | 6 => .sxtw | _ => .sxtx

def sizeOf (n : Nat) : Size := match n with | 0 => .b | 1 => .h | 2 => .w | _ => .x

def flagsOf (n : Nat) : Flags := ⟨n.testBit 3, n.testBit 2, n.testBit 1, n.testBit 0⟩

/-- `k` copies of the `e`-bit pattern `v`. -/
def repl (v e : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => v + repl v e k * 2 ^ e

/-- Immediate of the logical instructions for 64 bits (a 32-bit instruction uses the low half).
`N:NOT(imms)` gives the element size `2^len`, then `S + 1` ones are rotated right by `R` in each element. -/
def bitMask (n immr imms : Nat) : Option Nat :=
  let k := n * 64 + (63 - imms)
  if k < 2 then none else
  let len := Nat.log2 k
  let e := 2 ^ len
  let s := imms % e
  let r := immr % e
  if s = e - 1 then none else
  let ones := 2 ^ (s + 1) - 1
  let el := (ones >>> r) ||| ((ones <<< (e - r)) % 2 ^ e)
  some (repl el e (64 / e))

/-! ### Groups -/

def dpImm (w : Nat) : Option Instr :=
  let sf := w.testBit 31
  let ds := if sf then 64 else 32
  let rd := fld w 0 5; let rn := fld w 5 5
  match fld w 23 3 with
  | 0 | 1 =>
    let imm := fld w 5 19 * 4 + fld w 29 2
    some (.adr sf (rz rd) (sx imm 21 (if sf then 12 else 0)))
  | 2 =>
    let v := fld w 10 12 * (if w.testBit 22 then 4096 else 1)
    let s := w.testBit 29
    some (.alu (if w.testBit 30 then .sub else .add) s sf (if s then rz rd else rsp rd) (rsp rn) (.imm (.ofNat 64 v)))
  | 4 =>
    if !sf && w.testBit 22 then none else
    (bitMask (fld w 22 1) (fld w 16 6) (fld w 10 6)).map fun m =>
      let v : Word := .ofNat 64 (if sf then m else m % 2 ^ 32)
      match fld w 29 2 with
      | 0 => .alu .and false sf (rsp rd) (rz rn) (.imm v)
      | 1 => .alu .orr false sf (rsp rd) (rz rn) (.imm v)
      | 2 => .alu .eor false sf (rsp rd) (rz rn) (.imm v)
      | _ => .alu .and true sf (rz rd) (rz rn) (.imm v)
  | 5 =>
    let hw := fld w 21 2; let imm := fld w 5 16
    if !sf && 2 ≤ hw then none else
    let v := imm * 2 ^ (16 * hw)
    match fld w 29 2 with
    | 0 => some (.movi (rz rd) (.ofNat 64 (2 ^ ds - 1 - v)))
    | 2 => some (.movi (rz rd) (.ofNat 64 v))
    | 3 => some (.movk sf (rz rd) (.ofNat 16 imm) (16 * hw))
    | _ => none
  | 6 =>
    let r := fld w 16 6; let s := fld w 10 6
    if w.testBit 22 != sf || ds ≤ r || ds ≤ s then none else
    let go (k : Fill) : Option Instr := some <|
      if r ≤ s then .bf k sf (rz rd) (rz rn) r 0 (s - r + 1) else .bf k sf (rz rd) (rz rn) 0 (ds - r) (s + 1)
    match fld w 29 2 with
    | 0 => go .sign
    | 1 => go .keep
    | 2 => go .zero
    | _ => none
  | 7 =>
    let s := fld w 10 6
    if fld w 29 2 != 0 || w.testBit 22 != sf || w.testBit 21 || ds ≤ s then none else
    some (.extr sf (rz rd) (rz rn) (rz (fld w 16 5)) s)
  | _ => none

def branch (w : Nat) : Option Instr :=
  if fld w 26 5 = 5 then
    let d := sx (fld w 0 26) 26 2
    some (if w.testBit 31 then .bl d else .b d)
  else if fld w 25 6 = 0x1a then
    some (.cbz (w.testBit 24) (w.testBit 31) (rz (fld w 0 5)) (sx (fld w 5 19) 19 2))
  else if fld w 25 6 = 0x1b then
    some (.tbz (w.testBit 24) (rz (fld w 0 5)) (fld w 31 1 * 32 + fld w 19 5) (sx (fld w 5 14) 14 2))
  else if fld w 24 8 = 0x54 then
    if w.testBit 4 then none else some (.bcond (condOf (fld w 0 4)) (sx (fld w 5 19) 19 2))
  else if fld w 24 8 = 0xd4 then
    if fld w 21 3 = 0 ∧ fld w 0 5 = 1 then some (.svc (fld w 5 16))
    else if fld w 21 3 = 1 ∧ fld w 0 5 = 0 then some (.brk (fld w 5 16))
    else none
  else if fld w 12 20 = 0xd5032 ∧ fld w 0 5 = 31 then
    -- NOP, YIELD, WFE, WFI, SEV, SEVL. The other hints are reserved or belong to later extensions.
    if fld w 5 7 ≤ 5 then some .nop else none
  else if fld w 12 20 = 0xd5033 then
    match fld w 0 8 with
    | 0x5f => some .clrex
    | 0x9f | 0xbf | 0xdf => some .nop
    | _ => none
  else if fld w 0 5 = 0 then
    let rn := rz (fld w 5 5)
    match fld w 10 22 with
    | 0x3587c0 => some (.br rn)
    | 0x358fc0 => some (.blr rn)
    | 0x3597c0 => some (.ret rn)
    | _ => none
  else none

/-- Exclusives, load-acquire and store-release. Fields that should be ones must be ones. -/
def exclusive (w : Nat) : Option Instr :=
  let size := fld w 30 2
  let sz := sizeOf size
  let rs := fld w 16 5; let rt2 := fld w 10 5; let rn := fld w 5 5; let rt := fld w 0 5
  match fld w 21 3 with
  | 0 => -- STXR, STLXR
    if rt2 ≠ 31 ∨ rs = rt ∨ (rs = rn ∧ rn ≠ 31) then none else some (.stxr sz (rz rs) (rz rt) (rsp rn))
  | 2 => -- LDXR, LDAXR
    if rt2 ≠ 31 ∨ rs ≠ 31 then none else some (.ldar true sz (rz rt) (rsp rn))
  | 1 => -- STXP, STLXP
    if size < 2 ∨ rs = rt ∨ rs = rt2 ∨ (rs = rn ∧ rn ≠ 31) then none
    else some (.stxp sz (rz rs) (rz rt) (rz rt2) (rsp rn))
  | 3 => -- LDXP, LDAXP
    if size < 2 ∨ rs ≠ 31 ∨ rt = rt2 then none else some (.ldxp sz (rz rt) (rz rt2) (rsp rn))
  | 4 => -- STLR
    if !w.testBit 15 ∨ rt2 ≠ 31 ∨ rs ≠ 31 then none else some (.stlr sz (rz rt) (rsp rn))
  | 6 => -- LDAR
    if !w.testBit 15 ∨ rt2 ≠ 31 ∨ rs ≠ 31 then none else some (.ldar false sz (rz rt) (rsp rn))
  | _ => none

def pair (w : Nat) : Option Instr :=
  let rt := fld w 0 5; let rn := fld w 5 5; let rt2 := fld w 10 5
  let load := w.testBit 22
  let go (sz : Size) (k : Ld) (sh : Nat) : Option Instr :=
    let d := sx (fld w 15 7) 7 sh
    let mk (a : Addr) : Option Instr :=
      if load then (if rt = rt2 then none else some (.ldp sz k (rz rt) (rz rt2) a)) else some (.stp sz (rz rt) (rz rt2) a)
    let wb (a : Addr) : Option Instr := if rn ≠ 31 ∧ (rn = rt ∨ rn = rt2) then none else mk a
    match fld w 23 2 with
    | 0 => if k == .z then mk (.off (rsp rn) d) else none
    | 1 => wb (.post (rsp rn) d)
    | 2 => mk (.off (rsp rn) d)
    | _ => wb (.pre (rsp rn) d)
  match fld w 30 2 with
  | 0 => go .w .z 2
  | 1 => if load then go .w .s64 2 else none
  | 2 => go .x .z 3
  | _ => none

/-- One register. `a` is the address, `wb` if it writes back, `pf` if a prefetch exists in this mode. -/
def single (w : Nat) (a : Addr) (wb pf : Bool) : Option Instr :=
  let size := fld w 30 2
  let rt := fld w 0 5; let rn := fld w 5 5
  if wb && rn = rt && rn != 31 then none else
  match fld w 22 2 with
  | 0 => some (.str (sizeOf size) (rz rt) a)
  | 1 => some (.ldr (sizeOf size) .z (rz rt) a)
  | 2 => if size = 3 then (if pf then some .nop else none) else some (.ldr (sizeOf size) .s64 (rz rt) a)
  | _ => if size < 2 then some (.ldr (sizeOf size) .s32 (rz rt) a) else none

def loadStore (w : Nat) : Option Instr :=
  let rn := rsp (fld w 5 5)
  if w.testBit 26 then none else
  match fld w 27 3 with
  | 1 => if w.testBit 24 then none else exclusive w
  | 3 =>
    if w.testBit 24 then none else
    let d := sx (fld w 5 19) 19 2
    let rt := rz (fld w 0 5)
    match fld w 30 2 with
    | 0 => some (.ldr .w .z rt (.lit d))
    | 1 => some (.ldr .x .z rt (.lit d))
    | 2 => some (.ldr .w .s64 rt (.lit d))
    | _ => some .nop
  | 5 => pair w
  | 7 =>
    let size := fld w 30 2
    if w.testBit 24 then single w (.off rn (.ofNat 64 (fld w 10 12 * 2 ^ size))) false true
    else if w.testBit 21 then
      let o := fld w 13 3
      if fld w 10 2 ≠ 2 ∨ o % 4 < 2 then none else
      single w (.reg rn (rz (fld w 16 5)) (extOf o) (if w.testBit 12 then size else 0)) false true
    else
      let d := sx (fld w 12 9) 9 0
      match fld w 10 2 with
      | 0 => single w (.off rn d) false true
      | 1 => single w (.post rn d) true false
      | 2 => single w (.off rn d) false false
      | _ => single w (.pre rn d) true false
  | _ => none

def dpReg (w : Nat) : Option Instr :=
  let sf := w.testBit 31
  let ds := if sf then 64 else 32
  let rd := rz (fld w 0 5); let rn := rz (fld w 5 5); let rm := rz (fld w 16 5)
  let n := fld w 10 6
  match fld w 24 5 with
  | 0x0a =>
    if ds ≤ n then none else
    let o := Opnd.sh rm (shOf (fld w 22 2)) n
    let inv := w.testBit 21
    match fld w 29 2 with
    | 0 => some (.alu (if inv then .bic else .and) false sf rd rn o)
    | 1 => some (.alu (if inv then .orn else .orr) false sf rd rn o)
    | 2 => some (.alu (if inv then .eon else .eor) false sf rd rn o)
    | _ => some (.alu (if inv then .bic else .and) true sf rd rn o)
  | 0x0b =>
    let op := if w.testBit 30 then Alu.sub else .add
    let s := w.testBit 29
    if w.testBit 21 then
      if fld w 22 2 ≠ 0 ∨ 4 < fld w 10 3 then none else
      some (.alu op s sf (if s then rd else rsp (fld w 0 5)) (rsp (fld w 5 5)) (.ext rm (extOf (fld w 13 3)) (fld w 10 3)))
    else if fld w 22 2 = 3 ∨ ds ≤ n then none
    else some (.alu op s sf rd rn (.sh rm (shOf (fld w 22 2)) n))
  | 0x1a =>
    let s := w.testBit 29; let op := w.testBit 30
    match fld w 21 3 with
    | 0 => if n ≠ 0 then none else some (.alu (if op then .sbc else .adc) s sf rd rn (.sh rm .lsl 0))
    | 2 =>
      if !s ∨ w.testBit 10 ∨ w.testBit 4 then none else
      let o := if w.testBit 11 then Opnd.imm (.ofNat 64 (fld w 16 5)) else .sh rm .lsl 0
      some (.ccmp op sf rn o (flagsOf (fld w 0 4)) (condOf (fld w 12 4)))
    | 4 =>
      if s then none else
      let c := condOf (fld w 12 4)
      match fld w 10 2, op with
      | 0, false => some (.csel .id sf rd rn rm c)
      | 1, false => some (.csel .inc sf rd rn rm c)
      | 0, true => some (.csel .inv sf rd rn rm c)
      | 1, true => some (.csel .neg sf rd rn rm c)
      | _, _ => none
    | 6 =>
      if s then none else
      if op then
        if fld w 16 5 ≠ 0 then none else
        match n, sf with
        | 0, _ => some (.un .rbit sf rd rn)
        | 1, _ => some (.un .rev16 sf rd rn)
        | 2, _ => some (.un .rev32 sf rd rn)
        | 3, true => some (.un .rev sf rd rn)
        | 4, _ => some (.un .clz sf rd rn)
        | 5, _ => some (.un .cls sf rd rn)
        | _, _ => none
      else
        match n with
        | 2 => some (.div false sf rd rn rm)
        | 3 => some (.div true sf rd rn rm)
        | 8 => some (.shv .lsl sf rd rn rm)
        | 9 => some (.shv .lsr sf rd rn rm)
        | 10 => some (.shv .asr sf rd rn rm)
        | 11 => some (.shv .ror sf rd rn rm)
        | _ => none
    | _ => none
  | 0x1b =>
    if fld w 29 2 ≠ 0 then none else
    let sub := w.testBit 15
    let ra := rz (fld w 10 5)
    match fld w 21 3, sf with
    | 0, _ => some (.madd sub sf rd rn rm ra)
    | 1, true => some (.maddl true sub rd rn rm ra)
    | 5, true => some (.maddl false sub rd rn rm ra)
    | 2, true => if sub ∨ fld w 10 5 ≠ 31 then none else some (.mulh true rd rn rm)
    | 6, true => if sub ∨ fld w 10 5 ≠ 31 then none else some (.mulh false rd rn rm)
    | _, _ => none
  | _ => none

def decodeN (w : Nat) : Option Instr :=
  match fld w 25 4 with
  | 8 | 9 => dpImm w
  | 10 | 11 => branch w
  | 4 | 6 | 12 | 14 => loadStore w
  | 5 | 13 => dpReg w
  | _ => none

/-- The instruction of a word. -/
def decode (w : BitVec 32) : Option Instr := decodeN w.toNat

end Arm64.Machine
