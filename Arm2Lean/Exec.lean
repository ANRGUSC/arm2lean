import Arm2Lean.Model

namespace Arm2Lean

/-- NZCV for width-limited addition or subtraction. C means no borrow on SUB. -/
def arithFlags {n : Nat} (sub : Bool) (a b result : BitVec n) : Flags :=
  { n := result.msb
    z := result == 0
    c := if sub then decide (b ≤ a) else decide (result < a)
    v := ((a.msb != b.msb) == sub) && (result.msb != a.msb) }

def holds (f : Flags) (cond : BitVec 4) : Bool :=
  match cond.toNat with
  | 0 => f.z
  | 1 => !f.z
  | 2 => f.c
  | 3 => !f.c
  | 4 => f.n
  | 5 => !f.n
  | 6 => f.v
  | 7 => !f.v
  | 8 => f.c && !f.z
  | 9 => !f.c || f.z
  | 10 => f.n == f.v
  | 11 => f.n != f.v
  | 12 => !f.z && (f.n == f.v)
  | 13 => f.z || (f.n != f.v)
  | _ => true -- AL and NV both hold for CSEL

def arith {n : Nat} (s : State) (sub setFlags : Bool) (rd : Reg)
    (a b : BitVec n) : State :=
  let result := if sub then a - b else a + b
  let t := writeX s rd (result.zeroExtend 64)
  { t with flags := if setFlags then arithFlags sub a b result else s.flags
           pc := s.pc + 4 }

def exec (i : Instr) (s : State) : State :=
  match i with
  | .arith true sub setFlags rd rn rm =>
    arith s sub setFlags rd (readX s rn) (readX s rm)
  | .arith false sub setFlags rd rn rm =>
    arith s sub setFlags rd (readW s rn) (readW s rm)
  | .csel wide rd rn rm cond =>
    let test := holds s.flags cond
    let v := if wide then (if test then readX s rn else readX s rm)
             else (if test then readW s rn else readW s rm).zeroExtend 64
    writeX { s with pc := s.pc + 4 } rd v
  | .lsr wide rd rn amount =>
    let v := if wide then readX s rn >>> amount.toNat
             else (readW s rn >>> amount.toNat).zeroExtend 64
    writeX { s with pc := s.pc + 4 } rd v
  | .bic wide rd rn rm =>
    let v := if wide then readX s rn &&& ~~~(readX s rm)
             else (readW s rn &&& ~~~(readW s rm)).zeroExtend 64
    writeX { s with pc := s.pc + 4 } rd v
  | .ret rn => { s with pc := readX s rn }

/-- Execute one complete straight-line leaf body. The first word corresponds to
    the entry PC. No fetch, fault or alignment model is assumed. Unsupported
    words, fall-through and any words following RET fail closed. -/
def run : List Word → State → Option State
  | [], _ => none
  | w :: ws, s =>
    match decode w with
    | none => none
    | some (.ret rn) => if ws.isEmpty then some (exec (.ret rn) s) else none
    | some i => run ws (exec i s)

end Arm2Lean
