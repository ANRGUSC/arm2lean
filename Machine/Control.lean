import Machine.A64
import Machine.RV32

/- Indexed instruction fetch for the Rattle examples with backward transfers. -/
namespace A64

def jumpIndex (i bits n : Nat) : Option Nat :=
  if n < 2^(bits-1) then some (i+n)
  else if i + n < 2^bits then none else some (i+n-2^bits)

def controlLoop (pc : Nat) (code : List Nat) (base : Nat) (pool : List W) :
    Nat → Nat → State → RV32.Tree
  | 0, _, _ => .done none
  | fuel+1, i, s =>
    match code[i]? with
    | none => .done none
    | some word =>
      let go := controlLoop pc code base pool fuel
      let jump := fun width imm =>
        match jumpIndex i width imm with
        | some target => go target s
        | none => .done none
      if word >= 2^32 then .done none
      else if word &&& 0xfc000000 == 0x14000000 then jump 26 (bits word 0 26)
      else if word &&& 0xff000010 == 0x54000000 then
        .fork (s.flags (bits word 0 4)) (jump 19 (bits word 5 19)) (go (i+1) s)
      else if word &&& 0xffe0fc00 == 0x8b204000 then
        -- ADD Xd, Xn, Wm, UXTW #0. SP is outside this model.
        let d := bits word 0 5
        let n := bits word 5 5
        if d == 31 || n == 31 then .done none
        else go (i+1) (s.setX d (s.x n + (s.w (bits word 16 5)).zeroExtend 64))
      else
        match step (pc + 4*i) word base pool s with
        | .ret => .done (some (s.w 0))
        | .fault => .done none
        | .next t => go (i+1) t
        | .checked ok t => if ok then go (i+1) t else .done none
        | .branch taken off => if taken then go (i+off) s else go (i+1) s

def control (pc : Nat) (code : List Nat) (base : Nat) (pool : List W) (x y z : W) :=
  (controlLoop pc code base pool code.length 0 (initial x y z)).result

end A64
