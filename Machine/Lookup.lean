import Machine.A64
set_option maxRecDepth 16384

/- Splitting the compare/select suffix keeps reduction of symbolic comparisons bounded. -/
namespace Lookup
open A64

theorem cmp (s : State) (b p : Nat) (pool : List W) (fuel : Nat) (code : List Nat) :
    execute b pool (fuel+1) p (0x6b20013f :: code) s =
    execute b pool fuel (p+4) code {s with flags := compareFlags (s.w 9) (field (s.w 0) 0 8 <<< 0)} := by rfl

theorem sel (s : State) (b p : Nat) (pool : List W) :
    execute b pool 2 p [0x1a880160, 0xd65f03c0] s =
    some (if s.flags 0 then s.w 11 else s.w 8) := by rfl

theorem end2 (s : State) (b p : Nat) (pool : List W) :
    execute b pool 3 p [0x6b20013f, 0x1a880160, 0xd65f03c0] s =
    some (if s.w 9 == (field (s.w 0) 0 8 <<< 0) then s.w 11 else s.w 8) := by
  rw [cmp, sel]
  rfl

theorem cmp8 (s : State) (b p : Nat) (pool : List W) (fuel : Nat) (code : List Nat) :
    execute b pool (fuel+1) p (0x6b28013f :: code) s =
    execute b pool fuel (p+4) code {s with flags := compareFlags (s.w 9) (field (s.w 8) 0 8 <<< 0)} := by rfl

theorem inv8 (s : State) (b p : Nat) (pool : List W) (fuel : Nat) (code : List Nat) :
    execute b pool (fuel+1) p (0x5a9f0148 :: code) s =
    execute b pool fuel (p+4) code (s.setW 8 (if s.flags 0 then s.w 10 else ~~~(s.w 31))) := by rfl

theorem last (s : A64.State) (b p : Nat) (pool : List A64.W) :
      A64.execute b pool 5 p [0x6b28013f, 0x5a9f0148, 0x6b20013f, 0x1a880160, 0xd65f03c0] s =
      some (if s.w 9 == (A64.field (s.w 0) 0 8 <<< 0) then s.w 11 else
        if s.w 9 == (A64.field (s.w 8) 0 8 <<< 0) then s.w 10 else ~~~(s.w 31)) := by
  rw [cmp8, inv8, end2]
  rfl

end Lookup
