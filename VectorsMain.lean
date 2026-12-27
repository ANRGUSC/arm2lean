import Arm64.Machine.Exec
/-!
Test driver for `tests/machine/vectors.py`. `a64vec decode` reads words and says which ones the model accepts.
`a64vec run` reads one case per line: the words to run, X0 to X30 and SP, and NZCV, all in hex. Code lies in a read-only
page, data in a writable one, and the driver prints how the run ended and what it left.
-/
open Arm64.Machine

def hexNat (s : String) : Nat := s.foldl (init := 0) fun n c =>
  16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)

def codeBase : Nat := 0x400000
def dataBase : Nat := 0x402000
def page : Nat := 0x1000

/-- What the data page holds at the start, as in vectors.py. -/
def junk (n : Nat) : Byte := .ofNat 8 (n * 73 + n / 256 * 151 + 41)

def result (cfg : Config) : Nat → State → String × State
  | 0, s => ("next", s)
  | n + 1, s => match step cfg s with
    | .next t => result cfg n t
    | .fault (.access ..) => ("access", s)
    | .fault (.brk k) => (s!"brk{k}", s)
    | .fault k => ((toString (repr k)).replace " " "_", s)
    | .unsupported _ => ("unsupported", s)
    | .svc k t => (s!"svc{k}", t)

def one (line : String) : String :=
  let w := (line.splitOn " ").toArray
  let ws := ((w[0]!.splitOn ",").map hexNat).toArray
  let rs := ((w[1]!.splitOn ",").map hexNat).toArray
  let f := hexNat w[2]!
  let cfg : Config := {
    regions := [⟨.ofNat 64 codeBase, page, .rom⟩, ⟨.ofNat 64 dataBase, page, .ram⟩]
    rom := fun a => let k := a.toNat - codeBase; .ofNat 8 ((ws[k / 4]?.getD 0) >>> (8 * (k % 4))) }
  let s : State := { r := fun i => .ofNat 64 (rs[i.val]?.getD 0), pc := .ofNat 64 codeBase, f := flagsOf f, mem := fun a => junk a.toNat }
  let (r, t) := result cfg ws.size s
  let changed := (List.range page).filterMap fun k =>
    let a := dataBase + k; let b := t.mem (.ofNat 64 a)
    if b == junk a then none else some s!"{(BitVec.ofNat 16 k).toHex}{b.toHex}"
  " ".intercalate [r, t.pc.toHex, ",".intercalate ((List.range 32).map fun k => (t.r (Fin.ofNat 33 k)).toHex),
    toString (8 * t.f.n.toNat + 4 * t.f.z.toNat + 2 * t.f.c.toNat + t.f.v.toNat), ",".intercalate changed]

def main (a : List String) : IO UInt32 := do
  let h ← IO.getStdin
  let f : String → String := if a == ["decode"] then fun l => if (decode (.ofNat 32 (hexNat l))).isSome then "1" else "0" else one
  let out ← IO.getStdout
  repeat
    let l := (← h.getLine).trimAscii.toString
    if l.isEmpty then break
    out.putStrLn (f l)
  return 0
