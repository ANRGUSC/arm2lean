import Arm64.Machine.AnyData
import Arm64.Machine.Entry
/-!
The claim from the image's start data: `MeetsContractAnyData` with one more premise, and nothing else.

`MeetsContract` fixes the writable ranges that the code of one function reaches (`image.data`), so its premise differs
from function to function. `MeetsContractStartData img d` fixes the list `d` instead. The tool writes that list into every
image module as `startData`: every writable section of the ELF, whole, whatever the function reaches. A theorem
`MeetsContractStartData image startData signature contract` is labelled `start-data`.

The theorem speaks about a call in a state where the image's writable memory is as the ELF sets it. It says nothing about
other start states, nothing shows that a caller is in such a state, and a function that changes this memory leaves the
premise false for the next call.
-/
namespace Arm64.Machine
open CC2Lean

/-- The one premise: every chunk of `d` holds its bytes. -/
def StartData (d : List Chunk) (s : State) : Prop :=
  ∀ c ∈ d, ∀ j < c.size, s.mem (c.base + BitVec.ofNat 64 j) = c.byte j

/-- `MeetsContractAnyData` for the entry states in which `d` holds its start values. -/
def MeetsContractStartData (img : Image) (d : List Chunk) (g : Signature) (c : Contract) : Prop :=
  ∀ (i : In) (l : Layout) (s : State), c.pre i = true → Fits img g i l → EntryAnyData img g i l s → StartData d s →
    ∃ n s', run (callConfig img g i l) l.ret n s = .done s' ∧ Exit img g c i l s s'

/-- Without the premise it is the claim for any data, word for word. -/
theorem startData_nil {img g c} : MeetsContractStartData img [] g c ↔ MeetsContractAnyData img g c :=
  ⟨fun h i l s hp hf he => h i l s hp hf he (fun _ hc => nomatch hc), fun h i l s hp hf he _ => h i l s hp hf he⟩

/-- The claim for any data gives the claim from any start data. -/
theorem MeetsContractAnyData.startData {img g c} (d : List Chunk) (h : MeetsContractAnyData img g c) :
    MeetsContractStartData img d g c :=
  fun i l s hp hf he _ => h i l s hp hf he

/-- A longer list is a stronger premise, so the theorem with it says less. -/
theorem MeetsContractStartData.mono {img g c} {d d' : List Chunk} (hd : ∀ x ∈ d, x ∈ d') (h : MeetsContractStartData img d g c) :
    MeetsContractStartData img d' g c :=
  fun i l s hp hf he hs => h i l s hp hf he (fun x hx => hs x (hd x hx))

/-! ### From the ranges that a function reaches to all start data -/

/-- Byte `i` of the chunk as a number. -/
def Chunk.nat (c : Chunk) (i : Nat) : Nat :=
  (c.blocks.getD (i / blockBytes) 0 >>> (8 * (i % blockBytes))) % 256

theorem Chunk.byte_nat (c : Chunk) (i : Nat) : c.byte i = BitVec.ofNat 8 (c.nat i) := by
  apply BitVec.eq_of_toNat_eq
  simp [Chunk.byte, Chunk.nat]

/-- Beyond its stored blocks a chunk is zero. -/
theorem Chunk.nat_zero {c : Chunk} {i : Nat} (h : blockBytes * c.blocks.length ≤ i) : c.nat i = 0 := by
  have hl : c.blocks.length ≤ i / blockBytes := (Nat.le_div_iff_mul_le (by decide)).2 (by rw [Nat.mul_comm]; exact h)
  simp [Chunk.nat, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allBelow n p

theorem allBelow_spec {p : Nat → Bool} : ∀ n, allBelow n p = true → ∀ k < n, p k = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact allBelow_spec n h.2 k hk
    · exact h.1

/-- Byte `j` of `c` lies in a chunk of `d`, with the same value. -/
def byteIn (d : List Chunk) (c : Chunk) (j : Nat) : Bool :=
  d.any fun e => decide (e.base.toNat ≤ c.base.toNat + j ∧ c.base.toNat + j < e.base.toNat + e.size) &&
    Nat.beq (e.nat (c.base.toNat + j - e.base.toNat)) (c.nat j)

/-- The bytes of `c` from `n` on lie in one chunk of `d` that has no stored block, so is all zeros. -/
def zeroIn (d : List Chunk) (c : Chunk) (n : Nat) : Bool :=
  d.any fun e => e.blocks.isEmpty && decide (e.base.toNat ≤ c.base.toNat + n ∧ c.base.toNat + c.size ≤ e.base.toNat + e.size)

/-- The bytes of a chunk that its blocks store. The rest is zero. -/
def Chunk.stored (c : Chunk) : Nat := min c.size (blockBytes * c.blocks.length)

/-- Every byte of every chunk of `a` lies in a chunk of `d`, with the same value. Stored bytes are compared one by one,
the zeros after them by their bounds. -/
def within (a d : List Chunk) : Bool :=
  a.all fun c => allBelow c.stored (byteIn d c) && (decide (c.size ≤ c.stored) || zeroIn d c c.stored)

theorem within_spec {a d : List Chunk} (h : within a d = true) (c : Chunk) (hc : c ∈ a) (j : Nat) (hj : j < c.size) :
    ∃ e ∈ d, ∃ k < e.size, e.base + BitVec.ofNat 64 k = c.base + BitVec.ofNat 64 j ∧ e.byte k = c.byte j := by
  have h := List.all_eq_true.1 h c hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hb, hz⟩ := h
  have addr : ∀ e : Chunk, e.base.toNat ≤ c.base.toNat + j →
      e.base + BitVec.ofNat 64 (c.base.toNat + j - e.base.toNat) = c.base + BitVec.ofNat 64 j := by
    intro e he
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
    congr 1; omega
  by_cases hs : j < c.stored
  · have := allBelow_spec _ hb j hs
    simp only [byteIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨e, he, ⟨h1, h2⟩, h3⟩ := this
    refine ⟨e, he, c.base.toNat + j - e.base.toNat, by omega, addr e h1, ?_⟩
    rw [Chunk.byte_nat, Chunk.byte_nat, Nat.eq_of_beq_eq_true h3]
  · have hst : blockBytes * c.blocks.length ≤ j := by
      simp only [Chunk.stored] at hs; omega
    rcases hz with hz | hz
    · omega
    · simp only [zeroIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hz
      obtain ⟨e, he, hn, h1, h2⟩ := hz
      have h1 : e.base.toNat ≤ c.base.toNat + j := by simp only [Chunk.stored] at h1; omega
      refine ⟨e, he, c.base.toNat + j - e.base.toNat, by omega, addr e h1, ?_⟩
      rw [Chunk.byte_nat, Chunk.byte_nat, Chunk.nat_zero hst, Chunk.nat_zero (by simp [hn])]

/-- The claim from the ranges that the function reaches gives the claim from every list that holds them. -/
theorem MeetsContract.startData {img : Image} {d : List Chunk} {g c} (hw : within img.data d = true) (h : MeetsContract img g c) :
    MeetsContractStartData img d g c :=
  fun i l s hp hf he hs => h i l s hp hf (entry_iff.2 ⟨he, fun x hx j hj => by
    obtain ⟨e, he', k, hk, ha, hb⟩ := within_spec hw x hx j hj
    rw [← ha, hs e he' k hk, hb]⟩)

/-! ### The premises can be met -/

/-- Some intended input fits into memory beside the image and beside all of `d`: `Fits` for the image whose writable data
is `d` keeps stack and regions apart from every chunk of `d`, also from bytes that the function never reaches. -/
def CallableStartData (img : Image) (d : List Chunk) (g : Signature) (c : Contract) : Prop :=
  ∃ i l, c.pre i = true ∧ Fits img g i l ∧ Fits { img with data := d } g i l

theorem CallableStartData.callable {img d g c} (h : CallableStartData img d g c) : Callable img g c :=
  let ⟨i, l, hc, hf, _⟩ := h; ⟨i, l, hc, hf⟩

/-- Then there is an entry state to which a `MeetsContractStartData` applies. -/
theorem CallableStartData.entry {img d g c} (h : CallableStartData img d g c) :
    ∃ i l s, c.pre i = true ∧ Fits img g i l ∧ EntryAnyData img g i l s ∧ StartData d s := by
  obtain ⟨i, l, hc, hf, hf'⟩ := h
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := entry_iff.1 (entryState_entry hf' (fun _ => 0) {} (fun _ => 0))
  exact ⟨i, l, _, hc, hf, ⟨h1, h2, h3, h4, h5⟩, h6⟩

end Arm64.Machine
