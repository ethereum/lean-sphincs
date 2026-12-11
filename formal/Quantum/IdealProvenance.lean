module

public import Quantum.SqueezeCells

@[expose] public section

/-!
# The provenance of the ideal records

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6), towards the sources of the
hidden cells. The records of the ideal absorption of a query are exactly, round by round, the
three records of `idealRound` at the slot of the round, the state before it and its block
(`mem_idealAbsorb_iff`): the `capacityKeyIn` record at the rate of the state before the round
plus the block, the `capacityKeyOut` record at the rate the inner permutation leaves, the
`rateKey` record at the `capacityKeyOut` coin of the round (`keyInRecord`, `keyOutRecord`,
`rateKeyRecord`). So every cell of the ideal history is one of these, and names its source:
the `capacityKeyOut` cell of a round is reached from the `capacityKeyIn` coin of the round, the
`rateKey` cell from the `capacityKeyOut` coin, the `capacityKeyIn` cell of a later round from the
rate coin of the previous round.

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

section records

variable (π : Equiv.Perm SpongeState) (coins : Coins)

/-- The `capacityKeyIn` record of a round from a state and a block. -/
def keyInRecord (index : CoinSlot) (state : SpongeState) (block : RateBits) :
    Record CoinIndex SpongeKind.Cell SpongeKind.Val :=
  ⟨⟨.capacityKeyIn, (index, state.1 + block)⟩, Equiv.addRight (-state.2),
    coins ⟨.capacityKeyIn, index⟩ + -state.2⟩

/-- The state the inner permutation leaves in a round from a state and a block. -/
def permutedState (index : CoinSlot) (state : SpongeState) (block : RateBits) : SpongeState :=
  π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))

/-- The `capacityKeyOut` record of a round from a state and a block. -/
def keyOutRecord (index : CoinSlot) (state : SpongeState) (block : RateBits) :
    Record CoinIndex SpongeKind.Cell SpongeKind.Val :=
  ⟨⟨.capacityKeyOut, (index, (permutedState π coins index state block).1)⟩,
    Equiv.addRight (-(permutedState π coins index state block).2),
    coins ⟨.capacityKeyOut, index⟩ + -(permutedState π coins index state block).2⟩

/-- The `rateKey` record of a round from a state and a block. -/
def rateKeyRecord (index : CoinSlot) (state : SpongeState) (block : RateBits) :
    Record CoinIndex SpongeKind.Cell SpongeKind.Val :=
  ⟨⟨.rateKey, (index, (permutedState π coins index state block).2 +
      (coins ⟨.capacityKeyOut, index⟩ + -(permutedState π coins index state block).2))⟩,
    Equiv.addRight (-(permutedState π coins index state block).1),
    coins ⟨.rateKey, index⟩ + -(permutedState π coins index state block).1⟩

theorem idealRound_eq (index : CoinSlot) (state : SpongeState) (block : RateBits) :
    idealRound π coins index state block =
      [keyInRecord coins index state block, keyOutRecord π coins index state block,
        rateKeyRecord π coins index state block] :=
  rfl

/-- The `rateKey` record sits at the `capacityKeyOut` coin of the round. -/
theorem rateKeyRecord_cell (index : CoinSlot) (state : SpongeState) (block : RateBits) :
    (rateKeyRecord π coins index state block).1.cell =
      ⟨.rateKey, coins ⟨.capacityKeyOut, index⟩⟩ := by
  simp only [rateKeyRecord, Visit.cell]
  rw [add_comm (coins ⟨.capacityKeyOut, index⟩), add_neg_cancel_left]

/-- The permuted state of the round after another is the permuted state at the ideal state
after that round. -/
theorem mem_idealRound_iff (index : CoinSlot) (state : SpongeState) (block : RateBits)
    (record : Record CoinIndex SpongeKind.Cell SpongeKind.Val) :
    record ∈ idealRound π coins index state block ↔
      record = keyInRecord coins index state block ∨
        record = keyOutRecord π coins index state block ∨
          record = rateKeyRecord π coins index state block := by
  rw [idealRound_eq]
  simp only [List.mem_cons, List.mem_nil_iff, or_false]

/-- **The records of an absorption are the records of its rounds**: at the slot of the round,
the state before it and its block. -/
theorem mem_idealAbsorb_iff (input : HashInput) :
    ∀ (state : SpongeState) (round : ℕ) (blocks : List RateBits)
      (record : Record CoinIndex SpongeKind.Cell SpongeKind.Val),
      round + blocks.length ≤ maxRounds →
      (record ∈ idealAbsorb π coins input state round blocks ↔
        ∃ i, ∃ hi : i < blocks.length, ∃ hr : round + i < maxRounds,
          record ∈ idealRound π coins (coinIndexOf input (round + i) hr)
            (stateBefore coins input state round (round + i)) blocks[i])
  | _, _, [], record, _ => by
    simp only [idealAbsorb, List.not_mem_nil, List.length_nil, not_lt_zero, IsEmpty.exists_iff,
      exists_const]
  | state, round, block :: rest, record, hle => by
    have hround : round < maxRounds := by
      rw [List.length_cons] at hle
      omega
    rw [idealAbsorb, dite_eq_left hround, List.mem_append,
      mem_idealAbsorb_iff input _ (round + 1) rest record (by rw [List.length_cons] at hle; omega)]
    have hsb0 : stateBefore coins input state round (round + 0) = state := by
      unfold stateBefore
      exact ite_eq_left (Nat.add_zero round)
    constructor
    · rintro (h | ⟨i, hi, hr, h⟩)
      · refine ⟨0, by simp, hround, ?_⟩
        rw [hsb0, List.getElem_cons_zero]
        exact h
      · refine ⟨i + 1, by rw [List.length_cons]; omega, by omega, ?_⟩
        rw [List.getElem_cons_succ,
          coinIndexOf_congr input (show round + (i + 1) = round + 1 + i by omega) _ hr,
          show round + (i + 1) = round + 1 + i by omega,
          ← stateBefore_succ coins input state round (round + 1 + i) hround (by omega)]
        exact h
    · rintro ⟨i, hi, hr, h⟩
      cases i with
      | zero =>
        left
        rw [hsb0, List.getElem_cons_zero] at h
        exact h
      | succ i =>
        right
        refine ⟨i, by rw [List.length_cons] at hi; omega, by omega, ?_⟩
        rw [List.getElem_cons_succ,
          coinIndexOf_congr input (show round + (i + 1) = round + 1 + i by omega) hr (by omega),
          show round + (i + 1) = round + 1 + i by omega,
          ← stateBefore_succ coins input state round (round + 1 + i) hround (by omega)] at h
        exact h

/-- The state before a round of an absorption from the zero state at round `0`: the ideal state
after the previous round, the zero state at round `0`. -/
theorem stateBefore_zero (input : HashInput) (r : ℕ) :
    stateBefore coins input 0 0 r = if r = 0 then 0 else idealState coins input (r - 1) :=
  rfl

end records

/-! ## The cells of the ideal history by provenance -/

section cells

variable (π : Equiv.Perm SpongeState) (coins : Coins)

/-- The blocks of a query. -/
def blocksOf : SchemeHashSpec.Domain → List RateBits
  | .inl input => blocks padFirst input
  | .inr (input, read) => blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0

/-- The input of a query. -/
def inputOf' : SchemeHashSpec.Domain → HashInput
  | .inl input => input
  | .inr (input, _) => input

theorem idealRecords_eq_idealAbsorb (t : SchemeHashSpec.Domain) :
    idealRecords π coins t = idealAbsorb π coins (inputOf' t) 0 0 (blocksOf t) := by
  cases t with
  | inl input => rfl
  | inr call => rfl

theorem length_blocksOf (t : SchemeHashSpec.Domain) : (blocksOf t).length = idealRoundCount t := by
  cases t with
  | inl input => rfl
  | inr call =>
    simp only [blocksOf, idealRoundCount, List.length_append, List.length_replicate]

/-- **The records of a query are the records of its rounds** from the zero state. -/
theorem mem_idealRecords_iff (t : SchemeHashSpec.Domain) (hle : idealRoundCount t ≤ maxRounds)
    (record : Record CoinIndex SpongeKind.Cell SpongeKind.Val) :
    record ∈ idealRecords π coins t ↔
      ∃ i, ∃ hi : i < (blocksOf t).length, ∃ hr : i < maxRounds,
        record ∈ idealRound π coins (coinIndexOf (inputOf' t) i hr)
          (stateBefore coins (inputOf' t) 0 0 i) (blocksOf t)[i] := by
  rw [idealRecords_eq_idealAbsorb, mem_idealAbsorb_iff π coins (inputOf' t) 0 0 (blocksOf t)
    record (by rw [Nat.zero_add, length_blocksOf]; exact hle)]
  constructor
  · rintro ⟨i, hi, hr, h⟩
    refine ⟨i, hi, by omega, ?_⟩
    rw [coinIndexOf_congr (inputOf' t) (Nat.zero_add i) _ (by omega)] at h
    rw [show (stateBefore coins (inputOf' t) 0 0 i) = stateBefore coins (inputOf' t) 0 0 (0 + i) by
      rw [Nat.zero_add]]
    exact h
  · rintro ⟨i, hi, hr, h⟩
    refine ⟨i, hi, by omega, ?_⟩
    rw [coinIndexOf_congr (inputOf' t) (Nat.zero_add i) _ hr]
    rw [show (stateBefore coins (inputOf' t) 0 0 (0 + i)) = stateBefore coins (inputOf' t) 0 0 i by
      rw [Nat.zero_add]]
    exact h

end cells

end leanSphincs.Quantum
