module

public import Quantum.CoinTable
public import Quantum.SectorAveraging

@[expose] public section

/-!
# The squeeze cells of the honest SHAKE256 calls

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6), the free-key route at the
coins. A squeeze round of a SHAKE256 call absorbs no block: its `capacityKeyIn` cell is the rate
coin of the previous round, and its key is the `capacityKeyIn` coin of the round minus the
`capacityKeyOut` coin of the previous round (`idealRound`, `Quantum/IdealCoins.lean`). This file
names these cells and keys off the coins (`squeezeSlots`, `squeezeCell`, `squeezeKey`), packs
them into the table the hiding hybrid keeps (`squeezeTable`, a `setCells` of
`Quantum/SectorAveraging.lean`), shows the cells are records of the ideal history
(`squeezeRecord_mem_idealRecords`), and shows that the ideal data of the hardwired game does not
look at the `capacityKeyIn` coins of the rounds outside the Keccak-256 pool
(`coinData_update_capacityKeyIn`): the key of a squeeze cell is a free coordinate of the coins.

Status: definitions and the record membership; no security theorem is proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## Slots of consecutive rounds -/

/-- The slot of the previous round. -/
def prevSlot (slot : CoinSlot) : CoinSlot :=
  (slot.1, ⟨slot.2.1.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) slot.2.1.isLt⟩, slot.2.2)

theorem prevSlot_coinIndexOf (input : HashInput) (round : ℕ) (hround : round + 1 < maxRounds) :
    prevSlot (coinIndexOf input (round + 1) hround) =
      coinIndexOf input round (Nat.lt_of_succ_lt hround) :=
  rfl

/-- The honest SHAKE256 calls under the coins, by their domains. -/
noncomputable def shakeCalls (seed : MasterSeed) (coins : Coins) : List (HashInput × ShakeRead) :=
  (queries (coinHashes coins) (honestCallsOf seed)).filterMap shakeCallOf

/-- The absorbed blocks of a SHAKE256 call. -/
def absorbedCount (call : HashInput × ShakeRead) : ℕ := (blocks shakePadFirst call.1).length

/-- The squeeze rounds of a SHAKE256 call: the rounds after its absorbed blocks. -/
def squeezeRounds (call : HashInput × ShakeRead) : List ℕ :=
  (List.range (call.2.blocks - 1)).map fun k ↦ absorbedCount call + k

/-- The slots of the squeeze rounds of a call. -/
def squeezeSlotsOf (call : HashInput × ShakeRead) : List CoinSlot :=
  (squeezeRounds call).filterMap fun round ↦
    if h : round < maxRounds then some (coinIndexOf call.1 round h) else none

/-- **The squeeze slots**: the slots of the squeeze rounds of the honest SHAKE256 calls. -/
noncomputable def squeezeSlots (seed : MasterSeed) (coins : Coins) : Finset CoinSlot :=
  ((shakeCalls seed coins).flatMap squeezeSlotsOf).toFinset

/-- **The squeeze cell of a slot**: the rate coin of the previous round. -/
def squeezeCell (coins : Coins) (slot : CoinSlot) : RateBits :=
  coins ⟨.rateKey, prevSlot slot⟩

/-- **The squeeze key of a slot**: its `capacityKeyIn` coin minus the `capacityKeyOut` coin of
the previous round. -/
def squeezeKey (coins : Coins) (slot : CoinSlot) : CapacityBits :=
  coins ⟨.capacityKeyIn, slot⟩ + -coins ⟨.capacityKeyOut, prevSlot slot⟩

/-- The squeeze cells. -/
noncomputable def squeezeCells (seed : MasterSeed) (coins : Coins) : Finset RateBits :=
  (squeezeSlots seed coins).image (squeezeCell coins)

open Classical in
/-- The squeeze key at a cell: the key of a slot the cell belongs to, `0` elsewhere. -/
noncomputable def squeezeKeyAt (seed : MasterSeed) (coins : Coins) (cell : RateBits) :
    CapacityBits :=
  if h : ∃ slot ∈ squeezeSlots seed coins, squeezeCell coins slot = cell then
    squeezeKey coins h.choose else 0

/-- **The squeeze table**: the squeeze cells hardwired to their keys, nothing else. -/
noncomputable def squeezeTable (seed : MasterSeed) (coins : Coins) :
    HardwiredCells RateBits CapacityBits :=
  setCells (emptyHardwiredCells RateBits CapacityBits) (squeezeCells seed coins)
    (squeezeKeyAt seed coins)

/-- The squeeze key at a squeeze cell is the key of its slot, when the squeeze cells of distinct
squeeze slots are distinct. -/
theorem squeezeKeyAt_squeezeCell (seed : MasterSeed) (coins : Coins)
    (hinj : ∀ slot ∈ squeezeSlots seed coins, ∀ slot' ∈ squeezeSlots seed coins,
      squeezeCell coins slot = squeezeCell coins slot' → slot = slot')
    {slot : CoinSlot} (hslot : slot ∈ squeezeSlots seed coins) :
    squeezeKeyAt seed coins (squeezeCell coins slot) = squeezeKey coins slot := by
  unfold squeezeKeyAt
  have h : ∃ slot' ∈ squeezeSlots seed coins, squeezeCell coins slot' = squeezeCell coins slot :=
    ⟨slot, hslot, rfl⟩
  rw [dite_eq_left h, hinj _ h.choose_spec.1 _ hslot h.choose_spec.2]

/-! ## The squeeze cells are records of the ideal history -/

section records

variable (π : Equiv.Perm SpongeState) (coins : Coins)

/-- The ideal state before an absolute round of an absorption started at `state` at `round`. -/
def stateBefore (input : HashInput) (state : SpongeState) (round r : ℕ) : SpongeState :=
  if r = round then state else idealState coins input (r - 1)

/-- The state before a round of the absorption continued after one round. -/
theorem stateBefore_succ (input : HashInput) (state : SpongeState) (round r : ℕ)
    (hround : round < maxRounds) (hr : round < r) :
    stateBefore coins input (idealStateAfter coins (coinIndexOf input round hround)) (round + 1)
        r = stateBefore coins input state round r := by
  unfold stateBefore
  rw [ite_eq_right (show r ≠ round by omega)]
  by_cases h : r = round + 1
  · rw [ite_eq_left h, h, Nat.add_sub_cancel, idealState, dite_eq_left hround]
  · rw [ite_eq_right h]

/-- **The `capacityKeyIn` record of a round of an absorption**: at the slot of the round, the
rate of the state before it plus its block, with the coin of the round encoded by the capacity
of the state before it. -/
theorem keyIn_record_mem_idealAbsorb (input : HashInput) :
    ∀ (state : SpongeState) (round : ℕ) (blocks : List RateBits) (i : ℕ) (hi : i < blocks.length)
      (r : ℕ) (hr : r < maxRounds), round + i = r →
      (⟨⟨.capacityKeyIn, (coinIndexOf input r hr,
          (stateBefore coins input state round r).1 + blocks[i])⟩,
        Equiv.addRight (-(stateBefore coins input state round r).2),
        coins ⟨.capacityKeyIn, coinIndexOf input r hr⟩ +
          -(stateBefore coins input state round r).2⟩ :
          Record CoinIndex SpongeKind.Cell SpongeKind.Val) ∈
        idealAbsorb π coins input state round blocks
  | state, round, block :: rest, 0, _, r, hr, hri => by
    subst hri
    have hround : round < maxRounds := hr
    rw [idealAbsorb, dite_eq_left hround]
    refine List.mem_append_left _ ?_
    have hsb : stateBefore coins input state round (round + 0) = state := by
      unfold stateBefore
      exact ite_eq_left (Nat.add_zero round)
    rw [hsb, List.getElem_cons_zero]
    exact List.mem_cons_self ..
  | state, round, block :: rest, i + 1, hi, r, hr, hri => by
    have hround : round < maxRounds := by omega
    rw [idealAbsorb, dite_eq_left hround]
    refine List.mem_append_right _ ?_
    have h := keyIn_record_mem_idealAbsorb input
      (idealStateAfter coins (coinIndexOf input round hround)) (round + 1) rest i
      (by rw [List.length_cons] at hi; omega) r hr (by omega)
    rw [stateBefore_succ coins input state round r hround (by omega)] at h
    exact h

end records

/-! ## The squeeze records -/

section squeeze

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- A squeeze slot is the slot of a squeeze round of an honest SHAKE256 call. -/
theorem mem_squeezeSlots_iff (slot : CoinSlot) :
    slot ∈ squeezeSlots seed coins ↔
      ∃ call ∈ shakeCalls seed coins, ∃ k < call.2.blocks - 1,
        ∃ h : absorbedCount call + k < maxRounds,
          slot = coinIndexOf call.1 (absorbedCount call + k) h := by
  simp only [squeezeSlots, List.mem_toFinset, List.mem_flatMap, squeezeSlotsOf, squeezeRounds,
    List.mem_filterMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨call, hcall, round, ⟨k, hk, rfl⟩, hslot⟩
    by_cases h : absorbedCount call + k < maxRounds
    · rw [dite_eq_left h] at hslot
      exact ⟨call, hcall, k, hk, h, (Option.some.inj hslot).symm⟩
    · rw [dite_eq_right h] at hslot
      exact absurd hslot (by simp)
  · rintro ⟨call, hcall, k, hk, h, rfl⟩
    refine ⟨call, hcall, _, ⟨k, hk, rfl⟩, ?_⟩
    rw [dite_eq_left h]

/-- The absorbed count of a call is positive. -/
theorem absorbedCount_pos (call : HashInput × ShakeRead) : 0 < absorbedCount call := by
  unfold absorbedCount
  rw [length_blocks]
  omega

/-- **The squeeze record**: at a squeeze slot, the ideal records of its call hold the
`capacityKeyIn` record at the squeeze cell with the squeeze key, encoded by the
`capacityKeyOut` coin of the previous round. -/
theorem squeezeRecord_mem_idealRecords {call : HashInput × ShakeRead} {k : ℕ}
    (hk : k < call.2.blocks - 1) (h : absorbedCount call + k < maxRounds) :
    (⟨⟨.capacityKeyIn, (coinIndexOf call.1 (absorbedCount call + k) h,
        squeezeCell coins (coinIndexOf call.1 (absorbedCount call + k) h))⟩,
      Equiv.addRight
        (-coins ⟨.capacityKeyOut, prevSlot (coinIndexOf call.1 (absorbedCount call + k) h)⟩),
      squeezeKey coins (coinIndexOf call.1 (absorbedCount call + k) h)⟩ :
        Record CoinIndex SpongeKind.Cell SpongeKind.Val) ∈
      idealRecords π coins (.inr call) := by
  obtain ⟨input, read⟩ := call
  have hpos := absorbedCount_pos (input, read)
  have hk' : k < read.blocks - 1 := hk
  have hL : absorbedCount (input, read) = (blocks shakePadFirst input).length := rfl
  have hlen : (blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0).length =
      absorbedCount (input, read) + (read.blocks - 1) := by
    rw [List.length_append, List.length_replicate, hL]
  have hi : absorbedCount (input, read) + k <
      (blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0).length := by
    rw [hlen]
    omega
  have hmem := keyIn_record_mem_idealAbsorb π coins input 0 0
    (blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0)
    (absorbedCount (input, read) + k) hi (absorbedCount (input, read) + k) h (Nat.zero_add _)
  have hblock : (blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0)[absorbedCount
      (input, read) + k]'hi = 0 := by
    rw [List.getElem_append_right (by rw [← hL]; omega), List.getElem_replicate]
  have hstate : stateBefore coins input 0 0 (absorbedCount (input, read) + k) =
      idealStateAfter coins (prevSlot (coinIndexOf input (absorbedCount (input, read) + k) h)) := by
    unfold stateBefore
    rw [ite_eq_right (by omega), idealState, dite_eq_left (by omega)]
    rfl
  rw [hblock, add_zero, hstate] at hmem
  exact hmem

/-- The squeeze record of a squeeze slot is a record of the ideal history. -/
theorem squeezeRecord_mem_idealHistory {slot : CoinSlot} (hslot : slot ∈ squeezeSlots seed coins) :
    (⟨⟨.capacityKeyIn, (slot, squeezeCell coins slot)⟩,
      Equiv.addRight (-coins ⟨.capacityKeyOut, prevSlot slot⟩), squeezeKey coins slot⟩ :
        Record CoinIndex SpongeKind.Cell SpongeKind.Val) ∈ idealHistory π seed coins := by
  obtain ⟨call, hcall, k, hk, h, rfl⟩ := (mem_squeezeSlots_iff seed coins slot).1 hslot
  obtain ⟨t, ht, hcall⟩ := List.mem_filterMap.1 hcall
  have ht' : (.inr call : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed) := by
    cases t with
    | inl _ => exact absurd hcall (by simp [shakeCallOf])
    | inr call' =>
      cases Option.some.inj hcall
      exact ht
  exact List.mem_flatMap.2 ⟨.inr call, ht', squeezeRecord_mem_idealRecords π coins hk h⟩

end squeeze

/-! ## Changing a `capacityKeyIn` coin outside the Keccak-256 pool -/

section update

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) (s : CoinSlot)
  (v : CapacityBits)

/-- The coins with the `capacityKeyIn` coin of a slot changed. -/
noncomputable def setKeyIn : Coins :=
  Function.update coins ⟨.capacityKeyIn, s⟩ v

theorem setKeyIn_rateKey (index : CoinSlot) :
    setKeyIn coins s v ⟨.rateKey, index⟩ = coins ⟨.rateKey, index⟩ :=
  Function.update_of_ne (by simp) _ _

theorem setKeyIn_capacityKeyOut (index : CoinSlot) :
    setKeyIn coins s v ⟨.capacityKeyOut, index⟩ = coins ⟨.capacityKeyOut, index⟩ :=
  Function.update_of_ne (by simp) _ _

theorem setKeyIn_capacityKeyIn_of_ne {index : CoinSlot} (h : index ≠ s) :
    setKeyIn coins s v ⟨.capacityKeyIn, index⟩ = coins ⟨.capacityKeyIn, index⟩ :=
  Function.update_of_ne (by simp [h]) _ _

theorem setKeyIn_capacityKeyIn_self : setKeyIn coins s v ⟨.capacityKeyIn, s⟩ = v :=
  Function.update_self _ _ _

theorem idealStateAfter_setKeyIn (index : CoinSlot) :
    idealStateAfter (setKeyIn coins s v) index = idealStateAfter coins index := by
  simp only [idealStateAfter, setKeyIn_rateKey, setKeyIn_capacityKeyOut]

theorem idealState_setKeyIn (input : HashInput) (round : ℕ) :
    idealState (setKeyIn coins s v) input round = idealState coins input round := by
  unfold idealState
  split_ifs <;> simp only [idealStateAfter_setKeyIn]

theorem idealStatesFrom_setKeyIn (input : HashInput) (round count : ℕ) :
    idealStatesFrom (setKeyIn coins s v) input round count =
      idealStatesFrom coins input round count := by
  simp only [idealStatesFrom, idealState_setKeyIn]

/-- **The ideal answers do not look at the `capacityKeyIn` coins.** -/
theorem coinHashes_setKeyIn : coinHashes (setKeyIn coins s v) = coinHashes coins := by
  funext t
  cases t <;> simp only [coinHashes, idealStates, idealStatesFrom_setKeyIn]

theorem coinSeeded_setKeyIn : coinSeeded seed (setKeyIn coins s v) = coinSeeded seed coins := by
  simp only [coinSeeded, coinHashes_setKeyIn]

theorem shakeCalls_setKeyIn : shakeCalls seed (setKeyIn coins s v) = shakeCalls seed coins := by
  simp only [shakeCalls, coinHashes_setKeyIn]

theorem squeezeSlots_setKeyIn :
    squeezeSlots seed (setKeyIn coins s v) = squeezeSlots seed coins := by
  simp only [squeezeSlots, shakeCalls_setKeyIn]

theorem squeezeCell_setKeyIn (slot : CoinSlot) :
    squeezeCell (setKeyIn coins s v) slot = squeezeCell coins slot :=
  setKeyIn_rateKey coins s v _

theorem squeezeCells_setKeyIn :
    squeezeCells seed (setKeyIn coins s v) = squeezeCells seed coins := by
  simp only [squeezeCells, squeezeSlots_setKeyIn]
  exact Finset.image_congr fun slot _ ↦ squeezeCell_setKeyIn coins s v slot

theorem squeezeKey_setKeyIn_of_ne {slot : CoinSlot} (h : slot ≠ s) :
    squeezeKey (setKeyIn coins s v) slot = squeezeKey coins slot := by
  simp only [squeezeKey, setKeyIn_capacityKeyIn_of_ne coins s v h, setKeyIn_capacityKeyOut]

theorem squeezeKey_setKeyIn_self :
    squeezeKey (setKeyIn coins s v) s = v + -coins ⟨.capacityKeyOut, prevSlot s⟩ := by
  simp only [squeezeKey, setKeyIn_capacityKeyIn_self, setKeyIn_capacityKeyOut]

/-- The ideal records of a round at another slot do not change. -/
theorem idealRound_setKeyIn {index : CoinSlot} (h : index ≠ s) (state : SpongeState)
    (block : RateBits) :
    idealRound π (setKeyIn coins s v) index state block = idealRound π coins index state block := by
  unfold idealRound
  rw [setKeyIn_capacityKeyIn_of_ne coins s v h, setKeyIn_capacityKeyOut, setKeyIn_rateKey]

/-- The slot of a round, at equal rounds. -/
theorem coinIndexOf_congr (input : HashInput) {a b : ℕ} (hab : a = b) (ha : a < maxRounds)
    (hb : b < maxRounds) : coinIndexOf input a ha = coinIndexOf input b hb := by
  subst hab
  rfl

/-- The ideal records of an absorption whose rounds avoid the slot do not change. -/
theorem idealAbsorb_setKeyIn (input : HashInput) :
    ∀ (state : SpongeState) (round : ℕ) (blocks : List RateBits),
      (∀ i < blocks.length, ∀ h : round + i < maxRounds, coinIndexOf input (round + i) h ≠ s) →
      idealAbsorb π (setKeyIn coins s v) input state round blocks =
        idealAbsorb π coins input state round blocks
  | _, _, [], _ => rfl
  | state, round, block :: rest, hs => by
    unfold idealAbsorb
    split_ifs with h
    · have h0 : coinIndexOf input round h ≠ s := hs 0 (by simp) h
      rw [idealRound_setKeyIn π coins s v h0, idealStateAfter_setKeyIn,
        idealAbsorb_setKeyIn input _ (round + 1) rest fun i hi h' ↦ ?_]
      rw [coinIndexOf_congr input (show round + 1 + i = round + (i + 1) by omega)]
      exact hs (i + 1) (by rw [List.length_cons]; omega) (by omega)
    · rfl

/-- The ideal records of a Keccak-256 input whose rounds avoid the slot do not change. -/
theorem idealRecords_inl_setKeyIn (input : HashInput)
    (hs : ∀ round < (blocks padFirst input).length, ∀ h : round < maxRounds,
      coinIndexOf input round h ≠ s) :
    idealRecords π (setKeyIn coins s v) (.inl input) = idealRecords π coins (.inl input) :=
  idealAbsorb_setKeyIn π coins s v input 0 0 _ fun i hi h ↦ by
    rw [coinIndexOf_congr input (Nat.zero_add i) h (by omega)]
    exact hs i hi _

theorem idealPorts_setKeyIn (input : HashInput)
    (hs : ∀ round < (blocks padFirst input).length, ∀ h : round < maxRounds,
      coinIndexOf input round h ≠ s) :
    idealPorts π (setKeyIn coins s v) input = idealPorts π coins input :=
  congrArg _ (idealRecords_inl_setKeyIn π coins s v input hs)

/-- **The ideal data do not look at a `capacityKeyIn` coin outside the rounds of the Keccak-256
pool.** -/
theorem coinData_setKeyIn
    (hs : ∀ input ∈ honestPool (coinSeeded seed coins), ∀ round < (blocks padFirst input).length,
      ∀ h : round < maxRounds, coinIndexOf input round h ≠ s) :
    coinData π seed (setKeyIn coins s v) = coinData π seed coins := by
  unfold coinData
  rw [coinSeeded_setKeyIn]
  refine congrArg _ ?_
  refine batchPortsOf_congr _ fun input hin ↦ ?_
  rw [honestPool_honestSeeded] at hin
  exact idealPorts_setKeyIn π coins s v input (hs input hin)

end update

end leanSphincs.Quantum
