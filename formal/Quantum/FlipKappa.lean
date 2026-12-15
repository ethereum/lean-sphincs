module

public import Quantum.FlipGrade
public import Quantum.FlipRateKey
public import Quantum.HeadSourceBound

@[expose] public section

/-!
# The flip heads of a round's capacity coin

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the count `κ` of the program flips
(`quantum-security/OPEN-DECISIONS.md` §2). The head sets of the ideal game, for the flip sets of
the event of `TargetBad` at databases of grade at most `M` (`flipX`), at good coins
(`FlipGood`), are the flip heads (`flipHead`). At the position `3 r` (`3 r + 1`) of a pool
input's path, a state is in the flip head of the input's head label for few values of the
round-`r` `capacityKeyIn` (`capacityKeyOut`) coin; at the position `3 r + 2` it is in none.

* `mem_pathSet_of_mem_flipHead`: a flip head of the label of a pool input is the input's pulled-
  back flip set, at coins agreeing on the rate coins.
* `flipHead_rateKey`: the flip heads at the `rateKey` positions are empty.
* `card_flipHead_setKeyIn_le`, `card_flipHead_setKeyOut_le`: the counts over the values of the
  round's capacity coins.
* **The designated sources** (`flipSources`): at position `i`, the bits of the coin of kind
  `sourceKind i` and round `i / 3` at the address of the label; for the label of a pool input's
  head block, the bits of that input's coin (`flipSources_eq`).
* **The count `κ`** (`sum_flipSources_le`): over the bits at a fixed base assignment
  (`flipBitsHead`), the fractions of the values of the designated sources putting a state into a
  flip head sum to at most `flipCount / |CapacityBits|`; the tuples of a coin's bits spell its
  values injectively (`card_tuples_le_card_values`).

**Status.** No security theorem is proved here.
-/

open Matrix Finset
open scoped ENNReal
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

/-! ## The labels of the head blocks -/

/-- The capacity part of the label of a pool input's head block is not empty. -/
theorem nonempty_capPart_cellBits_headBlock (L : SeededHashes) {input : HashInput}
    (hin : input ∈ honestPool L) : (capPart (cellBits (headBlock input))).Nonempty := by
  have hpos : 0 < SpongeKind.capacityKeyIn.bits := by
    show 0 < capacityBits
    unfold capacityBits
    omega
  exact ⟨⟨⟨.capacityKeyIn, coinIndexOf input 0 (Nat.succ_pos _)⟩, ⟨0, hpos⟩⟩,
    nameBits_capacityKeyIn_subset_capPart L hin ((mem_nameBits _ _).2 rfl)⟩

/-- The parameter-aware label of a block with the label of a pool input's head block is that
label. -/
theorem cellBitsAt_eq_cellBits_of_eq (L : SeededHashes) {input : HashInput}
    (hin : input ∈ honestPool L) (parameter : PublicParameter) {block : RateBits}
    (h : cellBitsAt parameter block = cellBits (headBlock input)) :
    cellBitsAt parameter block = cellBits block := by
  by_cases hc : CarriesParameter parameter block
  · exact cellBitsAt_of_carries hc
  · rw [cellBitsAt_of_not_carries hc] at h
    obtain ⟨slot, hslot⟩ := nonempty_capPart_cellBits_headBlock L hin
    rw [← h, capPart_empty] at hslot
    exact absurd hslot (Finset.notMem_empty _)

/-! ## The flip heads -/

section flip

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (classicalCalls M : ℕ)

/-- **The flip sets at small databases**: the flip sets of the event of `TargetBad` of the
coins' per-tail target, at databases of grade at most `M`. -/
def flipX (coins : Coins) (port : ProgramPort RateBits CapacityBits) :
    Set (HardwiredRegister RateBits CapacityBits Unit) :=
  {s | s ∈ programFlipSet (unionTargetEvent Unit π rateDigest (coinTailTarget π seed coins)
    classicalCalls) port ∧ databaseGrade s.1 ≤ M}

/-- **The good coins of the flip count**: good non-heads, an ideal history of distinct cells and
no intermediate ideal hit. -/
def FlipGood (coins : Coins) : Prop :=
  GoodNonHeads π coins ∧ (History.cells (idealHistory π seed coins)).Nodup ∧
    ¬ IntermediateHit π seed coins

/-- **The flip heads**: at good coins, the head sets of the flip sets at small databases. -/
def flipHead (i : ℕ) (coins : Coins) (ℒ : Finset BitSlot) :
    Set (HardwiredRegister RateBits CapacityBits Unit) :=
  {s | FlipGood π seed coins ∧ s ∈ pathHeadSet (cellBitsAt (coinSeeded seed coins).parameter) π
    seed coins (flipX π seed classicalCalls M coins) i ℒ}

variable {π seed classicalCalls M}

theorem flipX_of_rateAgree {coins coins' : Coins} (h : RateAgree coins coins') :
    flipX π seed classicalCalls M coins' = flipX π seed classicalCalls M coins := by
  unfold flipX
  rw [coinTailTarget_of_rateAgree h]

/-- **A flip head of the label of a pool input is the input's pulled-back flip set**, at coins
agreeing on the rate coins. -/
theorem mem_pathSet_of_mem_flipHead {coins coins' : Coins} (h : RateAgree coins coins')
    {y : HashInput} (hy : y ∈ honestPool (coinSeeded 0 coins)) {i : ℕ}
    {s : HardwiredRegister RateBits CapacityBits Unit}
    (hs : s ∈ flipHead π seed classicalCalls M i coins' (cellBits (headBlock y))) :
    s ∈ pathSet (flipX π seed classicalCalls M coins) (idealPorts π coins' y) i := by
  obtain ⟨-, D, D', y', hy', hlab, hpath⟩ := hs
  have hpool : y' ∈ honestPool (coinSeeded 0 coins) := by
    have := batchInputs_subset_honestPool _ _ _ hy'
    rwa [coinSeeded_of_rateAgree h, honestPool_coinSeeded_seed coins seed 0] at this
  have hlab' := cellBitsAt_eq_cellBits_of_eq _ hy _ hlab
  rw [hlab'] at hlab
  obtain rfl := eq_of_cellBits_headBlock_eq coins hpool hy hlab
  rwa [flipX_of_rateAgree h] at hpath

/-- **The flip heads at the `rateKey` positions are empty.** -/
theorem flipHead_rateKey (coins : Coins) (r : ℕ) (ℒ : Finset BitSlot) :
    flipHead π seed classicalCalls M (3 * r + 2) coins ℒ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun s hs ↦ ?_
  obtain ⟨⟨-, hnodup, hint⟩, D, D', y, hy, -, hpath⟩ := hs
  exact notMem_pathSet_rateKey π seed coins y hnodup (batchInputs_subset_honestPool _ _ _ hy)
    hint classicalCalls (flipX π seed classicalCalls M coins) (fun _ _ hs ↦ hs.1) r s hpath

/-- A path holds no state at a round beyond its blocks. -/
theorem notMem_pathSet_of_length_le
    (X : ProgramPort RateBits CapacityBits → Set (HardwiredRegister RateBits CapacityBits Unit))
    (coins : Coins) (y : HashInput) {r : ℕ} (hlen : (blocks padFirst y).length ≤ r) (j : ℕ)
    (s : HardwiredRegister RateBits CapacityBits Unit) :
    s ∉ pathSet X (idealPorts π coins y) (3 * r + j) := by
  intro hs
  obtain ⟨port, hport, -⟩ := (mem_pathSet_iff X _ _ s).1 hs
  have h1 := length_idealAbsorb_le_three_mul π coins y (blocks padFirst y) 0 0
  have h2 : (idealPorts π coins y).length =
      (idealAbsorb π coins y 0 0 (blocks padFirst y)).length := by
    rw [idealPorts_eq_map_idealAbsorb, List.length_map]
  rw [List.getElem?_eq_none (by omega)] at hport
  exact absurd hport (by simp)

set_option maxRecDepth 100000 in
open scoped Classical in
/-- **The values of the `capacityKeyIn` coin of round `r` putting a state into the flip head of
position `3 r`** of a pool input's head label are few. -/
theorem card_flipHead_setKeyIn_le {bound : ℕ} (hπ : GoodPermutation π bound) (coins : Coins)
    {y : HashInput} (hy : y ∈ honestPool (coinSeeded 0 coins)) (r : ℕ) (hr : r < maxRounds)
    (s : HardwiredRegister RateBits CapacityBits Unit) :
    (univ.filter fun v : CapacityBits ↦ s ∈ flipHead π seed classicalCalls M (3 * r)
      (setKeyIn coins (coinIndexOf y r hr) v) (cellBits (headBlock y))).card ≤
      (classicalCalls + M + 1) * ((classicalCalls + M + 1) * (classicalCalls + M) +
        2 * (classicalCalls + M)) * bound := by
  by_cases hlen : r < (blocks padFirst y).length
  · refine (Finset.card_le_card fun v hv ↦ ?_).trans (card_pathSet_setKeyIn_le π coins y
      (flipX π seed classicalCalls M coins) _
      (fun cell s' ↦ (Finset.card_le_card fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hv).trans
          (card_programFlipSet_capacityKeyIn_le
          (truncate := rateDigest) (target := coinTailTarget π seed coins) (H := classicalCalls)
          hπ s' M cell)) r hr hlen s)
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, mem_pathSet_of_mem_flipHead (rateAgree_setKeyIn coins _ v) hy hv.2⟩
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ hv ↦ ?_)).trans_le
      (Nat.zero_le _)
    have := mem_pathSet_of_mem_flipHead (rateAgree_setKeyIn coins _ v) hy hv
    exact notMem_pathSet_of_length_le _ _ y (r := r) (by omega) 0 s (by simpa using this)

set_option maxRecDepth 100000 in
open scoped Classical in
/-- **The values of the `capacityKeyOut` coin of round `r` putting a state into the flip head of
position `3 r + 1`** of a pool input's head label are few. -/
theorem card_flipHead_setKeyOut_le {bound : ℕ} (hπ : GoodPermutation π bound) (coins : Coins)
    {y : HashInput} (hy : y ∈ honestPool (coinSeeded 0 coins)) (r : ℕ) (hr : r < maxRounds)
    (s : HardwiredRegister RateBits CapacityBits Unit) :
    (univ.filter fun v : CapacityBits ↦ s ∈ flipHead π seed classicalCalls M (3 * r + 1)
      (setKeyOut coins (coinIndexOf y r hr) v) (cellBits (headBlock y))).card ≤
      (classicalCalls + M + 1) + (classicalCalls + M) * ((classicalCalls + M + 1) *
        (classicalCalls + M) + (classicalCalls + M) + 1) * bound +
        (classicalCalls + M) * (classicalCalls + M) * bound + (classicalCalls + M) := by
  by_cases hlen : r < (blocks padFirst y).length
  · refine (Finset.card_le_card fun v hv ↦ ?_).trans (card_pathSet_setKeyOut_le π coins y
      (flipX π seed classicalCalls M coins) _
      (fun cell s' ↦ (Finset.card_le_card fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hv).trans
          (card_programFlipSet_capacityKeyOut_le
          (truncate := rateDigest) (target := coinTailTarget π seed coins) (H := classicalCalls)
          hπ s' M cell)) r hr hlen s)
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, mem_pathSet_of_mem_flipHead (rateAgree_setKeyOut coins _ v) hy hv.2⟩
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ hv ↦ ?_)).trans_le
      (Nat.zero_le _)
    have := mem_pathSet_of_mem_flipHead (rateAgree_setKeyOut coins _ v) hy hv
    exact notMem_pathSet_of_length_le _ _ y (r := r) (by omega) 1 s this

/-- A flip head lies at good coins and at the label of a pool input's head block. -/
theorem exists_of_mem_flipHead {i : ℕ} {coins : Coins} {ℒ : Finset BitSlot}
    {s : HardwiredRegister RateBits CapacityBits Unit}
    (hs : s ∈ flipHead π seed classicalCalls M i coins ℒ) :
    FlipGood π seed coins ∧ ∃ y ∈ honestPool (coinSeeded 0 coins), ℒ = cellBits (headBlock y) := by
  obtain ⟨hgood, D, D', y, hy, hlab, -⟩ := hs
  have hp := batchInputs_subset_honestPool _ _ _ hy
  refine ⟨hgood, y, by rwa [honestPool_coinSeeded_seed coins seed 0] at hp, ?_⟩
  rw [← hlab, cellBitsAt_of_carries (carriesParameter_headBlock_of_mem seed coins hp)]

end flip

/-! ## The flip heads over the bits -/

section bits

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (classicalCalls M : ℕ)
  (baseBits : (s : bitsOf base) → ZMod 2)

/-- **The flip heads at bits**: the flip heads at the coins of the bits, at a fixed assignment
of the base. -/
def flipBitsHead (i : ℕ) (bits : BitSlot → ZMod 2) (ℒ : Finset BitSlot) :
    Set (HardwiredRegister RateBits CapacityBits Unit) :=
  flipHead π seed classicalCalls M i (toCoins (updateOn (bitsOf base) bits baseBits)) ℒ

/-- The kind of the source coin at a position of a path: `capacityKeyOut` at the positions
`3 r + 1`, `capacityKeyIn` otherwise. -/
def sourceKind (i : ℕ) : SpongeKind :=
  if i % 3 = 1 then .capacityKeyOut else .capacityKeyIn

/-- **The designated sources** of a label at a position `i` of a path: the bits of the coin of
the position's kind and round `i / 3` at the address of a capacity slot of the label, when
inside the label's capacity part. -/
noncomputable def flipSources (i : Fin (3 * maxRounds)) (ℒ : Finset BitSlot) :
    Finset (Finset BitSlot) :=
  ((capPart ℒ).image fun slot ↦ nameBits ⟨sourceKind i, (slot.1.2.1,
    ⟨i / 3, by have := i.isLt; omega⟩, slot.1.2.2.2)⟩).filter (· ⊆ capPart ℒ)

theorem subset_capPart_of_mem_flipSources {i : Fin (3 * maxRounds)} {ℒ : Finset BitSlot}
    {S : Finset BitSlot} (hS : S ∈ flipSources i ℒ) : S ⊆ capPart ℒ :=
  (Finset.mem_filter.1 hS).2

/-- The capacity coins of a pool input have their bits in the capacity part of the label of
its head block. -/
theorem nameBits_subset_capPart (L : SeededHashes) {input : HashInput}
    (hin : input ∈ honestPool L) {kind : SpongeKind} (hkind : kind ≠ .rateKey) {r : ℕ}
    (hr : r < maxRounds) :
    nameBits ⟨kind, coinIndexOf input r hr⟩ ⊆ capPart (cellBits (headBlock input)) := by
  intro slot hslot
  rw [mem_nameBits] at hslot
  rw [capPart, Finset.mem_filter]
  refine ⟨?_, by rw [hslot]; exact hkind⟩
  obtain ⟨domain, payload, hrange, hlen, rfl⟩ := exists_tweakable_of_mem_honestPool L hin
  rw [cellBits_headBlock_eq _ hrange hlen]
  refine ownBits_subset_slotBits _ _ ?_
  rw [mem_bitsOf, hslot]
  simpa only [coinIndexOf, slotFields_tweakableHashInput] using
    mem_ownCoins (hashDomainFields domain) _ kind ⟨r, hr⟩

theorem sourceKind_ne_rateKey (i : ℕ) : sourceKind i ≠ .rateKey := by
  unfold sourceKind
  split_ifs <;> decide

/-- **The designated sources of the label of a pool input's head block** are the bits of the
input's coin of the position's kind and round. -/
theorem flipSources_eq (L : SeededHashes) {input : HashInput} (hin : input ∈ honestPool L)
    (i : Fin (3 * maxRounds)) :
    flipSources i (cellBits (headBlock input)) =
      {nameBits ⟨sourceKind i, coinIndexOf input (i / 3) (by have := i.isLt; omega)⟩} := by
  have hslots : ∀ slot ∈ capPart (cellBits (headBlock input)),
      nameBits ⟨sourceKind i, (slot.1.2.1, ⟨i / 3, by have := i.isLt; omega⟩, slot.1.2.2.2)⟩ =
        nameBits ⟨sourceKind i, coinIndexOf input (i / 3) (by have := i.isLt; omega)⟩ := by
    intro slot hslot
    obtain ⟨kind, r, hr, -, hname⟩ := exists_coinIndexOf_of_mem_capPart L hin hslot
    rw [hname]
    rfl
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun S hS ↦ ?_⟩
  · obtain ⟨slot, hslot⟩ := nonempty_capPart_cellBits_headBlock L hin
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨slot, hslot, hslots slot hslot⟩, ?_⟩
    exact nameBits_subset_capPart L hin (sourceKind_ne_rateKey i) _
  · obtain ⟨slot, hslot, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hS).1
    exact hslots slot hslot

/-- A state of a flip head at bits has a designated source. -/
theorem flipSources_nonempty {i : Fin (3 * maxRounds)} {bits : BitSlot → ZMod 2}
    {ℒ : Finset BitSlot} {s : HardwiredRegister RateBits CapacityBits Unit}
    (hs : s ∈ flipBitsHead π seed classicalCalls M baseBits i bits ℒ) :
    (flipSources i ℒ).Nonempty := by
  obtain ⟨-, y, hy, rfl⟩ := exists_of_mem_flipHead hs
  rw [flipSources_eq _ hy i]
  exact Finset.singleton_nonempty _

open scoped Classical in
/-- **The tuples of a capacity coin's bits are no more than its values** satisfying a property
of the coins: the tuples spell the coin's values injectively, the coin being outside the base. -/
theorem card_tuples_le_card_values (name : CoinName) (hname : name.1 ≠ .rateKey)
    (P : Coins → Prop) (bits : BitSlot → ZMod 2) :
    (univ.filter fun t : (x : nameBits name) → ZMod 2 ↦
      P (toCoins (updateOn (bitsOf base) (updateOn (nameBits name) bits t) baseBits))).card ≤
      (univ.filter fun v : name.1.Val ↦
        P (Function.update (toCoins (updateOn (bitsOf base) bits baseBits)) name v)).card := by
  refine Finset.card_le_card_of_injOn
    (fun t ↦ toCoins (updateOn (bitsOf base) (updateOn (nameBits name) bits t) baseBits) name)
    (fun t ht ↦ ?_) (fun t _ t' _ h ↦ ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    rwa [← toCoins_updateOn_nameBits]
  · have key : ∀ (t : (x : nameBits name) → ZMod 2) (slot : nameBits name), t slot =
        name.1.bitOf (toCoins (updateOn (bitsOf base) (updateOn (nameBits name) bits t)
          baseBits) name) (Fin.cast (by rw [(mem_nameBits _ _).1 slot.2]) slot.1.2) := by
      intro t ⟨⟨name', j⟩, hslot⟩
      have hn : name' = name := (mem_nameBits _ _).1 hslot
      subst hn
      have hb : (⟨name', j⟩ : BitSlot) ∉ bitsOf base := fun hb ↦
        hname (kind_eq_rateKey_of_mem_base ((mem_bitsOf _ _).1 hb))
      have h1 := congrFun (coinBit_toCoins (updateOn (bitsOf base)
        (updateOn (nameBits name') bits t) baseBits)) ⟨name', j⟩
      rw [updateOn_apply_of_notMem _ _ _ hb, updateOn_apply_of_mem _ _ _ hslot] at h1
      exact h1.symm
    funext slot
    rw [key t slot, key t' slot]
    simp only at h
    rw [h]

/-- Updating the bits of a capacity coin keeps the rate coins. -/
theorem rateAgree_toCoins_updateOn_nameBits (name : CoinName) (hname : name.1 ≠ .rateKey)
    (bits : BitSlot → ZMod 2) (t : (x : nameBits name) → ZMod 2) :
    RateAgree (toCoins (updateOn (bitsOf base) bits baseBits))
      (toCoins (updateOn (bitsOf base) (updateOn (nameBits name) bits t) baseBits)) := by
  intro index
  rw [toCoins_updateOn_nameBits, Function.update_of_ne]
  intro h
  exact hname (congrArg Sigma.fst h).symm

/-- The bound on the values of a capacity coin putting a state into a flip head: the counts of
`card_flipHead_setKeyIn_le` and `card_flipHead_setKeyOut_le` together. -/
def flipCount (classicalCalls M bound : ℕ) : ℕ :=
  (classicalCalls + M + 1) * ((classicalCalls + M + 1) * (classicalCalls + M) +
      2 * (classicalCalls + M)) * bound +
    ((classicalCalls + M + 1) + (classicalCalls + M) * ((classicalCalls + M + 1) *
      (classicalCalls + M) + (classicalCalls + M) + 1) * bound +
      (classicalCalls + M) * (classicalCalls + M) * bound + (classicalCalls + M))

theorem card_val_sourceKind (i : ℕ) :
    Fintype.card (sourceKind i).Val = Fintype.card CapacityBits := by
  unfold sourceKind
  split_ifs <;> rfl

set_option maxRecDepth 100000 in
open scoped Classical in
/-- **The values of the designated source coin putting a state into a flip head are few.** -/
theorem card_flipHead_update_le {bound : ℕ} (hπ : GoodPermutation π bound) (coins : Coins)
    {y : HashInput} (hy : y ∈ honestPool (coinSeeded 0 coins)) (i r : ℕ) (hir : i / 3 = r)
    (hr : r < maxRounds) (kind : SpongeKind) (hk : kind = sourceKind i)
    (s : HardwiredRegister RateBits CapacityBits Unit) :
    (univ.filter fun v : kind.Val ↦ s ∈ flipHead π seed classicalCalls M i
      (Function.update coins ⟨kind, coinIndexOf y r hr⟩ v)
        (cellBits (headBlock y))).card ≤ flipCount classicalCalls M bound := by
  unfold sourceKind at hk
  split_ifs at hk with h
  · subst hk
    obtain rfl : i = 3 * r + 1 := by omega
    refine (card_flipHead_setKeyOut_le (seed := seed) (classicalCalls := classicalCalls) (M := M)
      hπ coins hy r hr s).trans ?_
    unfold flipCount
    omega
  · subst hk
    rcases (by omega : i = 3 * r ∨ i = 3 * r + 2) with rfl | rfl
    · refine (card_flipHead_setKeyIn_le (seed := seed) (classicalCalls := classicalCalls)
        (M := M) hπ coins hy r hr s).trans ?_
      unfold flipCount
      omega
    · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ hv ↦ ?_)).trans_le
        (Nat.zero_le _)
      rw [flipHead_rateKey] at hv
      exact hv

open scoped Classical in
/-- **The count `κ` of the program flips at a position**: for every label, state and bit
assignment, the fractions of the values of the designated sources putting the state into the
flip head sum to at most `flipCount / 2^512`. -/
theorem sum_flipSources_le {bound : ℕ} (hπ : GoodPermutation π bound) (i : Fin (3 * maxRounds))
    (ℒ : Finset BitSlot) (s : HardwiredRegister RateBits CapacityBits Unit)
    (bits : BitSlot → ZMod 2) :
    ∑ S ∈ flipSources i ℒ,
      ((univ.filter fun t : (x : S) → ZMod 2 ↦
        s ∈ flipBitsHead π seed classicalCalls M baseBits i (updateOn S bits t) ℒ).card :
          ℝ≥0∞) * (Fintype.card ((x : S) → ZMod 2) : ℝ≥0∞)⁻¹ ≤
      (flipCount classicalCalls M bound : ℝ≥0∞) * (Fintype.card CapacityBits : ℝ≥0∞)⁻¹ := by
  by_cases hex : ∃ S ∈ flipSources i ℒ, ∃ t : (x : S) → ZMod 2,
      s ∈ flipBitsHead π seed classicalCalls M baseBits i (updateOn S bits t) ℒ
  · obtain ⟨S₀, hS₀, t₀, hs₀⟩ := hex
    obtain ⟨-, y, hy, rfl⟩ := exists_of_mem_flipHead hs₀
    have hr : i / 3 < maxRounds := by have := i.isLt; omega
    rw [flipSources_eq _ hy i, Finset.mem_singleton] at hS₀
    subst hS₀
    rw [flipSources_eq _ hy i, Finset.sum_singleton, card_tuples_nameBits,
      card_val_sourceKind]
    refine mul_le_mul' ?_ le_rfl
    rw [coinSeeded_of_rateAgree (rateAgree_toCoins_updateOn_nameBits baseBits _
      (sourceKind_ne_rateKey i) bits _)] at hy
    exact_mod_cast (card_tuples_le_card_values baseBits _ (sourceKind_ne_rateKey i)
      (fun c ↦ s ∈ flipHead π seed classicalCalls M i c (cellBits (headBlock y))) bits).trans
        (card_flipHead_update_le π seed classicalCalls M hπ _ hy i (i / 3) rfl hr _ rfl s)
  · simp only [not_exists, not_and] at hex
    refine (Finset.sum_eq_zero fun S hS ↦ ?_).trans_le bot_le
    rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ ↦ hex S hS t)]
    simp

end bits

end leanSphincs.Quantum

end
