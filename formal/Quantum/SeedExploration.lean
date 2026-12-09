module

public import Quantum.PublicChains
public import Quantum.HitCounts

@[expose] public section

/-!
# Exploring the chains of all seeds

Slice S3 of `quantum-security/qrpm-design.md` (§7.5), part 16. The seed-fiber condition
`GoodPublicFibers P bound` of `Quantum/PublicChains.lean` is a statement about the chains of
**all** seeds at a public part: the explicit chain of every other derivation at every seed, and
the key derivation's cell at every seed. This file explores them at once, as an adaptive
exploration of the public permutation `φ = spongePerm keys inner` in the sense of
`Quantum/SeedStageFraction.lean`: the steps are the blocks of a derivation and a round in
round-major order (`stepOf domain round`), each block holding one step per seed
(`seedStep`), and the state entering a step is the step's seed's chain of the step's derivation
at the step's round, read off the history (`seedsNext`): round `0` enters at the seed's cell,
round `k + 1` at the slot of round `k` and the capacity of the previous round's image. The
later rounds of the key derivation, which it never reads, repeat its cell (never fresh, never
hit). The exploration records the explicit chains (`explore_seedsNext`), and under the
**distinct-slots condition** `DistinctSlots` (the slots pairwise distinct and distinct from
the hidden derivations' seed cells) a step's state is an earlier step's state only within one
block, when the two
seeds' previous positions agree (`seedsInput_eq_of_lt`): the chains of two seeds that have
**merged**.

**Status.** This file counts nothing yet: it names the exploration. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset

namespace leanSphincs.Quantum

variable [Params]

/-! ## The steps -/

/-- The number of seeds (a definition, not an abbreviation, so that no elaboration unfolds the
cardinality of the seeds). -/
@[irreducible] def seedCount : ℕ := Fintype.card MasterSeed

theorem seedCount_eq : seedCount = Fintype.card MasterSeed := by
  unfold seedCount
  rfl

theorem seedCount_pos : 0 < seedCount := by
  rw [seedCount_eq]
  exact Fintype.card_pos

/-- The seeds, enumerated. -/
noncomputable def seedOfIndex : Fin seedCount ≃ MasterSeed :=
  (finCongr seedCount_eq).trans (Fintype.equivFin MasterSeed).symm

/-- The step of a seed in a block: the blocks are consecutive, one step per seed. -/
def seedStep (block seedIndex : ℕ) : ℕ := block * seedCount + seedIndex

/-- The block of a step. -/
def stepBlock (t : ℕ) : ℕ := t / seedCount

/-- The index of the seed of a step. -/
def stepSeedIndex (t : ℕ) : ℕ := t % seedCount

theorem stepSeedIndex_lt (t : ℕ) : stepSeedIndex t < seedCount := Nat.mod_lt _ seedCount_pos

/-- The seed of a step. -/
noncomputable def stepSeed (t : ℕ) : MasterSeed := seedOfIndex ⟨stepSeedIndex t, stepSeedIndex_lt t⟩

theorem stepBlock_seedStep (block : ℕ) {seedIndex : ℕ} (h : seedIndex < seedCount) :
    stepBlock (seedStep block seedIndex) = block := by
  rw [stepBlock, seedStep, Nat.mul_comm, Nat.mul_add_div seedCount_pos, Nat.div_eq_of_lt h,
    Nat.add_zero]

theorem stepSeedIndex_seedStep (block : ℕ) {seedIndex : ℕ} (h : seedIndex < seedCount) :
    stepSeedIndex (seedStep block seedIndex) = seedIndex := by
  rw [stepSeedIndex, seedStep, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

theorem seedStep_stepBlock (t : ℕ) : seedStep (stepBlock t) (stepSeedIndex t) = t := by
  rw [seedStep, stepBlock, stepSeedIndex, Nat.mul_comm, Nat.div_add_mod]

theorem stepSeed_seedStep (block : ℕ) {seedIndex : ℕ} (h : seedIndex < seedCount) :
    stepSeed (seedStep block seedIndex) = seedOfIndex ⟨seedIndex, h⟩ := by
  rw [stepSeed]
  congr 1
  exact Fin.ext (stepSeedIndex_seedStep block h)

/-- A block's steps come after every earlier block's. -/
theorem seedStep_lt_seedStep {block block' : ℕ} (h : block < block') {seedIndex : ℕ}
    (hs : seedIndex < seedCount) (seedIndex' : ℕ) :
    seedStep block seedIndex < seedStep block' seedIndex' := by
  rw [seedStep, seedStep]
  calc block * seedCount + seedIndex < block * seedCount + seedCount := Nat.add_lt_add_left hs _
    _ = (block + 1) * seedCount := by ring
    _ ≤ block' * seedCount := Nat.mul_le_mul_right _ h
    _ ≤ block' * seedCount + seedIndex' := Nat.le_add_right _ _

/-- A step's block is its derivation's block of its round. -/
theorem stepOf_stepDomain_stepRound (block : ℕ) :
    stepOf (stepDomain block) (stepRound block) = block := by
  rw [stepOf, stepDomain, Equiv.symm_apply_apply, stepRound, Nat.mul_comm, Nat.mod_add_div]

/-- The number of steps: one per derivation, round and seed. -/
def seedSteps : ℕ := domainCount * derivationBlocks * seedCount

theorem stepBlock_lt_of_lt {t : ℕ} (ht : t < seedSteps) :
    stepBlock t < domainCount * derivationBlocks := by
  rw [stepBlock]
  rw [seedSteps, Nat.mul_comm] at ht
  exact Nat.div_lt_of_lt_mul ht

theorem stepRound_lt_of_lt {t : ℕ} (ht : t < seedSteps) :
    stepRound (stepBlock t) < derivationBlocks := by
  rw [stepRound]
  exact Nat.div_lt_of_lt_mul (stepBlock_lt_of_lt ht)

/-! ## The chains under a permutation -/

/-- **The chain of a derivation under a permutation**, given the output blocks of its rounds:
round `0` enters at the cell, round `k + 1` at `outputs k` and the capacity of round `k`'s
image. -/
def chainOf (φ : Equiv.Perm SpongeState) (cell : RateBits) (outputs : ℕ → RateBits) :
    ℕ → SpongeState
  | 0 => (cell, 0)
  | k + 1 => (outputs k, (φ (chainOf φ cell outputs k)).2)

/-- Under the decomposed permutation, the chain is the chain of the capacity keys. -/
theorem chainOf_spongePerm (keys : SpongeKeys RateBits CapacityBits)
    (inner : Equiv.Perm SpongeState) (cell : RateBits) (outputs : ℕ → RateBits) :
    ∀ k : ℕ, chainOf (spongePerm keys inner) cell outputs k = chainState keys inner cell outputs k
  | 0 => rfl
  | k + 1 => by
    rw [chainOf, chainState, chainOf_spongePerm keys inner cell outputs k, spongePerm_apply_round]

/-- The explicit chain of another derivation is its chain under the public permutation. -/
theorem otherChain_eq_chainOf (P : PublicTable) (seed : MasterSeed) (domain : OtherDomain)
    (k : ℕ) :
    otherChain P seed domain k =
      chainOf (spongePerm P.1 P.2.1) (stagedCell (publicParameter P) domain.1 seed)
        (slotOutputs P.2.2.2 domain) k := by
  rw [otherChain, chainOf_spongePerm]

/-- The explicit position of a round is the capacity of the chain's image. -/
theorem otherPosition_eq_chainOf (P : PublicTable) (seed : MasterSeed) (domain : OtherDomain)
    (k : ℕ) :
    otherPosition P seed domain k =
      (spongePerm P.1 P.2.1 (chainOf (spongePerm P.1 P.2.1)
        (stagedCell (publicParameter P) domain.1 seed) (slotOutputs P.2.2.2 domain) k)).2 := by
  rw [otherPosition, otherChain_eq_chainOf, spongePerm_apply_round]

theorem keysPosition_eq (P : PublicTable) (seed : MasterSeed) :
    keysPosition P seed =
      (spongePerm P.1 P.2.1 (stagedCell (publicParameter P) .keys seed, 0)).2 := by
  rw [keysPosition, spongePerm_apply_round]

/-! ## The exploration -/

/-- **The state entering a step**: the step's seed's chain of the step's derivation at the
step's round; the key derivation's later rounds repeat its cell. -/
noncomputable def seedsInput (φ : Equiv.Perm SpongeState) (parameter : PublicParameter)
    (slots : OtherSlots) (t : ℕ) : SpongeState :=
  if h : (stepDomain (stepBlock t)).1 = .keys then (stagedCell parameter .keys (stepSeed t), 0)
  else
    chainOf φ (stagedCell parameter (stepDomain (stepBlock t)).1 (stepSeed t))
      (slotOutputs slots ⟨(stepDomain (stepBlock t)).1, h, (stepDomain (stepBlock t)).2⟩)
      (stepRound (stepBlock t))

/-- **The next state from the history**, at a step `t` (the history's length, kept as a
parameter so that rewriting the length never re-elaborates the state): at round `0` the seed's
cell; at a later round of another derivation, the slot of the previous round and the capacity
of the previous round's image, recorded at the step of the same seed in the previous round's
block; at a later round of the key derivation, its cell again. -/
noncomputable def seedsNextAt (parameter : PublicParameter) (slots : OtherSlots) (t : ℕ)
    (history : List (SpongeState × SpongeState)) : SpongeState :=
  if h : (stepDomain (stepBlock t)).1 = .keys then (stagedCell parameter .keys (stepSeed t), 0)
  else if stepRound (stepBlock t) = 0 then
    (stagedCell parameter (stepDomain (stepBlock t)).1 (stepSeed t), 0)
  else
    (slotOutputs slots ⟨(stepDomain (stepBlock t)).1, h, (stepDomain (stepBlock t)).2⟩
        (stepRound (stepBlock t) - 1),
      (history.getD (seedStep (stepOf (stepDomain (stepBlock t)) (stepRound (stepBlock t) - 1))
        (stepSeedIndex t)) zeroPair).2.2)

/-- The next state from the history. -/
noncomputable def seedsNext (parameter : PublicParameter) (slots : OtherSlots)
    (history : List (SpongeState × SpongeState)) : SpongeState :=
  seedsNextAt parameter slots history.length history

theorem seedsNextAt_of_keys (parameter : PublicParameter) (slots : OtherSlots) {t : ℕ}
    (h : (stepDomain (stepBlock t)).1 = .keys) (history : List (SpongeState × SpongeState)) :
    seedsNextAt parameter slots t history = (stagedCell parameter .keys (stepSeed t), 0) := by
  rw [seedsNextAt, dite_eq_left h]

theorem seedsNextAt_of_round_zero (parameter : PublicParameter) (slots : OtherSlots) {t : ℕ}
    (h : ¬ (stepDomain (stepBlock t)).1 = .keys) (hround : stepRound (stepBlock t) = 0)
    (history : List (SpongeState × SpongeState)) :
    seedsNextAt parameter slots t history =
      (stagedCell parameter (stepDomain (stepBlock t)).1 (stepSeed t), 0) := by
  rw [seedsNextAt, dite_eq_right h, ite_eq_left hround]

theorem seedsNextAt_of_round_succ (parameter : PublicParameter) (slots : OtherSlots) {t : ℕ}
    (h : ¬ (stepDomain (stepBlock t)).1 = .keys) {round : ℕ}
    (hround : stepRound (stepBlock t) = round + 1) (history : List (SpongeState × SpongeState)) :
    seedsNextAt parameter slots t history =
      (slotOutputs slots ⟨(stepDomain (stepBlock t)).1, h, (stepDomain (stepBlock t)).2⟩ round,
        (history.getD (seedStep (stepOf (stepDomain (stepBlock t)) round) (stepSeedIndex t))
          zeroPair).2.2) := by
  rw [seedsNextAt, dite_eq_right h, ite_eq_right (by omega), hround, Nat.add_sub_cancel]

/-- The step of the same seed in the previous round's block comes before. -/
theorem seedStep_previous_lt (t : ℕ) {round : ℕ}
    (hround : stepRound (stepBlock t) = round + 1) :
    seedStep (stepOf (stepDomain (stepBlock t)) round) (stepSeedIndex t) < t := by
  conv_rhs => rw [← seedStep_stepBlock t]
  refine seedStep_lt_seedStep ?_ (stepSeedIndex_lt t) _
  conv_rhs => rw [← stepOf_stepDomain_stepRound (stepBlock t), hround]
  rw [stepOf, stepOf]
  have := domainCount_pos
  nlinarith

/-- The next state from the recorded chains is the chain's state. -/
theorem seedsNext_map_range (φ : Equiv.Perm SpongeState) (parameter : PublicParameter)
    (slots : OtherSlots) (t : ℕ) :
    seedsNext parameter slots ((List.range t).map fun u ↦
      (seedsInput φ parameter slots u, φ (seedsInput φ parameter slots u))) =
      seedsInput φ parameter slots t := by
  have hlength : ((List.range t).map fun u ↦
      (seedsInput φ parameter slots u, φ (seedsInput φ parameter slots u))).length = t := by
    rw [List.length_map, List.length_range]
  rw [seedsNext, hlength]
  by_cases hkeys : (stepDomain (stepBlock t)).1 = .keys
  · rw [seedsNextAt_of_keys _ _ hkeys, seedsInput, dite_eq_left hkeys]
  · rw [seedsInput, dite_eq_right hkeys]
    rcases Nat.eq_zero_or_pos (stepRound (stepBlock t)) with hround | hround
    · rw [seedsNextAt_of_round_zero _ _ hkeys hround, hround, chainOf]
    · obtain ⟨round, hround'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hround)
      have hlt := seedStep_previous_lt t hround'
      rw [seedsNextAt_of_round_succ _ _ hkeys hround', getD_map_range_of_lt _ _ hlt, hround',
        chainOf]
      have hinput : seedsInput φ parameter slots
          (seedStep (stepOf (stepDomain (stepBlock t)) round) (stepSeedIndex t)) =
          chainOf φ (stagedCell parameter (stepDomain (stepBlock t)).1 (stepSeed t))
            (slotOutputs slots ⟨(stepDomain (stepBlock t)).1, hkeys, (stepDomain (stepBlock t)).2⟩)
            round := by
        have h1 := stepBlock_seedStep (stepOf (stepDomain (stepBlock t)) round) (stepSeedIndex_lt t)
        have h2 : stepDomain (stepBlock (seedStep (stepOf (stepDomain (stepBlock t)) round)
            (stepSeedIndex t))) = stepDomain (stepBlock t) := by
          rw [h1, stepDomain_stepOf]
        have h3 : stepRound (stepBlock (seedStep (stepOf (stepDomain (stepBlock t)) round)
            (stepSeedIndex t))) = round := by
          rw [h1, stepRound_stepOf]
        have h4 : stepSeed (seedStep (stepOf (stepDomain (stepBlock t)) round) (stepSeedIndex t)) =
            stepSeed t := by
          rw [stepSeed_seedStep _ (stepSeedIndex_lt t)]
          rfl
        unfold seedsInput
        simp only [h2, h3, h4, dite_eq_right hkeys]
      rw [hinput]

/-- **The exploration records the chains of all seeds.** -/
theorem explore_seedsNext (φ : Equiv.Perm SpongeState) (parameter : PublicParameter)
    (slots : OtherSlots) :
    ∀ t : ℕ, explore (seedsNext parameter slots) φ t =
      (List.range t).map fun u ↦
        (seedsInput φ parameter slots u, φ (seedsInput φ parameter slots u))
  | 0 => rfl
  | t + 1 => by
    rw [explore, explore_seedsNext φ parameter slots t, seedsNext_map_range, List.range_succ,
      List.map_append, List.map_singleton]

theorem seedsNext_explore (φ : Equiv.Perm SpongeState) (parameter : PublicParameter)
    (slots : OtherSlots) (t : ℕ) :
    seedsNext parameter slots (explore (seedsNext parameter slots) φ t) =
      seedsInput φ parameter slots t := by
  rw [explore_seedsNext, seedsNext_map_range]

theorem mem_inputs_explore_seedsNext (φ : Equiv.Perm SpongeState) (parameter : PublicParameter)
    (slots : OtherSlots) (t : ℕ) {x : SpongeState} :
    x ∈ inputs (explore (seedsNext parameter slots) φ t) ↔
      ∃ u < t, x = seedsInput φ parameter slots u := by
  rw [mem_inputs, explore_seedsNext]
  constructor
  · rintro ⟨pair, hpair, rfl⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hpair
    exact ⟨u, List.mem_range.1 hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩, rfl⟩

end leanSphincs.Quantum

namespace leanSphincs.Quantum

variable [Params]

/-! ## The shape of a step's state -/

/-- A seed cell determines its seed. -/
theorem seedOf_stagedCell (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) : seedOf (stagedCell parameter domain seed) = seed :=
  seedOf_padBlock_keygenHashInput _ _ _ _

/-- The seed cells of distinct derivations or seeds are distinct. -/
theorem stagedCell_eq_iff (parameter : PublicParameter) {domain domain' : KeygenDomain}
    {seed seed' : MasterSeed} :
    stagedCell parameter domain seed = stagedCell parameter domain' seed' ↔
      domain = domain' ∧ seed = seed' := by
  constructor
  · intro h
    have hseed : seed = seed' := by
      rw [← seedOf_stagedCell parameter domain seed, h, seedOf_stagedCell]
    subst hseed
    exact ⟨stagedCell_injective parameter seed h, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A step is **cell-shaped** when its derivation is the key derivation or its round is `0`:
its state is its seed's cell. -/
def CellStep (t : ℕ) : Prop :=
  (stepDomain (stepBlock t)).1 = .keys ∨ stepRound (stepBlock t) = 0

theorem seedsInput_of_cellStep (φ : Equiv.Perm SpongeState) (parameter : PublicParameter)
    (slots : OtherSlots) {t : ℕ} (h : CellStep t) :
    seedsInput φ parameter slots t =
      (stagedCell parameter (stepDomain (stepBlock t)).1 (stepSeed t), 0) := by
  rw [seedsInput]
  by_cases hkeys : (stepDomain (stepBlock t)).1 = .keys
  · rw [dite_eq_left hkeys, hkeys]
  · rw [dite_eq_right hkeys, h.resolve_left hkeys, chainOf]

/-- The step of the same seed in the previous round's block. -/
noncomputable def previousStep (t : ℕ) : ℕ :=
  seedStep (stepOf (stepDomain (stepBlock t)) (stepRound (stepBlock t) - 1)) (stepSeedIndex t)

theorem previousStep_eq {t round : ℕ} (hround : stepRound (stepBlock t) = round + 1) :
    previousStep t = seedStep (stepOf (stepDomain (stepBlock t)) round) (stepSeedIndex t) := by
  rw [previousStep, hround, Nat.add_sub_cancel]

theorem previousStep_lt {t : ℕ} (h : stepRound (stepBlock t) ≠ 0) : previousStep t < t := by
  obtain ⟨round, hround⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [previousStep_eq hround]
  exact seedStep_previous_lt t hround

/-- A step that is not cell-shaped enters at the slot of the previous round and the capacity of
the previous step's image. -/
theorem seedsInput_of_not_cellStep (φ : Equiv.Perm SpongeState) (parameter : PublicParameter)
    (slots : OtherSlots) {t : ℕ} (h : ¬ CellStep t) :
    seedsInput φ parameter slots t =
      (slotOutputs slots ⟨(stepDomain (stepBlock t)).1, fun hkeys ↦ h (Or.inl hkeys),
          (stepDomain (stepBlock t)).2⟩ (stepRound (stepBlock t) - 1),
        (φ (seedsInput φ parameter slots (previousStep t))).2) := by
  have hkeys : ¬ (stepDomain (stepBlock t)).1 = .keys := fun hkeys ↦ h (Or.inl hkeys)
  have hround : stepRound (stepBlock t) ≠ 0 := fun hround ↦ h (Or.inr hround)
  have hmap := seedsNext_map_range φ parameter slots t
  rw [← hmap, seedsNext, List.length_map, List.length_range]
  obtain ⟨round, hround'⟩ := Nat.exists_eq_succ_of_ne_zero hround
  have hsub : stepRound (stepBlock t) - 1 = round := by omega
  rw [seedsNextAt_of_round_succ _ _ hkeys hround', previousStep_eq hround',
    getD_map_range_of_lt _ _ (seedStep_previous_lt t hround')]
  simp only [hsub]

/-- Within a block the seeds are the steps' seeds, bijectively. -/
theorem stepSeed_injective_of_block {u t : ℕ} (hblock : stepBlock u = stepBlock t)
    (hseed : stepSeed u = stepSeed t) : u = t := by
  have h : stepSeedIndex u = stepSeedIndex t := by
    have := seedOfIndex.injective hseed
    exact Fin.mk.inj this
  rw [← seedStep_stepBlock u, ← seedStep_stepBlock t, hblock, h]

/-- **The distinct-slots condition**: the slots are pairwise distinct over the rounds and
derivations, and distinct from every seed cell at the parameter. -/
def DistinctSlots (parameter : PublicParameter) (slots : OtherSlots) : Prop :=
  Function.Injective (fun pair : Fin derivationBlocks × OtherDomain ↦ slots pair.1 pair.2) ∧
    ∀ (k : Fin derivationBlocks) (domain : OtherDomain) (domain' : HiddenDomain)
      (seed : MasterSeed), slots k domain ≠ stagedCell parameter domain'.1 seed

/-- The block of a cell-shaped step that is no key derivation step is a round-`0` block, the
first of its derivation. -/
theorem stepBlock_le_of_cellStep {t : ℕ} (h : CellStep t) (u : ℕ)
    (hdomain : stepDomain (stepBlock u) = stepDomain (stepBlock t))
    (hkeys : (stepDomain (stepBlock t)).1 ≠ .keys) :
    stepBlock t ≤ stepBlock u := by
  have hround : stepRound (stepBlock t) = 0 := h.resolve_left hkeys
  rw [← stepOf_stepDomain_stepRound (stepBlock t), ← stepOf_stepDomain_stepRound (stepBlock u),
    hdomain, hround, stepOf, stepOf]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right domainCount (Nat.zero_le _)) _

/-- **An earlier step with the same state.** Under the distinct-slots condition, if a step `t`
that is not cell-shaped has the state of an earlier step `u`, then `u` is in the same block and
the two steps' previous positions agree (the two seeds' chains have merged); a cell-shaped step
of a derivation other than the key derivation has the state of no earlier step; and a
cell-shaped step of the key derivation has the state of an earlier step of the same seed only. -/
theorem seedsInput_eq_of_lt (φ : Equiv.Perm SpongeState) {parameter : PublicParameter}
    {slots : OtherSlots} (hdistinct : DistinctSlots parameter slots) {u t : ℕ} (hut : u < t)
    (ht : t < seedSteps) (hu : u < seedSteps)
    (h : seedsInput φ parameter slots u = seedsInput φ parameter slots t) :
    (¬ CellStep t ∧ ¬ CellStep u ∧ stepBlock u = stepBlock t ∧
      (φ (seedsInput φ parameter slots (previousStep u))).2 =
        (φ (seedsInput φ parameter slots (previousStep t))).2) ∨
    ((stepDomain (stepBlock t)).1 = .keys ∧ stepRound (stepBlock t) ≠ 0 ∧
      (stepDomain (stepBlock u)).1 = .keys ∧ stepSeed u = stepSeed t) := by
  by_cases hct : CellStep t
  · rw [seedsInput_of_cellStep φ parameter slots hct] at h
    by_cases hcu : CellStep u
    · rw [seedsInput_of_cellStep φ parameter slots hcu, Prod.mk.injEq, stagedCell_eq_iff] at h
      obtain ⟨⟨hdomain, hseed⟩, -⟩ := h
      have hdomain' : stepDomain (stepBlock u) = stepDomain (stepBlock t) := Subtype.ext hdomain
      by_cases hkeys : (stepDomain (stepBlock t)).1 = .keys
      · refine Or.inr ⟨hkeys, fun hround ↦ ?_, hdomain.trans hkeys, hseed⟩
        -- round `0` of the key derivation: the block is the first of all, so `u` is in it too
        have hblock : stepBlock t ≤ stepBlock u := by
          rw [← stepOf_stepDomain_stepRound (stepBlock t),
            ← stepOf_stepDomain_stepRound (stepBlock u), hdomain', hround, stepOf, stepOf]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right domainCount (Nat.zero_le _)) _
        have hblock' : stepBlock u ≤ stepBlock t := Nat.div_le_div_right hut.le
        exact absurd (stepSeed_injective_of_block (Nat.le_antisymm hblock' hblock) hseed)
          (Nat.ne_of_lt hut)
      · exfalso
        have hblock : stepBlock t ≤ stepBlock u := stepBlock_le_of_cellStep hct u hdomain' hkeys
        have hblock' : stepBlock u ≤ stepBlock t := Nat.div_le_div_right hut.le
        exact absurd (stepSeed_injective_of_block (Nat.le_antisymm hblock' hblock) hseed)
          (Nat.ne_of_lt hut)
    · rw [seedsInput_of_not_cellStep φ parameter slots hcu, Prod.mk.injEq] at h
      exfalso
      have hround : stepRound (stepBlock u) - 1 < derivationBlocks :=
        lt_of_le_of_lt (Nat.sub_le _ _) (stepRound_lt_of_lt hu)
      rw [slotOutputs_of_lt _ _ hround] at h
      exact hdistinct.2 _ _ (stepDomain (stepBlock t)) _ h.1
  · rw [seedsInput_of_not_cellStep φ parameter slots hct] at h
    by_cases hcu : CellStep u
    · rw [seedsInput_of_cellStep φ parameter slots hcu, Prod.mk.injEq] at h
      exfalso
      have hround : stepRound (stepBlock t) - 1 < derivationBlocks :=
        lt_of_le_of_lt (Nat.sub_le _ _) (stepRound_lt_of_lt ht)
      rw [slotOutputs_of_lt _ _ hround] at h
      exact hdistinct.2 _ _ (stepDomain (stepBlock u)) _ h.1.symm
    · rw [seedsInput_of_not_cellStep φ parameter slots hcu, Prod.mk.injEq] at h
      have hroundt : stepRound (stepBlock t) - 1 < derivationBlocks :=
        lt_of_le_of_lt (Nat.sub_le _ _) (stepRound_lt_of_lt ht)
      have hroundu : stepRound (stepBlock u) - 1 < derivationBlocks :=
        lt_of_le_of_lt (Nat.sub_le _ _) (stepRound_lt_of_lt hu)
      rw [slotOutputs_of_lt _ _ hroundu, slotOutputs_of_lt _ _ hroundt] at h
      have hpair : ((⟨stepRound (stepBlock u) - 1, hroundu⟩,
          ⟨(stepDomain (stepBlock u)).1, fun hk ↦ hcu (Or.inl hk), (stepDomain (stepBlock u)).2⟩) :
            Fin derivationBlocks × OtherDomain) =
          (⟨stepRound (stepBlock t) - 1, hroundt⟩,
            ⟨(stepDomain (stepBlock t)).1, fun hk ↦ hct (Or.inl hk),
              (stepDomain (stepBlock t)).2⟩) :=
        hdistinct.1 h.1
      rw [Prod.mk.injEq] at hpair
      obtain ⟨hround, hdomain⟩ := hpair
      have hblock : stepBlock u = stepBlock t := by
        rw [← stepOf_stepDomain_stepRound (stepBlock u),
          ← stepOf_stepDomain_stepRound (stepBlock t)]
        have hdomain' : stepDomain (stepBlock u) = stepDomain (stepBlock t) :=
          Subtype.ext (congrArg (fun d : OtherDomain ↦ d.1) hdomain)
        have hround' : stepRound (stepBlock u) = stepRound (stepBlock t) := by
          have hu0 : stepRound (stepBlock u) ≠ 0 := fun h0 ↦ hcu (Or.inr h0)
          have ht0 : stepRound (stepBlock t) ≠ 0 := fun h0 ↦ hct (Or.inr h0)
          have := Fin.mk.inj hround
          omega
        rw [hdomain', hround']
      exact Or.inl ⟨hct, hcu, hblock, h.2⟩

end leanSphincs.Quantum
