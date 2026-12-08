module

public import Quantum.KeygenPrfFraction

@[expose] public section

/-!
# The seed fibers of the hidden positions

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7.5), part 12. The lazy challenger's
signing makes digest calls whose cells depend on the message the adversary chooses after seeing
the public part, so whether a digest call's round reads `rateKey` at a hidden position of the
seed stage cannot be an event on the table counted uniformly over the messages. It is an event
on the **seed**, the hidden coordinate of the seed stage: at a fixed public part `P`, the hidden
positions are functions of the seed (`seedPosition P seed domain k`), and a digest call's round
capacity is a function of the public part alone (its one block is absorbed on the zero state,
and the capacity keys and the inner permutation are public). So the seeds at which the call reads
a hidden position are those in the **seed fibers** of its capacity (`seedFiber P domain k y`,
the seeds sending round `k` of a derivation to `y`), and the **seed-fiber condition**
`GoodSeedFibers P bound` (no fiber larger than `bound`) bounds them by `chainSteps · bound`
(`card_filter_badOneBlock_le`, `card_filter_badDigest_le`), whatever the message.

The fraction of public parts failing the condition is not counted here; the design note
(§7.5) expects `bound = 2`, failing for about a `2^-207` fraction.

**Status.** This file states no security bound: it counts seeds. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

namespace leanSphincs.Quantum

variable [Params]

/-! ## The hidden positions as functions of the seed -/

/-- The table of a public part and a seed. -/
noncomputable def tableOf (P : PublicTable) (seed : MasterSeed) : SlottedTable :=
  seedReparam.symm (P, seed)

theorem seedReparam_tableOf (P : PublicTable) (seed : MasterSeed) :
    seedReparam (tableOf P seed) = (P, seed) :=
  Equiv.apply_symm_apply _ _

theorem tableOf_seed (P : PublicTable) (seed : MasterSeed) : (tableOf P seed).1.2.2 = seed := by
  rw [← seedReparam_snd, seedReparam_tableOf]

theorem tableOf_capacityKeyIn (P : PublicTable) (seed : MasterSeed) :
    (tableOf P seed).1.1.capacityKeyIn = P.1.capacityKeyIn := by
  rw [← seedStage_capacityKeyIn]
  have h := congrArg (fun pair : PublicTable × MasterSeed ↦ pair.1.1.capacityKeyIn)
    (seedReparam_tableOf P seed)
  rw [seedReparam_fst] at h
  exact h

theorem tableOf_capacityKeyOut (P : PublicTable) (seed : MasterSeed) :
    (tableOf P seed).1.1.capacityKeyOut = P.1.capacityKeyOut := by
  rw [← seedStage_capacityKeyOut]
  have h := congrArg (fun pair : PublicTable × MasterSeed ↦ pair.1.1.capacityKeyOut)
    (seedReparam_tableOf P seed)
  rw [seedReparam_fst] at h
  exact h

theorem tableOf_inner (P : PublicTable) (seed : MasterSeed) :
    (tableOf P seed).1.2.1 = P.2.1 := by
  rw [← seedStage_inner]
  have h := congrArg (fun pair : PublicTable × MasterSeed ↦ pair.1.2.1) (seedReparam_tableOf P seed)
  rw [seedReparam_fst] at h
  exact h

/-- **The hidden position of a round of a hidden derivation**, at a public part and a seed. -/
noncomputable def seedPosition (P : PublicTable) (seed : MasterSeed) (domain : HiddenDomain)
    (k : Fin derivationBlocks) : CapacityBits :=
  hiddenPosition (tableOf P seed) domain.1 k.val

/-- **The seed fiber** of a capacity: the seeds sending round `k` of a hidden derivation to it. -/
noncomputable def seedFiber (P : PublicTable) (domain : HiddenDomain) (k : Fin derivationBlocks)
    (y : CapacityBits) : Finset MasterSeed :=
  univ.filter fun seed ↦ seedPosition P seed domain k = y

/-- **The seed-fiber condition** at a bound: no capacity is a hidden position of a given round
of a given derivation for more than `bound` seeds. -/
def GoodSeedFibers (P : PublicTable) (bound : ℕ) : Prop :=
  ∀ (domain : HiddenDomain) (k : Fin derivationBlocks) (y : CapacityBits),
    #(seedFiber P domain k y) ≤ bound

/-! ## The seeds at which a capacity is hidden -/

open scoped Classical in
/-- **Under the seed-fiber condition, a capacity is a hidden position for at most
`chainSteps · bound` seeds.** -/
theorem card_filter_hidden_le {P : PublicTable} {bound : ℕ} (hgood : GoodSeedFibers P bound)
    (y : CapacityBits) :
    #(univ.filter fun seed : MasterSeed ↦ ¬ NotHidden (tableOf P seed) y) ≤ chainSteps * bound := by
  have h := card_filter_exists_le (K := MasterSeed)
    (univ : Finset (HiddenDomain × Fin derivationBlocks))
    (fun pair seed ↦ seedPosition P seed pair.1 pair.2 = y)
    (fun seed ↦ ¬ NotHidden (tableOf P seed) y) fun seed hseed ↦ by
      rw [NotHidden] at hseed
      push Not at hseed
      obtain ⟨domain, k, hk⟩ := hseed
      exact ⟨(domain, k), mem_univ _, hk⟩
  refine h.trans ?_
  calc (∑ pair : HiddenDomain × Fin derivationBlocks,
        #(univ.filter fun seed ↦ seedPosition P seed pair.1 pair.2 = y))
      ≤ ∑ _pair : HiddenDomain × Fin derivationBlocks, bound :=
        sum_le_sum fun pair _ ↦ hgood pair.1 pair.2 y
    _ = chainSteps * bound := by
        rw [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin]

/-- The one round of a one-block Keccak-256 call reads `rateKey` at the capacity of its padded
block entered on the zero state. -/
theorem roundCapacities_one_block (keys : SpongeKeys RateBits CapacityBits)
    (inner : Equiv.Perm SpongeState) {input : HashInput} (hlength : input.length < rate) :
    roundCapacities keys inner 0 (blocks padFirst input) =
      [roundCapacity keys inner (blockBits (padBlock padFirst input), 0)] := by
  rw [blocks_of_lt _ _ hlength, roundCapacities, roundCapacities, Prod.fst_zero, Prod.snd_zero,
    zero_add]

/-- **The capacity a one-block call reads is a function of the public part**: the capacity keys
and the inner permutation are the public part's. -/
theorem roundCapacity_tableOf (P : PublicTable) (seed : MasterSeed) (state : SpongeState) :
    roundCapacity (tableOf P seed).1.1 (tableOf P seed).1.2.1 state =
      roundCapacity P.1 P.2.1 state := by
  rw [tableOf_inner]
  exact roundCapacity_eq_of_keys (tableOf_capacityKeyIn P seed) (tableOf_capacityKeyOut P seed)
    _ _

open scoped Classical in
/-- **A one-block Keccak-256 call reads a hidden position for at most `chainSteps · bound`
seeds**, under the seed-fiber condition. -/
theorem card_filter_badOneBlock_le {P : PublicTable} {bound : ℕ} (hgood : GoodSeedFibers P bound)
    {input : HashInput} (hlength : input.length < rate) :
    #(univ.filter fun seed : MasterSeed ↦
      ¬ ∀ capacity ∈ roundCapacities (tableOf P seed).1.1 (tableOf P seed).1.2.1 0
        (blocks padFirst input), NotHidden (tableOf P seed) capacity) ≤
      chainSteps * bound := by
  refine (card_filter_le_card_filter_of_imp _
    (fun seed : MasterSeed ↦
      ¬ NotHidden (tableOf P seed)
        (roundCapacity P.1 P.2.1 (blockBits (padBlock padFirst input), 0)))
    fun seed h ↦ ?_).trans (card_filter_hidden_le hgood _)
  intro hnot
  refine h fun capacity hcapacity ↦ ?_
  rw [roundCapacities_one_block _ _ hlength, List.mem_singleton,
    roundCapacity_tableOf] at hcapacity
  exact hcapacity ▸ hnot

open scoped Classical in
/-- **A digest call reads a hidden position for at most `chainSteps · bound` seeds**, for every
parameter, root, message and randomness: the digest call is one block. -/
theorem card_filter_badDigest_le {P : PublicTable} {bound : ℕ} (hgood : GoodSeedFibers P bound)
    (parameter : PublicParameter) (root : Digest) (message : Message) (randomness : Randomness) :
    #(univ.filter fun seed : MasterSeed ↦
      ¬ ∀ capacity ∈ roundCapacities (tableOf P seed).1.1 (tableOf P seed).1.2.1 0
        (blocks padFirst (messageDigestInput parameter root message randomness)),
        NotHidden (tableOf P seed) capacity) ≤
      chainSteps * bound :=
  card_filter_badOneBlock_le hgood (input := messageDigestInput parameter root message randomness)
    (by rw [length_messageDigestInput, hashBytes_eq]; decide)

end leanSphincs.Quantum
