module

public import Quantum.SeedFibers

@[expose] public section

/-!
# The hidden positions as explicit chains of the public part

Slice S3 of `quantum-security/qrpm-design.md` (§7.5), part 15. The seed fibers of
`Quantum/SeedFibers.lean` are defined through the table of a public part and a seed
(`seedPosition P seed domain k = hiddenPosition (tableOf P seed) domain k`), whose permutation
carries the slots back into the hidden positions and so depends on the seed in a way that no
count over the public part can follow. On the good set of the seed stage the positions are
**explicit chains of the public part**: a derivation's chain enters round `0` at its cell
`(stagedCell (publicParameter P) domain seed, 0)`, and round `k + 1` at the slot of round `k`
(for the key derivation: at the key slot after round `0`, and at the sponge round of the public
keys after the later rounds, whose `rateKey` the stage does not move), with the capacity read in
round `k` as `roundCapacity` of the public capacity keys and inner permutation
(`publicChain`, `publicPosition`). The agreement `seedPosition_eq_publicPosition` holds at every
seed whose table is in the good set, since there the slots hold the honest outputs and `rateKey`
is unchanged off the hidden positions (`StagesInvariant`), and it lets the fiber condition be
counted over the public part alone (the seeds whose table is outside the good set are counted
separately: `card_filter_hidden_le_public`).

**Status.** This file states no security bound: it rewrites the hidden positions. No theorem
concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.Quantum

variable [Params]

/-! ## The staged table of a public part and a seed -/

/-- The seed stage of the table of a public part and a seed is their split. -/
theorem seedStage_tableOf (P : PublicTable) (seed : MasterSeed) :
    seedStage (tableOf P seed) = seedSplit.symm (P, seed) := by
  rw [Equiv.eq_symm_apply]
  exact seedReparam_tableOf P seed

theorem tableOf_stagedKeys (P : PublicTable) (seed : MasterSeed) :
    (seedStage (tableOf P seed)).1.1 = P.1 := by
  rw [seedStage_tableOf]
  rfl

theorem tableOf_stagedInner (P : PublicTable) (seed : MasterSeed) :
    (seedStage (tableOf P seed)).1.2.1 = P.2.1 := by
  rw [seedStage_tableOf]
  rfl

theorem tableOf_stagedSeed (P : PublicTable) (seed : MasterSeed) :
    (seedStage (tableOf P seed)).1.2.2 = seed := by
  rw [seedStage_tableOf]
  rfl

theorem tableOf_keySlot (P : PublicTable) (seed : MasterSeed) :
    (seedStage (tableOf P seed)).2.1 = P.2.2.1 := by
  rw [seedStage_tableOf]
  rfl

theorem tableOf_otherSlots (P : PublicTable) (seed : MasterSeed) :
    (seedStage (tableOf P seed)).2.2 = P.2.2.2 := by
  rw [seedStage_tableOf]
  rfl

/-- The parameter of the table of a public part and a seed is the public part's. -/
theorem tableOf_parameter (P : PublicTable) (seed : MasterSeed) :
    (decomposedTable (tableOf P seed).1).parameter = publicParameter P := by
  rw [publicParameter, ← tableOf_keySlot, seedStage_keySlot, slotParameter_honestOutput]

/-- The cell of a derivation at the table of a public part and a seed is its staged cell at the
public parameter. -/
theorem tableOf_seedCell (P : PublicTable) (seed : MasterSeed) (domain : KeygenDomain) :
    (decomposedTable (tableOf P seed).1).seedCell domain =
      stagedCell (publicParameter P) domain seed := by
  rw [HonestTable.seedCell_eq_stagedCell, tableOf_parameter, decomposedTable_seed, tableOf_seed]

theorem stagedParameter_of_ne (parameter : PublicParameter) {domain : KeygenDomain}
    (h : domain ≠ .keys) : stagedParameter parameter domain = parameter := by
  cases domain with
  | keys => exact absurd rfl h
  | _ => rfl

/-! ## The explicit chains -/

/-- **The chain of the key derivation** at a public part and a seed: round `0` at the seed's
cell, round `1` at the key slot and the capacity round `0` read, the later rounds the sponge
rounds of the public keys. -/
def keysChain (P : PublicTable) (seed : MasterSeed) : ℕ → SpongeState
  | 0 => (stagedCell (publicParameter P) .keys seed, 0)
  | 1 => (P.2.2.1, roundCapacity P.1 P.2.1 (stagedCell (publicParameter P) .keys seed, 0))
  | k + 2 => spongePerm P.1 P.2.1 (keysChain P seed (k + 1))

/-- **The chain of another derivation** at a public part and a seed: round `0` at the seed's
cell, round `k + 1` at the slot of round `k`. -/
def otherChain (P : PublicTable) (seed : MasterSeed) (domain : OtherDomain) (k : ℕ) :
    SpongeState :=
  chainState P.1 P.2.1 (stagedCell (publicParameter P) domain.1 seed)
    (slotOutputs P.2.2.2 domain) k

/-- **The chain of a hidden derivation** at a public part and a seed: the state entering round
`k`. -/
def publicChain (P : PublicTable) (seed : MasterSeed) (domain : HiddenDomain) (k : ℕ) :
    SpongeState :=
  if h : domain.1 = .keys then keysChain P seed k
  else otherChain P seed ⟨domain.1, h, domain.2⟩ k

/-- **The hidden position of a round, explicitly**: the capacity round `k` of the chain reads. -/
def publicPosition (P : PublicTable) (seed : MasterSeed) (domain : HiddenDomain) (k : ℕ) :
    CapacityBits :=
  roundCapacity P.1 P.2.1 (publicChain P seed domain k)

/-! ## Agreement on the good set -/

section good

variable {P : PublicTable} {seed : MasterSeed} (hgood : GoodSeedStage (tableOf P seed))
include hgood

/-- On the good set, the chain of another derivation under the table's permutation is the
explicit chain. -/
theorem iterate_eq_otherChain (domain : OtherDomain) (k : Fin derivationBlocks) :
    (spongePerm (tableOf P seed).1.1 (tableOf P seed).1.2.1)^[k.val]
        ((decomposedTable (tableOf P seed).1).seedCell domain.1, 0) =
      otherChain P seed domain k.val := by
  rw [otherChain,
    chainState_eq_of_keys (keys := (tableOf P seed).1.1) (keys' := P.1)
      (tableOf_capacityKeyIn P seed).symm (tableOf_capacityKeyOut P seed).symm,
    ← tableOf_inner, ← tableOf_seedCell]
  refine (chainState_iterate _ _ _ _ k.val fun j hj ↦ ?_).symm
  have hjd : j < derivationBlocks := hj.trans k.isLt
  rw [slotOutputs_of_lt _ _ hjd, ← tableOf_otherSlots P seed,
    seedStage_otherSlot hgood domain ⟨j, hjd⟩]
  rfl

/-- On the good set, the chain of the key derivation under the table's permutation is the
explicit chain: round `1` enters at the key slot, and the later rounds read `rateKey` at
positions the stage does not move. -/
theorem iterate_eq_keysChain :
    ∀ k : ℕ, k < derivationBlocks →
      (spongePerm (tableOf P seed).1.1 (tableOf P seed).1.2.1)^[k]
          ((decomposedTable (tableOf P seed).1).seedCell .keys, 0) =
        keysChain P seed k
  | 0, _ => by
    rw [Function.iterate_zero_apply, keysChain, tableOf_seedCell]
  | 1, _ => by
    have h0 := honestOutput_eq (tableOf P seed) .keys 0
    rw [Function.iterate_zero_apply, hiddenPosition, Function.iterate_zero_apply] at h0
    rw [Function.iterate_one, spongePerm_apply_round, ← h0, ← seedStage_keySlot, tableOf_keySlot,
      keysChain, tableOf_seedCell,
      roundCapacity_eq_of_keys (keys := P.1) (keys' := (tableOf P seed).1.1)
        (tableOf_capacityKeyIn P seed) (tableOf_capacityKeyOut P seed), tableOf_inner]
  | k + 2, hk => by
    have ih := iterate_eq_keysChain (k + 1) (Nat.lt_of_succ_lt hk)
    rw [Function.iterate_succ_apply', ih, keysChain]
    -- the round `k + 1` reads `rateKey` at the hidden position of round `k + 1` of the key
    -- derivation, which the stage leaves unchanged
    have hposition : roundCapacity P.1 P.2.1 (keysChain P seed (k + 1)) =
        hiddenPosition (tableOf P seed) .keys (k + 1) := by
      rw [hiddenPosition, ih,
        roundCapacity_eq_of_keys (keys := P.1) (keys' := (tableOf P seed).1.1)
          (tableOf_capacityKeyIn P seed) (tableOf_capacityKeyOut P seed), tableOf_inner]
    have hrate : P.1.rateKey (roundCapacity P.1 P.2.1 (keysChain P seed (k + 1))) =
        (tableOf P seed).1.1.rateKey (roundCapacity P.1 P.2.1 (keysChain P seed (k + 1))) := by
      rw [hposition]
      have h := (stagesInvariant_seedStage hgood).rateKey
        (hiddenPosition (tableOf P seed) .keys (k + 1)) ?_ ?_
      · rw [tableOf_stagedKeys] at h
        exact h
      · intro h
        have := (hgood.eq_of_hiddenPosition_eq (domain := ⟨.keys, reachable_keys⟩)
          (domain' := ⟨.keys, reachable_keys⟩) (k := ⟨0, derivationBlocks_pos⟩)
          (k' := ⟨k + 1, Nat.lt_of_succ_lt hk⟩) h).2
        exact absurd (congrArg Fin.val this) (Nat.zero_ne_add_one k)
      · intro domain j hj h
        have heq := (hgood.eq_of_hiddenPosition_eq (domain := domain.toHidden)
          (domain' := ⟨.keys, reachable_keys⟩) (k := ⟨j, hj⟩)
          (k' := ⟨k + 1, Nat.lt_of_succ_lt hk⟩) h).1
        exact domain.2.1 (congrArg (fun d : HiddenDomain ↦ d.1) heq)
    rw [tableOf_inner]
    exact (spongePerm_eq_of_rateKey_eq (keys := P.1) (keys' := (tableOf P seed).1.1)
      (tableOf_capacityKeyIn P seed) (tableOf_capacityKeyOut P seed) P.2.1 _ hrate.symm)

/-- **On the good set, the hidden positions are the explicit chains' capacities.** -/
theorem seedPosition_eq_publicPosition (domain : HiddenDomain) (k : Fin derivationBlocks) :
    seedPosition P seed domain k = publicPosition P seed domain k.val := by
  rw [seedPosition, hiddenPosition, publicPosition, publicChain]
  split_ifs with hkeys
  · obtain ⟨d, hreach⟩ := domain
    simp only at hkeys
    subst hkeys
    rw [iterate_eq_keysChain hgood k.val k.isLt,
      roundCapacity_eq_of_keys (keys := P.1) (keys' := (tableOf P seed).1.1)
        (tableOf_capacityKeyIn P seed) (tableOf_capacityKeyOut P seed), tableOf_inner]
  · rw [iterate_eq_otherChain hgood ⟨domain.1, hkeys, domain.2⟩ k,
      roundCapacity_eq_of_keys (keys := P.1) (keys' := (tableOf P seed).1.1)
        (tableOf_capacityKeyIn P seed) (tableOf_capacityKeyOut P seed), tableOf_inner]

end good

/-! ## The fiber condition on the explicit chains -/

/-- **The public seed fiber** of a capacity: the seeds whose explicit chain reads round `k` of a
hidden derivation at it. -/
noncomputable def publicFiber (P : PublicTable) (domain : HiddenDomain)
    (k : Fin derivationBlocks) (y : CapacityBits) : Finset MasterSeed :=
  univ.filter fun seed ↦ publicPosition P seed domain k.val = y

/-- **The seed-fiber condition on the explicit chains.** -/
def GoodPublicFibers (P : PublicTable) (bound : ℕ) : Prop :=
  ∀ (domain : HiddenDomain) (k : Fin derivationBlocks) (y : CapacityBits),
    #(publicFiber P domain k y) ≤ bound

open scoped Classical in
/-- **Under the condition on the explicit chains, a capacity is a hidden position for at most
`chainSteps · bound` seeds whose table is in the good set**, so for at most that many plus the
seeds whose table is outside it. -/
theorem card_filter_hidden_le_public {P : PublicTable} {bound : ℕ}
    (hgood : GoodPublicFibers P bound) (y : CapacityBits) :
    #(univ.filter fun seed : MasterSeed ↦ ¬ NotHidden (tableOf P seed) y) ≤
      #(univ.filter fun seed : MasterSeed ↦ ¬ GoodSeedStage (tableOf P seed)) +
        chainSteps * bound := by
  -- the seeds whose table is in the good set and at which `y` is hidden
  have hcount : #(univ.filter fun seed : MasterSeed ↦
      GoodSeedStage (tableOf P seed) ∧ ¬ NotHidden (tableOf P seed) y) ≤ chainSteps * bound := by
    have h := card_filter_exists_le (K := MasterSeed)
      (univ : Finset (HiddenDomain × Fin derivationBlocks))
      (fun pair seed ↦ publicPosition P seed pair.1 pair.2.val = y)
      (fun seed ↦ GoodSeedStage (tableOf P seed) ∧ ¬ NotHidden (tableOf P seed) y)
      fun seed hseed ↦ by
        obtain ⟨hg, hseed⟩ := hseed
        rw [NotHidden] at hseed
        push Not at hseed
        obtain ⟨domain, k, hk⟩ := hseed
        refine ⟨(domain, k), mem_univ _, ?_⟩
        rw [← seedPosition_eq_publicPosition hg]
        exact hk
    refine h.trans ?_
    calc (∑ pair : HiddenDomain × Fin derivationBlocks,
          #(univ.filter fun seed ↦ publicPosition P seed pair.1 pair.2.val = y))
        ≤ ∑ _pair : HiddenDomain × Fin derivationBlocks, bound :=
          sum_le_sum fun pair _ ↦ hgood pair.1 pair.2 y
      _ = chainSteps * bound := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  calc #(univ.filter fun seed : MasterSeed ↦ ¬ NotHidden (tableOf P seed) y)
      ≤ #(univ.filter fun seed : MasterSeed ↦ ¬ GoodSeedStage (tableOf P seed) ∨
          (GoodSeedStage (tableOf P seed) ∧ ¬ NotHidden (tableOf P seed) y)) :=
        card_filter_le_card_filter_of_imp _ _ fun seed h ↦ by
          by_cases hg : GoodSeedStage (tableOf P seed)
          · exact Or.inr ⟨hg, h⟩
          · exact Or.inl hg
    _ ≤ #(univ.filter fun seed : MasterSeed ↦ ¬ GoodSeedStage (tableOf P seed)) +
          #(univ.filter fun seed : MasterSeed ↦
            GoodSeedStage (tableOf P seed) ∧ ¬ NotHidden (tableOf P seed) y) := by
        rw [filter_or]
        exact card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left hcount _

end leanSphincs.Quantum
