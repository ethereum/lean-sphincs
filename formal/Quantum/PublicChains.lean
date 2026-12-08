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
`(stagedCell (publicParameter P) domain seed, 0)`, and round `k + 1` at the slot of round `k`,
with the capacity read in round `k` as `roundCapacity` of the public capacity keys and inner
permutation (`otherChain`, `otherPosition`; the key derivation has the one hidden position of
its round `0`, `keysPosition`, explicit at every seed). The agreement
`seedPosition_eq_otherPosition` holds at every seed whose table is in the good set, since there
the slots hold the honest outputs (`StagesInvariant`), and it lets the fiber condition be
counted over the public part alone (`GoodPublicFibers`; the seeds whose table is outside the
good set are counted separately: `card_filter_hidden_le_public`).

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

/-- **The hidden position of the key derivation**, explicit at every seed: the capacity its one
round reads. -/
def keysPosition (P : PublicTable) (seed : MasterSeed) : CapacityBits :=
  roundCapacity P.1 P.2.1 (stagedCell (publicParameter P) .keys seed, 0)

/-- **The chain of another derivation** at a public part and a seed: round `0` at the seed's
cell, round `k + 1` at the slot of round `k`. -/
def otherChain (P : PublicTable) (seed : MasterSeed) (domain : OtherDomain) (k : ℕ) :
    SpongeState :=
  chainState P.1 P.2.1 (stagedCell (publicParameter P) domain.1 seed)
    (slotOutputs P.2.2.2 domain) k

/-- **The hidden position of a round of another derivation, explicitly**: the capacity the round
reads. -/
def otherPosition (P : PublicTable) (seed : MasterSeed) (domain : OtherDomain) (k : ℕ) :
    CapacityBits :=
  roundCapacity P.1 P.2.1 (otherChain P seed domain k)

/-- The key derivation's hidden position at any seed is the explicit one. -/
theorem seedPosition_keys_eq (P : PublicTable) (seed : MasterSeed) :
    seedPosition P seed ⟨.keys, reachable_keys⟩ ⟨0, derivationBlocks_pos⟩ =
      keysPosition P seed := by
  rw [seedPosition, hiddenPosition, Function.iterate_zero_apply, tableOf_seedCell, keysPosition,
    roundCapacity_eq_of_keys (keys := P.1) (keys' := (tableOf P seed).1.1)
      (tableOf_capacityKeyIn P seed) (tableOf_capacityKeyOut P seed), tableOf_inner]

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

/-- **On the good set, the hidden positions of the other derivations are the explicit chains'
capacities.** -/
theorem seedPosition_eq_otherPosition (domain : OtherDomain) (k : Fin derivationBlocks) :
    seedPosition P seed domain.toHidden k = otherPosition P seed domain k.val := by
  rw [seedPosition, hiddenPosition, otherPosition, OtherDomain.toHidden,
    iterate_eq_otherChain hgood domain k,
    roundCapacity_eq_of_keys (keys := P.1) (keys' := (tableOf P seed).1.1)
      (tableOf_capacityKeyIn P seed) (tableOf_capacityKeyOut P seed), tableOf_inner]

end good

/-! ## The fiber condition on the explicit chains -/

/-- The seeds whose key derivation reads a capacity. -/
noncomputable def keysFiber (P : PublicTable) (y : CapacityBits) : Finset MasterSeed :=
  univ.filter fun seed ↦ keysPosition P seed = y

/-- The seeds whose explicit chain of another derivation reads a capacity in a round. -/
noncomputable def otherFiber (P : PublicTable) (domain : OtherDomain)
    (k : Fin derivationBlocks) (y : CapacityBits) : Finset MasterSeed :=
  univ.filter fun seed ↦ otherPosition P seed domain k.val = y

/-- **The seed-fiber condition on the explicit chains**: no capacity is the key derivation's
position, or a round's position of another derivation, for more than `bound` seeds. -/
def GoodPublicFibers (P : PublicTable) (bound : ℕ) : Prop :=
  (∀ y : CapacityBits, #(keysFiber P y) ≤ bound) ∧
    ∀ (domain : OtherDomain) (k : Fin derivationBlocks) (y : CapacityBits),
      #(otherFiber P domain k y) ≤ bound

/-- The other derivations are fewer than the hidden ones. -/
theorem card_otherDomain_lt : Fintype.card OtherDomain < domainCount :=
  Fintype.card_lt_of_injective_of_notMem OtherDomain.toHidden
    (fun _ _ h ↦ Subtype.ext (congrArg (fun d : HiddenDomain ↦ d.1) h))
    (b := ⟨.keys, reachable_keys⟩) fun ⟨domain, h⟩ ↦
      domain.2.1 (congrArg (fun d : HiddenDomain ↦ d.1) h)

open scoped Classical in
/-- **Under the condition on the explicit chains, a capacity is a hidden position for at most
`chainSteps · bound` seeds whose table is in the good set**, so for at most that many plus the
seeds whose table is outside it. -/
theorem card_filter_hidden_le_public {P : PublicTable} {bound : ℕ}
    (hgood : GoodPublicFibers P bound) (y : CapacityBits) :
    #(univ.filter fun seed : MasterSeed ↦ ¬ NotHidden (tableOf P seed) y) ≤
      #(univ.filter fun seed : MasterSeed ↦ ¬ GoodSeedStage (tableOf P seed)) +
        chainSteps * bound := by
  -- the seeds whose table is in the good set and at which `y` is hidden: the key derivation's
  -- fiber, or a round's fiber of another derivation
  have hother : #(univ.filter fun seed : MasterSeed ↦
      ∃ pair : OtherDomain × Fin derivationBlocks, otherPosition P seed pair.1 pair.2.val = y) ≤
      Fintype.card OtherDomain * derivationBlocks * bound := by
    refine (card_filter_exists_le (K := MasterSeed)
      (univ : Finset (OtherDomain × Fin derivationBlocks))
      (fun pair seed ↦ otherPosition P seed pair.1 pair.2.val = y) _ fun seed hseed ↦ by
        obtain ⟨pair, hpair⟩ := hseed
        exact ⟨pair, mem_univ _, hpair⟩).trans ?_
    calc (∑ pair : OtherDomain × Fin derivationBlocks,
          #(univ.filter fun seed ↦ otherPosition P seed pair.1 pair.2.val = y))
        ≤ ∑ _pair : OtherDomain × Fin derivationBlocks, bound :=
          sum_le_sum fun pair _ ↦ hgood.2 pair.1 pair.2 y
      _ = Fintype.card OtherDomain * derivationBlocks * bound := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  have hcount : #(univ.filter fun seed : MasterSeed ↦
      GoodSeedStage (tableOf P seed) ∧ ¬ NotHidden (tableOf P seed) y) ≤ chainSteps * bound := by
    calc #(univ.filter fun seed : MasterSeed ↦
          GoodSeedStage (tableOf P seed) ∧ ¬ NotHidden (tableOf P seed) y)
        ≤ #(univ.filter fun seed : MasterSeed ↦ keysPosition P seed = y ∨
            ∃ pair : OtherDomain × Fin derivationBlocks,
              otherPosition P seed pair.1 pair.2.val = y) :=
          card_filter_le_card_filter_of_imp _ _ fun seed h ↦ by
            obtain ⟨hg, hhidden⟩ := h
            rw [NotHidden, not_and_or] at hhidden
            rcases hhidden with hkeys | hhidden
            · left
              rw [← seedPosition_keys_eq]
              exact not_not.1 hkeys
            · right
              push Not at hhidden
              obtain ⟨domain, k, hk⟩ := hhidden
              refine ⟨(domain, k), ?_⟩
              rw [← seedPosition_eq_otherPosition hg]
              exact hk
      _ ≤ #(univ.filter fun seed : MasterSeed ↦ keysPosition P seed = y) +
            #(univ.filter fun seed : MasterSeed ↦ ∃ pair : OtherDomain × Fin derivationBlocks,
              otherPosition P seed pair.1 pair.2.val = y) := by
          rw [filter_or]
          exact card_union_le _ _
      _ ≤ bound + Fintype.card OtherDomain * derivationBlocks * bound :=
          Nat.add_le_add (hgood.1 y) hother
      _ ≤ (Fintype.card OtherDomain + 1) * derivationBlocks * bound := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_comm]
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_left bound derivationBlocks_pos) _
      _ ≤ chainSteps * bound :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_otherDomain_lt)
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
