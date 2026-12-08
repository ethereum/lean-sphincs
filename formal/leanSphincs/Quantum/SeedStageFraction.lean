module

public import leanSphincs.Quantum.SeedStage
public import leanSphincs.Quantum.KeccakBounds

@[expose] public section

/-!
# The bad fraction of the seed stage

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 4: the bound on the fraction of the
slotted tables outside the good set `GoodSeedStage` of `Quantum/SeedStage.lean`, the term the
seed-level view lemma (`avg_hiddenMass_seedCells_seedReparam_le`) adds to `2^-256` per call. A
table is bad when two seed derivations share a hidden capacity. The count runs in stage-0
coordinates, where the parameter of the derivations is read off the uniform key slot, and
resamples the capacity keys: two distinct cells share their hidden capacity only if their inner
rates collide (at most `bound` of the `capacityKeyIn` values at one cell, for an inner permutation
with `GoodPermutation _ bound`) or if `capacityKeyOut` at one inner rate lands on one value (one
of its values). The bound is `|KeygenDomain|² (bound + 1) / |CapacityBits|` plus the fraction of
inner permutations that are not good.

* **Resampling one value of a uniform table.** `card_mul_sum_eq_sum_sum_update`,
  `card_mul_sum_le_of_update`: summing a count over the tables and a fresh value at one cell
  counts every table `|Value|` times; `sum_ite_add_eq_one`: exactly one value lands on a target
  after a shift.
* **Collisions of hidden capacities**, over any `Rate` and `Capacity`. `capacityOf
  capacityKeyIn capacityKeyOut inner block`, the hidden capacity of a one-block cell as a
  function of the two capacity keys; `card_mul_sum_capacityOf_eq_le`: two distinct cells share
  their hidden capacity for at most `(bound + 1) / |Capacity|` of the capacity keys;
  `card_mul_sum_not_injective_capacityOf_le`: distinct cells `cell label` collide somewhere for
  at most `|Label|² (bound + 1) / |Capacity|` of them.
* **The staged cells.** `stagedParameter parameter domain`, the parameter of a seed derivation
  when the key derivation's output has parameter `parameter` (`keyTag` for the key derivation
  itself); `stagedCell parameter domain seed`, its padded block; `stagedCell_injective`: the
  slot parser reads the domain off the cell, so distinct derivations have distinct cells.
* **The staged positions.** `stagedPositions θ`, the hidden capacities of the staged cells at
  the parameter read off the key slot; `hiddenPositions_eq_stagedPositions`: the hidden positions
  of `θ` are the staged positions of `keyStage θ`, so the good set is `GoodStagedPositions` of
  the staged table (`goodSeedStage_iff`) and the bad tables are counted in stage-0 coordinates
  (`card_not_goodSeedStage`).
* **Counting the bad tables.** `slottedSplit`, the slotted tables as the split coordinates
  `SplitRest` (inner permutation, seed, key slot, other slots) and the keys; `badCount`, the
  indicator of a bad table; `sum_badCount_eq`: summed over the keys, the rate key is irrelevant;
  `card_mul_sum_badCount_le`: for a good inner permutation, at most a `|KeygenDomain|²
  (bound + 1) / |CapacityBits|` fraction of the keys is bad; `card_mul_card_not_goodSeedStage_le`:
  the count, `|CapacityBits| · |Perm| · #bad ≤ |SlottedTable| · (|Perm| · |KeygenDomain|²
  (bound + 1) + |CapacityBits| · #(permutations not good))`.
* **The fraction.** `fraction_not_goodSeedStage_le`: in `ℝ≥0∞`, the bad fraction is at most
  `|KeygenDomain|² (bound + 1) / |CapacityBits|` plus the bad fraction of the permutations;
  `fraction_not_goodSeedStage_keccak`: at Keccak's sizes and `bound = 18`, at most
  `|KeygenDomain|² · 19 / 2^512 + 2^-771` (`prob_not_goodPermutation_keccak`).

**A note on the proofs.** The cardinalities of `CapacityBits`, `RateBits → CapacityBits`,
`Equiv.Perm SpongeState` and `SpongeKeys` are numbers the kernel must never try to normalize:
a rewrite with a generic algebra lemma (`mul_assoc`, `smul_eq_mul`) on a product of them makes
the kernel unfold the cardinality as a natural-number literal, which does not terminate. The
arithmetic on these numbers is therefore done with `ring` (whose proofs compare syntactically),
with `Nat.mul_le_mul_left` and the like, with `Finset.sum_const_nat` and
`Fintype.card_eq_sum_ones` in place of `sum_const`, or in a separate lemma over plain variables
(`seedStage_count_arith`, `key` in `fraction_not_goodSeedStage_keccak`).

**What is not here.** The public evaluation of the honest algorithms (the derivations answered
by the slots) and its agreement with the table's evaluation when every public call avoids the
hidden positions, the charge of the `capacityKeyOut` and `rateKey` cells of the seed
derivations, and the disclosure schedule. These are the next part of S3.

**Status.** This file states no security bound: it counts tables. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal
open LeanVM.Protocol.KeccakHash (rate padFirst shakePadFirst padBlock)

namespace leanSphincs.Quantum

/-! ## Resampling one value of a uniform table -/

section resample

/-- **Resampling one value**: summing over a uniform table and a fresh value at `cell` counts
every table `|Value|` times. -/
theorem card_mul_sum_eq_sum_sum_update {Cell Value : Type} [Fintype Cell] [DecidableEq Cell]
    [Fintype Value] (count : (Cell → Value) → ℕ) (cell : Cell) :
    Fintype.card Value * ∑ table : Cell → Value, count table =
      ∑ table : Cell → Value, ∑ value, count (Function.update table cell value) := by
  let swap : (Cell → Value) × Value → (Cell → Value) × Value :=
    fun pair ↦ (Function.update pair.1 cell pair.2, pair.1 cell)
  have hswap : Function.Involutive swap := fun pair ↦ by
    simp only [swap, Function.update_idem, Function.update_eq_self, Function.update_self]
  rw [← Fintype.sum_prod_type' (fun table value ↦ count (Function.update table cell value)),
    Fintype.sum_equiv hswap.toPerm (fun pair ↦ count (Function.update pair.1 cell pair.2))
      (fun pair ↦ count pair.1) (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [sum_const, card_univ, smul_eq_mul, mul_sum, mul_comm]

/-- A bound on every resampled sum bounds the sum over the tables. -/
theorem card_mul_sum_le_of_update {Cell Value : Type} [Fintype Cell] [DecidableEq Cell]
    [Fintype Value] (count : (Cell → Value) → ℕ) (cell : Cell) (bound : ℕ)
    (h : ∀ table, ∑ value, count (Function.update table cell value) ≤ bound) :
    Fintype.card Value * ∑ table, count table ≤ Fintype.card (Cell → Value) * bound := by
  rw [card_mul_sum_eq_sum_sum_update count cell]
  calc ∑ table : Cell → Value, ∑ value, count (Function.update table cell value) ≤
        ∑ _table : Cell → Value, bound := sum_le_sum fun table _ ↦ h table
    _ = Fintype.card (Cell → Value) * bound := by rw [sum_const, card_univ, smul_eq_mul]

/-- Exactly one value lands on a target after a shift. -/
theorem sum_ite_add_eq_one {Value : Type} [Fintype Value] [DecidableEq Value] [AddGroup Value]
    (shift target : Value) : ∑ value, (if shift + value = target then 1 else 0) = 1 := by
  rw [Fintype.sum_equiv (Equiv.addLeft shift) (fun value ↦ if shift + value = target then 1 else 0)
    (fun value ↦ if value = target then 1 else 0) (fun _ ↦ rfl), sum_ite_eq']
  simp

end resample

/-! ## Collisions of hidden capacities -/

section collide

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Capacity]

/-- **The hidden capacity of a one-block cell** under the capacity keys `capacityKeyIn`,
`capacityKeyOut` and the inner permutation (`hiddenCapacity` as a function of the two key
tables). -/
def capacityOf (capacityKeyIn capacityKeyOut : Rate → Capacity)
    (inner : Equiv.Perm (Rate × Capacity)) (block : Rate) : Capacity :=
  (inner (block, capacityKeyIn block)).2 + capacityKeyOut (inner (block, capacityKeyIn block)).1

/-- Moving two inner sums out. -/
theorem sum_comm_four {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        sum_congr rfl fun a _ ↦ by
          rw [sum_comm]
          exact sum_congr rfl fun c _ ↦ sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
        rw [sum_comm]
        exact sum_congr rfl fun c _ ↦ sum_comm

/-- **Two distinct cells rarely share their hidden capacity**: for a permutation with rate counts
at most `bound`, for at most `(bound + 1) / |Capacity|` of the capacity keys. First the inner
rates collide (`capacityKeyIn` at `block` resampled: a rate count), or else `capacityKeyOut` at
the inner rate of `block`, resampled, lands on one value. -/
theorem card_mul_sum_capacityOf_eq_le (inner : Equiv.Perm (Rate × Capacity)) (bound : ℕ)
    (hgood : GoodPermutation inner bound) {block block' : Rate} (hblock : block ≠ block') :
    Fintype.card Capacity * ∑ capacityKeyIn : Rate → Capacity, ∑ capacityKeyOut : Rate → Capacity,
        (if capacityOf capacityKeyIn capacityKeyOut inner block =
            capacityOf capacityKeyIn capacityKeyOut inner block' then 1 else 0) ≤
      Fintype.card (Rate → Capacity) * Fintype.card (Rate → Capacity) * (bound + 1) := by
  have hsplit : ∀ capacityKeyIn capacityKeyOut : Rate → Capacity,
      (if capacityOf capacityKeyIn capacityKeyOut inner block =
          capacityOf capacityKeyIn capacityKeyOut inner block' then 1 else 0) ≤
        (if (inner (block, capacityKeyIn block)).1 = (inner (block', capacityKeyIn block')).1
          then 1 else 0) +
        (if (inner (block, capacityKeyIn block)).1 ≠ (inner (block', capacityKeyIn block')).1 ∧
            capacityOf capacityKeyIn capacityKeyOut inner block =
              capacityOf capacityKeyIn capacityKeyOut inner block' then 1 else 0) :=
    fun _ _ ↦ by split_ifs <;> simp_all
  have hrate : ∀ capacityKeyOut : Rate → Capacity, Fintype.card Capacity *
      ∑ capacityKeyIn : Rate → Capacity,
        (if (inner (block, capacityKeyIn block)).1 = (inner (block', capacityKeyIn block')).1
          then 1 else 0) ≤
      Fintype.card (Rate → Capacity) * bound :=
    fun _ ↦ card_mul_sum_le_of_update _ block bound fun capacityKeyIn ↦ by
      simp only [Function.update_self, Function.update_of_ne hblock.symm]
      rw [← card_filter]
      exact hgood.rate block _
  have hcapacity : ∀ capacityKeyIn : Rate → Capacity, Fintype.card Capacity *
      ∑ capacityKeyOut : Rate → Capacity,
        (if (inner (block, capacityKeyIn block)).1 ≠ (inner (block', capacityKeyIn block')).1 ∧
            capacityOf capacityKeyIn capacityKeyOut inner block =
              capacityOf capacityKeyIn capacityKeyOut inner block' then 1 else 0) ≤
      Fintype.card (Rate → Capacity) * 1 :=
    fun capacityKeyIn ↦ card_mul_sum_le_of_update _ (inner (block, capacityKeyIn block)).1 1
      fun capacityKeyOut ↦ by
        by_cases hne : (inner (block, capacityKeyIn block)).1 =
          (inner (block', capacityKeyIn block')).1
        · simp [hne]
        · simp only [capacityOf, Function.update_self, Function.update_of_ne (Ne.symm hne), ne_eq,
            hne, not_false_eq_true, true_and]
          exact (sum_ite_add_eq_one _ _).le
  calc Fintype.card Capacity * ∑ capacityKeyIn : Rate → Capacity,
        ∑ capacityKeyOut : Rate → Capacity,
          (if capacityOf capacityKeyIn capacityKeyOut inner block =
              capacityOf capacityKeyIn capacityKeyOut inner block' then 1 else 0)
      ≤ Fintype.card Capacity * ∑ capacityKeyIn : Rate → Capacity,
          ∑ capacityKeyOut : Rate → Capacity,
            ((if (inner (block, capacityKeyIn block)).1 = (inner (block', capacityKeyIn block')).1
                then 1 else 0) +
              (if (inner (block, capacityKeyIn block)).1 ≠
                  (inner (block', capacityKeyIn block')).1 ∧
                  capacityOf capacityKeyIn capacityKeyOut inner block =
                    capacityOf capacityKeyIn capacityKeyOut inner block' then 1 else 0)) := by
        gcongr with capacityKeyIn _ capacityKeyOut _
        exact hsplit capacityKeyIn capacityKeyOut
    _ = ∑ capacityKeyOut : Rate → Capacity, Fintype.card Capacity *
          ∑ capacityKeyIn : Rate → Capacity,
            (if (inner (block, capacityKeyIn block)).1 = (inner (block', capacityKeyIn block')).1
              then 1 else 0) +
        ∑ capacityKeyIn : Rate → Capacity, Fintype.card Capacity *
          ∑ capacityKeyOut : Rate → Capacity,
            (if (inner (block, capacityKeyIn block)).1 ≠
                (inner (block', capacityKeyIn block')).1 ∧
                capacityOf capacityKeyIn capacityKeyOut inner block =
                  capacityOf capacityKeyIn capacityKeyOut inner block' then 1 else 0) := by
        simp only [sum_add_distrib, mul_add, mul_sum]
        exact congrArg (· + _) sum_comm
    _ ≤ ∑ _capacityKeyOut : Rate → Capacity, Fintype.card (Rate → Capacity) * bound +
          ∑ _capacityKeyIn : Rate → Capacity, Fintype.card (Rate → Capacity) * 1 :=
        add_le_add (sum_le_sum fun capacityKeyOut _ ↦ hrate capacityKeyOut)
          (sum_le_sum fun capacityKeyIn _ ↦ hcapacity capacityKeyIn)
    _ = Fintype.card (Rate → Capacity) * Fintype.card (Rate → Capacity) * (bound + 1) := by
        simp only [sum_const, card_univ, smul_eq_mul]
        ring

/-- **Distinct cells rarely collide in hidden capacity**: for a permutation with rate counts at
most `bound`, the hidden capacities of the distinct cells `cell label` collide for at most
`|Label|² (bound + 1) / |Capacity|` of the capacity keys. -/
theorem card_mul_sum_not_injective_capacityOf_le {Label : Type} [Fintype Label]
    [DecidableEq Label] (inner : Equiv.Perm (Rate × Capacity)) (bound : ℕ)
    (hgood : GoodPermutation inner bound) (cell : Label → Rate)
    (hcell : Function.Injective cell) :
    Fintype.card Capacity * ∑ capacityKeyIn : Rate → Capacity, ∑ capacityKeyOut : Rate → Capacity,
        (if ¬ Function.Injective
            (fun label ↦ capacityOf capacityKeyIn capacityKeyOut inner (cell label)) then 1
          else 0) ≤
      Fintype.card (Rate → Capacity) * Fintype.card (Rate → Capacity) *
        (Fintype.card Label * Fintype.card Label * (bound + 1)) := by
  have hle : ∀ capacityKeyIn capacityKeyOut : Rate → Capacity,
      (if ¬ Function.Injective
          (fun label ↦ capacityOf capacityKeyIn capacityKeyOut inner (cell label)) then 1
        else 0) ≤
      ∑ label : Label, ∑ label' : Label,
        (if label ≠ label' ∧ capacityOf capacityKeyIn capacityKeyOut inner (cell label) =
            capacityOf capacityKeyIn capacityKeyOut inner (cell label') then 1 else 0) := by
    intro capacityKeyIn capacityKeyOut
    by_cases h : Function.Injective
      (fun label ↦ capacityOf capacityKeyIn capacityKeyOut inner (cell label))
    · rw [ite_eq_right (not_not.mpr h)]
      exact Nat.zero_le _
    · rw [ite_eq_left h]
      obtain ⟨label, label', hcollide, hne⟩ := Function.not_injective_iff.mp h
      have hone : (if label ≠ label' ∧
          capacityOf capacityKeyIn capacityKeyOut inner (cell label) =
            capacityOf capacityKeyIn capacityKeyOut inner (cell label') then 1 else 0) = 1 :=
        ite_eq_left ⟨hne, hcollide⟩
      calc 1 = _ := hone.symm
        _ ≤ ∑ label'' : Label, (if label ≠ label'' ∧
              capacityOf capacityKeyIn capacityKeyOut inner (cell label) =
                capacityOf capacityKeyIn capacityKeyOut inner (cell label'') then 1 else 0) :=
            single_le_sum (f := fun label'' ↦ if label ≠ label'' ∧
              capacityOf capacityKeyIn capacityKeyOut inner (cell label) =
                capacityOf capacityKeyIn capacityKeyOut inner (cell label'') then 1 else 0)
              (fun _ _ ↦ Nat.zero_le _) (mem_univ label')
        _ ≤ _ := single_le_sum (f := fun label₀ ↦ ∑ label'' : Label, if label₀ ≠ label'' ∧
              capacityOf capacityKeyIn capacityKeyOut inner (cell label₀) =
                capacityOf capacityKeyIn capacityKeyOut inner (cell label'') then 1 else 0)
              (fun _ _ ↦ Nat.zero_le _) (mem_univ label)
  have hpair : ∀ label label' : Label, Fintype.card Capacity *
      ∑ capacityKeyIn : Rate → Capacity, ∑ capacityKeyOut : Rate → Capacity,
        (if label ≠ label' ∧ capacityOf capacityKeyIn capacityKeyOut inner (cell label) =
            capacityOf capacityKeyIn capacityKeyOut inner (cell label') then 1 else 0) ≤
      Fintype.card (Rate → Capacity) * Fintype.card (Rate → Capacity) * (bound + 1) := by
    intro label label'
    by_cases h : label = label'
    · simp [h]
    · have hc := card_mul_sum_capacityOf_eq_le inner bound hgood (hcell.ne h)
      simpa only [ne_eq, h, not_false_eq_true, true_and] using hc
  calc Fintype.card Capacity * ∑ capacityKeyIn : Rate → Capacity,
        ∑ capacityKeyOut : Rate → Capacity,
          (if ¬ Function.Injective
              (fun label ↦ capacityOf capacityKeyIn capacityKeyOut inner (cell label)) then 1
            else 0)
      ≤ Fintype.card Capacity * ∑ capacityKeyIn : Rate → Capacity,
          ∑ capacityKeyOut : Rate → Capacity, ∑ label : Label, ∑ label' : Label,
            (if label ≠ label' ∧ capacityOf capacityKeyIn capacityKeyOut inner (cell label) =
                capacityOf capacityKeyIn capacityKeyOut inner (cell label') then 1 else 0) := by
        gcongr with capacityKeyIn _ capacityKeyOut _
        exact hle capacityKeyIn capacityKeyOut
    _ = ∑ label : Label, ∑ label' : Label, Fintype.card Capacity *
          ∑ capacityKeyIn : Rate → Capacity, ∑ capacityKeyOut : Rate → Capacity,
            (if label ≠ label' ∧ capacityOf capacityKeyIn capacityKeyOut inner (cell label) =
                capacityOf capacityKeyIn capacityKeyOut inner (cell label') then 1 else 0) := by
        rw [sum_comm_four]
        simp only [mul_sum]
    _ ≤ ∑ _label : Label, ∑ _label' : Label,
          Fintype.card (Rate → Capacity) * Fintype.card (Rate → Capacity) * (bound + 1) :=
        sum_le_sum fun label _ ↦ sum_le_sum fun label' _ ↦ hpair label label'
    _ = _ := by
        simp only [sum_const, card_univ, smul_eq_mul]
        ring

end collide

/-! ## The staged cells -/

variable [Params]

/-- **The parameter of a seed derivation** given the parameter of the key derivation's output:
`keyTag` for the key derivation itself and `parameter` for every other derivation
(`HonestTable.keygenParameter` as a function of the table's parameter alone). -/
def stagedParameter (parameter : PublicParameter) : KeygenDomain → PublicParameter
  | .keys => keyTag
  | _ => parameter

theorem HonestTable.keygenParameter_eq (L : HonestTable) (domain : KeygenDomain) :
    L.keygenParameter domain = stagedParameter L.parameter domain := by
  cases domain <;> rfl

/-- **The staged cell** of a seed derivation: its padded block when the key derivation's output
has parameter `parameter`. -/
def stagedCell (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    RateBits :=
  derivationCell (stagedParameter parameter domain) domain seed

theorem HonestTable.seedCell_eq_stagedCell (L : HonestTable) (domain : KeygenDomain) :
    L.seedCell domain = stagedCell L.parameter domain L.seed := by
  rw [seedCell_eq, keygenParameter_eq]
  rfl

theorem slotPadding_keygen_ne_zero (domain : KeygenDomain) : slotPadding (.keygen domain) ≠ 0 := by
  cases domain
  all_goals first | exact shakePadFirst_ne_zero | exact padFirst_ne_zero

/-- The slot parser reads the domain off a staged cell, at a public key with that parameter. -/
theorem slotOf_stagedCell (pk : PublicKey) (domain : KeygenDomain) (seed : MasterSeed) :
    slotOf pk [stagedCell pk.parameter domain seed] = some (.keygen domain) := by
  by_cases hkeys : domain = .keys
  · subst hkeys
    have h := slotOf_keygenHashInput_keys (Equiv.refl SpongeState) pk
      (slotPadding_keygen_ne_zero .keys) seed
    rw [spongeTail_blocks_of_lt _ _ _ (by rw [length_keygenHashInput, hashBytes_eq]; decide)] at h
    exact h
  · have h := slotOf_keygenHashInput (Equiv.refl SpongeState) pk
      (slotPadding_keygen_ne_zero domain) domain hkeys seed
    rw [spongeTail_blocks_of_lt _ _ _ (by rw [length_keygenHashInput, hashBytes_eq]; decide)] at h
    cases domain
    · exact h
    · exact h
    · exact h
    · exact absurd rfl hkeys

/-- **The staged cells of distinct derivations are distinct** (the slot parser reads the domain
off the cell). -/
theorem stagedCell_injective (parameter : PublicParameter) (seed : MasterSeed) :
    Function.Injective (fun domain ↦ stagedCell parameter domain seed) := by
  intro domain domain' h
  have h₁ := slotOf_stagedCell ⟨0, parameter⟩ domain seed
  have h₂ := slotOf_stagedCell ⟨0, parameter⟩ domain' seed
  simp only at h
  rw [h, h₂] at h₁
  exact (by simpa using h₁ : domain' = domain).symm


/-! ## The staged positions -/

theorem hiddenCapacity_eq_capacityOf (keys : SpongeKeys RateBits CapacityBits)
    (inner : Equiv.Perm SpongeState) (block : RateBits) :
    hiddenCapacity keys inner block =
      capacityOf keys.capacityKeyIn keys.capacityKeyOut inner block :=
  rfl

/-- **The hidden positions in stage-0 coordinates**: the hidden capacities of the staged cells
at the parameter read off the (uniform) key slot. -/
def stagedPositions (θ : SlottedTable) (domain : KeygenDomain) : CapacityBits :=
  capacityOf θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1
    (stagedCell (slotParameter θ.2.1) domain θ.1.2.2)

theorem hiddenPositions_eq_stagedPositions (θ : SlottedTable) :
    hiddenPositions θ = stagedPositions (keyStage θ) := by
  funext domain
  rw [hiddenPositions, stagedPositions, keyStage_capacityKeyIn, keyStage_capacityKeyOut,
    keyStage_inner, keyStage_seed, slotParameter_keyStage, HonestTable.seedCell_eq_stagedCell,
    hiddenCapacity_eq_capacityOf, decomposedTable_seed]

/-- The good set in stage-0 coordinates. -/
def GoodStagedPositions (θ : SlottedTable) : Prop := Function.Injective (stagedPositions θ)

/-- Membership in the good set of the seed stage is decidable (an injectivity test on the
finite type `KeygenDomain`). -/
instance instDecidableGoodSeedStage (θ : SlottedTable) : Decidable (GoodSeedStage θ) :=
  inferInstanceAs (Decidable (Function.Injective (hiddenPositions θ)))

instance instDecidableGoodStagedPositions (θ : SlottedTable) :
    Decidable (GoodStagedPositions θ) :=
  inferInstanceAs (Decidable (Function.Injective (stagedPositions θ)))

theorem goodSeedStage_iff (θ : SlottedTable) :
    GoodSeedStage θ ↔ GoodStagedPositions (keyStage θ) := by
  rw [GoodSeedStage, GoodStagedPositions, hiddenPositions_eq_stagedPositions]

/-- The bad tables of the seed stage are counted in stage-0 coordinates (`keyStage` is a
bijection). -/
theorem card_not_goodSeedStage :
    #(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) =
      #(univ.filter fun θ : SlottedTable ↦ ¬ GoodStagedPositions θ) :=
  card_equiv keyStage fun θ ↦ by
    simp only [mem_filter, mem_univ, true_and, goodSeedStage_iff]

/-! ## Counting the bad tables -/

/-- **The split coordinates**: the data of a slotted table other than the keys (the inner
permutation, the seed, the key slot, the other slots). -/
abbrev SplitRest : Type :=
  Equiv.Perm SpongeState × MasterSeed × RateBits × (OtherDomain → RateBits)

/-- The slotted tables split into the split coordinates and the keys. -/
def slottedSplit : SlottedTable ≃ SplitRest × SpongeKeys RateBits CapacityBits where
  toFun θ := ((θ.1.2.1, θ.1.2.2, θ.2.1, θ.2.2), θ.1.1)
  invFun pair := ((pair.2, pair.1.1, pair.1.2.1), pair.1.2.2.1, pair.1.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The indicator of a bad table, in split coordinates. -/
def badCount (rest : SplitRest) (keys : SpongeKeys RateBits CapacityBits) : ℕ :=
  if ¬ GoodStagedPositions (slottedSplit.symm (rest, keys)) then 1 else 0

theorem badCount_le_one (rest : SplitRest) (keys : SpongeKeys RateBits CapacityBits) :
    badCount rest keys ≤ 1 := by
  by_cases h : ¬ GoodStagedPositions (slottedSplit.symm (rest, keys))
  · rw [badCount, ite_eq_left h]
  · rw [badCount, ite_eq_right h]
    exact Nat.zero_le _

/-- The bad indicator as a function of the two capacity keys. -/
theorem badCount_eq (rest : SplitRest) (capacityKeyIn capacityKeyOut : RateBits → CapacityBits)
    (rateKey : CapacityBits → RateBits) :
    badCount rest (SpongeKeys.equivProd.symm (capacityKeyIn, capacityKeyOut, rateKey)) =
      if ¬ Function.Injective (fun domain ↦ capacityOf capacityKeyIn capacityKeyOut rest.1
          (stagedCell (slotParameter rest.2.2.1) domain rest.2.1)) then 1 else 0 := by
  simp only [badCount, GoodStagedPositions, slottedSplit, SpongeKeys.equivProd,
    Equiv.coe_fn_symm_mk]
  rfl

/-- The bad indicators summed over the keys: the rate key is irrelevant. -/
theorem sum_badCount_eq (rest : SplitRest) :
    ∑ keys, badCount rest keys = Fintype.card (CapacityBits → RateBits) *
      ∑ capacityKeyIn : RateBits → CapacityBits, ∑ capacityKeyOut : RateBits → CapacityBits,
        (if ¬ Function.Injective (fun domain ↦ capacityOf capacityKeyIn capacityKeyOut rest.1
            (stagedCell (slotParameter rest.2.2.1) domain rest.2.1)) then 1 else 0) := by
  rw [← Fintype.sum_equiv SpongeKeys.equivProd.symm
    (fun triple ↦ badCount rest (SpongeKeys.equivProd.symm triple)) (fun keys ↦ badCount rest keys)
    (fun _ ↦ rfl), Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun capacityKeyIn _ ↦ ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun capacityKeyOut _ ↦ ?_
  rw [sum_congr rfl fun rateKey _ ↦ badCount_eq rest capacityKeyIn capacityKeyOut rateKey,
    sum_const, card_univ, smul_eq_mul]


theorem card_spongeKeys : Fintype.card (SpongeKeys RateBits CapacityBits) =
    Fintype.card (RateBits → CapacityBits) * Fintype.card (RateBits → CapacityBits) *
      Fintype.card (CapacityBits → RateBits) := by
  rw [Fintype.card_congr SpongeKeys.equivProd, Fintype.card_prod, Fintype.card_prod]
  ring

/-- **The bad keys for a good inner permutation**: at most a `|KeygenDomain|² (bound + 1) /
|CapacityBits|` fraction of the keys. -/
theorem card_mul_sum_badCount_le (rest : SplitRest) (bound : ℕ)
    (hgood : GoodPermutation rest.1 bound) :
    Fintype.card CapacityBits * ∑ keys, badCount rest keys ≤
      Fintype.card (SpongeKeys RateBits CapacityBits) *
        (Fintype.card KeygenDomain * Fintype.card KeygenDomain * (bound + 1)) := by
  have h := card_mul_sum_not_injective_capacityOf_le rest.1 bound hgood
    (fun domain ↦ stagedCell (slotParameter rest.2.2.1) domain rest.2.1)
    (stagedCell_injective (slotParameter rest.2.2.1) rest.2.1)
  rw [sum_badCount_eq, card_spongeKeys]
  calc Fintype.card CapacityBits * (Fintype.card (CapacityBits → RateBits) * _)
      = Fintype.card (CapacityBits → RateBits) * (Fintype.card CapacityBits * _) := by ring
    _ ≤ Fintype.card (CapacityBits → RateBits) *
          (Fintype.card (RateBits → CapacityBits) * Fintype.card (RateBits → CapacityBits) *
            (Fintype.card KeygenDomain * Fintype.card KeygenDomain * (bound + 1))) :=
        Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- Trivially, at most every key is bad. -/
theorem sum_badCount_le (rest : SplitRest) :
    ∑ keys, badCount rest keys ≤ Fintype.card (SpongeKeys RateBits CapacityBits) := by
  rw [Fintype.card_eq_sum_ones]
  exact sum_le_sum fun keys _ ↦ badCount_le_one rest keys

/-- The slotted tables are counted in split coordinates. -/
theorem card_slottedTable : Fintype.card SlottedTable = Fintype.card (Equiv.Perm SpongeState) *
    Fintype.card (MasterSeed × RateBits × (OtherDomain → RateBits)) *
      Fintype.card (SpongeKeys RateBits CapacityBits) := by
  rw [Fintype.card_congr slottedSplit, Fintype.card_prod, Fintype.card_prod]

/-- The bad tables, counted in split coordinates. -/
theorem card_not_goodSeedStage_eq_sum :
    #(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) =
      ∑ rest : SplitRest, ∑ keys, badCount rest keys := by
  rw [card_not_goodSeedStage, card_filter,
    Fintype.sum_equiv slottedSplit (fun θ ↦ if ¬ GoodStagedPositions θ then 1 else 0)
      (fun pair ↦ badCount pair.1 pair.2)
      (fun θ ↦ by simp only [badCount, Prod.mk.eta, Equiv.symm_apply_apply])]
  exact Fintype.sum_prod_type _


/-- The arithmetic of `card_mul_card_not_goodSeedStage_le`, over plain variables (so that no
cardinality of a large type enters a kernel normalization). -/
theorem seedStage_count_arith (capacities permutations others keys domains bad badPerms
    bound : ℕ)
    (htotal : capacities * bad ≤ others * (permutations *
      (keys * (domains * domains * (bound + 1))) + badPerms * (capacities * keys))) :
    capacities * permutations * bad ≤ permutations * others * keys *
      (permutations * (domains * domains * (bound + 1)) + capacities * badPerms) := by
  calc capacities * permutations * bad = permutations * (capacities * bad) := by ring
    _ ≤ permutations * (others * (permutations * (keys * (domains * domains * (bound + 1))) +
          badPerms * (capacities * keys))) := Nat.mul_le_mul_left _ htotal
    _ = _ := by ring

/-- **The bad fraction of the seed stage, as a count.** With `bound` the goodness bound of the
inner permutation: `|CapacityBits| · |Perm| · #bad ≤ |SlottedTable| · (|Perm| ·
|KeygenDomain|² (bound + 1) + |CapacityBits| · #(permutations not `GoodPermutation`))`. -/
theorem card_mul_card_not_goodSeedStage_le (bound : ℕ) :
    Fintype.card CapacityBits * Fintype.card (Equiv.Perm SpongeState) *
        #(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) ≤
      Fintype.card SlottedTable * (Fintype.card (Equiv.Perm SpongeState) *
          (Fintype.card KeygenDomain * Fintype.card KeygenDomain * (bound + 1)) +
        Fintype.card CapacityBits *
          #(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodPermutation π bound)) := by
  -- the bound per split coordinate
  have hrest : ∀ rest : SplitRest, Fintype.card CapacityBits * ∑ keys, badCount rest keys ≤
      if GoodPermutation rest.1 bound then Fintype.card (SpongeKeys RateBits CapacityBits) *
          (Fintype.card KeygenDomain * Fintype.card KeygenDomain * (bound + 1))
      else Fintype.card CapacityBits * Fintype.card (SpongeKeys RateBits CapacityBits) := by
    intro rest
    split_ifs with hgood
    · exact card_mul_sum_badCount_le rest bound hgood
    · exact Nat.mul_le_mul_left _ (sum_badCount_le rest)
  -- the bound summed over the inner permutations
  have hperms : ∑ inner : Equiv.Perm SpongeState,
      (if GoodPermutation inner bound then Fintype.card (SpongeKeys RateBits CapacityBits) *
          (Fintype.card KeygenDomain * Fintype.card KeygenDomain * (bound + 1))
        else Fintype.card CapacityBits * Fintype.card (SpongeKeys RateBits CapacityBits)) ≤
      Fintype.card (Equiv.Perm SpongeState) * (Fintype.card (SpongeKeys RateBits CapacityBits) *
          (Fintype.card KeygenDomain * Fintype.card KeygenDomain * (bound + 1))) +
        #(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodPermutation π bound) *
          (Fintype.card CapacityBits * Fintype.card (SpongeKeys RateBits CapacityBits)) := by
    rw [sum_ite, sum_const_nat fun _ _ ↦ rfl, sum_const_nat fun _ _ ↦ rfl]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_univ _)) _
  -- the bound summed over the split coordinates
  have htotal : Fintype.card CapacityBits *
      #(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) ≤
      Fintype.card (MasterSeed × RateBits × (OtherDomain → RateBits)) *
        (Fintype.card (Equiv.Perm SpongeState) *
            (Fintype.card (SpongeKeys RateBits CapacityBits) *
              (Fintype.card KeygenDomain * Fintype.card KeygenDomain * (bound + 1))) +
          #(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodPermutation π bound) *
            (Fintype.card CapacityBits * Fintype.card (SpongeKeys RateBits CapacityBits))) := by
    rw [card_not_goodSeedStage_eq_sum, mul_sum]
    calc ∑ rest : SplitRest, Fintype.card CapacityBits * ∑ keys, badCount rest keys
        ≤ ∑ rest : SplitRest, (if GoodPermutation rest.1 bound then
            Fintype.card (SpongeKeys RateBits CapacityBits) *
              (Fintype.card KeygenDomain * Fintype.card KeygenDomain * (bound + 1))
            else Fintype.card CapacityBits * Fintype.card (SpongeKeys RateBits CapacityBits)) :=
          sum_le_sum fun rest _ ↦ hrest rest
      _ = ∑ inner : Equiv.Perm SpongeState,
            ∑ _other : MasterSeed × RateBits × (OtherDomain → RateBits),
              (if GoodPermutation inner bound then
                Fintype.card (SpongeKeys RateBits CapacityBits) *
                  (Fintype.card KeygenDomain * Fintype.card KeygenDomain * (bound + 1))
              else Fintype.card CapacityBits * Fintype.card (SpongeKeys RateBits CapacityBits)) :=
          Fintype.sum_prod_type _
      _ = ∑ inner : Equiv.Perm SpongeState,
            Fintype.card (MasterSeed × RateBits × (OtherDomain → RateBits)) *
              (if GoodPermutation inner bound then
                Fintype.card (SpongeKeys RateBits CapacityBits) *
                  (Fintype.card KeygenDomain * Fintype.card KeygenDomain * (bound + 1))
              else Fintype.card CapacityBits * Fintype.card (SpongeKeys RateBits CapacityBits)) :=
          sum_congr rfl fun _ _ ↦ sum_const_nat fun _ _ ↦ rfl
      _ = Fintype.card (MasterSeed × RateBits × (OtherDomain → RateBits)) *
            ∑ inner : Equiv.Perm SpongeState,
              (if GoodPermutation inner bound then
                Fintype.card (SpongeKeys RateBits CapacityBits) *
                  (Fintype.card KeygenDomain * Fintype.card KeygenDomain * (bound + 1))
              else Fintype.card CapacityBits * Fintype.card (SpongeKeys RateBits CapacityBits)) :=
          (mul_sum _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hperms
  rw [card_slottedTable]
  exact seedStage_count_arith _ _ _ _ _ _ _ _ htotal

/-- **The bad fraction of the seed stage.** The fraction of the slotted tables outside the good
set of the seed stage is at most `|KeygenDomain|² (bound + 1) / |CapacityBits|` plus the fraction
of the inner permutations that are not `GoodPermutation _ bound`. -/
theorem fraction_not_goodSeedStage_le (bound : ℕ) :
    (#(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) : ℝ≥0∞) /
        Fintype.card SlottedTable ≤
      (Fintype.card KeygenDomain * Fintype.card KeygenDomain * (bound + 1) : ℕ) /
          (Fintype.card CapacityBits : ℕ) +
        (#(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodPermutation π bound) : ℕ) /
          (Fintype.card (Equiv.Perm SpongeState) : ℕ) := by
  have hcapacity : (Fintype.card CapacityBits : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hperm : (Fintype.card (Equiv.Perm SpongeState) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcount : #(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) *
      (Fintype.card CapacityBits * Fintype.card (Equiv.Perm SpongeState)) ≤
      Fintype.card SlottedTable * (Fintype.card (Equiv.Perm SpongeState) *
          (Fintype.card KeygenDomain * Fintype.card KeygenDomain * (bound + 1)) +
        Fintype.card CapacityBits *
          #(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodPermutation π bound)) :=
    (Nat.mul_comm _ _).le.trans (card_mul_card_not_goodSeedStage_le bound)
  have h := natCast_div_le_natCast_div
    (Nat.mul_ne_zero Fintype.card_ne_zero Fintype.card_ne_zero) hcount
  refine h.trans_eq ?_
  push_cast
  rw [ENNReal.add_div]
  congr 1
  · rw [mul_comm (Fintype.card CapacityBits : ℝ≥0∞) (Fintype.card (Equiv.Perm SpongeState)),
      ENNReal.mul_div_mul_left _ _ hperm (ENNReal.natCast_ne_top _)]
  · rw [ENNReal.mul_div_mul_left _ _ hcapacity (ENNReal.natCast_ne_top _)]

/-- **The bad fraction of the seed stage at Keccak's sizes**: at most
`|KeygenDomain|² · 19 / 2^512 + 2^-771`. -/
theorem fraction_not_goodSeedStage_keccak :
    (#(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) : ℝ≥0∞) /
        Fintype.card SlottedTable ≤
      (Fintype.card KeygenDomain * Fintype.card KeygenDomain * 19 : ℕ) / 2 ^ 512 +
        1 / 2 ^ 771 := by
  refine (fraction_not_goodSeedStage_le 18).trans (add_le_add ?_ ?_)
  · exact le_of_eq (by rw [card_capacityBits, Nat.cast_pow, Nat.cast_ofNat])
  · have hreal := prob_not_goodPermutation_keccak (Rate := RateBits) (Capacity := CapacityBits)
      card_rateBits card_capacityBits
    have hperm : (0 : ℝ) < Fintype.card (Equiv.Perm SpongeState) := by
      exact_mod_cast Fintype.card_pos
    -- the conversion to `ℝ≥0∞`, for a general denominator (so that no power is evaluated)
    have key : ∀ denominator : ℕ, 0 < denominator →
        (#(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodPermutation π 18) : ℝ) /
          Fintype.card (Equiv.Perm SpongeState) ≤ 1 / (denominator : ℝ) →
        (#(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodPermutation π 18) : ℝ≥0∞) /
          Fintype.card (Equiv.Perm SpongeState) ≤ 1 / (denominator : ℝ≥0∞) := by
      intro denominator hpos h
      rw [div_le_div_iff₀ hperm (by exact_mod_cast hpos)] at h
      have hnat : #(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodPermutation π 18) *
          denominator ≤ 1 * Fintype.card (Equiv.Perm SpongeState) := by exact_mod_cast h
      have h' := natCast_div_le_natCast_div (p := 1) hpos.ne'
        ((hnat.trans_eq (Nat.one_mul _)).trans_eq (Nat.mul_one _).symm)
      push_cast at h'
      exact h'
    have h := key (2 ^ 771) (pow_pos two_pos 771)
      (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact hreal)
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    exact h

end leanSphincs.Quantum

end
