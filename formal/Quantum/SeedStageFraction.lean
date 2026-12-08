module

public import Quantum.SeedStage
public import Quantum.KeccakBounds

@[expose] public section

/-!
# Towards the bad fraction of the seed stage

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 4: the generic tools for bounding the
fraction of the slotted tables outside the good set `GoodSeedStage` of `Quantum/SeedStage.lean`,
the term the seed-level view lemma (`avg_hiddenMass_seedCells_seedReparam_le`) adds to `2^-256`
per call. A table is bad when two seed derivations share a hidden capacity at some squeeze
round. The count resamples the capacity keys: two distinct one-block cells share their hidden
capacity only if their inner rates collide (at most `bound` of the `capacityKeyIn` values at one
cell, for an inner permutation with `GoodPermutation _ bound`) or if `capacityKeyOut` at one
inner rate lands on one value (one of its values).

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
  `hiddenPosition_zero_eq_capacityOf`: the hidden position of squeeze round `0` of a derivation
  is the hidden capacity of its staged cell at the table's parameter, the quantity the
  collision count covers.

**A note on the proofs.** The cardinalities of `CapacityBits`, `RateBits → CapacityBits`,
`Equiv.Perm SpongeState` and `SpongeKeys` are numbers the kernel must never try to normalize:
a rewrite with a generic algebra lemma (`mul_assoc`, `smul_eq_mul`) on a product of them makes
the kernel unfold the cardinality as a natural-number literal, which does not terminate. The
arithmetic on these numbers is therefore done with `ring` (whose proofs compare syntactically),
with `Nat.mul_le_mul_left` and the like, with `Finset.sum_const_nat` and
`Fintype.card_eq_sum_ones` in place of `sum_const`, or in a separate lemma over plain variables.

**What is not here: the count itself.** The collision count above covers cells whose hidden
positions are functions of the capacity keys alone, which is the case for squeeze round `0`
only. The hidden position of a later round `k` is the capacity entering round `k`, a function of
the earlier output blocks, which read `rateKey` at the earlier positions. Bounding the fraction
of tables with a collision at some round is the next workstep of S3: resample the earlier
output blocks through their `rateKey` values (uniform and independent of the capacity keys off
the key position, once the earlier positions are distinct), so that the state entering round
`k` is uniform in its rate, and apply the collision count round by round, with
`|KeygenDomain| · derivationBlocks` cells in place of `|KeygenDomain|`. The public evaluation
of the honest algorithms (the derivations answered by the slots) and its agreement with the
table's evaluation when every public call avoids the hidden positions are in
`Quantum/PublicEvaluation.lean`; the charge of the `capacityKeyOut` and `rateKey` cells of the
seed derivations and the disclosure schedule are later parts of S3.

**Status.** This file states no security bound: it counts tables. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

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
  cases domain <;> exact shakePadFirst_ne_zero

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

theorem hiddenCapacity_eq_capacityOf (keys : SpongeKeys RateBits CapacityBits)
    (inner : Equiv.Perm SpongeState) (block : RateBits) :
    hiddenCapacity keys inner block =
      capacityOf keys.capacityKeyIn keys.capacityKeyOut inner block :=
  rfl

/-- **The hidden position of squeeze round `0`** of a derivation is the hidden capacity of its
staged cell at the table's parameter, a function of the two capacity keys. -/
theorem hiddenPosition_zero_eq_capacityOf (θ : SlottedTable) (domain : KeygenDomain) :
    hiddenPosition θ domain 0 =
      capacityOf θ.1.1.capacityKeyIn θ.1.1.capacityKeyOut θ.1.2.1
        (stagedCell (decomposedTable θ.1).parameter domain θ.1.2.2) := by
  rw [hiddenPosition_zero, hiddenCapacity_eq_capacityOf, HonestTable.seedCell_eq_stagedCell,
    decomposedTable_seed]

end leanSphincs.Quantum

end
