module

public import Quantum.RateCollisions
public import Quantum.HitCounts

@[expose] public section

/-!
# The bad fraction of the fibre condition

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 7 (a)): the inner permutations
failing the fibre condition `GoodHonestFibers π seed coins K` of `Quantum/CellSources.lean`
(at most `K` capacities lead to any one rate, at the rate entering every honest round and at
the rate coin of every honest slot). The honest rounds and their rates are functions of the
coins alone, so for fixed coins the condition fails when, for one of at most `2 ·
honestRoundBound` rates `x` and one of `|RateBits|` target rates `y`, the fibre `{k | (π (x,
k)).1 = y}` has more than `K` elements. The fibre is the number of hits of a non-adaptive
exploration of `π`, one capacity per step at the rate `x` (`fibreNext`, `rateTarget`,
`hitCount_fibreNext`), so the binomial tail of `Quantum/HitCounts.lean` bounds the permutations
with a large fibre (`card_filter_fiber_mul_le`: `C(|CapacityBits|, K + 1) · |CapacityBits|^(K
+ 1) / (|SpongeState| - |CapacityBits|)^(K + 1)`), and a union bound over the rates gives
**`card_filter_not_goodHonestFibers_mul_le`**; at Keccak's sizes under the parameter admits the
fraction is at most `2^1177 · 2^(-575 (K + 1))` (`fraction_not_goodHonestFibers_le`), about
`2^-548` at `K = 2`.

Status: no security theorem is proved here.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.Quantum

/-! ## Generic counts -/

/-- A value no element maps to is not in the image. -/
theorem notMem_image_of_forall_ne {α β : Type} [DecidableEq β] (f : α → β) (s : Finset α)
    (b : β) (h : ∀ a ∈ s, f a ≠ b) : b ∉ s.image f := by
  intro hb
  obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 hb
  exact h a ha hab

/-- The pairs with a given first component are at most the second components. -/
theorem card_filter_fst_eq_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (y : α) :
    #((univ : Finset (α × β)).filter fun s ↦ s.1 = y) ≤ Fintype.card β := by
  refine (Finset.card_le_card_of_injOn Prod.snd (t := univ)
    (by rw [Finset.coe_univ]; exact Set.mapsTo_univ _ _) ?_).trans (by rw [Finset.card_univ])
  intro s hs s' hs' h
  rw [Finset.coe_filter] at hs hs'
  exact Prod.ext (hs.2.trans hs'.2.symm) h

open SufCma

variable [Params]

/-! ## The fibre of a rate as an exploration -/

/-- The capacities enumerated. -/
noncomputable def capAt (t : ℕ) : CapacityBits :=
  if h : t < Fintype.card CapacityBits then (Fintype.equivFin CapacityBits).symm ⟨t, h⟩ else 0

omit [Params] in
theorem capAt_injOn {t t' : ℕ} (ht : t < Fintype.card CapacityBits)
    (ht' : t' < Fintype.card CapacityBits) (h : capAt t = capAt t') : t = t' := by
  unfold capAt at h
  rw [dite_eq_left ht, dite_eq_left ht'] at h
  have := congrArg Fin.val ((Fintype.equivFin CapacityBits).symm.injective h)
  exact this

omit [Params] in
theorem capAt_surj (k : CapacityBits) :
    ∃ t < Fintype.card CapacityBits, capAt t = k := by
  refine ⟨(Fintype.equivFin CapacityBits k).val, (Fintype.equivFin CapacityBits k).isLt, ?_⟩
  unfold capAt
  rw [dite_eq_left (Fintype.equivFin CapacityBits k).isLt, Fin.eta]
  exact Equiv.symm_apply_apply _ _

/-- **The exploration of the inputs at a rate**: one capacity per step. -/
noncomputable def fibreNext (x : RateBits) (history : List (SpongeState × SpongeState)) :
    SpongeState :=
  (x, capAt history.length)

/-- **The states with a given rate.** -/
noncomputable def rateTarget (y : RateBits) (_ : List (SpongeState × SpongeState)) :
    Finset SpongeState :=
  univ.filter fun s ↦ s.1 = y

omit [Params] in
theorem card_rateTarget_le (y : RateBits) (history : List (SpongeState × SpongeState)) :
    #(rateTarget y history) ≤ Fintype.card CapacityBits :=
  card_filter_fst_eq_le y

omit [Params] in
theorem fibreNext_explore (x : RateBits) (π : Equiv.Perm SpongeState) (t : ℕ) :
    fibreNext x (explore (fibreNext x) π t) = (x, capAt t) := by
  unfold fibreNext
  rw [length_explore]

omit [Params] in
theorem mem_rateTarget_iff (y : RateBits) (history : List (SpongeState × SpongeState))
    (s : SpongeState) : s ∈ rateTarget y history ↔ s.1 = y := by
  unfold rateTarget
  simp

omit [Params] in
theorem inputs_explore_fibreNext (x : RateBits) (π : Equiv.Perm SpongeState) :
    ∀ t, inputs (explore (fibreNext x) π t) = (range t).image fun s ↦ (x, capAt s)
  | 0 => by
    rw [explore, inputs, List.map_nil, List.toFinset_nil, Finset.range_zero, Finset.image_empty]
  | t + 1 => by
    ext s
    rw [mem_inputs_explore_succ, inputs_explore_fibreNext x π t, fibreNext_explore,
      Finset.range_add_one, Finset.image_insert, Finset.mem_insert, or_comm]

omit [Params] in
/-- **A hit of the exploration at a rate**: the input of the step is fresh, and the permutation
leaves the target rate at it. -/
theorem hitsAt_fibreNext_iff (x y : RateBits) (π : Equiv.Perm SpongeState) {t : ℕ}
    (ht : t < Fintype.card CapacityBits) :
    HitsAt (fibreNext x) (rateTarget y) t π ↔ (π (x, capAt t)).1 = y := by
  unfold HitsAt
  rw [fibreNext_explore, inputs_explore_fibreNext, mem_rateTarget_iff]
  constructor
  · exact fun hh ↦ hh.2
  · intro h
    refine ⟨notMem_image_of_forall_ne _ _ _ fun s hs heq ↦ ?_, h⟩
    have hs' := Finset.mem_range.1 hs
    have := capAt_injOn (by omega) ht (Prod.mk.inj heq).2
    omega

omit [Params] in
/-- **The fibre of a rate is the number of hits of its exploration.** -/
theorem hitCount_fibreNext (x y : RateBits) (π : Equiv.Perm SpongeState) :
    hitCount (fibreNext x) (rateTarget y) 0 (Fintype.card CapacityBits) π = fiberCard π x y := by
  classical
  unfold hitCount fiberCard
  rw [← Finset.range_eq_Ico]
  have h1 : #((range (Fintype.card CapacityBits)).filter fun t ↦
      HitsAt (fibreNext x) (rateTarget y) t π) =
      #((univ : Finset (Fin (Fintype.card CapacityBits))).filter fun i ↦
        (π (x, (Fintype.equivFin CapacityBits).symm i)).1 = y) := by
    refine Finset.card_bij (fun t ht ↦ ⟨t, Finset.mem_range.1 (Finset.mem_filter.1 ht).1⟩) ?_ ?_ ?_
    · intro t ht
      have hlt := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
      have hhit := (hitsAt_fibreNext_iff x y π hlt).1 (Finset.mem_filter.1 ht).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      unfold capAt at hhit
      rwa [dite_eq_left hlt] at hhit
    · intro t ht t' ht' h
      exact congrArg Fin.val h
    · intro i hi
      refine ⟨i.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 i.isLt, ?_⟩, Fin.ext rfl⟩
      rw [hitsAt_fibreNext_iff x y π i.isLt]
      unfold capAt
      rw [dite_eq_left i.isLt]
      exact (Finset.mem_filter.1 hi).2
  rw [h1]
  refine Finset.card_equiv (Fintype.equivFin CapacityBits).symm fun i ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-! ## The permutations with a large fibre -/

open scoped Classical in
omit [Params] in
/-- **The permutations whose fibre at a rate over a target rate exceeds `K`**: by the binomial
tail, at most a `C(|CapacityBits|, K + 1) |CapacityBits|^(K + 1) / (|SpongeState| -
|CapacityBits|)^(K + 1)` fraction. -/
theorem card_filter_fiber_mul_le (x y : RateBits) (K : ℕ) :
    #(univ.filter fun π : Equiv.Perm SpongeState ↦ K + 1 ≤ fiberCard π x y) *
        (Fintype.card SpongeState - Fintype.card CapacityBits) ^ (K + 1) ≤
      (Fintype.card CapacityBits).choose (K + 1) *
        (Fintype.card CapacityBits ^ (K + 1) * Fintype.card (Equiv.Perm SpongeState)) := by
  have h := card_filter_le_hitCount_mul_le (fibreNext x) (rateTarget y) 0
    (Fintype.card CapacityBits) (card_rateTarget_le y) (Fintype.card CapacityBits)
    (Nat.zero_le _) (K + 1)
  rw [Nat.sub_zero] at h
  have hpred : (fun π : Equiv.Perm SpongeState ↦
      K + 1 ≤ hitCount (fibreNext x) (rateTarget y) 0 (Fintype.card CapacityBits) π) =
      fun π ↦ K + 1 ≤ fiberCard π x y := funext fun π ↦ by rw [hitCount_fibreNext]
  simp only [hpred] at h
  exact h

/-! ## The rates of the honest rounds -/

/-- **The rates at which the fibre condition is asked**: the rates entering the honest rounds
and the rate coins of the honest slots. -/
noncomputable def fibreRates (seed : MasterSeed) (coins : Coins) : Finset RateBits :=
  rateEnterings seed coins ∪ (honestSlots seed coins).image fun s ↦ coins ⟨.rateKey, s⟩

theorem card_fibreRates_le (seed : MasterSeed) (coins : Coins) :
    (fibreRates seed coins).card ≤ 2 * honestRoundBound :=
  (Finset.card_union_le _ _).trans (by
    rw [two_mul]
    exact Nat.add_le_add (card_rateEnterings_le seed coins)
      (Finset.card_image_le.trans (card_honestSlots_le seed coins)))

/-- **A failure of the fibre condition is a large fibre at one of the rates.** -/
theorem exists_fiber_of_not_goodHonestFibers {π : Equiv.Perm SpongeState} {seed : MasterSeed}
    {coins : Coins} {K : ℕ} (h : ¬ GoodHonestFibers π seed coins K) :
    ∃ x ∈ fibreRates seed coins, ∃ y, K + 1 ≤ fiberCard π x y := by
  unfold GoodHonestFibers at h
  by_cases hA : ∀ tr ∈ queryRounds seed coins, FiberBound π (rateEntering coins tr) K
  · have hB : ¬ ∀ s, roundsAt seed coins s ≠ [] → FiberBound π (coins ⟨.rateKey, s⟩) K :=
      fun hB ↦ h ⟨hA, hB⟩
    push Not at hB
    obtain ⟨s, hne, hbound⟩ := hB
    unfold FiberBound at hbound
    push Not at hbound
    obtain ⟨y, hy⟩ := hbound
    obtain ⟨⟨t, r⟩, hmem⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨ht, hr, hmax, hs⟩ := (mem_roundsAt_iff seed coins s t r).1 hmem
    refine ⟨coins ⟨.rateKey, s⟩, Finset.mem_union_right _ (Finset.mem_image.2 ⟨s, ?_, rfl⟩), y, hy⟩
    exact (mem_honestSlots_iff seed coins s).2 ⟨t, ht, r, hr, hmax, hs.symm⟩
  · push Not at hA
    obtain ⟨tr, htr, hbound⟩ := hA
    unfold FiberBound at hbound
    push Not at hbound
    obtain ⟨y, hy⟩ := hbound
    exact ⟨rateEntering coins tr, Finset.mem_union_left _
      (Finset.mem_image.2 ⟨tr, List.mem_toFinset.2 htr, rfl⟩), y, hy⟩

open scoped Classical in
/-- **The permutations failing the fibre condition at given coins**: at most a `2 ·
honestRoundBound · |RateBits| · C(|CapacityBits|, K + 1) |CapacityBits|^(K + 1) /
(|SpongeState| - |CapacityBits|)^(K + 1)` fraction. -/
theorem card_filter_not_goodHonestFibers_mul_le (seed : MasterSeed) (coins : Coins) (K : ℕ) :
    #(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodHonestFibers π seed coins K) *
        (Fintype.card SpongeState - Fintype.card CapacityBits) ^ (K + 1) ≤
      2 * honestRoundBound * (Fintype.card RateBits *
        ((Fintype.card CapacityBits).choose (K + 1) *
          (Fintype.card CapacityBits ^ (K + 1) * Fintype.card (Equiv.Perm SpongeState)))) := by
  calc #(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodHonestFibers π seed coins K) *
        (Fintype.card SpongeState - Fintype.card CapacityBits) ^ (K + 1)
      ≤ (∑ p ∈ fibreRates seed coins ×ˢ (univ : Finset RateBits),
          #(univ.filter fun π : Equiv.Perm SpongeState ↦ K + 1 ≤ fiberCard π p.1 p.2)) *
          (Fintype.card SpongeState - Fintype.card CapacityBits) ^ (K + 1) :=
        Nat.mul_le_mul_right _ (@card_filter_exists_le (Equiv.Perm SpongeState) _
          (Classical.decEq _) (RateBits × RateBits) (fibreRates seed coins ×ˢ univ)
          (fun p π ↦ K + 1 ≤ fiberCard π p.1 p.2) inferInstance
          (fun π ↦ ¬ GoodHonestFibers π seed coins K) inferInstance fun π hπ ↦ by
            obtain ⟨x, hx, y, hy⟩ := exists_fiber_of_not_goodHonestFibers hπ
            exact ⟨(x, y), Finset.mem_product.2 ⟨hx, by simp⟩, hy⟩)
    _ = ∑ p ∈ fibreRates seed coins ×ˢ (univ : Finset RateBits),
          #(univ.filter fun π : Equiv.Perm SpongeState ↦ K + 1 ≤ fiberCard π p.1 p.2) *
            (Fintype.card SpongeState - Fintype.card CapacityBits) ^ (K + 1) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _p ∈ fibreRates seed coins ×ˢ (univ : Finset RateBits),
          (Fintype.card CapacityBits).choose (K + 1) *
            (Fintype.card CapacityBits ^ (K + 1) * Fintype.card (Equiv.Perm SpongeState)) :=
        Finset.sum_le_sum fun p _ ↦ card_filter_fiber_mul_le p.1 p.2 K
    _ = (fibreRates seed coins).card * Fintype.card RateBits *
          ((Fintype.card CapacityBits).choose (K + 1) *
            (Fintype.card CapacityBits ^ (K + 1) * Fintype.card (Equiv.Perm SpongeState))) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_univ]
    _ ≤ _ := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_right _ (card_fibreRates_le seed coins)

/-! ## The numbers -/

omit [Params] in
theorem card_capacityBits_eq : Fintype.card CapacityBits = 2 ^ 512 := by
  rw [card_capacityBits]

omit [Params] in
theorem card_rateBits_eq' : Fintype.card RateBits = 2 ^ 1088 := by
  rw [card_rateBits]

/-- The unused states at the end of the exploration: at least `2^1599`. -/
theorem two_pow_le_stateGap :
    2 ^ 1599 ≤ Fintype.card SpongeState - Fintype.card CapacityBits := by
  apply Nat.le_sub_of_add_le
  have key : ∀ m k : ℕ, m ≤ k → 2 ^ m ≤ 2 ^ k := fun _ _ h ↦ Nat.pow_le_pow_right (by decide) h
  have hcap : Fintype.card CapacityBits ≤ 2 ^ 1599 :=
    card_capacityBits_eq.trans_le (key 512 1599 (by norm_num))
  have hstate : 2 ^ 1599 + 2 ^ 1599 = Fintype.card SpongeState :=
    (by rw [← two_mul, ← pow_succ'] : 2 ^ 1599 + 2 ^ 1599 = 2 ^ 1600).trans card_spongeState.symm
  exact (Nat.add_le_add_left hcap _).trans hstate.le

omit [Params] in
/-- The arithmetic of the numeric fibre bound over abstract sizes: the sizes of the cell types
are substituted here, so that no size is ever compared with the type it counts. -/
theorem fibre_numeric_core (bad rounds rate cap state perm K : ℕ)
    (hgap : 2 ^ 1599 ≤ state - cap) (hcap : cap = 2 ^ 512) (hrate : rate = 2 ^ 1088)
    (hrounds : rounds ≤ 2 ^ 88)
    (hbound : bad * (state - cap) ^ (K + 1) ≤
      2 * rounds * (rate * (cap.choose (K + 1) * (cap ^ (K + 1) * perm)))) :
    (bad : ℝ≥0∞) ≤ perm * ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹) := by
  have h1 : bad * (2 ^ 1599) ^ (K + 1) ≤
      2 * 2 ^ 88 * (rate * (cap ^ (K + 1) * (cap ^ (K + 1) * perm))) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgap _)).trans
      (hbound.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hrounds)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)))))
  rw [hcap, hrate] at h1
  have h2 := (Nat.cast_le (α := ℝ≥0∞)).2 h1
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
  have hz0 : (((2 : ℝ≥0∞) ^ 1024) ^ (K + 1)) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ two_ne_zero)
  have hztop : (((2 : ℝ≥0∞) ^ 1024) ^ (K + 1)) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have hb0 : (((2 : ℝ≥0∞) ^ 1599) ^ (K + 1)) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ two_ne_zero)
  have hbtop : (((2 : ℝ≥0∞) ^ 1599) ^ (K + 1)) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hb0) (Or.inl hbtop), div_eq_mul_inv] at h2
  refine h2.trans (le_of_eq ?_)
  have hsq : ((2 : ℝ≥0∞) ^ 512) ^ (K + 1) * ((2 : ℝ≥0∞) ^ 512) ^ (K + 1) =
      ((2 : ℝ≥0∞) ^ 1024) ^ (K + 1) := by
    rw [← mul_pow, ← pow_add]
  have hsplit : (((2 : ℝ≥0∞) ^ 1599) ^ (K + 1))⁻¹ =
      (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ * (((2 : ℝ≥0∞) ^ 1024) ^ (K + 1))⁻¹ := by
    rw [show ((2 : ℝ≥0∞) ^ 1599) = 2 ^ 575 * 2 ^ 1024 by rw [← pow_add], mul_pow,
      ENNReal.mul_inv (Or.inl (pow_ne_zero _ (pow_ne_zero _ two_ne_zero)))
        (Or.inl (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)))]
  have hA : (2 : ℝ≥0∞) * 2 ^ 88 * 2 ^ 1088 = 2 ^ 1177 := by
    rw [← pow_succ', ← pow_add]
  calc (2 : ℝ≥0∞) * 2 ^ 88 * (2 ^ 1088 * ((2 ^ 512) ^ (K + 1) * ((2 ^ 512) ^ (K + 1) * perm))) *
        (((2 : ℝ≥0∞) ^ 1599) ^ (K + 1))⁻¹
      = (2 * 2 ^ 88 * 2 ^ 1088) * perm * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ *
          (((2 : ℝ≥0∞) ^ 1024) ^ (K + 1) * (((2 : ℝ≥0∞) ^ 1024) ^ (K + 1))⁻¹) := by
        rw [hsplit, ← hsq]
        generalize (2 : ℝ≥0∞) ^ 1088 = rate
        generalize (2 : ℝ≥0∞) ^ 512 = cap
        generalize (2 : ℝ≥0∞) ^ 575 = low
        generalize (2 : ℝ≥0∞) ^ 1024 = high
        ring
    _ = perm * ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹) := by
        rw [ENNReal.mul_inv_cancel hz0 hztop, mul_one, hA, mul_comm ((2 : ℝ≥0∞) ^ 1177) perm,
          mul_assoc]

open scoped Classical in
/-- **The permutations failing the fibre condition at given coins, at Keccak's sizes**: at most
a `2^1177 · 2^(-575 (K + 1))` fraction under the parameter admits, about `2^-548` at `K = 2`. -/
theorem fraction_not_goodHonestFibers_le (seed : MasterSeed) (coins : Coins) (K : ℕ) :
    (#(univ.filter fun π : Equiv.Perm SpongeState ↦ ¬ GoodHonestFibers π seed coins K) :
        ℝ≥0∞) ≤
      Fintype.card (Equiv.Perm SpongeState) *
        ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹) :=
  fibre_numeric_core _ _ _ _ _ _ K two_pow_le_stateGap card_capacityBits_eq card_rateBits_eq'
    honestRoundBound_le (card_filter_not_goodHonestFibers_mul_le seed coins K)

end leanSphincs.Quantum

end
