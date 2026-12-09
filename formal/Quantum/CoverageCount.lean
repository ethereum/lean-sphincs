module

public import Quantum.CoverageCertificate

@[expose] public section

/-!
# The expected coverage of uniform landings

Slice S5 of `quantum-security/qrpm-design.md` (§3.5), part 2: the per-cell price of the event
`CoverageHit` and its mean over the signer's landings.

A *landing* is the kept instance a signature lands on and the leaf it opens in each FORS tree;
the *disclosures* of a stream of landings record, at each instance, the opened leaves of each
tree (`disclosed`); a landing is *covered* when every one of its leaves is opened at its instance
(`Covered`); and the *price* of the disclosures is the fraction of the landings they cover
(`price`), the fraction of the values of a fresh digest cell that put the forger's digest on a
covered landing, which is the per-cell probability the event bound charges.

The signer's landings are uniform and independent (the walk lands every signed message
uniformly in the kept subtree, and the opened leaves are the digest's selectors), so the price
that enters the game is its mean over uniform streams, `expectedPrice`. This mean is the
binomial mean of the certificate: the load of a fixed instance is `Bin(n, 1 / |I|)`, and an
instance of load `m` has each tree's target leaf opened with probability `1 - (1 - 1/|F|)^m`,
independently over the trees (`expectedPrice_eq_binomialMean`). At the sizes of a key the mean
is `binomialMean signatureLimit (1 / 2^subtreeHeight) (coveredFraction forsTrees forsHeight)`,
and the coverage probability of `Quantum/CoverageCertificate.lean` is the mean times the
probability `2^(subtreeHeight - totalHeight)` of landing in the kept subtree
(`coverageProbability_eq_expectedPrice`).

**Status.** This file counts streams of landings: no security bound is stated. No theorem
concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset

namespace leanSphincs.Quantum

/-! ## Landings, disclosures and the price -/

/-- A landing: the kept instance a signature lands on and the leaf it opens in each tree. -/
abbrev Landing (I K F : Type*) := I × (K → F)

/-- What the signatures have disclosed: at each instance, the opened leaves of each tree. -/
abbrev Disclosures (I K F : Type*) := I → K → Finset F

section Landings

variable {I K F : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype F]
  [DecidableEq F]

/-- A landing is covered when every one of its leaves is opened at its instance. -/
def Covered (S : Disclosures I K F) (v : Landing I K F) : Prop := ∀ κ, v.2 κ ∈ S v.1 κ

instance (S : Disclosures I K F) : DecidablePred (Covered S) := fun v ↦
  inferInstanceAs (Decidable (∀ κ, v.2 κ ∈ S v.1 κ))

/-- The number of covered landings. -/
def coveredCount (S : Disclosures I K F) : ℕ := #(univ.filter (Covered S))

/-- The price of the disclosures: the fraction of the landings they cover. -/
def price (S : Disclosures I K F) : ℚ :=
  coveredCount S / (Fintype.card I * Fintype.card F ^ Fintype.card K)

theorem coveredCount_mono {S S' : Disclosures I K F} (h : ∀ idx κ, S idx κ ⊆ S' idx κ) :
    coveredCount S ≤ coveredCount S' :=
  card_le_card fun v hv ↦ by
    rw [mem_filter] at hv ⊢
    exact ⟨hv.1, fun κ ↦ h _ _ (hv.2 κ)⟩

theorem natCast_coveredCount (S : Disclosures I K F) :
    (coveredCount S : ℚ) = ∑ v : Landing I K F, if Covered S v then 1 else 0 := by
  rw [coveredCount, natCast_card_filter]

/-- The disclosures of a stream of landings. -/
def disclosed {n : ℕ} (d : Fin n → Landing I K F) : Disclosures I K F := fun idx κ ↦
  (univ.filter fun j ↦ (d j).1 = idx).image fun j ↦ (d j).2 κ

theorem covered_disclosed_iff {n : ℕ} (d : Fin n → Landing I K F) (v : Landing I K F) :
    Covered (disclosed d) v ↔ ∀ κ, ∃ j, (d j).1 = v.1 ∧ (d j).2 κ = v.2 κ := by
  simp [Covered, disclosed]

/-! ## Counting streams -/

/-- The positions of a stream of indices that hit `i0`. -/
def hits {n : ℕ} (x : Fin n → I) (i0 : I) : Finset (Fin n) := univ.filter fun j ↦ x j = i0

theorem card_filter_not_mem {n : ℕ} (A : Finset (Fin n)) :
    #(univ.filter fun j : Fin n ↦ j ∉ A) = n - #A := by
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ A),
    card_univ, Fintype.card_fin]

/-- The streams of indices whose hits at `i0` are exactly the positions `A`. -/
theorem card_filter_hits_eq {n : ℕ} (i0 : I) (A : Finset (Fin n)) :
    #(univ.filter fun x : Fin n → I ↦ hits x i0 = A) = (Fintype.card I - 1) ^ (n - #A) := by
  have hpi : (univ.filter fun x : Fin n → I ↦ hits x i0 = A) =
      Fintype.piFinset fun j ↦ if j ∈ A then {i0} else univ.erase i0 := by
    ext x
    simp only [mem_filter, mem_univ, true_and, hits, Finset.ext_iff, Fintype.mem_piFinset]
    refine forall_congr' fun j ↦ ?_
    by_cases hj : j ∈ A <;> simp [hj]
  rw [hpi, Fintype.card_piFinset]
  have hcard : ∀ j : Fin n, #(if j ∈ A then {i0} else univ.erase i0) =
      if j ∈ A then 1 else Fintype.card I - 1 := by
    intro j
    split_ifs <;> simp [card_erase_of_mem]
  rw [prod_congr rfl fun j _ ↦ hcard j, prod_ite, prod_const_one, one_mul, prod_const,
    card_filter_not_mem]

/-- The streams of leaves of one tree that open the leaf `c` at one of the positions `A`. -/
theorem card_filter_opens {n : ℕ} (A : Finset (Fin n)) (c : F) :
    (#(univ.filter fun f : Fin n → F ↦ ∃ j ∈ A, f j = c) : ℚ) =
      (Fintype.card F : ℚ) ^ n - ((Fintype.card F - 1 : ℕ) : ℚ) ^ #A *
        (Fintype.card F : ℚ) ^ (n - #A) := by
  have hmiss : (univ.filter fun f : Fin n → F ↦ ¬ ∃ j ∈ A, f j = c) =
      Fintype.piFinset fun j ↦ if j ∈ A then univ.erase c else univ := by
    ext f
    simp only [mem_filter, mem_univ, true_and, not_exists, not_and, Fintype.mem_piFinset]
    refine forall_congr' fun j ↦ ?_
    by_cases hj : j ∈ A <;> simp [hj]
  have hcard : ∀ j : Fin n, #(if j ∈ A then univ.erase c else (univ : Finset F)) =
      if j ∈ A then Fintype.card F - 1 else Fintype.card F := by
    intro j
    split_ifs <;> simp [card_erase_of_mem]
  have hmissCount : #(univ.filter fun f : Fin n → F ↦ ¬ ∃ j ∈ A, f j = c) =
      (Fintype.card F - 1) ^ #A * Fintype.card F ^ (n - #A) := by
    rw [hmiss, Fintype.card_piFinset, prod_congr rfl fun j _ ↦ hcard j, prod_ite, prod_const,
      prod_const, card_filter_not_mem, filter_mem_eq_inter, univ_inter]
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → F)))
    fun f ↦ ∃ j ∈ A, f j = c
  rw [hmissCount, card_univ, Fintype.card_fun, Fintype.card_fin] at hsplit
  rw [eq_sub_iff_add_eq]
  exact_mod_cast hsplit

/-- The streams of leaves that open every tree's target leaf at one of the positions `A`. -/
theorem card_filter_opens_all {n : ℕ} (A : Finset (Fin n)) (ℓ : K → F) :
    (#(univ.filter fun y : Fin n → K → F ↦ ∀ κ, ∃ j ∈ A, y j κ = ℓ κ) : ℚ) =
      ((Fintype.card F : ℚ) ^ n - ((Fintype.card F - 1 : ℕ) : ℚ) ^ #A *
        (Fintype.card F : ℚ) ^ (n - #A)) ^ Fintype.card K := by
  have hswap : #(univ.filter fun y : Fin n → K → F ↦ ∀ κ, ∃ j ∈ A, y j κ = ℓ κ) =
      #(Fintype.piFinset fun κ ↦ univ.filter fun f : Fin n → F ↦ ∃ j ∈ A, f j = ℓ κ) := by
    refine card_equiv (Equiv.piComm fun (_ : Fin n) (_ : K) ↦ F) fun y ↦ ?_
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Equiv.piComm_apply]
  rw [hswap, Fintype.card_piFinset, Nat.cast_prod,
    prod_congr rfl fun κ _ ↦ card_filter_opens A (ℓ κ), prod_const, card_univ]

/-- Streams of landings covering `v`, counted by the number `m` of landings at its instance. -/
theorem card_filter_covered_disclosed (n : ℕ) (v : Landing I K F) :
    (#(univ.filter fun d : Fin n → Landing I K F ↦ Covered (disclosed d) v) : ℚ) =
      ∑ m ∈ range (n + 1), (n.choose m : ℚ) * ((Fintype.card I - 1 : ℕ) : ℚ) ^ (n - m) *
        ((Fintype.card F : ℚ) ^ n - ((Fintype.card F - 1 : ℕ) : ℚ) ^ m *
          (Fintype.card F : ℚ) ^ (n - m)) ^ Fintype.card K := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ I) (fun _ ↦ K → F)
  have hcov : ∀ (x : Fin n → I) (y : Fin n → K → F),
      Covered (disclosed (e.symm (x, y))) v ↔ ∀ κ, ∃ j ∈ hits x v.1, y j κ = v.2 κ := by
    intro x y
    rw [covered_disclosed_iff]
    simp only [hits, mem_filter, mem_univ, true_and]
    exact Iff.rfl
  rw [natCast_card_filter, ← e.symm.sum_comp, Fintype.sum_prod_type]
  calc ∑ x : Fin n → I, ∑ y : Fin n → K → F,
        (if Covered (disclosed (e.symm (x, y))) v then (1 : ℚ) else 0)
      = ∑ x : Fin n → I, ((Fintype.card F : ℚ) ^ n -
          ((Fintype.card F - 1 : ℕ) : ℚ) ^ #(hits x v.1) *
          (Fintype.card F : ℚ) ^ (n - #(hits x v.1))) ^ Fintype.card K := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← card_filter_opens_all (hits x v.1) v.2, natCast_card_filter]
        exact sum_congr rfl fun y _ ↦ if_congr (hcov x y) rfl rfl
    _ = ∑ A ∈ (univ : Finset (Fin n)).powerset,
          ∑ x ∈ univ.filter fun x : Fin n → I ↦ hits x v.1 = A,
          ((Fintype.card F : ℚ) ^ n - ((Fintype.card F - 1 : ℕ) : ℚ) ^ #A *
            (Fintype.card F : ℚ) ^ (n - #A)) ^ Fintype.card K := by
        rw [sum_fiberwise_of_maps_to' (g := fun x ↦ hits x v.1)
          (fun x _ ↦ mem_powerset.2 (subset_univ _))]
    _ = ∑ A ∈ (univ : Finset (Fin n)).powerset, ((Fintype.card I - 1 : ℕ) : ℚ) ^ (n - #A) *
          ((Fintype.card F : ℚ) ^ n - ((Fintype.card F - 1 : ℕ) : ℚ) ^ #A *
            (Fintype.card F : ℚ) ^ (n - #A)) ^ Fintype.card K := by
        refine sum_congr rfl fun A _ ↦ ?_
        rw [sum_const, card_filter_hits_eq, nsmul_eq_mul, Nat.cast_pow]
    _ = _ := by
        rw [sum_powerset_apply_card fun m ↦ ((Fintype.card I - 1 : ℕ) : ℚ) ^ (n - m) *
          ((Fintype.card F : ℚ) ^ n - ((Fintype.card F - 1 : ℕ) : ℚ) ^ m *
            (Fintype.card F : ℚ) ^ (n - m)) ^ Fintype.card K, card_univ, Fintype.card_fin]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [nsmul_eq_mul, mul_assoc]

/-! ## The expected price -/

/-- The mean price of the disclosures of `n` uniform independent landings. -/
def expectedPrice (I K F : Type*) [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype F] [DecidableEq F] (n : ℕ) : ℚ :=
  (∑ d : Fin n → Landing I K F, price (disclosed d)) /
    (Fintype.card I * Fintype.card F ^ Fintype.card K : ℚ) ^ n

/-- The covered landings summed over the streams: every landing is covered by the same
number of streams, that of `card_filter_covered_disclosed`. -/
theorem sum_coveredCount_disclosed (n : ℕ) :
    ∑ d : Fin n → Landing I K F, (coveredCount (disclosed d) : ℚ) =
      (Fintype.card I * Fintype.card F ^ Fintype.card K : ℚ) *
        ∑ m ∈ range (n + 1), (n.choose m : ℚ) * ((Fintype.card I - 1 : ℕ) : ℚ) ^ (n - m) *
          ((Fintype.card F : ℚ) ^ n - ((Fintype.card F - 1 : ℕ) : ℚ) ^ m *
            (Fintype.card F : ℚ) ^ (n - m)) ^ Fintype.card K := by
  simp only [natCast_coveredCount]
  rw [sum_comm]
  calc ∑ v : Landing I K F, ∑ d : Fin n → Landing I K F,
        (if Covered (disclosed d) v then (1 : ℚ) else 0)
      = ∑ v : Landing I K F, ∑ m ∈ range (n + 1), (n.choose m : ℚ) *
          ((Fintype.card I - 1 : ℕ) : ℚ) ^ (n - m) *
          ((Fintype.card F : ℚ) ^ n - ((Fintype.card F - 1 : ℕ) : ℚ) ^ m *
            (Fintype.card F : ℚ) ^ (n - m)) ^ Fintype.card K :=
        sum_congr rfl fun v _ ↦ by rw [← card_filter_covered_disclosed, natCast_card_filter]
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, nsmul_eq_mul]
        push_cast
        ring

/-- The expected price is the binomial mean of the certificate: the load of a fixed instance is
`Bin(n, 1/|I|)`, and an instance of load `m` has each tree's target leaf opened with
probability `1 - (1 - 1/|F|)^m`, independently over the trees. -/
theorem expectedPrice_eq_binomialMean (n : ℕ) (hI : 0 < Fintype.card I)
    (hF : 0 < Fintype.card F) :
    expectedPrice I K F n =
      binomialMean n (1 / Fintype.card I)
        fun m ↦ (1 - (1 - 1 / Fintype.card F) ^ m) ^ Fintype.card K := by
  have hI' : (Fintype.card I : ℚ) ≠ 0 := by exact_mod_cast hI.ne'
  have hF' : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast hF.ne'
  have hL : (Fintype.card I * Fintype.card F ^ Fintype.card K : ℚ) ≠ 0 := by positivity
  have hIcast : ((Fintype.card I - 1 : ℕ) : ℚ) = Fintype.card I - 1 := by
    rw [Nat.cast_sub hI, Nat.cast_one]
  have hFcast : ((Fintype.card F - 1 : ℕ) : ℚ) = Fintype.card F - 1 := by
    rw [Nat.cast_sub hF, Nat.cast_one]
  unfold expectedPrice price
  rw [← sum_div, sum_coveredCount_disclosed, binomialMean, div_div, mul_div_mul_left _ _ hL,
    sum_div]
  refine sum_congr rfl fun m hm ↦ ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hm))
  rw [Nat.add_sub_cancel_left, hIcast, hFcast]
  have hpow : ((Fintype.card F : ℚ) ^ (m + r) - (Fintype.card F - 1) ^ m *
      (Fintype.card F : ℚ) ^ r) = (Fintype.card F : ℚ) ^ (m + r) *
        (1 - (1 - 1 / Fintype.card F) ^ m) := by
    rw [one_sub_div hF', div_pow]
    field_simp
    ring
  rw [hpow, mul_pow]
  generalize (1 - (1 - 1 / (Fintype.card F : ℚ)) ^ m) ^ Fintype.card K = X
  rw [one_sub_div hI', div_pow, div_pow, one_pow, mul_pow]
  have h1 : (Fintype.card I : ℚ) ^ m ≠ 0 := pow_ne_zero _ hI'
  have h2 : (Fintype.card I : ℚ) ^ r ≠ 0 := pow_ne_zero _ hI'
  have h3 : (Fintype.card I : ℚ) ^ (m + r) ≠ 0 := pow_ne_zero _ hI'
  have h4 : ((Fintype.card F : ℚ) ^ Fintype.card K) ^ (m + r) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ hF')
  field_simp
  ring

/-- At the sizes of the certificate: `2^s` instances, `k` trees of `2^a` leaves. -/
theorem expectedPrice_fin (s k a n : ℕ) :
    expectedPrice (Fin (2 ^ s)) (Fin k) (Fin (2 ^ a)) n =
      binomialMean n (1 / 2 ^ s) (coveredFraction k a) := by
  rw [expectedPrice_eq_binomialMean n (by simp) (by simp)]
  unfold coveredFraction
  simp [Fintype.card_fin]

end Landings

/-- The coverage probability of a key is the probability of landing in the kept subtree times
the expected price of the signatures' landings on its `2^subtreeHeight` instances. -/
theorem coverageProbability_eq_expectedPrice [Params] :
    coverageProbability =
      2 ^ subtreeHeight / 2 ^ totalHeight *
        expectedPrice (Fin (2 ^ subtreeHeight)) FTree FLeaf signatureLimit := by
  rw [coverageProbability, expectedPrice_fin]

end leanSphincs.Quantum
