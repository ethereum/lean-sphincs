module

public import Proof.V2.Lib.Expect

@[expose] public section

/-!
# Exchangeable cells of a weighted sample space (the posterior "cell swap" library, generic part)

The kernel rows of the front end's game (`Proof/V2/Front/Assembly.lean`) bound the posterior probability that a
hidden or outside cell of the sample takes a given value. The argument is a symmetry: swapping two admissible
values of the cell is a bijection of the samples that preserves the posterior weight, so every admissible value
has the same posterior mass, and the values outside the admissible set have none.

- `tsum_ite_eq_of_swap`: a weight-preserving bijection that maps `{cell = u}` onto `{cell = u'}` gives the two
  events the same weight;
- `cellMass_eq_div_card`: if all admissible values have the same weight and the others none, each admissible
  value has weight `total / |A|`;
- `cellMass_sum_le`: the weight of `{cell ∈ T}` is at most `|T| · total / |A|`.

The model-specific part (the bijections of `Sample` and the invariance of `prior`, the likelihood and the replay
under them) builds on these.
-/

open ENNReal

namespace leanSphincs.V2

variable {Ω V : Type} [DecidableEq V]

/-- **Swap invariance**: a bijection of the samples that preserves the weight and maps `{cell = u}` onto
`{cell = u'}` gives the two events the same weight. -/
theorem tsum_ite_eq_of_swap (w : Ω → ℝ≥0∞) (cell : Ω → V) (u u' : V) (τ : Ω ≃ Ω)
    (hw : ∀ ω, w (τ ω) = w ω) (hc : ∀ ω, cell (τ ω) = u' ↔ cell ω = u) :
    ∑' ω, (if cell ω = u then w ω else 0) = ∑' ω, (if cell ω = u' then w ω else 0) := by
  rw [← τ.tsum_eq (fun ω => if cell ω = u' then w ω else 0)]
  refine tsum_congr fun ω => ?_
  simp only [hw, hc]

/-- The weight of `{cell = u}`. -/
noncomputable def cellMass (w : Ω → ℝ≥0∞) (cell : Ω → V) (u : V) : ℝ≥0∞ :=
  ∑' ω, if cell ω = u then w ω else 0

theorem tsum_eq_sum_cellMass [Fintype V] (w : Ω → ℝ≥0∞) (cell : Ω → V) :
    ∑' ω, w ω = ∑ u, cellMass w cell u := by
  unfold cellMass
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_congr fun ω => ?_
  rw [Finset.sum_ite_eq Finset.univ (cell ω) (fun _ => w ω), ite_eq_left (Finset.mem_univ _)]

/-- **Exchangeable values share the weight**: if the admissible values `A` have equal weights and the other values
none, each admissible value has weight `total / |A|`. -/
theorem cellMass_eq_div_card [Fintype V] (w : Ω → ℝ≥0∞) (cell : Ω → V) (A : Finset V) (hA : A.Nonempty)
    (heq : ∀ u ∈ A, ∀ u' ∈ A, cellMass w cell u = cellMass w cell u')
    (hout : ∀ u ∉ A, cellMass w cell u = 0) {u : V} (hu : u ∈ A) :
    cellMass w cell u = (∑' ω, w ω) / A.card := by
  have hsum : ∑' ω, w ω = A.card * cellMass w cell u := by
    rw [tsum_eq_sum_cellMass w cell, ← Finset.sum_subset (Finset.subset_univ A)
      (fun v _ hv => hout v hv), Finset.sum_congr rfl (fun v hv => heq v hv u hu), Finset.sum_const,
      nsmul_eq_mul]
  have hc : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  rw [hsum, mul_comm, ENNReal.mul_div_cancel_right hc (ENNReal.natCast_ne_top _)]

/-- **The weight of a target set** of admissible-exchangeable values: at most `|T| · total / |A|`. -/
theorem cellMass_sum_le [Fintype V] (w : Ω → ℝ≥0∞) (cell : Ω → V) (A : Finset V) (hA : A.Nonempty)
    (heq : ∀ u ∈ A, ∀ u' ∈ A, cellMass w cell u = cellMass w cell u')
    (hout : ∀ u ∉ A, cellMass w cell u = 0) (T : Finset V) :
    ∑ u ∈ T, cellMass w cell u ≤ T.card * ((∑' ω, w ω) / A.card) := by
  calc ∑ u ∈ T, cellMass w cell u ≤ ∑ _u ∈ T, (∑' ω, w ω) / A.card := by
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hv : v ∈ A
        · exact (cellMass_eq_div_card w cell A hA heq hout hv).le
        · rw [hout v hv]
          exact zero_le
    _ = T.card * ((∑' ω, w ω) / A.card) := by rw [Finset.sum_const, nsmul_eq_mul]

end leanSphincs.V2
