module

public import Proof.CoverBound.PerIndex

@[expose] public section

/-! The near moment. A target is near covered at the free tree `κ` when every other tree is covered and the
sibling of the leaf it selects in tree `κ` is disclosed. The sibling of a uniform leaf is a uniform leaf, so the
factor of the free tree is the cover fraction too: the near value of the marks at an index, summed over the free
tree, has per-index mean `Σ_κ Ψ1(n)^k`. -/

open ENNReal

namespace leanSphincs.Security.H0

variable [Params]

open Concrete H0Avg leanSphincs.Base.Domination

set_option linter.unusedSectionVars false

open Classical in
/-- The per-tree factor of the near value: at the free tree `κ` the chance that the sibling of a uniform leaf is
disclosed, the cover fraction elsewhere. -/
noncomputable def nearFactor (κ κ' : FTree) (Xs : Multiset FLeaf) : ℝ≥0∞ :=
  freshAvg Finset.univ fun t : FLeaf => if (if κ' = κ then CoverF (sib t) Xs else CoverF t Xs) then 1 else 0

/-- The sibling of a uniform leaf is a uniform leaf: the factor of the free tree is the cover fraction. -/
theorem nearFactor_self (κ : FTree) (Xs : Multiset FLeaf) : nearFactor κ κ Xs = φF Xs := by
  classical
  unfold nearFactor φF freshAvg
  congr 1
  have h : ∀ t : FLeaf, (if (if κ = κ then CoverF (sib t) Xs else CoverF t Xs) then (1 : ℝ≥0∞) else 0) =
      (fun u : FLeaf => if CoverF u Xs then (1 : ℝ≥0∞) else 0) (sib t) := by
    intro t
    have hcond : (if κ = κ then CoverF (sib t) Xs else CoverF t Xs) = CoverF (sib t) Xs := ite_eq_left rfl
    by_cases hc : CoverF (sib t) Xs
    · rw [ite_eq_left (hcond.mpr hc)]
      exact (ite_eq_left hc).symm
    · rw [ite_eq_right (fun h' => hc (hcond.mp h'))]
      exact (ite_eq_right hc).symm
  rw [Finset.sum_congr rfl fun t _ => h t]
  exact Equiv.sum_comp (Function.Involutive.toPerm sib sib_sib) fun u : FLeaf => if CoverF u Xs then (1 : ℝ≥0∞) else 0

theorem nearFactor_of_ne {κ κ' : FTree} (h : κ' ≠ κ) (Xs : Multiset FLeaf) : nearFactor κ κ' Xs = φF Xs := by
  classical
  unfold nearFactor φF
  congr 1
  funext t
  have hcond : (if κ' = κ then CoverF (sib t) Xs else CoverF t Xs) = CoverF t Xs := ite_eq_right h
  by_cases hc : CoverF t Xs
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h' => hc (hcond.mp h')), ite_eq_right hc]

theorem nearFactor_eq (κ κ' : FTree) (Xs : Multiset FLeaf) : nearFactor κ κ' Xs = φF Xs := by
  by_cases h : κ' = κ
  · subst h
    exact nearFactor_self _ Xs
  · exact nearFactor_of_ne h Xs

noncomputable def yN (Ms : Multiset (FTree → FLeaf)) : ℝ≥0∞ :=
  ∑ κ, ∏ κ', nearFactor κ κ' (Ms.map fun m => m κ')

theorem avgN_sum_fin {U : Type} [Fintype U] [Nonempty U] {β : Type} [DecidableEq β] (s : Finset β)
    (φ : β → Multiset U → ℝ≥0∞) (n : ℕ) (X : Multiset U) :
    avgN (fun Y => ∑ b ∈ s, φ b Y) n X = ∑ b ∈ s, avgN (φ b) n X := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact avgN_const 0 n X
  | insert b s hb ih =>
      have h1 : (fun Y => ∑ b' ∈ insert b s, φ b' Y) = fun Y => φ b Y + ∑ b' ∈ s, φ b' Y :=
        funext fun Y => Finset.sum_insert hb
      rw [h1, avgN_add, ih, Finset.sum_insert hb]

theorem avgN_yN (n : ℕ) :
    avgN yN n 0 = ∑ _κ : FTree, ENNReal.ofReal (Ψ1R n) ^ forsTrees := by
  unfold yN
  rw [avgN_sum_fin]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [avgN_prod_coords (nearFactor κ) n 0]
  simp only [Multiset.map_zero]
  have h2 : ∀ κ' ∈ (Finset.univ : Finset FTree), avgN (nearFactor κ κ') n 0 = ENNReal.ofReal (Ψ1R n) := by
    intro κ' _
    rw [show nearFactor κ κ' = φF from funext (nearFactor_eq κ κ')]
    exact avgN_φF n
  rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_univ, card_ftree]

theorem nearFactor_le_one (κ κ' : FTree) (Xs : Multiset FLeaf) : nearFactor κ κ' Xs ≤ 1 := by
  classical
  rw [nearFactor_eq]
  unfold φF
  calc freshAvg Finset.univ (fun t : FLeaf => if CoverF t Xs then (1 : ℝ≥0∞) else 0)
      ≤ freshAvg Finset.univ (fun _ : FLeaf => (1 : ℝ≥0∞)) :=
        freshAvg_mono _ fun t _ => by split_ifs <;> simp
    _ = 1 := by rw [freshAvg_const _ Finset.univ_nonempty]

theorem yN_le (Ms : Multiset (FTree → FLeaf)) : yN Ms ≤ forsTrees := by
  unfold yN
  calc ∑ κ, ∏ κ', nearFactor κ κ' (Ms.map fun m => m κ') ≤ ∑ _κ : FTree, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun κ _ => Finset.prod_le_one fun κ' _ => nearFactor_le_one κ κ' _
    _ = forsTrees := by
        simp only [Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul, mul_one]

end leanSphincs.Security.H0
