module

public import Proof.CoverPotential.GenericWitness
public import Proof.CoverBound.NearMoment

@[expose] public section

/-! The near witness. A target is near covered at tree `κ` when the leaf it selects in every other tree is
disclosed by a disclosed view at its index, and so is the sibling of the leaf it selects in tree `κ` (a forged
opening of a leaf needs the value of its sibling, which only an opening of the pair shows); the witness counts
the trees at which the target is near covered. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner leanSphincs.Base.Domination

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable


def NearSub (target : View) (κ : FTree) (D : Multiset View) : Prop :=
  ∀ κ', κ' ≠ κ → TreeCovered target κ' D

/-- Some disclosed view at the target's index discloses the sibling of the leaf the target selects in tree `κ`. -/
def SibCovered (target : View) (κ : FTree) (D : Multiset View) : Prop :=
  ∃ v ∈ D, v.1 = target.1 ∧ v.2 κ = sib (target.2 κ)

/-- The near witness: the number of trees `κ` at which the target is near covered and the sibling of its leaf
is disclosed. -/
noncomputable def witnessNear (target : View) (D : Multiset View) : ℝ≥0∞ :=
  ∑ κ, if NearSub target κ D ∧ SibCovered target κ D then 1 else 0

theorem nearSub_mono {target : View} {κ : FTree} {small large : Multiset View} (hle : small ≤ large)
    (h : NearSub target κ small) : NearSub target κ large :=
  fun κ' hκ => treeCovered_mono hle (h κ' hκ)

theorem sibCovered_mono {target : View} {κ : FTree} {small large : Multiset View} (hle : small ≤ large)
    (h : SibCovered target κ small) : SibCovered target κ large := by
  obtain ⟨v, hv, h1, h2⟩ := h
  exact ⟨v, Multiset.mem_of_le hle hv, h1, h2⟩

theorem witnessNear_le (target : View) (D : Multiset View) : witnessNear target D ≤ forsTrees := by
  unfold witnessNear
  calc ∑ κ, (if NearSub target κ D ∧ SibCovered target κ D then (1 : ℝ≥0∞) else 0) ≤ ∑ _κ : FTree, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun κ _ => by split_ifs <;> simp
    _ = forsTrees := by simp

theorem witnessNear_props : WitnessProps witnessNear := by
  intro v
  refine ⟨fun small large hle => ?_, fun D => ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (witnessNear_le v D)⟩
  unfold witnessNear
  refine Finset.sum_le_sum fun κ _ => ?_
  by_cases h : NearSub v κ small ∧ SibCovered v κ small
  · rw [ite_eq_left h, ite_eq_left ⟨nearSub_mono hle h.1, sibCovered_mono hle h.2⟩]
  · rw [ite_eq_right h]; exact zero_le

theorem treeCovered_of_treeCov {R : List Coordinate} {d : Multiset View} (hD : DInv R d) (digest : MessageDigest)
    (κ : FTree) (hcov : TreeCov (HiddenBridge.revealedSet R) (fullDigestView digest) κ) :
    TreeCovered (Lifetime.localDigestView digest) κ d := by
  unfold TreeCov at hcov
  simp only [fullDigestView, HiddenBridge.revealedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hcov
  obtain ⟨v, hv, h1, h2⟩ := hD _ _ _ hcov
  exact ⟨v, hv, by rw [localDigestView_fst]; exact h1, by rw [localDigestView_snd]; exact h2⟩

theorem sibCovered_of_revealed {R : List Coordinate} {d : Multiset View} (hD : DInv R d) (digest : MessageDigest)
    (κ : FTree) (hsib : sib (digestLeaves digest κ) ∈ HiddenBridge.revealedSet R (digestIndex digest) κ) :
    SibCovered (Lifetime.localDigestView digest) κ d := by
  simp only [HiddenBridge.revealedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsib
  obtain ⟨v, hv, h1, h2⟩ := hD _ _ _ hsib
  exact ⟨v, hv, by rw [localDigestView_fst]; exact h1, by rw [localDigestView_snd]; exact h2⟩

theorem nearWitness_pos {R : List Coordinate} {d : Multiset View} (hD : DInv R d) (digest : MessageDigest)
    (κ : FTree) (hsib : sib (digestLeaves digest κ) ∈ HiddenBridge.revealedSet R (digestIndex digest) κ)
    (hnear : ∀ κ', κ' ≠ κ → TreeCov (HiddenBridge.revealedSet R) (fullDigestView digest) κ') :
    1 ≤ witnessNear (Lifetime.localDigestView digest) d := by
  have hsub : NearSub (Lifetime.localDigestView digest) κ d :=
    fun κ' hκ => treeCovered_of_treeCov hD digest κ' (hnear κ' hκ)
  have hs : SibCovered (Lifetime.localDigestView digest) κ d := sibCovered_of_revealed hD digest κ hsib
  unfold witnessNear
  refine le_trans ?_ (Finset.single_le_sum (f := fun κ => if NearSub (Lifetime.localDigestView digest) κ d ∧
    SibCovered (Lifetime.localDigestView digest) κ d then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le)
    (Finset.mem_univ κ))
  rw [ite_eq_left ⟨hsub, hs⟩]

end leanSphincs.Security.ForsPotential

namespace leanSphincs.Security.H0

variable [Params]

open Concrete ForsPrice leanSphincs.Base.Domination H0Avg ForsPotential


theorem freshAvg_sum' {V β : Type} (U : Finset V) (s : Finset β) (g : β → V → ℝ≥0∞) :
    freshAvg U (fun u => ∑ b ∈ s, g b u) = ∑ b ∈ s, freshAvg U (g b) := by
  unfold freshAvg
  rw [Finset.sum_comm, Finset.mul_sum]

theorem nearSub_iff (l : Fin (2 ^ subtreeHeight)) (τ : FTree → FLeaf) (κ : FTree) (d : Multiset View) :
    NearSub (l, τ) κ d ↔ ∀ κ', κ' = κ ∨ CoverF (τ κ') ((marksAt l d).map fun m => m κ') := by
  unfold NearSub TreeCovered CoverF
  simp only [mem_marks_map]
  constructor
  · intro h κ'
    by_cases hκ : κ' = κ
    · exact Or.inl hκ
    · exact Or.inr (h κ' hκ)
  · intro h κ' hκ
    rcases h κ' with h0 | h1
    · exact absurd h0 hκ
    · exact h1

theorem sibCovered_iff (l : Fin (2 ^ subtreeHeight)) (τ : FTree → FLeaf) (κ : FTree) (d : Multiset View) :
    SibCovered (l, τ) κ d ↔ CoverF (sib (τ κ)) ((marksAt l d).map fun m => m κ) := by
  unfold SibCovered CoverF
  rw [mem_marks_map]

/-- Near covered at the free tree `κ` with the sibling disclosed: tree by tree, the sibling of the leaf is
disclosed at `κ` and the leaf elsewhere. -/
theorem near_iff (l : Fin (2 ^ subtreeHeight)) (τ : FTree → FLeaf) (κ : FTree) (d : Multiset View) :
    NearSub (l, τ) κ d ∧ SibCovered (l, τ) κ d ↔
      ∀ κ', if κ' = κ then CoverF (sib (τ κ')) ((marksAt l d).map fun m => m κ')
        else CoverF (τ κ') ((marksAt l d).map fun m => m κ') := by
  rw [nearSub_iff, sibCovered_iff]
  constructor
  · rintro ⟨h, hs⟩ κ'
    by_cases hκ : κ' = κ
    · rw [ite_eq_left hκ, hκ]
      exact hs
    · rw [ite_eq_right hκ]
      exact (h κ').resolve_left hκ
  · intro h
    refine ⟨fun κ' => ?_, ?_⟩
    · by_cases hκ : κ' = κ
      · exact Or.inl hκ
      · have h' := h κ'
        rw [ite_eq_right hκ] at h'
        exact Or.inr h'
    · have h' := h κ
      rwa [ite_eq_left rfl] at h'

theorem priceNear_decomp (d : Multiset View) :
    priceW witnessNear d = ∑ l : Fin (2 ^ subtreeHeight), κE * yN (marksAt l d) := by
  classical
  unfold priceW
  rw [show (Finset.univ : Finset View) = (Finset.univ : Finset (Fin (2 ^ subtreeHeight) × (FTree → FLeaf)))
    from rfl, freshAvg_prod]
  have hw : ∀ (l : Fin (2 ^ subtreeHeight)) (τ : FTree → FLeaf), witnessNear (l, τ) d =
      ∑ κ, ∏ κ', (fun κ' (t : FLeaf) => if (if κ' = κ then CoverF (sib t) ((marksAt l d).map fun m => m κ')
        else CoverF t ((marksAt l d).map fun m => m κ')) then (1 : ℝ≥0∞) else 0) κ' (τ κ') := by
    intro l τ
    unfold witnessNear
    refine Finset.sum_congr rfl fun κ _ => ?_
    by_cases h : NearSub (l, τ) κ d ∧ SibCovered (l, τ) κ d
    · rw [ite_eq_left h]
      exact (Finset.prod_eq_one fun κ' _ => ite_eq_left ((near_iff l τ κ d).1 h κ')).symm
    · rw [ite_eq_right h]
      rw [near_iff] at h
      obtain ⟨κ', hκ'⟩ := not_forall.1 h
      exact (Finset.prod_eq_zero (Finset.mem_univ κ') (ite_eq_right hκ')).symm
  simp only [hw]
  have hy : ∀ l : Fin (2 ^ subtreeHeight), (freshAvg Finset.univ fun τ : FTree → FLeaf =>
      ∑ κ, ∏ κ', (fun κ' (t : FLeaf) => if (if κ' = κ then CoverF (sib t) ((marksAt l d).map fun m => m κ')
        else CoverF t ((marksAt l d).map fun m => m κ')) then (1 : ℝ≥0∞) else 0) κ' (τ κ')) =
        yN (marksAt l d) := by
    intro l
    unfold yN
    rw [freshAvg_sum']
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [freshAvg_pi_prod (fun κ' (t : FLeaf) => if (if κ' = κ then CoverF (sib t) ((marksAt l d).map fun m => m κ')
        else CoverF t ((marksAt l d).map fun m => m κ')) then (1 : ℝ≥0∞) else 0)]
    refine Finset.prod_congr rfl fun κ' _ => ?_
    unfold nearFactor
    rfl
  simp only [hy]
  unfold freshAvg κE
  rw [Finset.mul_sum, Finset.mul_sum, Finset.card_univ]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end leanSphincs.Security.H0
