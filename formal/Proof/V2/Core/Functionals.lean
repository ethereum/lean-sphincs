module

public import Proof.V2.Front.State
public import Proof.V2.Core.Params
public import Proof.V2.Lib.Bracket

@[expose] public section

/-!
# The padded cover functionals `C`, `Ĉ` (PHASE1B-v2 §1.4, Lemma 1.2)

For each kept instance `I` touched by a disclosure or a flag and each tree `c`, with global availability (all
disclosures): `a_c = max(1, |avail I c|)`, `g_c = max(a_c, |avail I c ∪ opc I c|)`. Then
- `C = 2^-H Σ_I ∏_c (a_c / 2^a)`, the probability that a fresh digest lands on a Covered view (bounded);
- `Ĉ = 2^-H Σ_I F_I / 2^(a k)`, `F_I = Σ_c (∏_{c'≠c} a_{c'}) g_c − (k − 1) ∏_c a_c`, the same for Covered or near;
with `H = totalHeight`, `a = forsHeight`, `k = forsTrees` (on both keys `λ 2^-b = 2^-28`, REVIEW-DELTA nit).
`c = C/ν`, `ĉ = Ĉ/ν`.
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

namespace HState

variable (σ : HState)

/-- The instances touched by some disclosure or flag. -/
def touched : Finset Inst :=
  (σ.views.map fun d => d.view.1).toFinset ∪ (σ.skH ∪ σ.pre ∪ σ.labH).image Prod.fst

/-- `a_c = max(1, |avail I c|)` at the global disclosures. -/
noncomputable def padA (I : Inst) (c : FTree) : ℕ := max 1 (σ.availIn σ.views I c).ncard

/-- `g_c = max(a_c, |avail I c ∪ opc I c|)`. -/
noncomputable def padG (I : Inst) (c : FTree) : ℕ :=
  max (σ.padA I c) (σ.availIn σ.views I c ∪ σ.opcIn σ.views I c).ncard

/-- `F_I = Σ_c (∏_{c'≠c} a_{c'}) g_c − (k − 1) ∏_c a_c` (in `ℝ`). -/
noncomputable def coverNearCount (I : Inst) : ℝ :=
  (∑ c, (∏ c' ∈ Finset.univ.erase c, (σ.padA I c' : ℝ)) * σ.padG I c) -
    ((forsTrees : ℝ) - 1) * ∏ c, (σ.padA I c : ℝ)

/-- `C(σ)`, the padded cover (PHASE1B-v2 §1.4). -/
noncomputable def coverC : ℝ :=
  ((2 : ℝ) ^ totalHeight)⁻¹ * ∑ I ∈ σ.touched, ∏ c, (σ.padA I c : ℝ) / 2 ^ forsHeight

/-- `Ĉ(σ)`, the padded cover-or-near (PHASE1B-v2 §1.4). -/
noncomputable def coverHat : ℝ :=
  ((2 : ℝ) ^ totalHeight)⁻¹ * ∑ I ∈ σ.touched, σ.coverNearCount I / ((2 : ℝ) ^ forsHeight) ^ forsTrees

/-- `c = C/ν`. -/
noncomputable def cR : ℝ := σ.coverC / nu

/-- `ĉ = Ĉ/ν`. -/
noncomputable def cHat : ℝ := σ.coverHat / nu

/-- A view is Covered at the global availability. -/
def CoveredView (v : View) : Prop := ∀ c, v.2 c ∈ σ.availIn σ.views v.1 c

/-- A view is near-armed at the global availability. -/
def NearView (v : View) : Prop :=
  ∃ c, v.2 c ∈ σ.opcIn σ.views v.1 c ∧ ∀ c', c' ≠ c → v.2 c' ∈ σ.availIn σ.views v.1 c'

end HState

/-! ## The padded counts -/

/-- The sibling map is an involution. -/
theorem sib_sib (t : FLeaf) : sib (sib t) = t :=
  Fin.ext (by simp [sib, Nat.xor_assoc])

/-- A set of leaves of a tree has at most `2^a` elements. -/
theorem ncard_leaves_le (s : Set FLeaf) : s.ncard ≤ 2 ^ forsHeight :=
  (Set.ncard_le_ncard (Set.subset_univ s)).trans_eq (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])

namespace HState

theorem one_le_padA (σ : HState) (I : Inst) (c : FTree) : 1 ≤ σ.padA I c := le_max_left _ _

theorem padA_le_padG (σ : HState) (I : Inst) (c : FTree) : σ.padA I c ≤ σ.padG I c := le_max_left _ _

theorem padG_le (σ : HState) (I : Inst) (c : FTree) : σ.padG I c ≤ 2 ^ forsHeight :=
  max_le (max_le Nat.one_le_two_pow (ncard_leaves_le _)) (ncard_leaves_le _)

/-- `F_I` is the bracket of `a` and `g` (`Proof.V2.Lib.Bracket`). -/
theorem coverNearCount_eq (σ : HState) (I : Inst) :
    σ.coverNearCount I = nearBracket Finset.univ (fun c => (σ.padA I c : ℝ)) fun c => (σ.padG I c : ℝ) := by
  have h : ∑ c : FTree, (∏ c' ∈ Finset.univ.erase c, (σ.padA I c' : ℝ)) * σ.padA I c =
      forsTrees * ∏ c, (σ.padA I c : ℝ) := by
    rw [Finset.sum_congr rfl fun c _ => Finset.prod_erase_mul _ _ (Finset.mem_univ c), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold coverNearCount nearBracket
  simp only [mul_sub, Finset.sum_sub_distrib, h]
  ring

/-- `avail ∪ opc` grows with the disclosures and the flags. -/
theorem availIn_union_opcIn_mono {τ τ' : HState} (h : τ.Le τ') (I : Inst) (c : FTree) :
    τ.availIn τ.views I c ∪ τ.opcIn τ.views I c ⊆ τ'.availIn τ'.views I c ∪ τ'.opcIn τ'.views I c := by
  have hav := availIn_mono h.skH h.pre h.labH h.views I c
  rintro t (ht | ⟨-, hcond⟩)
  · exact Or.inl (hav ht)
  by_cases ht' : t ∈ τ'.availIn τ'.views I c
  · exact Or.inl ht'
  refine Or.inr ⟨ht', ?_⟩
  rcases hcond with hlab | hsk | hpre
  · exact Or.inl (labIn_mono h.labH h.views hlab)
  · exact Or.inr (Or.inl (h.skH hsk))
  · exact Or.inr (Or.inr (h.pre hpre))

theorem padA_mono {τ τ' : HState} (h : τ.Le τ') (I : Inst) (c : FTree) : τ.padA I c ≤ τ'.padA I c :=
  max_le_max le_rfl (Set.ncard_le_ncard (availIn_mono h.skH h.pre h.labH h.views I c))

theorem padG_mono {τ τ' : HState} (h : τ.Le τ') (I : Inst) (c : FTree) : τ.padG I c ≤ τ'.padG I c :=
  max_le_max (padA_mono h I c) (Set.ncard_le_ncard (availIn_union_opcIn_mono h I c))

theorem touched_mono {τ τ' : HState} (h : τ.Le τ') : τ.touched ⊆ τ'.touched :=
  Finset.union_subset_union (Multiset.toFinset_subset.2 (Multiset.subset_of_le (Multiset.map_le_map h.views)))
    (Finset.image_subset_image (Finset.union_subset_union (Finset.union_subset_union h.skH h.pre) h.labH))

/-- At a flag-free state `avail = opened` and `opc ⊆ sib(opened)`, so `g_c ≤ 2a_c`. -/
theorem padG_le_two_mul (σ : HState) (hf : σ.FlagFree) (I : Inst) (c : FTree) :
    σ.padG I c ≤ 2 * σ.padA I c := by
  obtain ⟨hsk, hpre, hlab⟩ := hf
  set O := openedIn σ.views I c
  have hsub : σ.availIn σ.views I c ∪ σ.opcIn σ.views I c ⊆ O ∪ sib '' O := by
    rintro t (ht | ⟨-, hcond⟩)
    · rcases ht with ht | ⟨hsp, -⟩
      · exact Or.inl ht
      · simp [hsk, hpre] at hsp
    · rcases hcond with (hl | hl | hl) | hsp | hsp
      · exact Or.inr ⟨sib t, hl, sib_sib t⟩
      · exact Or.inl (by rwa [sib_sib] at hl)
      · simp [hlab] at hl
      · simp [hsk] at hsp
      · simp [hpre] at hsp
  have hO : O.ncard ≤ σ.padA I c :=
    (Set.ncard_le_ncard (Set.subset_union_left : O ⊆ σ.availIn σ.views I c)).trans (le_max_right _ _)
  refine max_le (by omega) ((Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans ?_))
  have := Set.ncard_image_le (f := sib) (s := O)
  omega

end HState

/-! ## Lemma 1.2 (PHASE1B-v2 §1.4) -/

/-- The landing probability in `ℝ`. -/
noncomputable def landR : ℝ := ((2 : ℝ) ^ (totalHeight - subtreeHeight))⁻¹

/-- **Lemma 1.2(a)**: a fresh digest lands on a Covered view with probability at most `C`. -/
theorem landing_covered_le (σ : HState) :
    landR * ({v : View | σ.CoveredView v}.ncard / Fintype.card View : ℝ) ≤ σ.coverC := by
  sorry

/-- **Lemma 1.2(a)**: a fresh digest lands on a Covered or near view with probability at most `Ĉ`. -/
theorem landing_coveredNear_le (σ : HState) :
    landR * ({v : View | σ.CoveredView v ∨ σ.NearView v}.ncard / Fintype.card View : ℝ) ≤ σ.coverHat := by
  sorry

/-- **Lemma 1.2(b)**: `C` and `Ĉ` are nondecreasing in `⪯` (disclosures and flags). -/
theorem coverC_mono {τ τ' : HState} (h : τ.Le τ') : τ.coverC ≤ τ'.coverC := by
  have hf : ∀ (σ : HState) I, 0 ≤ ∏ c, (σ.padA I c : ℝ) / 2 ^ forsHeight := fun σ I => by positivity
  unfold HState.coverC
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ I ∈ τ.touched, ∏ c, (τ.padA I c : ℝ) / 2 ^ forsHeight
      ≤ ∑ I ∈ τ.touched, ∏ c, (τ'.padA I c : ℝ) / 2 ^ forsHeight :=
        Finset.sum_le_sum fun I _ => Finset.prod_le_prod₀ (fun c _ => by positivity) fun c _ =>
          div_le_div_of_nonneg_right (by exact_mod_cast HState.padA_mono h I c) (by positivity)
    _ ≤ ∑ I ∈ τ'.touched, ∏ c, (τ'.padA I c : ℝ) / 2 ^ forsHeight :=
        Finset.sum_le_sum_of_subset_of_nonneg (HState.touched_mono h) fun I _ _ => hf τ' I

/-- **Lemma 1.2(b)**. -/
theorem coverHat_mono {τ τ' : HState} (h : τ.Le τ') : τ.coverHat ≤ τ'.coverHat := by
  have hF : ∀ (σ : HState) I, 0 ≤ σ.coverNearCount I := fun σ I => by
    rw [HState.coverNearCount_eq]
    exact (Finset.prod_nonneg fun c _ => by positivity).trans
      (prod_le_nearBracket _ (fun c => by positivity) fun c => by exact_mod_cast σ.padA_le_padG I c)
  unfold HState.coverHat
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ I ∈ τ.touched, τ.coverNearCount I / ((2 : ℝ) ^ forsHeight) ^ forsTrees
      ≤ ∑ I ∈ τ.touched, τ'.coverNearCount I / ((2 : ℝ) ^ forsHeight) ^ forsTrees := by
        refine Finset.sum_le_sum fun I _ => div_le_div_of_nonneg_right ?_ (by positivity)
        rw [HState.coverNearCount_eq, HState.coverNearCount_eq]
        exact nearBracket_mono _ (fun c => by positivity) (fun c => by exact_mod_cast HState.padA_mono h I c)
          (fun c => by exact_mod_cast τ.padA_le_padG I c) (fun c => by exact_mod_cast HState.padG_mono h I c)
          fun c => by exact_mod_cast τ'.padA_le_padG I c
    _ ≤ ∑ I ∈ τ'.touched, τ'.coverNearCount I / ((2 : ℝ) ^ forsHeight) ^ forsTrees :=
        Finset.sum_le_sum_of_subset_of_nonneg (HState.touched_mono h) fun I _ _ =>
          div_nonneg (hF τ' I) (by positivity)

/-- **Lemma 1.2(c)**: `0 ≤ C ≤ Ĉ ≤ λ`. -/
theorem coverC_le_coverHat (σ : HState) : 0 ≤ σ.coverC ∧ σ.coverC ≤ σ.coverHat ∧ σ.coverHat ≤ landR := by
  have hpow : ∀ I, ∏ c, (σ.padA I c : ℝ) / 2 ^ forsHeight =
      (∏ c, (σ.padA I c : ℝ)) / ((2 : ℝ) ^ forsHeight) ^ forsTrees := fun I => by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have ha0 : ∀ I c, (0 : ℝ) ≤ σ.padA I c := fun I c => by positivity
  have hag : ∀ I c, (σ.padA I c : ℝ) ≤ σ.padG I c := fun I c => by exact_mod_cast σ.padA_le_padG I c
  refine ⟨by unfold HState.coverC; positivity, ?_, ?_⟩
  · unfold HState.coverC HState.coverHat
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => ?_) (by positivity)
    rw [hpow, HState.coverNearCount_eq]
    exact div_le_div_of_nonneg_right (prod_le_nearBracket _ (ha0 I) (hag I)) (by positivity)
  · have hterm : ∀ I, σ.coverNearCount I / ((2 : ℝ) ^ forsHeight) ^ forsTrees ≤ 1 := fun I => by
      rw [div_le_one (by positivity), HState.coverNearCount_eq]
      refine (nearBracket_le_prod _ (ha0 I) (hag I)).trans ?_
      calc ∏ c, (σ.padG I c : ℝ) ≤ ∏ _c : FTree, (2 : ℝ) ^ forsHeight :=
            Finset.prod_le_prod₀ (fun c _ => by positivity) fun c _ => by exact_mod_cast σ.padG_le I c
        _ = ((2 : ℝ) ^ forsHeight) ^ forsTrees := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcard : (σ.touched.card : ℝ) ≤ 2 ^ subtreeHeight := by
      exact_mod_cast (Finset.card_le_univ σ.touched).trans_eq (Fintype.card_fin _)
    have hH : (2 : ℝ) ^ totalHeight = 2 ^ (totalHeight - subtreeHeight) * 2 ^ subtreeHeight := by
      rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]
    unfold HState.coverHat landR
    calc ((2 : ℝ) ^ totalHeight)⁻¹ * ∑ I ∈ σ.touched, σ.coverNearCount I / ((2 : ℝ) ^ forsHeight) ^ forsTrees
        ≤ ((2 : ℝ) ^ totalHeight)⁻¹ * 2 ^ subtreeHeight := by
          refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun I _ => hterm I).trans ?_) (by positivity)
          simpa using hcard
      _ = ((2 : ℝ) ^ (totalHeight - subtreeHeight))⁻¹ := by
          rw [hH, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

/-- **Lemma 1.2(c)**, flag-free states: `ĉ ≤ 17c` (`ĉ = c + Σ_I Σ_c ∏_{c'≠c} d_{c'} t_c`, `t_c ≤ d_c`). -/
theorem coverHat_le_flagFree (σ : HState) (h : σ.FlagFree) :
    σ.coverHat ≤ ((forsTrees : ℝ) + 1) * σ.coverC := by
  suffices hI : ∀ I, σ.coverNearCount I / ((2 : ℝ) ^ forsHeight) ^ forsTrees ≤
      ((forsTrees : ℝ) + 1) * ∏ c, (σ.padA I c : ℝ) / 2 ^ forsHeight by
    unfold HState.coverHat HState.coverC
    calc ((2 : ℝ) ^ totalHeight)⁻¹ * ∑ I ∈ σ.touched, σ.coverNearCount I / ((2 : ℝ) ^ forsHeight) ^ forsTrees
        ≤ ((2 : ℝ) ^ totalHeight)⁻¹ * ∑ I ∈ σ.touched, ((forsTrees : ℝ) + 1) * ∏ c, (σ.padA I c : ℝ) / 2 ^ forsHeight :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => hI I) (by positivity)
      _ = _ := by rw [← Finset.mul_sum]; ring
  intro I
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc',
    HState.coverNearCount_eq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hk : ∑ c : FTree, (∏ c' ∈ Finset.univ.erase c, (σ.padA I c' : ℝ)) * σ.padA I c =
      forsTrees * ∏ c, (σ.padA I c : ℝ) := by
    rw [Finset.sum_congr rfl fun c _ => Finset.prod_erase_mul _ _ (Finset.mem_univ c), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∑ c : FTree, (∏ c' ∈ Finset.univ.erase c, (σ.padA I c' : ℝ)) * (σ.padG I c - σ.padA I c) ≤
      ∑ c : FTree, (∏ c' ∈ Finset.univ.erase c, (σ.padA I c' : ℝ)) * σ.padA I c := by
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := σ.padG_le_two_mul h I c
    have : (σ.padG I c : ℝ) ≤ 2 * σ.padA I c := by exact_mod_cast this
    linarith
  rw [nearBracket]
  linarith

/-- **L-Δc** (PHASE1B-v2 §4.6): one flag multiplies one instance's term by at most 3, so
`ΔC ≤ 2C + 3·2^-H·2^-(ak)` (the second term for an untouched instance). -/
theorem coverC_flag_le (σ : HState) (t : LeafAt) :
    (σ.addSkH t).coverC ≤ 3 * σ.coverC + 3 * ((2 : ℝ) ^ totalHeight)⁻¹ * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ ∧
    (σ.addPre t).coverC ≤ 3 * σ.coverC + 3 * ((2 : ℝ) ^ totalHeight)⁻¹ * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ ∧
    (σ.addLabH t).coverC ≤ 3 * σ.coverC + 3 * ((2 : ℝ) ^ totalHeight)⁻¹ * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ := by
  sorry

end leanSphincs.V2
