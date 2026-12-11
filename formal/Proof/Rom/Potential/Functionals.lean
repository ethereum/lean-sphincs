module

public import Proof.Rom.FrontEnd.Sibling
public import Proof.Rom.Potential.Params
public import Proof.Rom.Lib.Bracket

@[expose] public section

/-!
# The padded cover functionals `C`, `Ĉ`

For each kept instance `I` touched by a disclosure or a flag and each tree `c`, with global availability (all
disclosures): `a_c = max(1, |avail I c|)`, `g_c = max(a_c, |avail I c ∪ opc I c|)`. Then
- `C = 2^-H Σ_I ∏_c (a_c / 2^a)` bounds the probability that a fresh digest lands on a Covered view;
- `Ĉ = 2^-H Σ_I F_I / 2^(a k)`, `F_I = Σ_c (∏_{c'≠c} a_{c'}) g_c − (k − 1) ∏_c a_c`, the same for Covered or near;
with `H = totalHeight`, `a = forsHeight`, `k = forsTrees` (on both keys the landing probability `λ` and the kept
instances `2^b` give `λ 2^-b = 2^-H`). `c = C/ν`, `ĉ = Ĉ/ν`.

The three properties used by the potential:
- a fresh digest lands on a Covered view with probability at most `C`, and on a Covered or near view with
  probability at most `Ĉ` (`landing_covered_le`, `landing_coveredNear_le`);
- `C` and `Ĉ` are nondecreasing in the state order `⪯` (`coverC_mono`, `coverHat_mono`);
- `0 ≤ C ≤ Ĉ ≤ λ` (`coverC_le_coverHat`), and `ĉ ≤ 17c` at flag-free states (`coverHat_le_flagFree`).

One flag (`coverC_flag_le`) changes availability in one tree only, so it raises `C` to at most `3C` plus the
weight of one instance.
-/

open ENNReal

namespace leanSphincs.Rom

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

/-- `C(σ)`, the padded cover. -/
noncomputable def coverC : ℝ :=
  ((2 : ℝ) ^ totalHeight)⁻¹ * ∑ I ∈ σ.touched, ∏ c, (σ.padA I c : ℝ) / 2 ^ forsHeight

/-- `Ĉ(σ)`, the padded cover-or-near. -/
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

/-- `F_I` is the bracket of `a` and `g` (`Proof.Rom.Lib.Bracket`). -/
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

/-! ## Landing probabilities, monotonicity and bounds -/

/-- The landing probability in `ℝ`. -/
noncomputable def landR : ℝ := ((2 : ℝ) ^ (totalHeight - subtreeHeight))⁻¹

/-! ### Counting landed views -/

/-- An instance untouched by disclosures and flags has no available leaf. -/
theorem HState.availIn_eq_empty_of_not_mem_touched {σ : HState} {I : Inst} (hI : I ∉ σ.touched) (c : FTree) :
    σ.availIn σ.views I c = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro (⟨d, hd, h1, -⟩ | ⟨hsp, -⟩)
  · exact hI (Finset.mem_union_left _ (Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨d, hd, h1⟩)))
  · refine hI (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(I, c, u), ?_, rfl⟩))
    rcases hsp with h | h <;> simp [h]

theorem HState.padA_of_not_mem_touched {σ : HState} {I : Inst} (hI : I ∉ σ.touched) (c : FTree) : σ.padA I c = 1 := by
  rw [HState.padA, HState.availIn_eq_empty_of_not_mem_touched hI c, Set.ncard_empty]
  rfl

open Classical in
/-- The views split by instance. -/
theorem ncard_view_eq_sum (P : Inst → (FTree → FLeaf) → Prop) :
    {v : View | P v.1 v.2}.ncard = ∑ I, {f : FTree → FLeaf | P I f}.ncard := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]

open Classical in
/-- The tuples inside given sets. -/
theorem ncard_setOf_forall_mem (A : FTree → Set FLeaf) :
    {f : FTree → FLeaf | ∀ c, f c ∈ A c}.ncard = ∏ c, (A c).ncard := by
  have h : {f : FTree → FLeaf | ∀ c, f c ∈ A c} = ↑(Fintype.piFinset fun c => (A c).toFinset) := by
    ext f
    simp
  rw [h, Set.ncard_coe_finset, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun c _ => (Set.ncard_eq_toFinset_card' _).symm

open Classical in
/-- The tuples with all coordinates in `A`, or one in `O` and the others in `A`. -/
theorem ncard_setOf_near_le (A O : FTree → Set FLeaf) :
    ({f : FTree → FLeaf | (∀ c, f c ∈ A c) ∨ ∃ c, f c ∈ O c ∧ ∀ c', c' ≠ c → f c' ∈ A c'}.ncard : ℝ) ≤
      ∏ c, ((A c).ncard : ℝ) + ∑ c, ((O c).ncard : ℝ) * ∏ c' ∈ Finset.univ.erase c, ((A c').ncard : ℝ) := by
  set AF : FTree → Finset FLeaf := fun c => (A c).toFinset
  have hsub : {f : FTree → FLeaf | (∀ c, f c ∈ A c) ∨ ∃ c, f c ∈ O c ∧ ∀ c', c' ≠ c → f c' ∈ A c'} ⊆
      ↑(Fintype.piFinset AF ∪ Finset.univ.biUnion fun c => Fintype.piFinset (Function.update AF c (O c).toFinset)) := by
    rintro f (hf | ⟨c, hc, hf⟩)
    · exact Finset.mem_union_left _ (Fintype.mem_piFinset.2 fun c => by simpa [AF] using hf c)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, Fintype.mem_piFinset.2 fun c' => ?_⟩)
      by_cases h : c' = c
      · subst h
        simpa using hc
      · simpa [Function.update_of_ne h, AF] using hf c' h
  have hcard : ∀ c, (Fintype.piFinset (Function.update AF c (O c).toFinset)).card =
      (O c).ncard * ∏ c' ∈ Finset.univ.erase c, (A c').ncard := by
    intro c
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c), Function.update_self,
      ← Set.ncard_eq_toFinset_card']
    congr 1
    refine Finset.prod_congr rfl fun c' hc' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hc'), Set.ncard_eq_toFinset_card']
  have h1 := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at h1
  have h2 : (Fintype.piFinset AF ∪ Finset.univ.biUnion fun c =>
      Fintype.piFinset (Function.update AF c (O c).toFinset)).card ≤
      (Fintype.piFinset AF).card + ∑ c, (Fintype.piFinset (Function.update AF c (O c).toFinset)).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  rw [Fintype.card_piFinset] at h2
  simp only [hcard] at h2
  have h3 : ∀ c, (AF c).card = (A c).ncard := fun c => (Set.ncard_eq_toFinset_card' _).symm
  simp only [h3] at h2
  exact_mod_cast h1.trans h2

theorem card_view : Fintype.card View = 2 ^ subtreeHeight * (2 ^ forsHeight) ^ forsTrees := by
  simp [Fintype.card_prod, Fintype.card_fin]

/-- `λ / (2^b (2^a)^k) = 2^-H (2^a)^-k`. -/
theorem landR_div_card_view :
    landR / (Fintype.card View : ℝ) = ((2 : ℝ) ^ totalHeight)⁻¹ * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ := by
  have hH : (2 : ℝ) ^ totalHeight = 2 ^ (totalHeight - subtreeHeight) * 2 ^ subtreeHeight := by
    rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]
  rw [card_view, landR, hH]
  push_cast
  field_simp

/-- At an instance untouched by disclosures and flags, no leaf is one-probe completable. -/
theorem HState.opcIn_eq_empty_of_not_mem_touched {σ : HState} {I : Inst} (hI : I ∉ σ.touched) (c : FTree) :
    σ.opcIn σ.views I c = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, hcond⟩
  have hav := HState.availIn_eq_empty_of_not_mem_touched hI c
  have hlab : ∀ w, ¬ σ.labIn σ.views I c w := by
    rintro w (⟨d, hd, h1, -⟩ | ⟨d, hd, h1, -⟩ | h)
    · exact hI (Finset.mem_union_left _ (Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨d, hd, h1⟩)))
    · exact hI (Finset.mem_union_left _ (Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨d, hd, h1⟩)))
    · exact hI (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(I, c, w), by simp [h], rfl⟩))
  rcases hcond with h | h | h
  · exact hlab _ h
  · exact hI (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(I, c, u), by simp [h], rfl⟩))
  · exact hI (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(I, c, u), by simp [h], rfl⟩))

theorem forsTree_nonempty : Nonempty FTree := ⟨⟨0, Params.forsTrees_pos⟩⟩

/-- A fresh digest lands on a Covered view with probability at most `C`. -/
theorem landing_covered_le (σ : HState) :
    landR * ({v : View | σ.CoveredView v}.ncard / Fintype.card View : ℝ) ≤ σ.coverC := by
  have hcount : ({v : View | σ.CoveredView v}.ncard : ℝ) ≤ ∑ I ∈ σ.touched, ∏ c, (σ.padA I c : ℝ) := by
    have h := ncard_view_eq_sum fun I f => ∀ c, f c ∈ σ.availIn σ.views I c
    simp only [ncard_setOf_forall_mem] at h
    change ({v : View | ∀ c, v.2 c ∈ σ.availIn σ.views v.1 c}.ncard : ℝ) ≤ _
    rw [h, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ σ.touched) fun I _ hI => ?_]
    · refine Finset.sum_le_sum fun I _ => ?_
      push_cast
      exact Finset.prod_le_prod₀ (fun c _ => by positivity) fun c _ => by exact_mod_cast le_max_right _ _
    · obtain ⟨c0⟩ := forsTree_nonempty
      push_cast
      exact Finset.prod_eq_zero (Finset.mem_univ c0) (by
        rw [HState.availIn_eq_empty_of_not_mem_touched hI, Set.ncard_empty, Nat.cast_zero])
  have hprod : ∀ I, ∏ c, (σ.padA I c : ℝ) / 2 ^ forsHeight =
      (∏ c, (σ.padA I c : ℝ)) * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ := fun I => by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_eq_mul_inv]
  rw [mul_div_assoc', mul_comm, mul_div_assoc, landR_div_card_view]
  unfold HState.coverC
  simp only [hprod, ← Finset.sum_mul]
  have h0 : (0 : ℝ) ≤ ((2 : ℝ) ^ totalHeight)⁻¹ * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ := by positivity
  nlinarith

/-- A fresh digest lands on a Covered or near view with probability at most `Ĉ`. -/
theorem landing_coveredNear_le (σ : HState) :
    landR * ({v : View | σ.CoveredView v ∨ σ.NearView v}.ncard / Fintype.card View : ℝ) ≤ σ.coverHat := by
  have hnat : ∀ m : ℕ, (m : ℝ) = 0 ∨ 1 ≤ (m : ℝ) := fun m => by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by exact_mod_cast h)
  have hI : ∀ I, ({f : FTree → FLeaf | (∀ c, f c ∈ σ.availIn σ.views I c) ∨
      ∃ c, f c ∈ σ.opcIn σ.views I c ∧ ∀ c', c' ≠ c → f c' ∈ σ.availIn σ.views I c'}.ncard : ℝ) ≤
      if I ∈ σ.touched then σ.coverNearCount I else 0 := by
    intro I
    refine (ncard_setOf_near_le _ _).trans ?_
    split_ifs with hI
    · rw [HState.coverNearCount_eq]
      refine (nearCount_le_nearBracket _ (fun c => hnat _) fun c => hnat _).trans (le_of_eq ?_)
      congr 1
      · funext c; simp [HState.padA]
      · funext c
        have hdis : Disjoint (σ.availIn σ.views I c) (σ.opcIn σ.views I c) :=
          Set.disjoint_left.2 fun u hu ho => ho.1 hu
        simp only [HState.padG, HState.padA, Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _),
          Nat.cast_max, Nat.cast_one, Nat.cast_add]
    · obtain ⟨c0⟩ := forsTree_nonempty
      simp only [HState.availIn_eq_empty_of_not_mem_touched hI, HState.opcIn_eq_empty_of_not_mem_touched hI,
        Set.ncard_empty, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ c0) rfl).le
  have hcount : ({v : View | σ.CoveredView v ∨ σ.NearView v}.ncard : ℝ) ≤
      ∑ I ∈ σ.touched, σ.coverNearCount I := by
    have h := ncard_view_eq_sum fun I f => (∀ c, f c ∈ σ.availIn σ.views I c) ∨
      ∃ c, f c ∈ σ.opcIn σ.views I c ∧ ∀ c', c' ≠ c → f c' ∈ σ.availIn σ.views I c'
    change ({v : View | (∀ c, v.2 c ∈ σ.availIn σ.views v.1 c) ∨ ∃ c, v.2 c ∈ σ.opcIn σ.views v.1 c ∧
      ∀ c', c' ≠ c → v.2 c' ∈ σ.availIn σ.views v.1 c'}.ncard : ℝ) ≤ _
    rw [h, Nat.cast_sum]
    refine (Finset.sum_le_sum fun I _ => hI I).trans (le_of_eq ?_)
    rw [← Finset.sum_filter]
    simp
  rw [mul_div_assoc', mul_comm, mul_div_assoc, landR_div_card_view]
  unfold HState.coverHat
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have h0 : (0 : ℝ) ≤ ((2 : ℝ) ^ totalHeight)⁻¹ * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ := by positivity
  nlinarith

/-- `C` is nondecreasing in `⪯` (disclosures and flags). -/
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

/-- `Ĉ` is nondecreasing in `⪯` (disclosures and flags). -/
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

/-- `0 ≤ C ≤ Ĉ ≤ λ`. -/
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

/-- At flag-free states `ĉ ≤ 17c` (`ĉ = c + Σ_I Σ_c ∏_{c'≠c} d_{c'} t_c`, `t_c ≤ d_c`). -/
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

/-! ## One flag -/

namespace HState

variable {σ σ' : HState} {t : LeafAt}

theorem OneFlag.touched_subset (h : OneFlag σ σ' t) : σ'.touched ⊆ insert t.1 σ.touched := by
  intro I hI
  simp only [touched, h.views, Finset.mem_union, Finset.mem_image] at hI
  rcases hI with hI | ⟨u, hu, rfl⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hI)
  · have hu' : u ∈ insert t (σ.skH ∪ σ.pre ∪ σ.labH) := by
      rcases hu with (hu | hu) | hu
      · exact (Finset.insert_subset_insert t (Finset.subset_union_left.trans Finset.subset_union_left)) (h.skH hu)
      · exact (Finset.insert_subset_insert t (Finset.subset_union_right.trans Finset.subset_union_left)) (h.pre hu)
      · exact (Finset.insert_subset_insert t Finset.subset_union_right) (h.labH hu)
    rcases Finset.mem_insert.1 hu' with rfl | hu'
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu'))

/-- Away from the flagged tree, availability does not grow. -/
theorem OneFlag.availIn_subset (h : OneFlag σ σ' t) {I : Inst} {c : FTree} (hIc : (I, c) ≠ (t.1, t.2.1)) :
    σ'.availIn σ'.views I c ⊆ σ.availIn σ.views I c := fun u hu =>
  h.mem_availIn (h.views ▸ hu) (fun he => hIc (by rw [← he])) (fun he => hIc (by rw [← he]))

/-- At the flagged tree, availability grows by at most the flagged leaf and its sibling. -/
theorem OneFlag.availIn_subset_insert (h : OneFlag σ σ' t) :
    σ'.availIn σ'.views t.1 t.2.1 ⊆ insert t.2.2 (insert (sib t.2.2) (σ.availIn σ.views t.1 t.2.1)) := by
  intro u hu
  by_cases h1 : u = t.2.2
  · exact Or.inl h1
  by_cases h2 : sib u = t.2.2
  · exact Or.inr (Or.inl (by rw [← h2, sib_sib]))
  refine Or.inr (Or.inr (h.mem_availIn (h.views ▸ hu) (fun he => h1 ?_) (fun he => h2 ?_)))
  · rw [← he]
  · rw [← he]

theorem OneFlag.padA_le (h : OneFlag σ σ' t) {I : Inst} {c : FTree} (hIc : (I, c) ≠ (t.1, t.2.1)) :
    σ'.padA I c ≤ σ.padA I c :=
  max_le_max le_rfl (Set.ncard_le_ncard (h.availIn_subset hIc))

/-- One flag at most triples the padded count of its tree (`a_c ≥ 1`). -/
theorem OneFlag.padA_le_three (h : OneFlag σ σ' t) : σ'.padA t.1 t.2.1 ≤ 3 * σ.padA t.1 t.2.1 := by
  have h1 : (σ'.availIn σ'.views t.1 t.2.1).ncard ≤ (σ.availIn σ.views t.1 t.2.1).ncard + 2 :=
    (Set.ncard_le_ncard h.availIn_subset_insert).trans ((Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_insert_le _ _) 1))
  have h2 := σ.one_le_padA t.1 t.2.1
  have h3 : (σ.availIn σ.views t.1 t.2.1).ncard ≤ σ.padA t.1 t.2.1 := le_max_right _ _
  exact max_le (by omega) (by omega)

/-- The cover term of one instance. -/
noncomputable def coverTerm (σ : HState) (I : Inst) : ℝ := ∏ c, (σ.padA I c : ℝ) / 2 ^ forsHeight

theorem coverTerm_nonneg (σ : HState) (I : Inst) : 0 ≤ σ.coverTerm I := by
  unfold coverTerm; positivity

theorem OneFlag.coverTerm_le (h : OneFlag σ σ' t) {I : Inst} (hI : I ≠ t.1) : σ'.coverTerm I ≤ σ.coverTerm I :=
  Finset.prod_le_prod₀ (fun c _ => by positivity) fun c _ => div_le_div_of_nonneg_right
    (by exact_mod_cast h.padA_le fun he => hI (congrArg Prod.fst he)) (by positivity)

theorem OneFlag.coverTerm_le_three (h : OneFlag σ σ' t) : σ'.coverTerm t.1 ≤ 3 * σ.coverTerm t.1 := by
  unfold coverTerm
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t.2.1), ← Finset.mul_prod_erase _ _ (Finset.mem_univ t.2.1),
    ← mul_assoc]
  refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun c _ => by positivity) fun c hc => div_le_div_of_nonneg_right
    (by exact_mod_cast h.padA_le fun he => (Finset.mem_erase.1 hc).1 (congrArg Prod.snd he))
    (by positivity)) (Finset.prod_nonneg fun c _ => by positivity) (by positivity)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h.padA_le_three) (by positivity)

/-- One flag raises `C` to at most `3C`, plus `3·2^-H·2^-(ak)` for a new instance. -/
theorem OneFlag.coverC_le (h : OneFlag σ σ' t) :
    σ'.coverC ≤ 3 * σ.coverC + 3 * ((2 : ℝ) ^ totalHeight)⁻¹ * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ := by
  have hC : ∀ τ : HState, τ.coverC = ((2 : ℝ) ^ totalHeight)⁻¹ * ∑ I ∈ τ.touched, τ.coverTerm I := fun _ => rfl
  rw [hC, hC]
  set δ := (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹
  have hδ : 0 ≤ δ := by positivity
  suffices hs : ∑ I ∈ σ'.touched, σ'.coverTerm I ≤ 3 * ∑ I ∈ σ.touched, σ.coverTerm I + 3 * δ by
    have hH : (0 : ℝ) ≤ ((2 : ℝ) ^ totalHeight)⁻¹ := by positivity
    nlinarith
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg h.touched_subset fun I _ _ => coverTerm_nonneg σ' I
  have hrest : ∀ s : Finset Inst, t.1 ∉ s → ∑ I ∈ s, σ'.coverTerm I ≤ ∑ I ∈ s, σ.coverTerm I := fun s hs =>
    Finset.sum_le_sum fun I hI => h.coverTerm_le fun he => hs (he ▸ hI)
  have h0 : ∀ s : Finset Inst, 0 ≤ ∑ I ∈ s, σ.coverTerm I := fun s => Finset.sum_nonneg fun I _ =>
    coverTerm_nonneg σ I
  by_cases ht : t.1 ∈ σ.touched
  · rw [Finset.insert_eq_of_mem ht] at hsub
    rw [← Finset.add_sum_erase σ.touched σ'.coverTerm ht] at hsub
    rw [← Finset.add_sum_erase σ.touched σ.coverTerm ht]
    have := hrest (σ.touched.erase t.1) (Finset.notMem_erase t.1 σ.touched)
    have := h.coverTerm_le_three
    have := h0 (σ.touched.erase t.1)
    nlinarith
  · rw [Finset.sum_insert ht] at hsub
    have hT : σ.coverTerm t.1 = δ := by
      simp only [coverTerm, padA_of_not_mem_touched ht, Nat.cast_one, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, δ, one_div, inv_pow]
    have := hrest _ ht
    have := h.coverTerm_le_three
    have := h0 σ.touched
    nlinarith

end HState

/-- **One flag**: a flag multiplies one instance's term by at most 3, so
`ΔC ≤ 2C + 3·2^-H·2^-(ak)` (the second term for an untouched instance). -/
theorem coverC_flag_le (σ : HState) (t : LeafAt) :
    (σ.addSkH t).coverC ≤ 3 * σ.coverC + 3 * ((2 : ℝ) ^ totalHeight)⁻¹ * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ ∧
    (σ.addPre t).coverC ≤ 3 * σ.coverC + 3 * ((2 : ℝ) ^ totalHeight)⁻¹ * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ ∧
    (σ.addLabH t).coverC ≤ 3 * σ.coverC + 3 * ((2 : ℝ) ^ totalHeight)⁻¹ * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ :=
  ⟨(HState.oneFlag_addSkH σ t).coverC_le, (HState.oneFlag_addPre σ t).coverC_le,
    (HState.oneFlag_addLabH σ t).coverC_le⟩

end leanSphincs.Rom
