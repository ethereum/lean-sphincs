module

public import Proof.Qrpm.Assembly.SkeletonMixed

@[expose] public section

/-!
# Sharpened structural and trial counts (multi-user QRPM)

`Load.round_count` relaxes the number of structural rounds to `2^76`. The same cardinal injection
(the positions are the union of the images of their constructors) gives, for both profiles,

* `card_position_lt`: fewer than `2^57` positions;
* `card_round_le`: at most `6 · #Position ≤ 2^60` rounds;
* `card_trials_le`: at most `2^29 · 2^18 = 2^47` honest WOTS+C trials per key vector.

For `n` users the structural rows `Fin n × Round` number at most `n · 2^60` (`card_rows_le`) and
the static rows `Fin n × (Round ⊕ trials)` of the joint forest at most `n · (2^60 + 2^47)`
(`card_idx_le`, `card_forest_le`); for `n ≤ 2^40` these are `≤ 2^100` and `≤ 2^101`
(`card_rows_le_pow`, `card_forest_le_pow`), the trials alone `≤ 2^87`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge leanSphincs.Security Spec Finset

/-- The positions are the union of the images of the constructors. -/
theorem card_position_le_sum [Params] :
    Fintype.card Position ≤
      numLayers * (2 ^ totalHeight * (2 ^ maxLayerHeight * (numChains * (chainLength - 1)))) +
      numLayers * (2 ^ totalHeight * 2 ^ maxLayerHeight) +
      numLayers * (2 ^ totalHeight * (maxLayerHeight * 2 ^ maxLayerHeight)) +
      2 ^ totalHeight * (forsTrees * 2 ^ forsHeight) +
      2 ^ totalHeight * (forsTrees * (forsHeight * 2 ^ forsHeight)) + 2 ^ totalHeight := by
  have union_image {D I : Type} [DecidableEq D] [Fintype I] (s : Finset D) (f : I → D) :
      #(s ∪ univ.image f) ≤ #s + Fintype.card I :=
    (card_union_le _ _).trans (Nat.add_le_add le_rfl (card_image_le.trans (le_of_eq card_univ)))
  have h₀ {D I : Type} [DecidableEq D] [Fintype I] (f : I → D) :
      #(univ.image f) ≤ Fintype.card I := card_image_le.trans (le_of_eq card_univ)
  refine (union_image _ _).trans ?_
  refine (Nat.add_le_add (union_image _ _) le_rfl).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (union_image _ _) le_rfl) le_rfl).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (union_image _ _) le_rfl) le_rfl)
    le_rfl).trans ?_
  have last {D A B : Type} [Fintype A] [Fintype B] [DecidableEq D] (f : A → D) (g : B → D) :
      #(univ.image f ∪ univ.image g) ≤ Fintype.card A + Fintype.card B :=
    (union_image _ g).trans (Nat.add_le_add (h₀ _) le_rfl)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (last _ _) le_rfl)
    le_rfl) le_rfl) le_rfl).trans ?_
  simp only [Fintype.card_prod, Layer, TreeIndex, ChainStep, ChainIndex, LeafIndex, Index,
    FTree, FLeaf, Fintype.card_fin]
  gcongr
  rw [Fintype.card_sigma]
  refine (sum_le_card_nsmul _ _ (2 ^ forsHeight) fun i _ ↦ ?_).trans ?_
  · rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  · simp [FLevel]

/-- **Fewer than `2^57` structural positions**, for both profiles. -/
theorem card_position_lt (p : Profile) : Fintype.card (@Position p.params) < 2 ^ 57 := by
  let _ := p.params
  refine (card_position_le_sum).trans_lt ?_
  cases p <;> decide

/-- **At most `2^60` structural rounds** (`≤ 6` per position). -/
theorem card_round_le (p : Profile) : Fintype.card (@Paths.Round p.params) ≤ 2 ^ 60 := by
  let _ := p.params
  refine (Fintype.card_le_of_injective (fun r : Paths.Round ↦ r.val) Subtype.val_injective).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  have := card_position_lt p
  omega

/-- At most `2^47` honest trials (`2^29` active keys, `2^18` counters). -/
theorem card_trials_le (p : Profile) : #(@FixedTrial.trials p.params) ≤ 2 ^ 47 :=
  @FixedTrial.card_trials_le p.params (Qrom.Assembly.Commit.keyBound_profile_le p)

/-- The static rows of one user: rounds and trials. -/
theorem card_idx_le (p : Profile) :
    Fintype.card (@SkeletonMixed.Idx p.params) ≤ 2 ^ 60 + 2 ^ 47 := by
  let _ := p.params
  rw [Fintype.card_sum, Fintype.card_coe]
  exact Nat.add_le_add (card_round_le p) (card_trials_le p)

/-- `R = n · #Round ≤ n · 2^60`. -/
theorem card_rows_le (p : Profile) (n : ℕ) :
    Fintype.card (Fin n × @Paths.Round p.params) ≤ n * 2 ^ 60 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul le_rfl (card_round_le p)

/-- `N = n · #trials ≤ n · 2^47`. -/
theorem card_trialRows_le (p : Profile) (n : ℕ) :
    Fintype.card (Fin n × ↥(@FixedTrial.trials p.params)) ≤ n * 2 ^ 47 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  exact Nat.mul_le_mul le_rfl (card_trials_le p)

/-- `I = R + N ≤ n · (2^60 + 2^47)`. -/
theorem card_forest_le (p : Profile) (n : ℕ) :
    Fintype.card (Fin n × @SkeletonMixed.Idx p.params) ≤ n * (2 ^ 60 + 2 ^ 47) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul le_rfl (card_idx_le p)

theorem card_rows_le_pow (p : Profile) {n : ℕ} (hn : n ≤ 2 ^ 40) :
    Fintype.card (Fin n × @Paths.Round p.params) ≤ 2 ^ 100 :=
  (card_rows_le p n).trans ((Nat.mul_le_mul hn le_rfl).trans_eq (by norm_num))

theorem card_trialRows_le_pow (p : Profile) {n : ℕ} (hn : n ≤ 2 ^ 40) :
    Fintype.card (Fin n × ↥(@FixedTrial.trials p.params)) ≤ 2 ^ 87 :=
  (card_trialRows_le p n).trans ((Nat.mul_le_mul hn le_rfl).trans_eq (by norm_num))

theorem card_forest_le_pow (p : Profile) {n : ℕ} (hn : n ≤ 2 ^ 40) :
    Fintype.card (Fin n × @SkeletonMixed.Idx p.params) ≤ 2 ^ 101 :=
  (card_forest_le p n).trans ((Nat.mul_le_mul hn le_rfl).trans (by norm_num))

end leanSphincs.QuantumGame.Multi.Qrpm
