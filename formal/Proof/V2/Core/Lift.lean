module

public import Proof.V2.Core.Risk
public import Proof.V2.Core.Push

@[expose] public section

/-!
# The lift: `R` is a supersolution (PHASE1B-v2 §6.5; SELECTION §4.3–§4.5)

For every non-bad `σ` and every step class:
- local steps (neither a fresh digest nor a signature): `E[R(σ', n, k)] ≤ R(σ, n + cost, k + signs)`, proved here
  from H_push (`hpush`), Fubini for the completion operator, its invariance under local steps (P1) and (M6);
- signatures: `E[R(σ', n, k)] ≤ R(σ, n, k+1)` (PHASE1B-v2 §6.1 with SELECTION §4.4), a leaf;
- fresh digests: automated (`λ = 1`, `p_Y = 2ν`, PHASE1B-v2 §6.3 and SELECTION §7) and standard (the combined
  row of SELECTION §4.3 on `P = min(1, R + Λ)`), leaves.

The rows hold for the key's shape (`totalHeight = 28`, `forsTrees = 16`, `forsHeight = 10`; the standard rows also
`subtreeHeight = 20`): L-Δc and the numeric constants of N0 are specific to it.

`supersolutionAuto` and `supersolutionStd` assemble the `Supersolution` structures from these rows. The budget is
`x + 1 ≤ S/2` (`Budget`; PHASE1B-v2 §1.1 uses `p + n + 1 ≤ S/2`, §8.1 `x < S/2`).
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

open Security.HiddenDebt (spaceReal)

/-! ## The budget -/

/-- The budget hypothesis `x + 1 ≤ S/2` (PHASE1B-v2 §1.1, §8.1). -/
def Budget (x : ℕ) : Prop := (x : ℝ) + 1 ≤ spaceReal / 2

/-- `x < 2^143` is within budget at `S = 2^144`. -/
theorem budget_of_lt {x : ℕ} (hx : x < 2 ^ 143) : Budget x := by
  unfold Budget Security.HiddenDebt.spaceReal
  rw [digestBits_eq]
  have h : x + 1 ≤ 2 ^ 143 := hx
  have h' : (x : ℝ) + 1 ≤ 2 ^ 143 := by exact_mod_cast h
  calc (x : ℝ) + 1 ≤ 2 ^ 143 := h'
    _ = 2 ^ 144 / 2 := by norm_num

/-- Within the invariant at budget `x`, `p + n + 1 ≤ S/2`. -/
theorem Inv.probes_real {x : ℕ} (hx : Budget x) {σ : HState} {n : ℕ} (h : Inv x σ n) :
    (σ.probes + n + 1 : ℝ) ≤ spaceReal / 2 := by
  have h1 : ((σ.probes + n : ℕ) : ℝ) ≤ x := by exact_mod_cast h.1
  unfold Budget at hx
  push_cast at h1
  linarith

/-- Within the invariant at `n + 1`, `p + n + 1 < S`. -/
theorem Inv.probes_lt {x : ℕ} (hx : Budget x) {σ : HState} {n : ℕ} (h : Inv x σ (n + 1)) :
    (σ.probes + n + 1 : ℝ) < spaceReal := by
  have h1 := Inv.probes_real hx h
  push_cast at h1
  linarith [Security.HiddenDebt.spaceReal_pos]

theorem StepClass.cost_eq_zero_or_one (s : StepClass) : s.cost = 0 ∨ s.cost = 1 := by
  cases s <;> simp [StepClass.cost]

theorem StepClass.signs_eq_zero_or_one (s : StepClass) : s.signs = 0 ∨ s.signs = 1 := by
  cases s <;> simp [StepClass.signs]

/-- `2ν ≤ 1`. -/
theorem pAuto_le_one : pAuto ≤ 1 := by
  have h : 2 * nu ≤ 1 := by linarith [nu_le_half]
  unfold pAuto nuE
  calc 2 * ENNReal.ofReal nu = ENNReal.ofReal (2 * nu) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h
    _ = 1 := ENNReal.ofReal_one

/-- `p_std(x) ≤ 1` on the range of the theorem, for the standard key (SELECTION §2.2:
`p_std ≤ (2 − λ)ν/((1 − λ)·0.18277)`, by `N0min_ge`). -/
theorem pStd_le_one (hH : totalHeight = 28) (hb : subtreeHeight = 20) (x : ℕ) (hx : 812 ≤ x) (hx' : x < 2 ^ 143) :
    pStd x ≤ 1 := by
  have hl : (landNN : ℝ) = 1 / 256 := by
    unfold landNN
    rw [hH, hb]
    norm_num
  have hN := N0min_ge hH hb x hx hx'
  have hν := nu_le_small
  rw [pStd, ENNReal.ofReal_le_one, hl]
  exact div_le_one_of_le₀ (by nlinarith) (by positivity)

theorem risk_mono_k_le (pY : ℝ≥0∞) (σ : HState) (n : ℕ) {k k' : ℕ} (h : k ≤ k') :
    risk pY σ n k ≤ risk pY σ n k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (risk_mono_k pY σ n _)

/-! ## Local steps (PHASE1B-v2 §6.5, proof for non-sign, non-digest steps) -/

/-- **The lift for local steps** (PHASE1B-v2 §6.5). A local step changes no `Q_m` and no pending element
(`KernelRow.local_frozen`), so the law of the completion is unchanged (`compOp_congr`); Fubini
(`expect_compOp`) moves the step's expectation inside; for each completion `W` H_push gives
`E[g(σ' ⊕ W, n)] ≤ g(σ ⊕ W, n + cost)`; and (M6) (`compOp_le_succ`) moves the completion from `n` to `n + cost`. -/
theorem lift_local (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (pY : ℝ≥0∞) (hp : pY ≤ 1) {x : ℕ}
    (hx : Budget x) (σ : HState) (s : StepClass)
    (μ : PMF HState) (n k : ℕ) (hσ : ¬ σ.IsBad) (hs : s.IsLocal) (hK : KernelRow σ s μ)
    (hI : Inv x σ (n + s.cost)) :
    expect μ (fun σ' => risk pY σ' n k) ≤ risk pY σ (n + s.cost) k := by
  have hc1 : (s.cost : ℝ) ≤ 1 := by
    rcases s.cost_eq_zero_or_one with h | h <;> simp [h]
  have hb : (σ.probes + n + 1 : ℝ) ≤ spaceReal / 2 := by
    have h := Inv.probes_real hx hI
    push_cast at h
    have : (0 : ℝ) ≤ s.cost := Nat.cast_nonneg _
    linarith
  have h1 : expect μ (fun σ' => risk pY σ' n k) =
      expect μ (fun σ' => compOp pY σ n k fun W => gfun (σ'.complete W) n) :=
    expect_congr_support μ fun σ' hσ' => by
      obtain ⟨hc, hm, hsg, -⟩ := hK.local_frozen hs σ' hσ'
      exact compOp_congr pY hc hm hsg n k _
  rw [h1, expect_compOp]
  have hW : ∀ W, expect μ (fun σ' => gfun (σ'.complete W) n) ≤ gfun (σ.complete W) (n + s.cost) := by
    intro W
    have hle : ∀ σ' ∈ μ.support, psi0 (σ'.complete W) n ≤ 1 := fun σ' hσ' => by
      apply psi0_le_one
      have h := hK.probes_le σ' hσ'
      have h' : (σ'.probes : ℝ) ≤ σ.probes + s.cost := by exact_mod_cast h
      show (σ'.probes + n : ℝ) < spaceReal
      linarith [Security.HiddenDebt.spaceReal_pos]
    calc expect μ (fun σ' => gfun (σ'.complete W) n)
        = 1 - expect μ (fun σ' => psi0 (σ'.complete W) n) := expect_one_sub_support μ hle
      _ ≤ 1 - psi0 (σ.complete W) (n + s.cost) := by
          refine tsub_le_tsub_left ?_ 1
          have h := hpush hH hk ha σ s μ hσ hs hK W n hb
          rwa [expect_map] at h
      _ = gfun (σ.complete W) (n + s.cost) := rfl
  calc compOp pY σ n k (fun W => expect μ fun σ' => gfun (σ'.complete W) n)
      ≤ compOp pY σ n k (fun W => gfun (σ.complete W) (n + s.cost)) := compOp_mono pY σ n k hW
    _ ≤ compOp pY σ (n + s.cost) k (fun W => gfun (σ.complete W) (n + s.cost)) := by
        rcases s.cost_eq_zero_or_one with h0 | h1
        · rw [h0]; exact le_rfl
        · rw [h1]
          exact compOp_le_succ pY hp σ n k _ fun W W' h => gfun_complete_mono σ W W' h (n + 1)
    _ = risk pY σ (n + s.cost) k := rfl

/-! ## Signatures and fresh digests (leaves) -/

/-- **Sign row** (PHASE1B-v2 §6.1, with SELECTION §4.4's coupling of the real scan and `T_m` through the same
start): `E[R(σ', n, k)] ≤ R(σ, n, k+1)`. -/
theorem lift_sign (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (pY : ℝ≥0∞) (hp : pY ≤ 1)
    {x : ℕ} (hx : Budget x) (σ : HState) (m : Message)
    (μ : PMF HState) (n k : ℕ) (hσ : ¬ σ.IsBad) (hK : KernelRow σ (.sign m) μ) (hI : Inv x σ n) :
    expect μ (fun σ' => risk pY σ' n k) ≤ risk pY σ n (k + 1) := by
  sorry

/-- Signing does not change the landed-pair counter `L` (SELECTION §4.4: "L and n are unchanged by signing"). -/
theorem KernelRow.sign_landed {σ : HState} {m : Message} {μ : PMF HState} (h : KernelRow σ (.sign m) μ) :
    ∀ σ' ∈ μ.support, σ'.landedLive = σ.landedLive := by
  sorry

/-- **Digest row, automated profile** (PHASE1B-v2 §6.3; SELECTION §7): with `λ = 1` and `p_Y = 2ν`,
`E[R(σ', n, k)] ≤ R(σ, n+1, k)` for a fresh digest. Uses Lemmas MT, EX, Y, (BD), (M6) and
`ω_m ≤ νx < ½` (from `Inv` and `Budget`). -/
theorem lift_digest_auto (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (hland : landE = 1)
    {x : ℕ} (hx : Budget x) (σ : HState) (m : Message)
    (R : Randomness) (μ : PMF HState) (n k : ℕ) (hσ : ¬ σ.IsBad) (hK : KernelRow σ (.digest m R) μ)
    (hI : Inv x σ (n + 1)) :
    expect μ (fun σ' => risk pAuto σ' n k) ≤ risk pAuto σ (n + 1) k := by
  sorry

/-- **Digest row, standard profile, combined with the cap** (SELECTION §4.3, "Combined row"): with
`p_Y = p_std(x)`, `E[P(σ', n, k)] ≤ P(σ, n+1, k)` for a fresh digest, `P = min(1, R + Λ)`. Uses Lemma GR,
Lemma N0 under the cap (`idMass_ge_N0min`, `N0min_ge`), (BD), the exact cap step `capLam_step`, and (M6). -/
theorem lift_digest_std (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (hb : subtreeHeight = 20)
    {x : ℕ} (hx : Budget x) (h812 : 812 ≤ x) (hx' : x < 2 ^ 143) (σ : HState)
    (m : Message) (R : Randomness) (μ : PMF HState) (n k : ℕ) (hσ : ¬ σ.IsBad)
    (hK : KernelRow σ (.digest m R) μ) (hI : Inv x σ (n + 1)) :
    expect μ (fun σ' => riskStd x σ' n k) ≤ riskStd x σ (n + 1) k := by
  sorry

/-! ## The standard potential from the base rows (SELECTION §4.3, "Combined row") -/

theorem riskStd_le_one (x : ℕ) (σ : HState) (n k : ℕ) : riskStd x σ n k ≤ 1 := by
  unfold riskStd
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- A row of `R` that leaves `L` unchanged gives the row of `P = min(1, R + Λ)`: if `L ≥ Lmax` then `P(σ) = 1`;
otherwise every successor has `P(σ') ≤ R(σ') + Λ(L, n)` (a bad successor has `R = 1`), and `Λ` is
nondecreasing in `n`. -/
theorem riskStd_step_of_risk {x : ℕ} (hp : pStd x ≤ 1) (σ : HState) (μ : PMF HState) (n k n' k' : ℕ)
    (hσ : ¬ σ.IsBad) (hL : ∀ σ' ∈ μ.support, σ'.landedLive = σ.landedLive) (hn : n ≤ n')
    (hbase : expect μ (fun σ' => risk (pStd x) σ' n k) ≤ risk (pStd x) σ n' k') :
    expect μ (fun σ' => riskStd x σ' n k) ≤ riskStd x σ n' k' := by
  by_cases hc : capOf x ≤ σ.landedLive
  · unfold riskStd
    rw [ite_eq_left (Or.inr hc)]
    exact expect_le_const μ fun σ' => riskStd_le_one x σ' n k
  have hpt : ∀ σ' ∈ μ.support,
      riskStd x σ' n k ≤ risk (pStd x) σ' n k + capLam x σ.landedLive n := by
    intro σ' hσ'
    unfold riskStd
    rw [hL σ' hσ']
    split_ifs with h
    · rcases h with h | h
      · rw [risk_of_bad _ hp σ' h]; exact le_self_add
      · exact absurd h hc
    · exact min_le_right _ _
  have hσ' : riskStd x σ n' k' = min 1 (risk (pStd x) σ n' k' + capLam x σ.landedLive n') := by
    unfold riskStd
    rw [ite_eq_right (by tauto)]
  rw [hσ']
  refine le_min (expect_le_const μ fun σ' => riskStd_le_one x σ' n k) ?_
  calc expect μ (fun σ' => riskStd x σ' n k)
      ≤ expect μ (fun σ' => risk (pStd x) σ' n k + capLam x σ.landedLive n) := expect_mono_support μ hpt
    _ = expect μ (fun σ' => risk (pStd x) σ' n k) + capLam x σ.landedLive n := by
        rw [expect_add, expect_const]
    _ ≤ risk (pStd x) σ n' k' + capLam x σ.landedLive n' := add_le_add hbase (capLam_mono le_rfl hn)

/-! ## The two supersolutions (PHASE1B-v2 §6.5; SELECTION §4.5) -/

/-- The automated supersolution: `R` with `p_Y = 2ν` (`λ = 1`). -/
noncomputable def supersolutionAuto (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (hland : landE = 1)
    {x : ℕ} (hx : Budget x) : Supersolution x where
  R := risk pAuto
  le_one σ n k := risk_le_one pAuto pAuto_le_one σ n k
  of_bad σ n k h := risk_of_bad pAuto pAuto_le_one σ h n k
  mono_n σ n k hI := risk_mono_n pAuto pAuto_le_one σ n k (Inv.probes_lt hx hI)
  mono_k σ n k := risk_mono_k pAuto σ n k
  step σ s μ n k hσ hK hI := by
    by_cases hs : s.IsLocal
    · exact (lift_local hH hk ha pAuto pAuto_le_one hx σ s μ n k hσ hs hK hI).trans
        (risk_mono_k_le pAuto σ _ (Nat.le_add_right k s.signs))
    · cases s with
      | digest m R => exact lift_digest_auto hH hk ha hland hx σ m R μ n k hσ hK hI
      | sign m => exact lift_sign hH hk ha pAuto pAuto_le_one hx σ m μ n k hσ hK hI
      | _ => exact absurd trivial hs

/-- The standard supersolution: `P = min(1, R + Λ)` with `p_Y = p_std(x)` (SELECTION §2.3). -/
noncomputable def supersolutionStd (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (hb : subtreeHeight = 20)
    {x : ℕ} (hx : Budget x) (h812 : 812 ≤ x) (hx' : x < 2 ^ 143) : Supersolution x where
  R := riskStd x
  le_one := riskStd_le_one x
  of_bad σ n k h := by unfold riskStd; rw [ite_eq_left (Or.inl h)]
  mono_n σ n k hI := by
    have hp := pStd_le_one hH hb x h812 hx'
    have hr := risk_mono_n (pStd x) hp σ n k (Inv.probes_lt hx hI)
    unfold riskStd
    split_ifs
    · exact le_rfl
    · exact min_le_min le_rfl (add_le_add hr (capLam_mono le_rfl (Nat.le_succ n)))
  mono_k σ n k := by
    unfold riskStd
    split_ifs
    · exact le_rfl
    · exact min_le_min le_rfl (add_le_add (risk_mono_k _ σ n k) le_rfl)
  step σ s μ n k hσ hK hI := by
    have hp := pStd_le_one hH hb x h812 hx'
    by_cases hs : s.IsLocal
    · refine riskStd_step_of_risk hp σ μ n k _ _ hσ
        (fun σ' h => (hK.local_frozen hs σ' h).2.2.2.2.2) (Nat.le_add_right n s.cost) ?_
      exact (lift_local hH hk ha (pStd x) hp hx σ s μ n k hσ hs hK hI).trans
        (risk_mono_k_le _ σ _ (Nat.le_add_right k s.signs))
    · cases s with
      | digest m R => exact lift_digest_std hH hk ha hb hx h812 hx' σ m R μ n k hσ hK hI
      | sign m =>
          exact riskStd_step_of_risk hp σ μ n k _ _ hσ hK.sign_landed le_rfl
            (lift_sign hH hk ha (pStd x) hp hx σ m μ n k hσ hK hI)
      | _ => exact absurd trivial hs

end leanSphincs.V2
