module

public import Proof.V2.Core.Initial
public import Proof.V2.Core.Lift
public import Proof.V2.Core.Obl
public import Proof.V2.Front.Interface

@[expose] public section

/-!
# Theorem C: the closing (PHASE1B-v2 §8.1; SELECTION §5)

Given the front end (`FrontEnd`), a supersolution at budget `x = q + 812` bounds the bad probability of every
strategy within `x` paid steps and `N` signatures (L1, `Mdp.badProb_le`, through the projection to hazard states:
`FrontEnd.badProb_le`). At the initial state the risk is bounded by the obligation's expectation plus the
truncation and phantom terms (steps 1–4 of PHASE1B-v2 §8.1; SELECTION §5 on standard, with the cap term `Λ(0, x)`).
Step 5 is the arithmetic `closing_arith`, step 6 the trivial range `x ≥ 2^143`.
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

open Security.HiddenDebt (spaceReal)

/-! ## Facts about the initial state and `ν` -/

/-- The initial hazard state is not bad. -/
theorem init_not_bad : ¬ HState.init.IsBad := by
  simp [HState.IsBad, HState.init, HState.Revealed, HState.Compatible]

/-- `u = xν < ½` for `x < 2^143`. -/
theorem x_nu_lt {x : ℕ} (hx : x < 2 ^ 143) : (x : ℝ) * nu < 1 / 2 := by
  have h : (x : ℝ) < 2 ^ 143 := by exact_mod_cast hx
  rw [nu_eq]
  calc (x : ℝ) * (1 / 2) ^ 144 < 2 ^ 143 * (1 / 2) ^ 144 := by gcongr
    _ = 1 / 2 := by norm_num

theorem capOf_pos (x : ℕ) : 0 < capOf x := by
  unfold capOf Security.H0.LmaxOf
  positivity

/-! ## L1 through the projection (BLUEPRINT §6.2; PHASE1B-v2 §6.5) -/

open Classical in
/-- **L1 for the front end**: a supersolution at budget `x` bounds the probability that a strategy within `x`
paid steps and `k` signatures reaches a bad state, by its value at the initial hazard state. The potential of
`Mdp.badProb_le` is `R(proj s, n, k)` inside the invariant (`Inv`) and `1` outside it; inside it the probes are at
most `x < 2^143`, as `FrontEnd.kernel_row` requires. -/
theorem FrontEnd.badProb_le (F : FrontEnd) {x : ℕ} (hx : x < 2 ^ 143) (S : Supersolution x) (σ : F.M.Strategy)
    {k : ℕ} (hW : σ.Within x k) : σ.badProb F.init ≤ S.R HState.init x k := by
  let V : F.M.St → ℕ → ℕ → ℝ≥0∞ := fun s n k => if Inv x (F.proj s) n then S.R (F.proj s) n k else 1
  have hV1 : ∀ s n k, V s n k ≤ 1 := fun s n k => by
    simp only [V]
    split_ifs
    · exact S.le_one _ _ _
    · exact le_rfl
  have hbad : ∀ s n k, F.M.bad s → 1 ≤ V s n k := fun s n k hs => by
    simp only [V]
    split_ifs
    · exact (S.of_bad _ _ _ (F.bad_proj s hs)).ge
    · exact le_rfl
  have hstep : ∀ s a n k, ¬ F.M.bad s →
      expect (F.M.step s a) (fun s' => V s' n k) ≤ V s (n + F.M.cost a) (k + F.M.signs a) := by
    intro s a n k _
    by_cases hI : Inv x (F.proj s) (n + F.M.cost a)
    · have hV : V s (n + F.M.cost a) (k + F.M.signs a) = S.R (F.proj s) (n + F.M.cost a) (k + F.M.signs a) :=
        ite_eq_left hI
      rw [hV]
      by_cases hpb : (F.proj s).IsBad
      · rw [S.of_bad _ _ _ hpb]
        exact expect_le_const _ fun s' => hV1 s' n k
      · have hK := F.kernel_row s a hpb (lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hI.1) hx)
        have hI' : Inv x (F.proj s) (n + (F.classify s a).cost) := by rw [F.cost_eq]; exact hI
        have hInv := hK.inv_step hI'
        have h1 : expect (F.M.step s a) (fun s' => V s' n k) =
            expect ((F.M.step s a).map F.proj) (fun σ' => S.R σ' n k) := by
          rw [expect_map]
          refine expect_congr_support _ fun s' hs' => ?_
          exact ite_eq_left (hInv _ ((PMF.mem_support_map_iff _ _ _).2 ⟨s', hs', rfl⟩))
        rw [h1]
        have h2 := S.step (F.proj s) (F.classify s a) _ n k hpb hK hI'
        rwa [F.cost_eq, F.signs_eq] at h2
    · have hV : V s (n + F.M.cost a) (k + F.M.signs a) = 1 := ite_eq_right hI
      rw [hV]
      exact expect_le_const _ fun s' => hV1 s' n k
  calc σ.badProb F.init ≤ V F.init x k := Mdp.badProb_le V hbad hstep σ F.init x k hW
    _ = S.R HState.init x k := by
        simp only [V, F.proj_init]
        exact ite_eq_left (Inv.init x)

/-! ## Steps 1–4 of the closing (leaves) -/

/-- **Theorem C, steps 1–4, automated** (PHASE1B-v2 §8.1): initial completion (class U, `Ψ₀ = A_C(0, x) M_x`),
truncation of `Y ∼ Bin(x, 2ν)` at 64 (`≤ 2u·2^-302`), the phantom term (`≤ u·2^-131` [num], `E[c] ≤ 1.85`),
and the envelope `Φ_d ≤ Φ⁺` (`cν ≤ ½` on the real support). `u = xν`. -/
theorem closing_auto (hN : signatureLimit = 32610000) (hb : subtreeHeight = 28) (hH : totalHeight = 28)
    (hk : forsTrees = 16) (ha : forsHeight = 10) (x : ℕ) (h812 : 812 ≤ x) (hx : x < 2 ^ 143) :
    risk pAuto HState.init x signatureLimit ≤
      oblExp signatureLimit (x * nu) +
        ENNReal.ofReal (2 * (x * nu) * (1 / 2) ^ 302 + (x * nu) * (1 / 2) ^ 131) := by
  have hν := nu_pos
  have hu0 : (0 : ℝ) ≤ x * nu := by positivity
  have hu := (x_nu_lt hx).le
  have hN64 : ((signatureLimit + 64 : ℕ) : ℝ) / 2 ^ totalHeight ≤ 1 / 2 := by rw [hN, hH]; norm_num
  have hp : pAuto ≤ ENNReal.ofReal (2 * nu) := by
    unfold pAuto nuE
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  -- the mean load is at most `μ = (N + 63) 2^-28 ≈ 0.1215`; `R = 6` is past the mode
  have hK : ∀ M, M ≤ signatureLimit + 63 →
      phantomCoef M ≤ ENNReal.ofReal (17 * (1 / 2) ^ 160 * 120000) := by
    intro M hM
    rw [hN] at hM
    refine phantomCoef_le_ofReal hk ha M 6 (μ := 32610063 / 2 ^ 28) ?_ (by norm_num) (by norm_num) ?_
    · rw [hb]
      gcongr
      exact_mod_cast (by omega : M ≤ 32610063)
    · norm_num [Finset.sum_range_succ, Nat.factorial]
  refine (risk_init_le pAuto pAuto_le_one x signatureLimit hu hN64 _ hK).trans ?_
  have ht : binomAvg x pAuto (fun y => if 65 ≤ y then 1 else 0) ≤
      ENNReal.ofReal (2 * (x * nu) * (1 / 2) ^ 302) := by
    refine (binomAvg_tail65_le x (by positivity) hp pAuto_le_one).trans (ENNReal.ofReal_le_ofReal ?_)
    -- `2^302 ≤ 65!` (`log₂ 65! ≈ 302.02`)
    have h65 : (2 : ℝ) ^ 302 ≤ (65 : ℕ).factorial := by
      exact_mod_cast (by decide +kernel : 2 ^ 302 ≤ (65 : ℕ).factorial)
    have hB : (1 : ℝ) ^ 64 / (65 : ℕ).factorial ≤ (1 / 2) ^ 302 := by
      rw [one_pow, one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
      exact h65
    calc ((x : ℝ) * (2 * nu)) ^ 65 / (65 : ℕ).factorial ≤ x * (2 * nu) * (1 / 2) ^ 302 :=
          pow65_div_le (c := 1) (by positivity) (by linarith) hB
      _ = 2 * (x * nu) * (1 / 2) ^ 302 := by rw [show (x : ℝ) * (2 * nu) = 2 * (x * nu) by ring]
  have hph : ENNReal.ofReal (17 * (1 / 2) ^ 160 * 120000) * (x * pAuto) ≤
      ENNReal.ofReal ((x * nu) * (1 / 2) ^ 131) := by
    calc ENNReal.ofReal (17 * (1 / 2) ^ 160 * 120000) * (x * pAuto)
        ≤ ENNReal.ofReal (17 * (1 / 2) ^ 160 * 120000) * ENNReal.ofReal (x * (2 * nu)) := by
          gcongr
          exact natCast_mul_le_ofReal x hp
      _ = ENNReal.ofReal (17 * (1 / 2) ^ 160 * 120000 * 2 * (x * nu)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          ring_nf
      _ ≤ ENNReal.ofReal ((x * nu) * (1 / 2) ^ 131) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h : 17 * (1 / 2 : ℝ) ^ 160 * 120000 * 2 ≤ (1 / 2) ^ 131 := by norm_num
          nlinarith
  calc _ ≤ ENNReal.ofReal (2 * (x * nu) * (1 / 2) ^ 302) + oblExp signatureLimit (x * nu) +
        ENNReal.ofReal ((x * nu) * (1 / 2) ^ 131) := add_le_add (add_le_add ht le_rfl) hph
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        ring

/-- **Theorem C, steps 1–3, standard** (SELECTION §5): `Y ∼ Bin(x, p_std(x))`, `P(Y ≥ 65) ≤ 2u·2^-146.0` [num]
(stated with the weaker `2u·2^-140`), phantom term `≤ u·2^-128.8` [num] (stated with the weaker `2^-128`), envelope
as on automated. -/
theorem closing_std (hN : signatureLimit = 340000) (hb : subtreeHeight = 20) (hH : totalHeight = 28)
    (hk : forsTrees = 16) (ha : forsHeight = 10) (x : ℕ) (h812 : 812 ≤ x) (hx : x < 2 ^ 143) :
    risk (pStd x) HState.init x signatureLimit ≤
      oblExp signatureLimit (x * nu) +
        ENNReal.ofReal (2 * (x * nu) * (1 / 2) ^ 140 + (x * nu) * (1 / 2) ^ 128) := by
  have hν := nu_pos
  have hu0 : (0 : ℝ) ≤ x * nu := by positivity
  have hu := (x_nu_lt hx).le
  have hN64 : ((signatureLimit + 64 : ℕ) : ℝ) / 2 ^ totalHeight ≤ 1 / 2 := by rw [hN, hH]; norm_num
  have hp1 := pStd_le_one hH hb x h812 hx
  have hp := pStd_le_eleven hH hb x h812 hx
  -- the mean load is at most `μ = (N + 63) 2^-20 ≈ 0.3243`; `R = 10` is past the mode
  have hK : ∀ M, M ≤ signatureLimit + 63 →
      phantomCoef M ≤ ENNReal.ofReal (17 * (1 / 2) ^ 160 * 15000000) := by
    intro M hM
    rw [hN] at hM
    refine phantomCoef_le_ofReal hk ha M 10 (μ := 340063 / 2 ^ 20) ?_ (by norm_num) (by norm_num) ?_
    · rw [hb]
      gcongr
      exact_mod_cast (by omega : M ≤ 340063)
    · norm_num [Finset.sum_range_succ, Nat.factorial]
  refine (risk_init_le (pStd x) hp1 x signatureLimit hu hN64 _ hK).trans ?_
  have ht : binomAvg x (pStd x) (fun y => if 65 ≤ y then 1 else 0) ≤
      ENNReal.ofReal (2 * (x * nu) * (1 / 2) ^ 140) := by
    refine (binomAvg_tail65_le x (by positivity) hp hp1).trans (ENNReal.ofReal_le_ofReal ?_)
    -- `11^65 2^75 ≤ 65!`, i.e. `(11/2)^64 / 65! ≤ 2^-139 / 11`
    calc ((x : ℝ) * (11 * nu)) ^ 65 / (65 : ℕ).factorial ≤ x * (11 * nu) * (2 * (1 / 2) ^ 140 / 11) :=
          pow65_div_le (c := 11 / 2) (by positivity) (by linarith) (by norm_num [Nat.factorial])
      _ = 2 * (x * nu) * (1 / 2) ^ 140 := by ring
  have hph : ENNReal.ofReal (17 * (1 / 2) ^ 160 * 15000000) * (x * pStd x) ≤
      ENNReal.ofReal ((x * nu) * (1 / 2) ^ 128) := by
    calc ENNReal.ofReal (17 * (1 / 2) ^ 160 * 15000000) * (x * pStd x)
        ≤ ENNReal.ofReal (17 * (1 / 2) ^ 160 * 15000000) * ENNReal.ofReal (x * (11 * nu)) := by
          gcongr
          exact natCast_mul_le_ofReal x hp
      _ = ENNReal.ofReal (17 * (1 / 2) ^ 160 * 15000000 * 11 * (x * nu)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          ring_nf
      _ ≤ ENNReal.ofReal ((x * nu) * (1 / 2) ^ 128) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h : 17 * (1 / 2 : ℝ) ^ 160 * 15000000 * 11 ≤ (1 / 2) ^ 128 := by norm_num
          nlinarith
  calc _ ≤ ENNReal.ofReal (2 * (x * nu) * (1 / 2) ^ 140) + oblExp signatureLimit (x * nu) +
        ENNReal.ofReal ((x * nu) * (1 / 2) ^ 128) := add_le_add (add_le_add ht le_rfl) hph
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        ring

/-! ## Step 5: the arithmetic (PHASE1B-v2 §8.1 step 5; SELECTION §5 step 5) -/

set_option exponentiation.threshold 600 in
/-- `2(q + 2^70)·2^-256 + ε_ctr + 2u(1 − 2^-110) + E ≤ (q + 814)/2^143` for `u = (q + 812)ν`, `E ≤ u·2^-120`. -/
theorem closing_arith (q : ℕ) (E : ℝ) (hE : E ≤ ((q : ℝ) + 812) * nu * (1 / 2) ^ 120) :
    2 * ((q : ℝ) + 2 ^ 70) / 2 ^ 256 + epsCtr + 2 * (((q : ℝ) + 812) * nu) * (1 - (1 / 2) ^ 110) + E ≤
      ((q : ℝ) + 814) / 2 ^ 143 := by
  have heps : epsCtr ≤ (1 / 2 : ℝ) ^ 450 :=
    epsCtr_le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num))
  rw [nu_eq] at hE ⊢
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  norm_num at hE heps ⊢
  linarith

/-- The target in `ℝ≥0∞`. -/
theorem ofReal_target (q : ℕ) :
    ENNReal.ofReal (((q : ℝ) + 814) / 2 ^ 143) = ((q : ℝ≥0∞) + 814) / ((2 ^ 143 : ℕ) : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
  push_cast
  norm_num

/-- `ofReal` of a sum of three nonnegative terms. -/
theorem ofReal_add3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal a + (ENNReal.ofReal b + ENNReal.ofReal c) = ENNReal.ofReal (a + b + c) := by
  rw [ENNReal.ofReal_add (by positivity) hc, ENNReal.ofReal_add ha hb, add_assoc]

/-! ## Theorem C (PHASE1B-v2 §8.1; SELECTION §5) -/

/-- The closing from a bound on the bad probability: if every adversary's strategy has bad probability at most
`ofReal(2u(1 − 2^-110) + E)` with `E ≤ u·2^-120`, the key has 143 bits with slack 814. Step 6 (`x ≥ 2^143`) is the
trivial range. -/
theorem bits_of_bad (F : FrontEnd) (hV : Security.verifierHashCalls = 812)
    (hbad : ∀ x : ℕ, 812 ≤ x → x < 2 ^ 143 → ∀ σ : F.M.Strategy, σ.Within x signatureLimit →
      ∃ E : ℝ, 0 ≤ E ∧ E ≤ (x : ℝ) * nu * (1 / 2) ^ 120 ∧
        σ.badProb F.init ≤ ENNReal.ofReal (2 * (x * nu) * (1 - (1 / 2) ^ 110)) + ENNReal.ofReal E) :
    Game.HasSecurityBits 143 814 := by
  intro q adversary hown hbound
  by_cases hbig : 2 ^ 143 ≤ q + 814
  · refine le_trans (prEvent_le_one _) ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast hbig
  obtain ⟨σ, hW, hadv⟩ := F.reduction q adversary hown hbound
  rw [hV] at hW
  obtain ⟨E, hE0, hE, hσ⟩ := hbad (q + 812) (by omega) (by omega) σ hW
  have hu : (0 : ℝ) ≤ 2 * (((q + 812 : ℕ) : ℝ) * nu) * (1 - (1 / 2) ^ 110) := by
    have := nu_pos
    have h2 : (0 : ℝ) ≤ 1 - (1 / 2) ^ 110 := by norm_num
    positivity
  have hA : (0 : ℝ) ≤ 2 * ((q : ℝ) + 2 ^ 70) / 2 ^ 256 + epsCtr := by have := epsCtr_nonneg; positivity
  calc Game.forgeAdvantage adversary
      ≤ ENNReal.ofReal (2 * ((q : ℝ) + 2 ^ 70) / 2 ^ 256 + epsCtr) + σ.badProb F.init := hadv
    _ ≤ ENNReal.ofReal (2 * ((q : ℝ) + 2 ^ 70) / 2 ^ 256 + epsCtr) +
          (ENNReal.ofReal (2 * (((q + 812 : ℕ) : ℝ) * nu) * (1 - (1 / 2) ^ 110)) + ENNReal.ofReal E) :=
        add_le_add le_rfl hσ
    _ = ENNReal.ofReal (2 * ((q : ℝ) + 2 ^ 70) / 2 ^ 256 + epsCtr +
          2 * (((q + 812 : ℕ) : ℝ) * nu) * (1 - (1 / 2) ^ 110) + E) :=
        ofReal_add3 hA hu hE0
    _ ≤ ENNReal.ofReal (((q : ℝ) + 814) / 2 ^ 143) := by
        refine ENNReal.ofReal_le_ofReal ?_
        push_cast at hE ⊢
        exact closing_arith q E hE
    _ = ((q : ℝ≥0∞) + 814) / ((2 ^ 143 : ℕ) : ℝ≥0∞) := ofReal_target q

set_option exponentiation.threshold 600 in
/-- **Theorem C, automated** (PHASE1B-v2 §8.1): the front end, the automated supersolution (`λ = 1`), steps 1–4
and (OBL) give 143 bits with slack 814. -/
theorem theoremC_auto (F : FrontEnd) (hV : Security.verifierHashCalls = 812) (hland : landE = 1)
    (hN : signatureLimit = 32610000) (hb : subtreeHeight = 28) (hH : totalHeight = 28) (hk : forsTrees = 16)
    (ha : forsHeight = 10) (hobl : OBL signatureLimit) :
    Game.HasSecurityBits 143 814 := by
  refine bits_of_bad F hV fun x h812 hx σ hW => ?_
  have hu0 : (0 : ℝ) ≤ x * nu := by have := nu_pos; positivity
  have hu : 812 * nu ≤ x * nu := by
    have := nu_pos
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h812) this.le
  have hu1 : (x : ℝ) * nu < 1 / 2 := x_nu_lt hx
  refine ⟨2 * (x * nu) * (1 / 2) ^ 302 + (x * nu) * (1 / 2) ^ 131, by positivity, ?_, ?_⟩
  · have h : 2 * (1 / 2 : ℝ) ^ 302 + (1 / 2) ^ 131 ≤ (1 / 2) ^ 120 := by norm_num
    calc 2 * (x * nu) * (1 / 2 : ℝ) ^ 302 + (x * nu) * (1 / 2) ^ 131
        = (x * nu) * (2 * (1 / 2 : ℝ) ^ 302 + (1 / 2) ^ 131) := by ring
      _ ≤ (x * nu) * (1 / 2) ^ 120 := mul_le_mul_of_nonneg_left h hu0
  calc σ.badProb F.init ≤ risk pAuto HState.init x signatureLimit :=
        F.badProb_le hx (supersolutionAuto hH hk ha hland (budget_of_lt hx)) σ hW
    _ ≤ oblExp signatureLimit (x * nu) +
          ENNReal.ofReal (2 * (x * nu) * (1 / 2) ^ 302 + (x * nu) * (1 / 2) ^ 131) :=
        closing_auto hN hb hH hk ha x h812 hx
    _ ≤ _ := add_le_add (hobl _ hu hu1) le_rfl

set_option exponentiation.threshold 600 in
/-- **Theorem C, standard** (SELECTION §5): as on automated, with `P = min(1, R + Λ)` and the cap term
`Λ(0, x) ≤ 2^-512`. -/
theorem theoremC_std (F : FrontEnd) (hV : Security.verifierHashCalls = 812)
    (hN : signatureLimit = 340000) (hb : subtreeHeight = 20) (hH : totalHeight = 28) (hk : forsTrees = 16)
    (ha : forsHeight = 10) (hobl : OBL signatureLimit) :
    Game.HasSecurityBits 143 814 := by
  refine bits_of_bad F hV fun x h812 hx σ hW => ?_
  have hu0 : (0 : ℝ) ≤ x * nu := by have := nu_pos; positivity
  have hu : 812 * nu ≤ x * nu := by
    have := nu_pos
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h812) this.le
  have hu1 : (x : ℝ) * nu < 1 / 2 := x_nu_lt hx
  refine ⟨2 * (x * nu) * (1 / 2) ^ 140 + (x * nu) * (1 / 2) ^ 128 + (1 / 2) ^ 512, by positivity, ?_, ?_⟩
  · have h1 : (812 : ℝ) * (1 / 2) ^ 144 ≤ x * nu := by rw [← nu_eq]; exact hu
    have h2 : ((1 : ℝ) / 2) ^ 512 ≤ 812 * (1 / 2) ^ 144 * (1 / 2) ^ 130 := by norm_num
    have h3 : 2 * (1 / 2 : ℝ) ^ 140 + (1 / 2) ^ 128 + (1 / 2) ^ 130 ≤ (1 / 2) ^ 120 := by norm_num
    have h4 : (812 : ℝ) * (1 / 2) ^ 144 * (1 / 2) ^ 130 ≤ (x * nu) * (1 / 2) ^ 130 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    calc 2 * (x * nu) * (1 / 2 : ℝ) ^ 140 + (x * nu) * (1 / 2) ^ 128 + (1 / 2) ^ 512
        ≤ (x * nu) * (2 * (1 / 2 : ℝ) ^ 140 + (1 / 2) ^ 128 + (1 / 2) ^ 130) := by nlinarith
      _ ≤ (x * nu) * (1 / 2) ^ 120 := mul_le_mul_of_nonneg_left h3 hu0
  have hstd : riskStd x HState.init x signatureLimit ≤
      risk (pStd x) HState.init x signatureLimit + capLam x 0 x := by
    unfold riskStd
    rw [ite_eq_right (by
      rintro (h | h)
      · exact init_not_bad h
      · exact absurd h (Nat.not_le.2 (capOf_pos x)))]
    exact min_le_right _ _
  have hcap : capLam x 0 x ≤ ENNReal.ofReal ((1 / 2) ^ 512) := by
    refine (capLam_start x).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  calc σ.badProb F.init ≤ riskStd x HState.init x signatureLimit :=
        F.badProb_le hx (supersolutionStd hH hk ha hb (budget_of_lt hx) h812 hx) σ hW
    _ ≤ risk (pStd x) HState.init x signatureLimit + capLam x 0 x := hstd
    _ ≤ (oblExp signatureLimit (x * nu) +
          ENNReal.ofReal (2 * (x * nu) * (1 / 2) ^ 140 + (x * nu) * (1 / 2) ^ 128)) +
          ENNReal.ofReal ((1 / 2) ^ 512) :=
        add_le_add (closing_std hN hb hH hk ha x h812 hx) hcap
    _ ≤ ENNReal.ofReal (2 * (x * nu) * (1 - (1 / 2) ^ 110)) +
          (ENNReal.ofReal (2 * (x * nu) * (1 / 2) ^ 140 + (x * nu) * (1 / 2) ^ 128) +
            ENNReal.ofReal ((1 / 2) ^ 512)) := by
        rw [add_assoc]
        exact add_le_add (hobl _ hu hu1) le_rfl
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end leanSphincs.V2
