module

public import Proof.V2.Core.Potential
public import Proof.V2.Front.Rows

@[expose] public section

/-!
# Generic step lemmas (PHASE1B-v2 §4)

Fix a non-bad completed state `τ` with `n + 1` steps left and a law `μ` of the next completed state, *as seen at
`τ`*: bad with probability `π_w`, the stay state `τ'` (`τ` with `p ↦ p'`), or a non-bad target `τ_j` with
probability `π_j`. The row to prove is

  `(Row)  Σ_j π_j Ψ₀(τ_j, n) + (1 − π_w − π_tr) Ψ₀(τ', n) ≥ Ψ₀(τ, n+1)`,

that is `Ψ₀(τ, n+1) ≤ E_μ[Ψ₀(·, n)]` (`Row`; bad outcomes have `Ψ₀ = 0`). Lemmas L-AC, L-I, L-II, L-K, L-T and
L-Δc give it from rate hypotheses.
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

open Security.HiddenDebt (spaceReal)
open Classical

/-- **(Row)** at `τ` for the law `μ` (PHASE1B-v2 §4). -/
def Row (μ : PMF HState) (τ : HState) (n : ℕ) : Prop :=
  psi0 τ (n + 1) ≤ expect μ fun s => psi0 s n

/-- `π_w`: the mass of bad outcomes. -/
noncomputable def badMass (μ : PMF HState) : ℝ≥0∞ := μ.toOuterMeasure {s | s.IsBad}

/-- `π_tr`: the mass of the targets, the non-bad outcomes `s` with `Ψ₀(s, n) < Ψ₀(τ', n)`. The other non-bad
outcomes count as stays: PHASE1B-v2 §4's stay state is `τ'` "possibly with one more excluded value", and any
outcome with `Ψ₀ ≥ Ψ₀(τ')` contributes at least a stay's value to (Row). -/
noncomputable def targetMass (μ : PMF HState) (τ' : HState) (n : ℕ) : ℝ≥0∞ :=
  μ.toOuterMeasure {s | ¬ s.IsBad ∧ psi0 s n < psi0 τ' n}

/-- A law whose outcomes are bad, stays (`Ψ₀ ≥ Ψ₀(τ')`), or satisfy `Target`. -/
def Outcomes (μ : PMF HState) (τ' : HState) (n : ℕ) (Target : HState → Prop) : Prop :=
  ∀ s ∈ μ.support, s.IsBad ∨ psi0 τ' n ≤ psi0 s n ∨ Target s

/-- `A_C(p, n) ζ^T` at `τ`: the reference value of the target ratios `t̃_j` and `t_j`. -/
noncomputable def baseValue (τ : HState) (p n : ℕ) : ℝ≥0∞ :=
  armedA (ENNReal.ofReal τ.coverC) p n * ENNReal.ofReal (zeta ^ τ.ticketCount)

/-- The class-U bonus is in force: class U with `m > 0`. -/
def BonusOn (τ : HState) : Prop := τ.InU ∧ 0 < mPar τ.cR τ.cHat

/-! ## The factors of `Ψ₀` and the split of a law -/

theorem psi0_ne_top (τ : HState) (n : ℕ) : psi0 τ n ≠ ⊤ := by
  unfold psi0
  split_ifs
  · exact ENNReal.zero_ne_top
  · exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (Security.Unified.bellmanA_le_budget _ _ _)) ENNReal.ofReal_ne_top

theorem psi0_of_not_bad {τ : HState} (h : ¬ τ.IsBad) (n : ℕ) :
    psi0 τ n = armedA (ENNReal.ofReal τ.coverC) τ.probes n *
      ENNReal.ofReal (classFactor τ n * zeta ^ τ.ticketCount) := by
  simp only [psi0, h, ↓reduceIte]

/-- Without the class-U bonus the class factor does not grow with `n`. -/
theorem classFactor_succ_le_of_not_bonus {τ : HState} (hM : ¬ BonusOn τ) (n : ℕ) :
    classFactor τ (n + 1) ≤ classFactor τ n := by
  by_cases hU : τ.InU
  · have hm : mPar τ.cR τ.cHat = 0 := le_antisymm (not_lt.1 fun h => hM ⟨hU, h⟩) (mPar_nonneg _ _)
    simp [classFactor_of_InU hU, Mfac, hm]
  · rw [classFactor_of_not_InU hU, classFactor_of_not_InU hU]
    split_ifs
    · rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg theta_nonneg n) theta_le_one
    · exact le_rfl

/-- `f_p ≤ 1` while `p < S`. -/
theorem fPE_le_one {p : ℕ} (hp : (p : ℝ) < spaceReal) : fPE p ≤ 1 :=
  mul_le_one' (ENNReal.ofReal_le_one.2 (by
    have : 0 ≤ 1 / (spaceReal - p) := div_nonneg zero_le_one (by linarith)
    linarith)) tsub_le_self

/-- `1 − γ_p = f_p` in `ℝ≥0∞`, while `p + 1 ≤ S`. -/
theorem one_sub_gammaPE (p : ℕ) (hp : (p : ℝ) + 1 ≤ spaceReal) : 1 - gammaPE p = fPE p := by
  have hS := Security.HiddenDebt.spaceReal_pos
  have ha0 : 0 ≤ aP p := by unfold aP; exact div_nonneg zero_le_one (by linarith)
  have ha1 : aP p ≤ 1 := by unfold aP; rw [div_le_one (by linarith)]; linarith
  have hf0 : 0 ≤ fP p := mul_nonneg one_sub_nu_pos.le (by linarith)
  have hf1 : fP p ≤ 1 := by
    unfold fP
    nlinarith [nu_pos, one_sub_nu_pos]
  rw [fPE_eq p hp, gammaPE, gammaP, ENNReal.ofReal_sub _ hf0, ENNReal.ofReal_one,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.ofReal_le_one.2 hf1)]

/-- The mass of the stays: the non-bad outcomes with `Ψ₀ ≥ Ψ₀(τ')`. -/
noncomputable def stayMass (μ : PMF HState) (τ' : HState) (n : ℕ) : ℝ≥0∞ :=
  μ.toOuterMeasure {s | ¬ s.IsBad ∧ ¬ psi0 s n < psi0 τ' n}

/-- Bad outcomes, targets and stays exhaust the law. -/
theorem badMass_add_targetMass_add_stayMass (μ : PMF HState) (τ' : HState) (n : ℕ) :
    badMass μ + targetMass μ τ' n + stayMass μ τ' n = 1 := by
  simp only [badMass, targetMass, stayMass, PMF.toOuterMeasure_apply]
  rw [← tsum_add, ← tsum_add, ← PMF.tsum_coe μ]
  refine tsum_congr fun s => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hb : s.IsBad <;> by_cases hlt : psi0 s n < psi0 τ' n <;> simp [hb, hlt]

theorem badMass_add_targetMass_le_one (μ : PMF HState) (τ' : HState) (n : ℕ) :
    badMass μ + targetMass μ τ' n ≤ 1 :=
  (badMass_add_targetMass_add_stayMass μ τ' n) ▸ le_self_add

/-- **The split of a law seen at `τ'`**: stays are worth at least `Ψ₀(τ', n)` and targets at least `Q`, so
`Ψ₀(τ', n)(1 − π_w − π_tr) + Q π_tr ≤ E_μ[Ψ₀(·, n)]`. -/
theorem split_le_expect (μ : PMF HState) (τ' : HState) (n : ℕ) (Q : ℝ≥0∞) {Target : HState → Prop}
    (hout : Outcomes μ τ' n Target) (hT : ∀ s, Target s → Q ≤ psi0 s n) :
    psi0 τ' n * (1 - badMass μ - targetMass μ τ' n) + Q * targetMass μ τ' n ≤
      expect μ fun s => psi0 s n := by
  have hstay : 1 - badMass μ - targetMass μ τ' n ≤ stayMass μ τ' n := by
    rw [tsub_tsub, tsub_le_iff_right, add_comm, ← badMass_add_targetMass_add_stayMass μ τ' n]
  refine (add_le_add_left (mul_le_mul_right hstay _) _).trans ?_
  simp only [stayMass, targetMass, PMF.toOuterMeasure_apply, expect]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun s => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hs : s ∈ μ.support
  · rcases hout s hs with hb | hst | ht
    · simp [hb]
    · simp only [not_lt.2 hst, and_false, ite_false, mul_zero, add_zero]
      split_ifs
      · rw [mul_comm]; exact mul_le_mul_right hst _
      · simp
    · by_cases hb : s.IsBad
      · simp [hb]
      by_cases hlt : psi0 s n < psi0 τ' n
      · simp only [hb, hlt, not_false_eq_true, not_true_eq_false, and_true, and_false, ite_true, ite_false,
          mul_zero, zero_add]
        rw [mul_comm]; exact mul_le_mul_right (hT s ht) _
      · simp only [hb, hlt, not_false_eq_true, and_true, and_false, ite_true, ite_false, mul_zero, add_zero]
        rw [mul_comm]; exact mul_le_mul_right (not_lt.1 hlt) _
  · rw [PMF.mem_support_iff, not_not] at hs
    simp [hs]

/-- `x (1 − a − b) + y b` in `ℝ≥0∞` as one real, for reals `a, b ≥ 0` with `a + b ≤ 1`. -/
theorem ofReal_split (x y a b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    ENNReal.ofReal x * (1 - ENNReal.ofReal a - ENNReal.ofReal b) + ENNReal.ofReal y * ENNReal.ofReal b =
      ENNReal.ofReal (x * (1 - a - b) + y * b) := by
  rw [tsub_tsub, ← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul hy, ← ENNReal.ofReal_add (mul_nonneg hx (by linarith))
      (mul_nonneg hy hb), sub_sub]

/-- A mass of a law, as a real. -/
theorem ofReal_toReal_mass {m : ℝ≥0∞} (h : m ≤ 1) : ENNReal.ofReal m.toReal = m :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h)

/-! ## L-AC (PHASE1B-v2 §4.1) -/

/-- **Lemma L-AC** (classes A and C, and U with `m = 0`). With a step ratio `r` such that `Ψ₀(τ, n+1) ≤ r Ψ₀(τ', n)`
(probe: `r = f_p` by A1; digest: `1 − C` by A2; other: `1 − γ⋆`, or `1 − 36ν` in class C, by A5), (Row) holds when
`π_w + Σ_j π_j (1 − t_j)⁺ ≤ 1 − r`, `t_j = Ψ₀(τ_j, n)/Ψ₀(τ', n)`. -/
theorem row_AC (μ : PMF HState) (τ τ' : HState) (n : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1)
    (hratio : psi0 τ (n + 1) ≤ r * psi0 τ' n)
    (hAC : badMass μ + ∑' s, (if s.IsBad ∨ s = τ' then 0 else μ s * (1 - psi0 s n / psi0 τ' n)) ≤ 1 - r) :
    Row μ τ n := by
  set P := psi0 τ' n with hP
  have hPt : P ≠ ⊤ := psi0_ne_top τ' n
  have hpt : ∀ s, μ s * P ≤ μ s * psi0 s n + P * ((if s.IsBad then μ s else 0) +
      if s.IsBad ∨ s = τ' then 0 else μ s * (1 - psi0 s n / P)) := by
    intro s
    by_cases hb : s.IsBad
    · simp only [hb, ite_true, true_or, add_zero]
      rw [mul_comm]
      exact le_add_self
    by_cases he : s = τ'
    · subst he
      exact le_self_add
    simp only [hb, he, ite_false, or_self, zero_add]
    rw [mul_left_comm, ← mul_add]
    refine mul_le_mul_right ?_ _
    rcases le_or_gt P (psi0 s n) with hle | hlt
    · exact le_add_right hle
    have hP0 : P ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
    rw [ENNReal.mul_sub fun _ _ => hPt, mul_one, ENNReal.mul_div_cancel hP0 hPt,
      add_tsub_cancel_of_le hlt.le]
  have hsum : P ≤ (expect μ fun s => psi0 s n) + P * (1 - r) := by
    calc P = ∑' s, μ s * P := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ ∑' s, (μ s * psi0 s n + P * ((if s.IsBad then μ s else 0) +
            if s.IsBad ∨ s = τ' then 0 else μ s * (1 - psi0 s n / P))) := tsum_le_tsum hpt
      _ = (expect μ fun s => psi0 s n) + P * (badMass μ +
            ∑' s, if s.IsBad ∨ s = τ' then 0 else μ s * (1 - psi0 s n / P)) := by
          rw [tsum_add, ENNReal.tsum_mul_left, tsum_add]
          simp only [badMass, PMF.toOuterMeasure_apply, Set.indicator_apply, Set.mem_ofPred_eq]
          rfl
      _ ≤ (expect μ fun s => psi0 s n) + P * (1 - r) := add_le_add_right (mul_le_mul_right hAC P) _
  have hsplit : r * P + (1 - r) * P = P := by rw [← add_mul, add_tsub_cancel_of_le hr, one_mul]
  have hfin : (1 - r) * P ≠ ⊤ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hPt
  refine hratio.trans ((ENNReal.add_le_add_iff_right hfin).1 ?_)
  rw [hsplit, mul_comm (1 - r)]
  exact hsum

/-- The L-AC step ratio of a probe (A1 and `θ ≤ 1`): `Ψ₀(τ, n+1) ≤ f_p Ψ₀(τ⁺, n)` when `M_τ = 1`. -/
theorem ratio_probe (τ : HState) (n : ℕ) (hM : ¬ BonusOn τ) (hτ : ¬ τ.IsBad)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    psi0 τ (n + 1) ≤ fPE τ.probes * psi0 τ.withProbe n := by
  rw [psi0_of_not_bad hτ, psi0_of_not_bad (τ := τ.withProbe) hτ, ← mul_assoc]
  exact mul_le_mul' (armedA_probe _ _ _ hb) (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (classFactor_succ_le_of_not_bonus hM n) (pow_nonneg zeta_nonneg _)))

/-- The L-AC step ratio of a fresh digest (A2): `Ψ₀(τ, n+1) ≤ (1 − C) Ψ₀(τ, n)` when `M_τ = 1`. -/
theorem ratio_digest (τ : HState) (n : ℕ) (hM : ¬ BonusOn τ) (hτ : ¬ τ.IsBad)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    psi0 τ (n + 1) ≤ (1 - ENNReal.ofReal τ.coverC) * psi0 τ n := by
  simp only [psi0_of_not_bad hτ]
  rw [← mul_assoc]
  exact mul_le_mul' (armedA_digest _ _ _ hb) (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (classFactor_succ_le_of_not_bonus hM n) (pow_nonneg zeta_nonneg _)))

/-- The L-AC step ratio of any other step (A5; `(1 − γ⋆)θ = 1 − 36ν` in class C). -/
theorem ratio_other (τ : HState) (n : ℕ) (hM : ¬ BonusOn τ) (hτ : ¬ τ.IsBad)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    psi0 τ (n + 1) ≤ ENNReal.ofReal (if τ.InC then 1 - 36 * nu else 1 - gammaStar) * psi0 τ n := by
  have hg : 0 ≤ 1 - gammaStar := by rw [one_sub_gammaStar]; positivity
  have hz : 0 ≤ zeta ^ τ.ticketCount := pow_nonneg zeta_nonneg _
  simp only [psi0_of_not_bad hτ]
  have hA := armedA_step (ENNReal.ofReal τ.coverC) τ.probes n hb
  by_cases hC : τ.InC
  · have hU : ¬ τ.InU := fun hU => hU.2.2 hC
    simp only [classFactor_of_not_InU hU, hC, ite_true]
    calc armedA (ENNReal.ofReal τ.coverC) τ.probes (n + 1) * ENNReal.ofReal (theta ^ (n + 1) * zeta ^ τ.ticketCount)
        ≤ ENNReal.ofReal (1 - gammaStar) * armedA (ENNReal.ofReal τ.coverC) τ.probes n *
            ENNReal.ofReal (theta ^ (n + 1) * zeta ^ τ.ticketCount) := mul_le_mul_left hA _
      _ = ENNReal.ofReal (1 - 36 * nu) * (armedA (ENNReal.ofReal τ.coverC) τ.probes n *
            ENNReal.ofReal (theta ^ n * zeta ^ τ.ticketCount)) := by
          rw [← one_sub_gammaStar_mul_theta, ENNReal.ofReal_mul hg, pow_succ, mul_comm (theta ^ n) theta,
            mul_assoc theta, ENNReal.ofReal_mul theta_nonneg]
          ring
  · simp only [hC, ite_false]
    rw [← mul_assoc]
    exact mul_le_mul' hA (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (classFactor_succ_le_of_not_bonus hM n) hz))

/-! ## L-I and L-II (PHASE1B-v2 §4.2, §4.3) -/

/-- The closing of a row in real numbers: if `Ψ₀(τ, n+1) ≤ A·L`, the stays are worth `A·x` and the targets at
least `A·y`, then (Row) follows from `L ≤ x(1 − π_w − π_tr) + y π_tr` for the real masses. -/
theorem row_of_real (μ : PMF HState) (τ τ' : HState) (n : ℕ) (A : ℝ≥0∞) (L x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {Target : HState → Prop} (hout : Outcomes μ τ' n Target)
    (hT : ∀ s, Target s → A * ENNReal.ofReal y ≤ psi0 s n)
    (hψ : psi0 τ (n + 1) ≤ A * ENNReal.ofReal L) (hP : psi0 τ' n = A * ENNReal.ofReal x)
    (hreal : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → ENNReal.ofReal a = badMass μ →
      ENNReal.ofReal b = targetMass μ τ' n → L ≤ x * (1 - a - b) + y * b) :
    Row μ τ n := by
  have h1 := badMass_add_targetMass_le_one μ τ' n
  have hw1 : badMass μ ≤ 1 := le_self_add.trans h1
  have ht1 : targetMass μ τ' n ≤ 1 := le_add_self.trans h1
  set a := (badMass μ).toReal
  set b := (targetMass μ τ' n).toReal
  have ha : ENNReal.ofReal a = badMass μ := ofReal_toReal_mass hw1
  have hb : ENNReal.ofReal b = targetMass μ τ' n := ofReal_toReal_mass ht1
  have hab : a + b ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_add ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg, ha, hb, ENNReal.ofReal_one]
    exact h1
  have hsplit := split_le_expect μ τ' n (A * ENNReal.ofReal y) hout hT
  rw [hP, ← ha, ← hb, mul_assoc, mul_assoc, ← mul_add,
    ofReal_split x y a b hx hy ENNReal.toReal_nonneg ENNReal.toReal_nonneg hab] at hsplit
  exact hψ.trans ((mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (hreal a b ENNReal.toReal_nonneg ENNReal.toReal_nonneg hab ha hb)) A).trans hsplit)

/-- The class-U bonus data: `M_n ≥ 1 ≥ E_n ≥ 0`, `0 < κ ≤ ½`, `M_{n+1} = M_n + κνE_n`. -/
theorem bonus_facts {τ : HState} (hU : BonusOn τ) (n : ℕ) :
    0 ≤ Efac τ.cR τ.cHat n ∧ Efac τ.cR τ.cHat n ≤ 1 ∧ 1 ≤ Mfac τ.cR τ.cHat n ∧ 0 < kappa τ.cR ∧
      kappa τ.cR ≤ 1 / 2 ∧
      Mfac τ.cR τ.cHat (n + 1) = Mfac τ.cR τ.cHat n + kappa τ.cR * nu * Efac τ.cR τ.cHat n := by
  have hk := (mPar_pos_iff _ _).1 hU.2
  obtain ⟨hE0, hE1⟩ := Efac_mem τ.cHat τ.cHat_mul_nu_le_one hk n
  exact ⟨hE0, hE1, one_le_Mfac _ _ τ.cHat_mul_nu_le_one n, hk,
    (kappa_le_half_sub _).trans (by linarith [nu_pos]), Mfac_succ _ _ hU.2 n⟩

/-- **Lemma L-I** (class U, non-probe step, `m > 0`). If `π_w ≤ wν`, `π_w + π_tr ≤ (w + α)ν`, every target has
`Ψ₀(τ_j, n) ≥ A_C(p, n) ζ^T`, and (I-1) `γ⋆ − wν ≥ (1 − γ⋆)κν`, (I-0) `(γ⋆ − wν)(1 + m) ≥ mαν`, then (Row). -/
theorem row_I (μ : PMF HState) (τ : HState) (n : ℕ) (w α : ℝ) (hw0 : 0 ≤ w) (hU : BonusOn τ)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal)
    (hout : Outcomes μ τ n fun s => baseValue τ τ.probes n ≤ psi0 s n)
    (hw : badMass μ ≤ ENNReal.ofReal (w * nu))
    (hwα : badMass μ + targetMass μ τ n ≤ ENNReal.ofReal ((w + α) * nu))
    (hI1 : (1 - gammaStar) * kappa τ.cR * nu ≤ gammaStar - w * nu)
    (hI0 : mPar τ.cR τ.cHat * α * nu ≤ (gammaStar - w * nu) * (1 + mPar τ.cR τ.cHat)) :
    Row μ τ n := by
  have hτ : ¬ τ.IsBad := hU.1.1
  obtain ⟨hE0, hE1, hM1, hk0, -, hMs⟩ := bonus_facts hU n
  set m := mPar τ.cR τ.cHat
  set E := Efac τ.cR τ.cHat n
  set M := Mfac τ.cR τ.cHat n
  set κ := kappa τ.cR
  set z := zeta ^ τ.ticketCount
  have hz : 0 ≤ z := pow_nonneg zeta_nonneg _
  have hν := nu_pos
  have hg : 0 ≤ 1 - gammaStar := by rw [one_sub_gammaStar]; positivity
  have hM : M = 1 + m * (1 - E) := rfl
  have hm0 : 0 ≤ m := mPar_nonneg _ _
  set A := armedA (ENNReal.ofReal τ.coverC) τ.probes n
  refine row_of_real μ τ τ n A ((1 - gammaStar) * (M + κ * nu * E) * z) (M * z) z (by positivity) hz hout
    (fun s hs => by simpa [baseValue] using hs) ?_ ?_ ?_
  · rw [psi0_of_not_bad hτ, classFactor_of_InU hU.1, hMs]
    calc armedA (ENNReal.ofReal τ.coverC) τ.probes (n + 1) * ENNReal.ofReal ((M + κ * nu * E) * z)
        ≤ ENNReal.ofReal (1 - gammaStar) * A * ENNReal.ofReal ((M + κ * nu * E) * z) :=
          mul_le_mul_left (armedA_step _ _ _ hb) _
      _ = A * ENNReal.ofReal ((1 - gammaStar) * (M + κ * nu * E) * z) := by
          rw [mul_assoc (1 - gammaStar), ENNReal.ofReal_mul hg]; ring
  · rw [psi0_of_not_bad hτ, classFactor_of_InU hU.1]
  · intro a b ha hb _ hπw hπ
    have hwa : a ≤ w * nu := by
      rw [← hπw] at hw
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hw0 hν.le)).1 hw
    rw [← hπw, ← hπ, ← ENNReal.ofReal_add ha hb] at hwα
    have hκ : (1 - gammaStar) * κ * nu ≥ 0 := by positivity
    suffices key : (1 - gammaStar) * (M + κ * nu * E) ≤ M * (1 - a - b) + b by nlinarith
    rcases (ENNReal.ofReal_le_ofReal_iff').1 hwα with hab | hab
    · have f1 : 0 ≤ gammaStar - w * nu - (1 - gammaStar) * κ * nu := by linarith
      have f0 : 0 ≤ (gammaStar - w * nu) * (1 + m) - m * α * nu := by linarith
      have hid : M * (1 - a - b) + b - (1 - gammaStar) * (M + κ * nu * E) =
          (M - 1) * ((w + α) * nu - (a + b)) + (w * nu - a) +
            E * (gammaStar - w * nu - (1 - gammaStar) * κ * nu) +
            (1 - E) * ((gammaStar - w * nu) * (1 + m) - m * α * nu) := by
        rw [hM]; ring
      have := mul_nonneg (sub_nonneg.2 hM1) (sub_nonneg.2 hab)
      have := mul_nonneg hE0 f1
      have := mul_nonneg (sub_nonneg.2 hE1) f0
      linarith
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      subst ha0 hb0
      have : (1 - gammaStar) * κ * nu * E ≤ (1 - gammaStar) * κ * nu := mul_le_of_le_one_right hκ hE1
      have : gammaStar ≤ gammaStar * M := le_mul_of_one_le_right (by nlinarith [nu_le_small]) hM1
      nlinarith

/-- The instances of (II-b) (PHASE1B-v2 §4.3, `κ ≤ ½`): a single contact `a_p`, a single hit `ν`, and a hit plus
pair² `ν + 2a_p²` are all `≤ γ_p − (1 − γ_p)κν`, for `p + 1 ≤ S/2`. -/
theorem IIb_instances (p : ℕ) (c : ℝ) (hp : (p : ℝ) + 1 ≤ spaceReal / 2) :
    aP p ≤ gammaP p - (1 - gammaP p) * kappa c * nu ∧
    nu ≤ gammaP p - (1 - gammaP p) * kappa c * nu ∧
    nu + 2 * aP p ^ 2 ≤ gammaP p - (1 - gammaP p) * kappa c * nu := by
  have hS := Security.HiddenDebt.spaceReal_pos
  have hν0 := nu_pos
  have hνs := nu_le_small
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hSp : 0 < spaceReal - p := by linarith
  have hνS : nu * spaceReal = 1 := by rw [nu, one_div, inv_mul_cancel₀ hS.ne']
  have haS : aP p * (spaceReal - p) = 1 := by rw [aP, one_div, inv_mul_cancel₀ hSp.ne']
  have ha_ge : nu ≤ aP p := by
    unfold aP nu
    exact one_div_le_one_div_of_le hSp (by linarith)
  have ha_le : aP p ≤ 2 * nu := by nlinarith
  have hκ : kappa c ≤ 1 / 2 := (kappa_le_half_sub c).trans (by linarith)
  have hγ : gammaP p = aP p + nu - aP p * nu := by rw [gammaP, fP]; ring
  have hγ1 : 0 ≤ 1 - gammaP p := by rw [hγ]; nlinarith
  have hK : (1 - gammaP p) * kappa c * nu ≤ (1 - aP p) * (1 / 2) * nu := by
    have h1 : 1 - gammaP p ≤ 1 - aP p := by rw [hγ]; nlinarith
    calc (1 - gammaP p) * kappa c * nu ≤ (1 - gammaP p) * (1 / 2) * nu :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ hγ1) hν0.le
      _ ≤ (1 - aP p) * (1 / 2) * nu := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> rw [hγ] at hK ⊢ <;> nlinarith

/-- **Lemma L-II** (class U, probe, `p' = p + 1`). If (II-a) `π_w + π_tr ≤ γ_p`, (II-b) `π_w ≤ γ_p − (1 − γ_p)κν`,
(II-c) every target has `Ψ₀(τ_j, n) ≥ E_n A_C(p+1, n) ζ^T`, then (Row). -/
theorem row_II (μ : PMF HState) (τ : HState) (n : ℕ) (hU : BonusOn τ)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal)
    (hout : Outcomes μ τ.withProbe n fun s =>
      ENNReal.ofReal (Efac τ.cR τ.cHat n) * baseValue τ (τ.probes + 1) n ≤ psi0 s n)
    (hIIa : badMass μ + targetMass μ τ.withProbe n ≤ gammaPE τ.probes)
    (hIIb : badMass μ ≤ ENNReal.ofReal (gammaP τ.probes - (1 - gammaP τ.probes) * kappa τ.cR * nu)) :
    Row μ τ n := by
  have hτ : ¬ τ.IsBad := hU.1.1
  obtain ⟨hE0, hE1, hM1, hk0, hk1, hMs⟩ := bonus_facts hU n
  set E := Efac τ.cR τ.cHat n
  set M := Mfac τ.cR τ.cHat n
  set κ := kappa τ.cR
  set z := zeta ^ τ.ticketCount
  have hz : 0 ≤ z := pow_nonneg zeta_nonneg _
  have hν := nu_pos
  have hS := Security.HiddenDebt.spaceReal_pos
  have hp1 : (τ.probes : ℝ) + 1 ≤ spaceReal := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hSp : 0 < spaceReal - τ.probes := by linarith
  have ha0 : 0 ≤ aP τ.probes := by unfold aP; positivity
  have ha1 : aP τ.probes ≤ 1 := by unfold aP; rw [div_le_one hSp]; linarith
  have hf0 : 0 ≤ fP τ.probes := mul_nonneg one_sub_nu_pos.le (by linarith)
  set A := armedA (ENNReal.ofReal τ.coverC) (τ.probes + 1) n
  refine row_of_real μ τ τ.withProbe n A (fP τ.probes * (M + κ * nu * E) * z) (M * z) (E * z) (by positivity)
    (by positivity) hout (fun s hs => ?_) ?_ ?_ ?_
  · refine le_trans (le_of_eq ?_) hs
    rw [baseValue, ENNReal.ofReal_mul hE0]
    ring
  · rw [psi0_of_not_bad hτ, classFactor_of_InU hU.1, hMs]
    calc armedA (ENNReal.ofReal τ.coverC) τ.probes (n + 1) * ENNReal.ofReal ((M + κ * nu * E) * z)
        ≤ fPE τ.probes * A * ENNReal.ofReal ((M + κ * nu * E) * z) :=
          mul_le_mul_left (armedA_probe _ _ _ hb) _
      _ = A * ENNReal.ofReal (fP τ.probes * (M + κ * nu * E) * z) := by
          rw [fPE_eq _ hp1, mul_assoc (fP τ.probes), ENNReal.ofReal_mul hf0]; ring
  · rw [psi0_of_not_bad (τ := τ.withProbe) hτ, classFactor_of_InU (τ := τ.withProbe) hU.1]
    rfl
  · intro a b ha hb _ hπw hπ
    have hf1 : fP τ.probes ≤ 1 := by unfold fP; nlinarith [one_sub_nu_pos, nu_pos]
    have hg : fP τ.probes = 1 - gammaP τ.probes := by rw [gammaP]; ring
    have hK0 : 0 ≤ gammaP τ.probes - (1 - gammaP τ.probes) * κ * nu := by
      have h1 : 0 ≤ 1 - gammaP τ.probes := by rw [← hg]; exact hf0
      have h2 : 1 - gammaP τ.probes ≤ 1 := by rw [← hg]; exact hf1
      have h3 : (1 - gammaP τ.probes) * κ * nu ≤ 1 * (1 / 2) * nu :=
        mul_le_mul_of_nonneg_right (mul_le_mul h2 hk1 hk0.le zero_le_one) hν.le
      have h4 : nu ≤ gammaP τ.probes := by
        have : gammaP τ.probes = nu + aP τ.probes * (1 - nu) := by rw [gammaP, fP]; ring
        rw [this]; nlinarith [one_sub_nu_pos]
      linarith
    have hIIa' : a + b ≤ gammaP τ.probes := by
      rw [← hπw, ← hπ, ← ENNReal.ofReal_add ha hb, gammaPE] at hIIa
      exact (ENNReal.ofReal_le_ofReal_iff (by rw [gammaP]; linarith)).1 hIIa
    have hIIb' : a ≤ gammaP τ.probes - (1 - gammaP τ.probes) * κ * nu := by
      rw [← hπw] at hIIb
      exact (ENNReal.ofReal_le_ofReal_iff hK0).1 hIIb
    suffices key : fP τ.probes * (M + κ * nu * E) ≤ M * (1 - a - b) + E * b by nlinarith
    rw [hg]
    have h1 := mul_nonneg (sub_nonneg.2 (hE1.trans hM1)) (sub_nonneg.2 hIIa')
    have h2 := mul_nonneg hE0 (sub_nonneg.2 hIIb')
    nlinarith

/-- **Lemma L-II** with `m = 0` (class U, or the A-class probe bound): (II-a) alone suffices (with `π_tr` the mass
of outcomes below `Ψ₀(τ⁺, n)`, no condition on targets is needed). -/
theorem row_II_zero (μ : PMF HState) (τ : HState) (n : ℕ) (hτ : ¬ τ.IsBad) (hM : ¬ BonusOn τ)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal)
    (hIIa : badMass μ + targetMass μ τ.withProbe n ≤ gammaPE τ.probes) :
    Row μ τ n := by
  have hp1 : (τ.probes : ℝ) + 1 ≤ spaceReal := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hsplit := split_le_expect μ τ.withProbe n 0 (Target := fun _ => True)
    (fun _ _ => Or.inr (Or.inr trivial)) fun _ _ => zero_le
  rw [zero_mul, add_zero] at hsplit
  calc psi0 τ (n + 1) ≤ fPE τ.probes * psi0 τ.withProbe n := ratio_probe τ n hM hτ hb
    _ = psi0 τ.withProbe n * (1 - gammaPE τ.probes) := by rw [one_sub_gammaPE _ hp1, mul_comm]
    _ ≤ psi0 τ.withProbe n * (1 - badMass μ - targetMass μ τ.withProbe n) := by
        rw [tsub_tsub]; exact mul_le_mul_right (tsub_le_tsub_left hIIa 1) _
    _ ≤ _ := hsplit

/-! ## L-K, L-T, L-Δc (PHASE1B-v2 §4.4–§4.6) -/

theorem fP_nonneg {p : ℕ} (ha1 : aP p ≤ 1) : 0 ≤ fP p :=
  mul_nonneg one_sub_nu_pos.le (by linarith)

/-- The probe constants within the budget: `p + 1 ≤ S`, `0 ≤ a_p ≤ 1`, and `f_p` in `ℝ≥0∞`. -/
theorem probe_facts (τ : HState) (n : ℕ) (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    (τ.probes : ℝ) + 1 ≤ spaceReal ∧ 0 ≤ aP τ.probes ∧ aP τ.probes ≤ 1 ∧
      fPE τ.probes = ENNReal.ofReal (fP τ.probes) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp1 : (τ.probes : ℝ) + 1 ≤ spaceReal := by linarith
  have hSp : 0 < spaceReal - τ.probes := by linarith
  refine ⟨hp1, by unfold aP; positivity, ?_, fPE_eq _ hp1⟩
  unfold aP
  rw [div_le_one hSp]
  linarith


/-- **Lemma L-K** (U → C): a target that only sets `D_ℓ := e_i` has `Ψ₀(τ_j, n) ≥ E_n A_C(p+1, n) ζ^T`, since
`θ^n ≥ (1 − 35ν)^n ≥ E_n` (`ρ ≥ 35`) and the dropped tickets only raise `ζ^{−ΔT}` (REVIEW-DELTA nit: the factor
is `≥ 1`). -/
theorem LK (τ : HState) (ℓ : Key) (i : ChainIndex) (n : ℕ) (hU : BonusOn τ) (_hD : τ.depth ℓ = none)
    (hbad : ¬ (τ.withProbe.setDepth ℓ i).IsBad) :
    ENNReal.ofReal (Efac τ.cR τ.cHat n) * baseValue τ (τ.probes + 1) n ≤ psi0 (τ.withProbe.setDepth ℓ i) n := by
  set τ' := τ.withProbe.setDepth ℓ i
  obtain ⟨hE0, -, -, hk0, -, -⟩ := bonus_facts hU n
  have hC : τ'.InC := ⟨hbad, ℓ, i, by simp [τ', HState.setDepth]⟩
  have hU' : ¬ τ'.InU := fun h => h.2.2 hC
  have hT : τ'.ticketCount ≤ τ.ticketCount := Multiset.card_le_card (Multiset.filter_le _ _)
  have hρ := rho_ge _ _ hU.2
  obtain ⟨hρ0, hρ1⟩ := rho_nu_mem τ.cHat τ.cHat_mul_nu_le_one hk0
  have hEθ : Efac τ.cR τ.cHat n ≤ theta ^ n :=
    pow_le_pow_left₀ (by linarith) ((by nlinarith [nu_pos] : 1 - rho τ.cR τ.cHat * nu ≤ 1 - 35 * nu).trans
      theta_ge) n
  rw [psi0_of_not_bad hbad, classFactor_of_not_InU hU', ite_eq_left_of_eq_true _ _ (eq_true hC), baseValue,
    mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.ofReal_mul hE0]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul hEθ (pow_le_pow_of_le_one zeta_nonneg zeta_le_one hT)
    (pow_nonneg zeta_nonneg _) (pow_nonneg theta_nonneg _))

/-- **Lemma L-T, create** (every class): `(1 − a_p) Ψ₀(τ⁺ + ticket, n) ≥ Ψ₀(τ, n+1)`. -/
theorem LT_create (τ : HState) (ℓ : Key) (i : ChainIndex) (n : ℕ) (hτ : ¬ τ.IsBad) (_hD : τ.depth ℓ = none)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    psi0 τ (n + 1) ≤ (1 - aPE τ.probes) * psi0 (τ.withProbe.addTicket ℓ i) n := by
  obtain ⟨hp1, ha0, ha1, hf⟩ := probe_facts τ n hb
  have hT : (τ.withProbe.addTicket ℓ i).ticketCount = τ.ticketCount + 1 := by
    simp [HState.ticketCount, HState.addTicket, HState.withProbe]
  have hF := classFactor_succ_le τ n
  have hF0 := classFactor_nonneg τ n
  have hz := pow_nonneg zeta_nonneg τ.ticketCount
  have hν := nu_pos
  rw [psi0_of_not_bad hτ, psi0_of_not_bad (τ := τ.withProbe.addTicket ℓ i) hτ, hT]
  calc armedA (ENNReal.ofReal τ.coverC) τ.probes (n + 1) *
        ENNReal.ofReal (classFactor τ (n + 1) * zeta ^ τ.ticketCount)
      ≤ fPE τ.probes * armedA (ENNReal.ofReal τ.coverC) (τ.probes + 1) n *
          ENNReal.ofReal (classFactor τ (n + 1) * zeta ^ τ.ticketCount) :=
        mul_le_mul_left (armedA_probe _ _ _ hb) _
    _ = armedA (ENNReal.ofReal τ.coverC) (τ.probes + 1) n *
          ENNReal.ofReal (fP τ.probes * (classFactor τ (n + 1) * zeta ^ τ.ticketCount)) := by
        rw [hf, ENNReal.ofReal_mul (fP_nonneg ha1)]; ring
    _ ≤ armedA (ENNReal.ofReal τ.coverC) (τ.probes + 1) n *
          ENNReal.ofReal ((1 - aP τ.probes) * (classFactor τ n * zeta ^ (τ.ticketCount + 1))) := by
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        have hζ : (1 - nu) * (1 + nu / 2) ≤ zeta := by unfold zeta; nlinarith
        have h1 : 0 ≤ 1 - aP τ.probes := by linarith
        rw [pow_succ, fP]
        calc (1 - nu) * (1 - aP τ.probes) * (classFactor τ (n + 1) * zeta ^ τ.ticketCount)
            ≤ (1 - nu) * (1 - aP τ.probes) * ((1 + nu / 2) * classFactor τ n * zeta ^ τ.ticketCount) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF hz)
                (mul_nonneg one_sub_nu_pos.le h1)
          _ = (1 - aP τ.probes) * ((1 - nu) * (1 + nu / 2)) * (classFactor τ n * zeta ^ τ.ticketCount) := by
              ring
          _ ≤ (1 - aP τ.probes) * zeta * (classFactor τ n * zeta ^ τ.ticketCount) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζ h1) (mul_nonneg hF0 hz)
          _ = _ := by ring
    _ = (1 - aPE τ.probes) * (armedA (ENNReal.ofReal τ.coverC) (τ.probes + 1) n *
          ENNReal.ofReal (classFactor τ n * zeta ^ (τ.ticketCount + 1))) := by
        rw [ENNReal.ofReal_mul (by linarith), aPE, ENNReal.ofReal_sub _ ha0, ENNReal.ofReal_one]; ring

/-- **Lemma L-T, create without a ticket** (a deep probe at `j < x − 2`): `(1 − a_p) Ψ₀(τ⁺, n) ≥ Ψ₀(τ, n+1)`. -/
theorem LT_deep (τ : HState) (n : ℕ) (hτ : ¬ τ.IsBad) (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    psi0 τ (n + 1) ≤ (1 - aPE τ.probes) * psi0 τ.withProbe n := by
  obtain ⟨hp1, ha0, ha1, hf⟩ := probe_facts τ n hb
  have hF := classFactor_succ_le τ n
  have hF0 := classFactor_nonneg τ n
  have hz := pow_nonneg zeta_nonneg τ.ticketCount
  have hν := nu_pos
  rw [psi0_of_not_bad hτ, psi0_of_not_bad (τ := τ.withProbe) hτ]
  calc armedA (ENNReal.ofReal τ.coverC) τ.probes (n + 1) *
        ENNReal.ofReal (classFactor τ (n + 1) * zeta ^ τ.ticketCount)
      ≤ fPE τ.probes * armedA (ENNReal.ofReal τ.coverC) (τ.probes + 1) n *
          ENNReal.ofReal (classFactor τ (n + 1) * zeta ^ τ.ticketCount) :=
        mul_le_mul_left (armedA_probe _ _ _ hb) _
    _ = armedA (ENNReal.ofReal τ.coverC) (τ.probes + 1) n *
          ENNReal.ofReal (fP τ.probes * (classFactor τ (n + 1) * zeta ^ τ.ticketCount)) := by
        rw [hf, ENNReal.ofReal_mul (fP_nonneg ha1)]; ring
    _ ≤ armedA (ENNReal.ofReal τ.coverC) (τ.probes + 1) n *
          ENNReal.ofReal ((1 - aP τ.probes) * (classFactor τ n * zeta ^ τ.ticketCount)) := by
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        have hζ : (1 - nu) * (1 + nu / 2) ≤ 1 := by nlinarith
        have h1 : 0 ≤ 1 - aP τ.probes := by linarith
        rw [fP]
        calc (1 - nu) * (1 - aP τ.probes) * (classFactor τ (n + 1) * zeta ^ τ.ticketCount)
            ≤ (1 - nu) * (1 - aP τ.probes) * ((1 + nu / 2) * classFactor τ n * zeta ^ τ.ticketCount) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF hz)
                (mul_nonneg one_sub_nu_pos.le h1)
          _ = (1 - aP τ.probes) * ((1 - nu) * (1 + nu / 2)) * (classFactor τ n * zeta ^ τ.ticketCount) := by
              ring
          _ ≤ (1 - aP τ.probes) * 1 * (classFactor τ n * zeta ^ τ.ticketCount) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζ h1) (mul_nonneg hF0 hz)
          _ = _ := by ring
    _ = (1 - aPE τ.probes) * (armedA (ENNReal.ofReal τ.coverC) (τ.probes + 1) n *
          ENNReal.ofReal (classFactor τ n * zeta ^ τ.ticketCount)) := by
        rw [ENNReal.ofReal_mul (by linarith), aPE, ENNReal.ofReal_sub _ ha0, ENNReal.ofReal_one]; ring

/-- **Lemma L-T, use** (every class): `f_p Ψ₀(τ⁺ − ticket, n) ≥ Ψ₀(τ, n+1)`. -/
theorem LT_use (τ : HState) (ℓ : Key) (i : ChainIndex) (n : ℕ) (hτ : ¬ τ.IsBad) (ht : (ℓ, i) ∈ τ.tickets)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    psi0 τ (n + 1) ≤ fPE τ.probes * psi0 (τ.withProbe.useTicket ℓ i) n := by
  have hT : (τ.withProbe.useTicket ℓ i).ticketCount + 1 = τ.ticketCount := by
    simp only [HState.ticketCount, HState.useTicket, HState.withProbe]
    rw [Multiset.card_erase_of_mem ht]
    exact Nat.sub_add_cancel (Multiset.card_pos_iff_exists_mem.2 ⟨_, ht⟩)
  have hF := classFactor_succ_le τ n
  have hF0 := classFactor_nonneg τ n
  have hν := nu_pos
  rw [psi0_of_not_bad hτ, psi0_of_not_bad (τ := τ.withProbe.useTicket ℓ i) hτ, ← mul_assoc]
  refine mul_le_mul' (armedA_probe _ _ _ hb) (ENNReal.ofReal_le_ofReal ?_)
  have hz := pow_nonneg zeta_nonneg (τ.withProbe.useTicket ℓ i).ticketCount
  have hζ : (1 + nu / 2) * zeta ≤ 1 := by unfold zeta; nlinarith
  rw [← hT, pow_succ]
  change classFactor τ (n + 1) * _ ≤ classFactor τ n * _
  calc classFactor τ (n + 1) * (zeta ^ (τ.withProbe.useTicket ℓ i).ticketCount * zeta)
      ≤ (1 + nu / 2) * classFactor τ n * (zeta ^ (τ.withProbe.useTicket ℓ i).ticketCount * zeta) :=
        mul_le_mul_of_nonneg_right hF (mul_nonneg hz zeta_nonneg)
    _ = ((1 + nu / 2) * zeta) * (classFactor τ n * zeta ^ (τ.withProbe.useTicket ℓ i).ticketCount) := by ring
    _ ≤ 1 * (classFactor τ n * zeta ^ (τ.withProbe.useTicket ℓ i).ticketCount) :=
        mul_le_mul_of_nonneg_right hζ (mul_nonneg hF0 hz)
    _ = _ := one_mul _

/-- **Lemma L-Δc, claim** (PHASE1B-v2 §4.6): in a U-class probe row with `m > 0`, a non-bad single-flag target
has `Ψ₀(τ_j, n) ≥ E_n A_C(p+1, n) ζ^T` (`ΔC ≤ 5ν` and `5ν/(1 − 2ν) ≤ 35ν ≤ ρν`). The bound `ΔC ≤ 5ν` uses the key's
shape (`H = 28`, `k = 16`, `a = 10`: the untouched-instance term `3·2^-H·2^-ak` of L-Δc is then negligible). -/
theorem LDc (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (τ : HState) (t : LeafAt) (n : ℕ)
    (hU : BonusOn τ)
    (_hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    ∀ τj ∈ ({τ.withProbe.addSkH t, τ.withProbe.addPre t, τ.withProbe.addLabH t} : Set HState),
      ¬ τj.IsBad → ENNReal.ofReal (Efac τ.cR τ.cHat n) * baseValue τ (τ.probes + 1) n ≤ psi0 τj n := by
  have hδ : 3 * ((2 : ℝ) ^ totalHeight)⁻¹ * (((2 : ℝ) ^ forsHeight) ^ forsTrees)⁻¹ ≤ nu := by
    have h : nu = (1 / 2) ^ 144 := by
      unfold nu Security.HiddenDebt.spaceReal
      rw [digestBits_eq]
      norm_num
    rw [h, hH, hk, ha]
    norm_num
  intro τj hτj hbad
  have hflag : τj.coverC ≤ 3 * τ.coverC + nu ∧ τj.probes = τ.probes + 1 ∧ τj.ticketCount = τ.ticketCount ∧
      τj.depth = τ.depth := by
    rcases hτj with rfl | rfl | rfl
    · exact ⟨(coverC_flag_le τ t).1.trans (by linarith), rfl, rfl, rfl⟩
    · exact ⟨(coverC_flag_le τ t).2.1.trans (by linarith), rfl, rfl, rfl⟩
    · exact ⟨(coverC_flag_le τ t).2.2.trans (by linarith), rfl, rfl, rfl⟩
  obtain ⟨hCj, hp, hT, hD⟩ := hflag
  obtain ⟨hE0, -, -, hk0, -, -⟩ := bonus_facts hU n
  have hν := nu_pos
  have hνs := nu_le_small
  have hC0 := (coverC_le_coverHat τ).1
  have hC2 : τ.coverC < 2 * nu := by
    have h1 : τ.cR < 2 - nu := by
      have := hk0
      unfold kappa at this
      linarith [min_le_left (2 - τ.cR) (1 / 2)]
    have h2 : τ.coverC = τ.cR * nu := by rw [HState.cR, div_mul_cancel₀ _ hν.ne']
    nlinarith
  -- the class factor of the target is at least `1`
  have hnC : ¬ τj.InC := fun ⟨_, ℓ, i, hi⟩ => hU.1.2.2 ⟨hU.1.1, ℓ, i, hD ▸ hi⟩
  have hF := one_le_classFactor_of_not_InC hnC n
  have hz := pow_nonneg zeta_nonneg τ.ticketCount
  rw [psi0_of_not_bad hbad, hp, hT, baseValue, ← mul_assoc]
  refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hz hF))
  -- `E_n A_C ≤ A_{C_j}`
  have hρ := rho_ge _ _ hU.2
  obtain ⟨hρ0, hρ1⟩ := rho_nu_mem τ.cHat τ.cHat_mul_nu_le_one hk0
  rcases le_or_gt τj.coverC τ.coverC with hle | hlt
  · exact (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (Efac_mem τ.cHat τ.cHat_mul_nu_le_one hk0 n).2)).trans
      (armedA_anti_C (ENNReal.ofReal_le_ofReal hle) _ _)
  set d := τj.coverC - τ.coverC
  have hd0 : 0 < d := sub_pos.2 hlt
  have hd5 : d ≤ 5 * nu := by
    have : d ≤ 2 * τ.coverC + nu := by simp only [d]; linarith
    linarith
  have h1C : 0 < 1 - τ.coverC := by linarith
  have hq : d / (1 - τ.coverC) ≤ 35 * nu := by
    rw [div_le_iff₀ h1C]
    nlinarith
  have hq0 : 0 ≤ d / (1 - τ.coverC) := div_nonneg hd0.le h1C.le
  have hsplit : ENNReal.ofReal τj.coverC = ENNReal.ofReal τ.coverC + ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_add hC0 hd0.le]; simp only [d]; ring_nf
  have hlt1 : ENNReal.ofReal τ.coverC + ENNReal.ofReal d < 1 := by
    rw [← hsplit, ENNReal.ofReal_lt_one]; linarith
  have hstep := armedA_cover_step (ENNReal.ofReal τ.coverC) (ENNReal.ofReal d) hlt1 (τ.probes + 1) n
  rw [← hsplit] at hstep
  refine le_trans (mul_le_mul_left ?_ _) hstep
  have hfac : 1 - ENNReal.ofReal d / (1 - ENNReal.ofReal τ.coverC) = ENNReal.ofReal (1 - d / (1 - τ.coverC)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hC0, ← ENNReal.ofReal_div_of_pos h1C,
      ENNReal.ofReal_sub _ hq0]
  rw [hfac, ← ENNReal.ofReal_pow (by linarith)]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) ?_ n)
  nlinarith

end leanSphincs.V2
