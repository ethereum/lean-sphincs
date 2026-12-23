module

public import Proof.Qrpm.Multi.DecoupleLedger
public import Proof.Qrpm.Multi.GraphLaw
public import Proof.Qrpm.Multi.Ledger
public import Proof.Quantum.Compat.MultiRpmSecurity
public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Games.Instances
public import Proof.Quantum.Parallel.DirectToChoice
public import Proof.Quantum.Parallel.Double
public import Proof.Quantum.Compat.Security
public import Proof.Quantum.Multi.Within
public import Proof.Quantum.Multi.Compile

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec QuantumBridge Curves
open scoped ENNReal

variable (p : Profile) {n B d W : ℕ}

/-- The credit needed after the physical cut, including the exact adaptive forecast: the bank at
`(d W, 1)`, the work rows at `(W, 1)`. -/
noncomputable def residual (n B d W : ℕ) : ℝ≥0∞ :=
  bankRow p n B (d * W) 1 (forecastPrice p n B) + sectorRow p n + contactRow p n B W 1 +
    cutRow p n B W 1

/-- Without keys there is nothing to forge. -/
theorem wideRpmWin_zero_users (a : Wide.Adversary 0 Parallel.Rpm) : wideRpmWin p a = 0 := by
  have empty (w : PermWorld 0) : {o | wins (permHonest p w) o} = ∅ :=
    Set.eq_empty_of_forall_notMem fun o ↦ Fin.elim0 o.1.1
  simp only [wideRpmWin, winOf, empty, MeasureTheory.measure_empty, avg_const]

/-- The global payoff uses one switch per primitive and one monitored forest for all users.
No lower bound on the population or cap on the depth is needed at the public game; the work guard
`W ≤ wcap p` is free, since beyond it the curve is trivial (`one_le_wamendedRaw`). -/
theorem public_forecast {a : Wide.Adversary n Parallel.Rpm} (ha : Wide.Capped a d W B p.limit)
    (h : 0 < n → n ≤ 2^40 → W ≤ wcap p → ∀ b : Wide.Adversary n Parallel.Rpm,
      Wide.Capped b d W B p.limit → monitoredJ p (Wide.serial W b) ^ (2⁻¹ : ℝ) ≤
        residual p n B d W + groupedRow p n B (d * W) 1 + projectionRow p n) :
    wideRpmWin p a ≤ min 1 (wamendedRaw p n B d W (forecastPrice p n B)) := by
  have h1 : wideRpmWin p a ≤ 1 := avg_le fun _ ↦ winOf_le_one _ _ _
  by_cases hc : n ≠ 0 ∧ wcap p < W
  · exact le_min h1 (h1.trans (one_le_wamendedRaw p hc.1 hc.2))
  refine le_min h1 (le_wrawAt p (forecastPrice_le_certPrice p n B) h1 ?_ ?_)
  · rintro rfl
    exact wideRpmWin_zero_users p a
  intro h0 hn _
  have hw : W ≤ wcap p := not_lt.mp fun hlt ↦ hc ⟨h0.ne', hlt⟩
  have hm := h h0 hn hw (Ranked.forgetₙ p a) ⟨fun _ ↦ ha.bound _, ha.total⟩
  have hstatic := (ENNReal.rpow_le_rpow (privateWin_le_monitored p (Wide.serial W a))
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num)).trans (root_add_le _ _)
  refine (decouple_row p ha.bound ha.total).trans
    ((add_le_add (hstatic.trans (add_le_add hm le_rfl)) le_rfl).trans_eq ?_)
  unfold wledger ledger2 residual staticRow roundBound
  ac_rfl

end leanSphincs.QuantumGame.Multi.Qrpm
