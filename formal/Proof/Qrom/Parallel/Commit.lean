module

public import Proof.Qrom.Assembly.Split
public import Proof.Qrom.Parallel.Curve

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave Coordinates QuantumBridge Spec Security
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  leanSphincs.Quantum.Selection
open scoped ENNReal Classical

variable (p : Profile)

private theorem profile_keys : @keyBound p.params = Parallel.keys p := by
  cases p
  · exact keyBound_standard
  · exact keyBound_automated

private theorem commitment_cost :
    letI := p.params
    (activeKeys.card : ℝ≥0∞) * (((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff +
      ((selectionCutoff * selectionCutoff : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ≤
      Parallel.commitment p := by
  let _ := p.params
  have hr : (keyBound : ℝ≥0∞) * ((2047 : ℝ≥0∞)/2048)^selectionCutoff ≤ Wots.qromWotsLoss p := by
    cases p
    · exact standard_bound
    · exact automated_bound
  refine (mul_le_mul_left (Nat.cast_le.mpr card_activeKeys_le) _).trans ?_
  rw [mul_add, Parallel.commitment, ← profile_keys]
  refine add_le_add hr (le_of_eq ?_)
  rw [selectionCutoff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_two]

/-- The sector weights use the actual profile key count. A coarser common bound
would erase the advantage of the standard profile at low depth. -/
theorem committed_mean :
    letI := p.params
    ∀ A data (extend : (Commit.TrialAddr A data → DigestResponse) → Digests),
      (∀ f (z : Commit.TrialAddr A data), extend f z = f z) →
      avg (fun t ↦ flag (¬Commit.Committed A data (xorTable (extend t)))) ≤
        Parallel.commitment p := by
  let _ := p.params
  let _ := SampleableType.ofFintype Digests
  intro A d extend he
  rw [sector_bad (Commit.trialAddrs A d) extend he (fun H ↦ ¬Commit.Committed A d (xorTable H))
    (fun _ _ h ↦ not_congr (Commit.committed_congr_xor A d h)), Wots.avg_flag_eq_prob]
  refine le_trans (prob_mono_uniform (fun H h ↦ (Commit.not_committed_iff A d
    (xorTable H)).mp h)) ?_
  exact (Commit.prob_exists_keyBad_le Graph.out 1 Commit.card_out_fiber activeKeys
    (fun key c ↦ address (Commit.keyTrial A d key c))
    (fun _ _ _ hc _ hc' h ↦ (Commit.cell_keyTrial_inj A d Commit.separates_address hc hc' h).2)).trans
      (commitment_cost p)

attribute [local instance] storeDec

variable (par₀ : Word) (w : @World p.params) (b : Adversary OnlyH)

theorem integrate_parallel (P q : ℕ)
    (h : letI := p.params
      ∀ H : Digests, Commit.Committed (par p par₀ (tab w)) (trialData p par₀ w) (xorTable H) →
      let ρ := Sector.cut (trialSet p par₀ w) H (entry p par₀ w)
      played p par₀ w b ρ ^ (2⁻¹ : ℝ) ≤ Parallel.event p P q * Cut.wt ρ ^ (2⁻¹ : ℝ)) :
    prunedAt p par₀ w b ≤ Parallel.event p P q ^ 2 + Parallel.commitment p := by
  let _ := p.params
  rw [split_play]
  let T := trialSet p par₀ w
  let extend : (↥T → DigestResponse) → Digests := Sector.extendFn T
  have hc := committed_mean p (par p par₀ (tab w)) (trialData p par₀ w) extend
    (fun f z ↦ Sector.extendFn_of_mem f z.2)
  exact sum_weighted (sector_weight p par₀ w) (fun _ ↦ (played_payoff p par₀ w b).le _)
    (fun i hi ↦ h (extend i) hi) hc

theorem initial_parallel (P q : ℕ) (mass : ℝ≥0∞) :
    letI := p.params
    Cut.reserve 0 (Cut.forecast (fun d ↦ 6 * rateH d) 0 p.limit * mass) mass
        (2^12 + q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) (2^44)⁻¹ ≤
      Parallel.event p P q * mass ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  unfold Cut.reserve rateH Parallel.event Parallel.freshRate
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), zero_add, Cut.forecast_rate,
    ENNReal.mul_rpow_of_nonneg _ mass (by norm_num : (0 : ℝ) ≤ 2⁻¹), ← mul_assoc, ← add_mul,
    show (2:ℝ≥0∞)^12 = 4096 by norm_num, add_comm 4096]
  have h := Curves.stream_le p (n := p.limit) le_rfl
  gcongr

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
