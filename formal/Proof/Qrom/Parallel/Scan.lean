module

public import Proof.Qrom.Parallel.LiveSigner

@[expose] public section

/-!
# The amortized scan cut of the actual scalar adversary

For an `OnlyH` adversary with at most `q` direct calls on every path and **any** number of signing
requests, the uncut game exceeds the pruned game by at most `√(q L / 2^160)` in amplitude, where
`L = limit p` is the scan window:

`√emptyWin ≤ √prunedWin + √(q L / 2^160)`  (`empty_bound_live`).

The potential is the live prior grade (`liveG`): the compressed and hardwired digest cells in
the fibers of the messages not yet requested. It is zero at entry (`entry_live`), grows by at
most the weight at each direct call (`PriorGrade.growth`), never grows at a signing request
(`publish_live`), and pays the window mass of each first request by the cells it removes
(`window_live`). The square root is taken once, after all averages.
-/

namespace leanSphincs.QuantumGame.Qrom.Parallel

open IPFunctor Private Stopped StaticWave StaticWave.Cut GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete Assembly Assembly.Staged Assembly.Coordinates Assembly.PriorGrade
  Parallel.Amortized
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable (p : Profile) (P : Word) (w : @World p.params) {b : Adversary OnlyH} {q s : ℕ}

/-- The live potential of the entry state is zero. -/
theorem entry_live :
    letI := p.params
    load (liveG (par p P (tab w)) (data p P w)) (fun _ ↦ none) (entry p P w) = 0 := by
  let _ := p.params
  have hs := growth_run (growth (liveExcl p P w fun _ ↦ none) empty)
    (setup_live p P w _ (short_live p P w fun _ ↦ none))
    (ρ := (SubState.basis ()).prod oracle.init) (supportedOn_init (liveExcl p P w fun _ ↦ none) empty (SubState.basis ()).matrix) ()
  exact mean_eq_zero_of_supp hs

theorem pruned_at_live (hb : Bounded b q s) :
    letI := p.params
    letI : MeasurableSpace (Output × Bool) := ⊤
    avg (fun R ↦ (Cut.play hPort oracle w (Staged.issue p P w) (judge p P w) R
      (user p P w b)).outcomeMeasure (entry p P w) Won) ^ (2⁻¹ : ℝ) ≤
      prunedAt p P w b ^ (2⁻¹ : ℝ) + ((q : ℝ≥0∞) * limit p / 2^160) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  let pk := publicBytes p P w ++ (Surrogates.nodes p (tab w)).flatten
  have hq : IFreeM.IsChargeBound (user p P w b) (charge direct) q :=
    charge_logSigns _ [] (hb pk).1
  have h := amortized hPort oracle w (Staged.issue p P w)
    (clear (par p P (tab w)) (data p P w) (limit p)) (liveG (par p P (tab w)) (data p P w))
    (fun t ↦ priorCost (liveExcl p P w t)) ((limit p : ℝ≥0∞) / 2^160) (judge p P w) Won
    MeasurableSpace.measurableSet_top (fun t ↦ growth (liveExcl p P w t) empty)
    (fun _ _ ↦ le_rfl) (fun t m u hu B ↦ publish_live p P w u (by rw [hu]; exact Option.some_ne_none u) B)
    (fun B t m hm ρ ↦ window_live _ _ (limit p) B hm ρ) (user p P w b) hq (entry p P w)
  refine h.trans (add_le_add le_rfl (Compare.root_mono ?_))
  erw [entry_live p P w]
  rw [zero_add, mul_div_assoc, mul_comm (q : ℝ≥0∞) (_ / _)]
  gcongr
  exact mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr (entry p P w).trace_re_le_one)

/-- **The amortized scan cut.** Taking the square root after all three averages. -/
theorem empty_bound_live (hb : Bounded b q s) :
    emptyWin p b ^ (2⁻¹ : ℝ) ≤ prunedWin p b ^ (2⁻¹ : ℝ) +
      ((q : ℝ≥0∞) * limit p / 2^160) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  refine Cut.root_shift _ _ _ fun P ↦ ?_
  let f := fun R w ↦ oracle.evalDist₂ .instruments (realizeT w (programmed p P R b))
    (SubState.basis ()) Won
  change avg (fun R ↦ avg (f R)) ^ (2⁻¹ : ℝ) ≤ (avg fun w ↦ prunedAt p P w b) ^ (2⁻¹ : ℝ) + _
  rw [avg_comm f]
  refine Cut.root_shift _ _ _ fun w ↦ ?_
  have h := avg_congr (fun R ↦ law_factor p P w b R)
  exact (Compare.root_mono h.le).trans (pruned_at_live p P w hb)

end leanSphincs.QuantumGame.Qrom.Parallel
