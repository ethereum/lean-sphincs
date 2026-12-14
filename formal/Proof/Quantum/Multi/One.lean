module

public import Proof.Quantum.Multi.OneCharges
public import Proof.Quantum.Parallel.One

@[expose] public section

/-!
# One user is the single-key parallel game

At one user the multi-key game with total cap `B` and per-user cap `s` is the single-key
parallel game with cap `min B s`, for every sampled family of stateful direct runtimes, honest
algorithms and bound (`multiSecure_one`). Both directions use the one-user translations of
`Proof.Quantum.Multi.OneLaw`: their in-budget winning masses agree after averaging over the
sampled world (`sampledWinWithin_toParallel`, `sampledWinWithin_ofParallel`), as do their raw
winning masses (`sampledWin_toParallel`, `sampledWin_ofParallel`), and their charges transfer
exactly (`bounded_toParallel`, `bounded_ofParallel`). At width one with product unitary actions
this is the scalar game (`multiSecure_one_one`, through `Parallel.secure_one_iff`). With no
users nothing wins (`sampledWin_zero_users`, `sampledWinWithin_zero_users`).
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum

variable {I Ω : Type} {P : ℕ} {R : I → QReg}

/-- With no keys there is no output carrying a valid user index. This also covers
subnormalized adversaries, without choosing a default user. -/
theorem sampledWin_zero_users (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → Honest 0)
    (a : Adversary 0 P R) : sampledWin μ O h a = 0 := by
  have empty (w : Ω) : {o | wins (h w) o} = ∅ := Set.eq_empty_of_forall_notMem fun o ↦
    Fin.elim0 o.1.1
  simp only [sampledWin, winOf, empty, MeasureTheory.measure_empty, mul_zero, tsum_zero]

/-- With no keys no path wins within any budgets. -/
theorem sampledWinWithin_zero_users (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → Honest 0) (q B s : ℕ)
    (a : Adversary 0 P R) : sampledWinWithin μ O h q B s a = 0 := by
  have empty (w : Ω) : {z | winsWithin (h w) q B s z} = ∅ := Set.eq_empty_of_forall_notMem
    fun z ↦ Fin.elim0 z.1.1.1
  simp only [sampledWinWithin, winWithin, empty, MeasureTheory.measure_empty, mul_zero, tsum_zero]

/-- One user to single key within the budgets, after sampling the runtime and the honest
algorithms. -/
theorem sampledWinWithin_toParallel (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → QuantumGame.Honest)
    (q B s : ℕ) (a : Adversary 1 P R) :
    Parallel.sampledWinWithin μ O h q (min B s) (toParallel a) =
      sampledWinWithin μ O (fun w _ ↦ h w) q B s a :=
  tsum_congr fun w ↦ congrArg (μ.val w * ·) (winWithin_toParallel (O w) (h w) q B s a)

/-- Single key to one user within the budgets, after sampling the runtime and the honest
algorithms. -/
theorem sampledWinWithin_ofParallel (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → Honest 1) (q B s : ℕ)
    (a : Parallel.Adversary P R) :
    sampledWinWithin μ O h q B s (ofParallel a) =
      Parallel.sampledWinWithin μ O (fun w ↦ h w 0) q (min B s) a :=
  tsum_congr fun w ↦ congrArg (μ.val w * ·) (winWithin_ofParallel (O w) (h w) q B s a)

/-- One user to single key, after sampling the runtime and the honest algorithms. -/
theorem sampledWin_toParallel (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → QuantumGame.Honest)
    (a : Adversary 1 P R) :
    Parallel.sampledWin μ O h (toParallel a) = sampledWin μ O (fun w _ ↦ h w) a :=
  tsum_congr fun w ↦ congrArg (μ.val w * ·) (winOf_toParallel (O w) (h w) a)

/-- Single key to one user, after sampling the runtime and the honest algorithms. -/
theorem sampledWin_ofParallel (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → Honest 1)
    (a : Parallel.Adversary P R) :
    sampledWin μ O h (ofParallel a) = Parallel.sampledWin μ O (fun w ↦ h w 0) a :=
  tsum_congr fun w ↦ congrArg (μ.val w * ·) (winOf_ofParallel (O w) (h w) a)

/-- **One user is the single-key parallel game with cap `min B s`.** -/
theorem multiSecure_one (P : ℕ) (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R)))
    (h : Ω → QuantumGame.Honest) (B s : ℕ) (f : ℕ → ℝ≥0∞) :
    Secure 1 P R μ O (fun w _ ↦ h w) B s f ↔ Parallel.Secure P R μ O h (min B s) f :=
  ⟨fun hs q a ↦ (sampledWinWithin_ofParallel μ O (fun w _ ↦ h w) q B s a).symm.trans_le
      (hs q (ofParallel a)),
    fun hs q a ↦ (sampledWinWithin_toParallel μ O h q B s a).symm.trans_le
      (hs q (toParallel a))⟩

/-- **One user at width one is the scalar game with cap `min B s`**, for product unitary
actions. -/
theorem multiSecure_one_one (μ : Distribution Ω) (A : Ω → QuantumGame.Action R)
    (h : Ω → QuantumGame.Honest) (B s : ℕ) (f : ℕ → ℝ≥0∞) :
    Secure 1 1 R μ (fun w ↦ Parallel.oracle 1 (A w)) (fun w _ ↦ h w) B s f ↔
      QuantumGame.Secure μ (fun w ↦ unitaryOracle (A w)) h (min B s) f :=
  (multiSecure_one 1 μ _ h B s f).trans (Parallel.secure_one_iff μ A h (min B s) f)

end leanSphincs.QuantumGame.Multi
