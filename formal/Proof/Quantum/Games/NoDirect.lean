module

public import Proof.Quantum.Games.Preprocess
public import Proof.Quantum.Choice.Public

@[expose] public section

namespace leanSphincs.QuantumGame

open _root_.Quantum QuantumBridge Spec IPFunctor
open scoped ENNReal

variable {I : Type} {R : I → QReg}

/-- A program with a zero direct-call cap is syntactically unchanged under
any replacement of the direct interface by blocks on the same registers. -/
theorem Compiler.zero {k : ℕ} (c : Compiler R R k) {s : ℕ} {a : Adversary R}
    (ha : Bounded a 0 s) : c.compile a = a := by
  suffices aux : ∀ {Y : QReg → Type} {A : QReg}
      (x : QuantumComp LocalSig.instruments.{0} (spec R) Y A),
      IFreeM.IsChargeBound x (charge direct) 0 → c.translate x = x from
    funext fun pk ↦ aux (a pk) (ha pk).1
  intro Y A x hx
  induction x using QuantumComp.inductionOn with
  | pure => rfl
  | primBind _ o f ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hx
    exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down (hx.2 b))
  | queryBind _ i E e f ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hx
    cases i with
    | direct => exact (Nat.not_succ_le_zero 0 hx.1).elim
    | sign => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down (hx.2 b))

theorem sampledWin_no_direct {s : ℕ} {a : Adversary (rpmReg (X × Z))} (ha : Bounded a 0 s)
    (μ : Distribution PermWorld) (h : PermWorld → Honest) :
    sampledWin μ quantumPermutation h a = sampledWin μ classicalPermutation h a := by
  let c := preprocess (rpmMeasure (X × Z))
  have e : ∀ w, c.oracle (quantumPermutation w) = classicalPermutation w := by
    intro w
    change QuantumRuntime.mk U (SubState.basis ()) _ = QuantumRuntime.mk U (SubState.basis ()) _
    exact congrArg _ (funext (measured_rpm_step _))
  simpa only [c.zero ha, funext e] using c.sampledWin_compile μ quantumPermutation h a

theorem Secure.qrpm_zero {p : Profile} {s : ℕ} {b : ℕ → ℝ≥0∞}
    (H : Secure (uniform PermWorld) classicalPermutation (permHonest p) s b)
    {a : Adversary (rpmReg (X × Z))} (ha : Bounded a 0 s) : rpmWin p a ≤ b 0 := by
  rw [← permutationWin_eq, ← sampledWin_qrpm, sampledWin_no_direct ha]
  exact H.apply_bounded 0 a ha

theorem Secure.qrpm_choice_zero {p : Profile} {s : ℕ} {b : ℕ → ℝ≥0∞}
    (H : Secure (uniform PermWorld) classicalPermutation (permHonest p) s b)
    {a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))} (ha : Bounded a 0 s) :
    Choice.rpmChoiceWin p a ≤ b 0 := by
  rw [Choice.rpmChoiceWin_eq]
  exact H.qrpm_zero (Choice.bounded_compile _ _ ha)

end leanSphincs.QuantumGame
