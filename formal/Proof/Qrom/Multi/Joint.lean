module

public import Proof.Qrom.Multi.Coordinates
public import Proof.Qrom.Multi.Outcome
public import Proof.Qrom.Multi.Curve
public import Proof.Qrom.Parallel.Joint

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec QuantumGame.Qrom
  QuantumGame.Qrom.Assembly Coordinates Chunks _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  Support
open scoped ENNReal Kronecker

section
variable [Params] {n : ℕ}

def guardedAll (A : Fin n → Word) (w : Worldₙ n) (hsb : shakeBytes = 18432)
    (d : Book DigestResponse Address (Coordₙ n)) : Prop :=
  ∀ s, rdₙ hsb s ⊆ d.2 → d.1.1 (cellOfₙ A w s) ≠ none

abbrev Labels (n : ℕ) := Finset (Coordₙ n) × (Fin n → Selector.Memory)

abbrev Circuitₙ (n : ℕ) := Tmpl (Coordₙ n) Valₙ (Fin n → Selector.Memory)

end

variable (p : Profile) {n : ℕ} {A : Fin n → Word} (hA : Function.Injective A)

noncomputable def rowsHwₙ (w : @Worldₙ p.params n) : Hw DigestResponse Address :=
  letI := p.params
  (tableₙ p hA (fun u ↦ tab (restrict w u))).toLazy.hwOf (rowsₙ w)

def rowSetₙ (w : @Worldₙ p.params n) : Set Address := {z | (rowsHwₙ p hA w).1 z ≠ none}

theorem row_coversₙ (w : @Worldₙ p.params n) :
    _root_.Quantum.Xmss.Hybrid.Covers (rowsHwₙ p hA w) (rowSetₙ p hA w) ∅ ∅ :=
  ⟨fun _ hz ↦ hz, fun _ h ↦ (h rfl).elim, fun _ h ↦ (h rfl).elim⟩

theorem row_origin (w : @Worldₙ p.params n) (z : Address) (hz : z ∈ rowSetₙ p hA w) :
    letI := p.params
    ∃ s, cellOfₙ A w s = z := by
  let _ := p.params
  by_contra h
  push Not at h
  exact hz ((tableₙ p hA (fun u ↦ tab (restrict w u))).toLazy.tableDb_of_forall_ne h)

/-- Disclosed coordinates guard the entire interleaved computation. No union over users
is needed for a fixed address, including when an adversary calls before its first sign. -/
theorem joint_mass (m : Fin n → @Selector.Memory p.params)
    (y : QComp (@Circuitₙ p.params n) U U (Multi.Output n × Bool))
    (hy : letI := p.params; Disc y ∅)
    (hs : letI := p.params; ∀ w : Worldₙ n, Safe (guardedAll A w (shakeBytes_profile p))
      (fun _ ↦ True) (realizeT w y) (hwEmpty _ _, ∅))
    {d r : ℕ}
    (hd : letI := p.params; ∀ w : Worldₙ n, IFreeM.IsChargeBound (realizeT w y)
      (portCharge fun i ↦ if extCls DigestResponse Address (Labels n)
        (recSpec (Coordₙ n) (Fin n → Selector.Memory)) i then 0 else 1) d)
    (hr : letI := p.params; ∀ w : Worldₙ n, IFreeM.IsChargeBound (realizeT w y)
      (portCharge fun i ↦ if Mass.readPort (X := DigestResponse) (Z := Address) (S := Coordₙ n)
        (M' := Fin n → Selector.Memory) i then 1 else 0) r) :
    letI := p.params
    let rt := runtimeR (X := DigestResponse) (Z := Address) (S := Coordₙ n) (∅,m)
    let ρ := (SubState.basis ()).matrix ⊗ₖ rt.init.matrix
    uavg (fun w ↦ rt.totalWeight .instruments (spongeMass (rowSetₙ p hA w) ∅ ∅) (realizeT w y) ρ) ≤
      d * Mass.hiddenRate ∧
    uavg (fun w ↦ rt.totalWeight .instruments (readMass (rowSetₙ p hA w) ∅ ∅) (realizeT w y) ρ) ≤
      r * Mass.hiddenRate := by
  let _ := p.params
  let inv := fun (w : Worldₙ n) (z : HwReg DigestResponse Address (Labels n)) ↦
    guardedAll A w (shakeBytes_profile p) (z.2.1, z.2.2.1)
  let src := sourcesₙ p (shakeBytes_profile p) hA (X := DigestResponse) (S := Coordₙ n)
    (M' := Fin n → Selector.Memory) (fun z ↦ z.2.2.1) inv (rowSetₙ p hA) (row_origin p hA)
    (fun w z s hi hn ↦ by
      by_contra h
      push Not at h
      exact hi s h hn)
  let e : Worldₙ n ≃ Unit × Worldₙ n := (Equiv.punitProd _).symm
  let ρ₀ := (SubState.basis ()).matrix ⊗ₖ
    (runtimeR (X := DigestResponse) (Z := Address) (S := Coordₙ n)
      (M := Fin n → Selector.Memory) (∅,m)).init.matrix
  have hview := fun (_ : Unit) j ↦ (viewBy_runtimeR_of_disc .instruments (∅,m) y ∅ hy
    (fun _ ↦ ρ₀) (lazy_const (D := Valₙ) _ ρ₀) (fun _ ↦ suppAt_empty _ _) j).viewByOn
      (fun i ↦ i.isLeft = true)
  constructor
  · exact Mass.uavg_spongeMass_le .instruments e (∅,m) (fun z ↦ z.2.2.1) (fun w ↦ realizeT w y)
      (SubState.basis ()) hview (fun _ ↦ inv)
      (fun _ w ↦ safe_initial (∅,m) (hs w) _ (by
        rintro (((i | c) | c) | t) h <;> trivial) (SubState.basis ()).matrix)
      (rowSetₙ p hA) Mass.hiddenRate (fun _ ↦ src) hd
  · exact Mass.uavg_readMass_le_reads .instruments e (∅,m) (fun z ↦ z.2.2.1) (fun w ↦ realizeT w y)
      (SubState.basis ()) hview (fun _ ↦ inv)
      (fun _ w ↦ safe_initial (∅,m) (hs w) _ (by
        rintro (((i | c) | c) | t) h <;> trivial) (SubState.basis ()).matrix)
      (rowSetₙ p hA) Mass.hiddenRate (fun _ ↦ src) hr

theorem layer_cost (n B P q : ℕ) :
    (4 * ((q : ℝ≥0∞) * (↑(P*q) * Mass.hiddenRate))) ^ (2⁻¹ : ℝ) +
      (readCount p n B * Mass.hiddenRate) ^ (2⁻¹ : ℝ) = hiddenAmp p n B P q := by
  rw [Nat.cast_mul, mul_right_comm (P : ℝ≥0∞), mul_comm (P * Mass.hiddenRate : ℝ≥0∞),
    Mass.hidden_amp_eq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hiddenAmp,
    Mass.hiddenRate, Curves.root_inv_pow' 72 144 rfl, ← mul_assoc]
  simp only [div_eq_mul_inv]

end leanSphincs.QuantumGame.Multi.Shared
