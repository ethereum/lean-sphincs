module

public import Proof.Qrom.Assembly.SelectionCostEvent

@[expose] public section

/-! # The forgery event below the selection-monotone event

Event weights are monotone in the event (`eventWeight_le_of_proj_le`: for projectors `Q`, `Q'`
with `Q' - Q` a projector, the weight on `1 ⊗ Q` is at most the weight on `1 ⊗ Q'`, on every
positive semidefinite input). The projectors of nested events differ by a projector
(`hwProjector_sub_proj`), so the graded bound for `BadS` bounds the forgery event `BadE`
(`eventWeight_runtimeR_badE_le_of_badS`): the selection costs of the trial reads, priced for
`BadS` in `SelectionCost`, enter the bound of `BadE` unchanged.
-/

open Matrix
open scoped ENNReal ComplexOrder Kronecker

universe u v w u₁ v₁

namespace leanSphincs.QuantumGame.Qrom.Assembly

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge

section mono

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {Ω : QReg → Type w} {A : QReg}

/-- The trace against `1 ⊗ P` of a conjugation by `1 ⊗ P`, for a projector `P`. -/
theorem trace_conj_one_kronecker {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix R.D R.D ℂ}
    (h1 : Pᴴ = P) (h2 : P * P = P) (b : Matrix (n × R.D) (n × R.D) ℂ) :
    (MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ P) b).trace = (((1 : Matrix n n ℂ) ⊗ₖ P) * b).trace := by
  rw [MatrixMap.trace_conj_apply, conjTranspose_kronecker, conjTranspose_one, h1,
    ← mul_kronecker_mul, Matrix.one_mul, h2]

/-- **Event weights are monotone in the event**: if `Q' - Q` is a projector, the weight on `Q` is
at most the weight on `Q'`. -/
theorem eventWeight_le_of_proj_le {Q Q' : Matrix R.D R.D ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hQ' : Q'ᴴ = Q') (hQQ' : Q' * Q' = Q') (hd : (Q' - Q)ᴴ * (Q' - Q) = Q' - Q)
    (x : QuantumComp L spec Ω A) {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.eventWeight I Q x ρ ≤ R.eventWeight I Q' x ρ := by
  unfold QuantumRuntime.eventWeight
  refine tsum_le_tsum fun p ↦ ENNReal.ofReal_le_ofReal ?_
  have hM := (R.run I x).posSemidef_branch_apply p hρ
  rw [trace_conj_one_kronecker R hQ hQQ, trace_conj_one_kronecker R hQ' hQQ', ← sub_nonneg]
  have hsub : (((1 : Matrix p.1 p.1 ℂ) ⊗ₖ Q') * (R.run I x).branch p ρ).trace.re -
      (((1 : Matrix p.1 p.1 ℂ) ⊗ₖ Q) * (R.run I x).branch p ρ).trace.re =
      (((1 : Matrix p.1 p.1 ℂ) ⊗ₖ (Q' - Q)) * (R.run I x).branch p ρ).trace.re := by
    have hk : (1 : Matrix p.1 p.1 ℂ) ⊗ₖ (Q' - Q) =
        (1 : Matrix p.1 p.1 ℂ) ⊗ₖ Q' - (1 : Matrix p.1 p.1 ℂ) ⊗ₖ Q := by
      ext ⟨a, c⟩ ⟨b, d⟩
      simp [kroneckerMap_apply, mul_sub]
    rw [hk, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [hsub]
  refine Matrix.PosSemidef.trace_mul_re_nonneg ?_ hM
  rw [show (1 : Matrix p.1 p.1 ℂ) ⊗ₖ (Q' - Q) =
      ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ (Q' - Q))ᴴ * ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ (Q' - Q)) by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hd]]
  exact posSemidef_conjTranspose_mul_self _

end mono

section hw

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype M]
  [DecidableEq M]

theorem hwProjector_selfAdjoint (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)] :
    (hwProjector S)ᴴ = hwProjector S :=
  (isStarProjection_labelProjector (α := ℂ) (fun s : HwReg X Z M ↦ decide (s ∈ S))
    true).isSelfAdjoint

theorem hwProjector_idem (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)] :
    hwProjector S * hwProjector S = hwProjector S :=
  (isStarProjection_labelProjector (α := ℂ) (fun s : HwReg X Z M ↦ decide (s ∈ S))
    true).isIdempotentElem

/-- **The projectors of nested events differ by a projector.** -/
theorem hwProjector_sub_proj {S S' : Set (HwReg X Z M)} [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ S')] (h : S ⊆ S') :
    (hwProjector S' - hwProjector S)ᴴ * (hwProjector S' - hwProjector S) =
      hwProjector S' - hwProjector S := by
  unfold hwProjector labelProjector
  rw [diagonal_sub, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1
  funext s
  by_cases h2 : s ∈ S'
  · by_cases h1 : s ∈ S <;> simp [h1, h2]
  · have h1 : s ∉ S := fun h1 ↦ h2 (h h1)
    simp [h1, h2]

end hw

section bad

open Security Security.Graph Security.PrunedGraph Concrete Completeness QuantumBridge
  _root_.Quantum.Qrom Graph leanSphincs.Quantum.Fibers TargetAssignment TargetSum
  _root_.Quantum.Xmss.Assembly

variable [Params] (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)
  {M : Type} (root : Digest) (S : KeptDisclosures) (ex : M → Address → Prop) (Sr : Type)
  [Fintype Sr] [DecidableEq Sr] [Fintype M] [DecidableEq M]
  {L : LocalSig.{u, u}} {Wf : QReg → Type w} {A : QReg}

/-- **The forgery event weighs at most the selection-monotone event.** -/
theorem eventWeight_runtimeR_badE_le_badS (m₀ : Finset Sr × (M × SelMem)) (I : L.Interp)
    (x : QuantumComp L (recHwSpec DigestResponse Address Sr (M × SelMem)) Wf A)
    {ρ : Matrix (A × HwReg DigestResponse Address (Finset Sr × (M × SelMem)))
      (A × HwReg DigestResponse Address (Finset Sr × (M × SelMem))) ℂ} (hρ : ρ.PosSemidef) :
    (runtimeR m₀).eventWeight I (hwProjector (BadE P ots fts sur v root S ex Sr)) x ρ ≤
      (runtimeR m₀).eventWeight I (hwProjector (BadS P ots fts sur v root S ex Sr)) x ρ :=
  eventWeight_le_of_proj_le (runtimeR m₀) I (hwProjector_selfAdjoint _) (hwProjector_idem _)
    (hwProjector_selfAdjoint _) (hwProjector_idem _)
    (hwProjector_sub_proj (badE_subset_badS P ots fts sur v root S ex Sr)) x hρ

/-- **The graded event bound of the forgery event through `BadS`**: with read and program costs
`dR`, `dP` for the selection-monotone event (e.g. the trial-read costs of `SelectionCost`), the
weight of `BadE` is at most `(q √(6 ε) + √(total cost))²`, `ε = 2^-160 + coverFraction S + 2^-160`. -/
theorem eventWeight_runtimeR_badE_le_of_badS (m₀ : Finset Sr × (M × SelMem)) {q K : ℕ}
    (dR : HwRead DigestResponse Address (Finset Sr × (M × SelMem)) →
      Matrix (Unit × HwReg DigestResponse Address (Finset Sr × (M × SelMem)))
        (Unit × HwReg DigestResponse Address (Finset Sr × (M × SelMem))) ℂ → ℝ≥0∞)
    (dP : HwProg DigestResponse Address →
      Matrix (Unit × HwReg DigestResponse Address (Finset Sr × (M × SelMem)))
        (Unit × HwReg DigestResponse Address (Finset Sr × (M × SelMem))) ℂ → ℝ≥0∞)
    (hdR : ∀ c σ, σ.PosSemidef → ∑' r, potential (hwProjector (BadS P ots fts sur v root S ex Sr))
      (MatrixMap.conj (hwReadKraus c r) σ) ≤
        potential (hwProjector (BadS P ots fts sur v root S ex Sr)) σ + dR c σ)
    (hdP : ∀ c σ, σ.PosSemidef → ∑' r, potential (hwProjector (BadS P ots fts sur v root S ex Sr))
      (MatrixMap.conj (hwProgKraus c r) σ) ≤
        potential (hwProjector (BadS P ots fts sur v root S ex Sr)) σ + dP c σ)
    (I : L.Interp) (x : QuantumComp L (recHwSpec DigestResponse Address Sr (M × SelMem)) Wf A)
    (hxq : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun i ↦ if extCls DigestResponse Address (Finset Sr × (M × SelMem))
        (recSpec Sr (M × SelMem)) i then 0 else 1) q)
    (hxK : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun i ↦ if extCls DigestResponse Address (Finset Sr × (M × SelMem))
        (recSpec Sr (M × SelMem)) i then 1 else 0) K)
    (ρ : SubState A) :
    (runtimeR m₀).eventWeight I (hwProjector (BadE P ots fts sur v root S ex Sr)) x
        (Matrix.kronecker ρ.matrix
          (runtimeR (X := DigestResponse) (Z := Address) m₀).init.matrix) ≤
      (q * (6 * ((2 ^ 160 : ℝ≥0∞)⁻¹ + coverFraction S + (2 ^ 160 : ℝ≥0∞)⁻¹)) ^ (2⁻¹ : ℝ) +
        (runtimeR m₀).totalWeight I (extWeight (hwCost dR dP)) x
          (Matrix.kronecker ρ.matrix
            (runtimeR (X := DigestResponse) (Z := Address) m₀).init.matrix) ^ (2⁻¹ : ℝ)) ^ 2 :=
  (eventWeight_runtimeR_badE_le_badS P ots fts sur v root S ex Sr m₀ I x
    (ρ.posSemidef.kronecker (runtimeR (X := DigestResponse) (Z := Address) m₀).init.posSemidef)).trans
    (eventWeight_runtimeR_badS_le P ots fts sur v root S ex Sr m₀ dR dP hdR hdP I x hxq hxK ρ)

end bad

end leanSphincs.QuantumGame.Qrom.Assembly

end
