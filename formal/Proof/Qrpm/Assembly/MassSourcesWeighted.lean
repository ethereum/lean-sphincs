module

public import Proof.Qrpm.Assembly.MassSources
public import Proof.Quantum.Hybrid.ViewWeighted

@[expose] public section

/-!
# Hidden masses on an invariant, with a source weight depending on the hidden values

`SourcesW` is `Sources` with the per-cell weight `κ v` a function of the hidden values `v`
(a constant `κ` is `Sources`). The total hidden mass is then at most `∑ᵥ κ v q` times the traces
(`sum_totalWeight_portMass_runtimeR_le_inv_weighted`), by the weighted view lemma
(`sum_queryWeight_view_le_on_weighted`): a world with a heavier cell pays only for itself.
-/

open IPFunctor Matrix
open scoped ENNReal ComplexOrder Kronecker

universe u v u₁ v₁ w

namespace leanSphincs.QuantumGame.Qrpm.Mass

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid Quantum.Xmss.Assembly

section runtimeR

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {Sv : Type} [Fintype Sv] [DecidableEq Sv] {Dv : Sv → Type} [∀ s, Fintype (Dv s)]
  [∀ s, DecidableEq (Dv s)] [∀ s, Nonempty (Dv s)]
  {Λ : LocalSig.{u, v}} (I : Λ.Interp) {Xf : QReg → Type w} {A : QReg}

variable (X Z S M' Sv Dv) in
/-- **The sources of the hidden cells, weighted**: as `Sources`, but per cell the sets weigh at
most `κ v`, depending on the hidden values `v`. -/
structure SourcesW (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (Inv : ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (Hhv : ((s : Sv) → Dv s) → Set Z) (Hkv Hk'v : ((s : Sv) → Dv s) → Set X)
    (κ : ((s : Sv) → Dv s) → ℝ≥0∞) where
  /-- The sources of an `h`-cell. -/
  sh : Z → HwReg X Z (Finset S × M') → Finset Sv
  /-- The sources of a `k`-cell. -/
  sk : X → HwReg X Z (Finset S × M') → Finset Sv
  /-- The sources of a `k'`-cell. -/
  sk' : X → HwReg X Z (Finset S × M') → Finset Sv
  /-- The values of a source that put the `h`-cell in the hidden set. -/
  Fh : Z → HwReg X Z (Finset S × M') → (s : Sv) → ((s : Sv) → Dv s) → Finset (Dv s)
  /-- The values of a source that put the `k`-cell in the hidden set. -/
  Fk : X → HwReg X Z (Finset S × M') → (s : Sv) → ((s : Sv) → Dv s) → Finset (Dv s)
  /-- The values of a source that put the `k'`-cell in the hidden set. -/
  Fk' : X → HwReg X Z (Finset S × M') → (s : Sv) → ((s : Sv) → Dv s) → Finset (Dv s)
  hFh : ∀ z r s v d, Fh z r s (Function.update v s d) = Fh z r s v
  hFk : ∀ y r s v d, Fk y r s (Function.update v s d) = Fk y r s v
  hFk' : ∀ y r s v d, Fk' y r s (Function.update v s d) = Fk' y r s v
  hh : ∀ v z r, Inv v r → z ∈ Hhv v → r.2.1.1 z = none →
    ∃ s ∈ sh z r, s ∉ lab r ∧ v s ∈ Fh z r s v
  hk : ∀ v y r, Inv v r → y ∈ Hkv v → r.2.1.2.1 y = none →
    ∃ s ∈ sk y r, s ∉ lab r ∧ v s ∈ Fk y r s v
  hk' : ∀ v y r, Inv v r → y ∈ Hk'v v → r.2.1.2.2 y = none →
    ∃ s ∈ sk' y r, s ∉ lab r ∧ v s ∈ Fk' y r s v
  hκh : ∀ z r v, ∑ s ∈ sh z r, ((Fh z r s v).card : ℝ≥0∞) * (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ ≤ κ v
  hκk : ∀ y r v, ∑ s ∈ sk y r, ((Fk y r s v).card : ℝ≥0∞) * (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ ≤ κ v
  hκk' : ∀ y r v, ∑ s ∈ sk' y r, ((Fk' y r s v).card : ℝ≥0∞) * (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ ≤ κ v

/-- **The per-call hidden-mass bound for `runtimeR` on an invariant, weighted**: as
`sum_queryWeight_portMass_runtimeR_le_inv`, with the source weight `κ v` of the hidden values. -/
theorem sum_queryWeight_portMass_runtimeR_le_inv_weighted (Q : (recHwSpec X Z S M').Port → Prop)
    [DecidablePred Q] (m₀ : Finset S × M') (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (x : ((s : Sv) → Dv s) → QuantumComp Λ (recHwSpec X Z S M') Xf A)
    (ρ : ((s : Sv) → Dv s) → Matrix (A × QReg.of (HwReg X Z (Finset S × M')))
      (A × QReg.of (HwReg X Z (Finset S × M'))) ℂ)
    (hρ : ∀ v, (ρ v).PosSemidef) (j : ℕ)
    (hview : ViewByOn (runtimeR m₀) I (fun i ↦ i.isLeft = true) lab x ρ j)
    (Inv : ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (hinv : ∀ v, (runtimeR m₀).ForallQueries I (invSupp (runtimeR m₀) Q (Inv v)) (x v) (ρ v))
    (Hhv : ((s : Sv) → Dv s) → Set Z) (Hkv Hk'v : ((s : Sv) → Dv s) → Set X)
    (κ : ((s : Sv) → Dv s) → ℝ≥0∞) (src : SourcesW X Z S M' Sv Dv lab Inv Hhv Hkv Hk'v κ) :
    ∑ v, (runtimeR m₀).queryWeight I (portMass Q (Hhv v) (Hkv v) (Hk'v v)) (x v) (ρ v) j ≤
      ∑ v, κ v * (runtimeR m₀).queryWeight I
        (fun i σ ↦ if Q i then ENNReal.ofReal σ.trace.re else 0) (x v) (ρ v) j := by
  have hw : ∀ v, (runtimeR m₀).queryWeight I (portMass Q (Hhv v) (Hkv v) (Hk'v v)) (x v) (ρ v) j =
      (runtimeR m₀).queryWeight I
        (fun i ↦ diagMass (invHidSet Q (Inv v) (Hhv v) (Hkv v) (Hk'v v) i)) (x v) (ρ v) j :=
    fun v ↦ queryWeight_eq_of_forallQueries (runtimeR m₀) I
      (P := invSupp (runtimeR m₀) Q (Inv v))
      (w := portMass Q (Hhv v) (Hkv v) (Hk'v v))
      (w' := fun i ↦ diagMass (invHidSet Q (Inv v) (Hhv v) (Hkv v) (Hk'v v) i))
      (fun i E σ hσ ↦ portMass_eq_invHidSet Q (Inv v) _ _ _ i E σ hσ) (x v) (ρ v) (hinv v) j
  rw [Finset.sum_congr rfl fun v _ ↦ hw v]
  refine sum_queryWeight_view_le_on_weighted (runtimeR m₀) I lab x ρ hρ j _ hview Q
    (fun v i ↦ invHidSet Q (Inv v) (Hhv v) (Hkv v) (Hk'v v) i)
    (fun v i hi ↦ ?_) (fun v i hi ↦ by simp only [invHidSet, hi, ↓reduceIte]; rfl)
    (sumPort (liftCells src.sh src.sk src.sk' ∅) fun _ _ ↦ ∅)
    (sumPort (liftCells src.Fh src.Fk src.Fk' fun _ _ ↦ ∅) fun _ _ _ _ ↦ ∅) (fun i p s v d ↦ ?_)
    (fun v i p hp ↦ ?_) κ (fun i p v ↦ ?_)
  · rcases i with i | T
    · exact absurd rfl hi
    · by_cases hQi : Q (Sum.inr T)
      · simp only [invHidSet, hQi, ↓reduceIte]
        exact Set.empty_inter _
      · simp only [invHidSet, hQi, ↓reduceIte]
        rfl
  · rcases i with (((_ | _ | _) | (⟨z, upd⟩ | ⟨y, upd⟩ | ⟨y, upd⟩)) | c) | T
    · exact src.hFh _ _ s v d
    · exact src.hFk _ _ s v d
    · exact src.hFk' _ _ s v d
    · exact src.hFh _ _ s v d
    · exact src.hFk _ _ s v d
    · exact src.hFk' _ _ s v d
    · rfl
    · rfl
  · by_cases hQi : Q i
    · simp only [invHidSet, hQi, ↓reduceIte] at hp
      obtain ⟨hp, hI⟩ := hp
      rcases i with (((_ | _ | _) | (⟨z, upd⟩ | ⟨y, upd⟩ | ⟨y, upd⟩)) | c) | T
      · exact src.hh v _ _ hI hp.1 hp.2
      · exact src.hk v _ _ hI hp.1 hp.2
      · exact src.hk' v _ _ hI hp.1 hp.2
      · exact src.hh v _ _ hI hp.1 hp.2
      · exact src.hk v _ _ hI hp.1 hp.2
      · exact src.hk' v _ _ hI hp.1 hp.2
      · exact hp.elim
      · exact hp.elim
    · simp only [invHidSet, hQi, ↓reduceIte] at hp
      exact hp.elim
  · rcases i with (((_ | _ | _) | (⟨z, upd⟩ | ⟨y, upd⟩ | ⟨y, upd⟩)) | c) | T
    · exact src.hκh _ _ v
    · exact src.hκk _ _ v
    · exact src.hκk' _ _ v
    · exact src.hκh _ _ v
    · exact src.hκk _ _ v
    · exact src.hκk' _ _ v
    · simp [sumPort, liftCells]
    · simp [sumPort]

/-- **The total hidden mass at the ports `Q` for `runtimeR`, on an invariant, weighted**: with at
most `q` calls of the ports `Q` on every path, at most `∑ᵥ κ v q` times the traces. -/
theorem sum_totalWeight_portMass_runtimeR_le_inv_weighted (Q : (recHwSpec X Z S M').Port → Prop)
    [DecidablePred Q] (m₀ : Finset S × M') (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (x : ((s : Sv) → Dv s) → QuantumComp Λ (recHwSpec X Z S M') Xf A)
    (ρ : ((s : Sv) → Dv s) → Matrix (A × QReg.of (HwReg X Z (Finset S × M')))
      (A × QReg.of (HwReg X Z (Finset S × M'))) ℂ)
    (hρ : ∀ v, (ρ v).PosSemidef)
    (hview : ∀ j, ViewByOn (runtimeR m₀) I (fun i ↦ i.isLeft = true) lab x ρ j)
    (Inv : ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (hinv : ∀ v, (runtimeR m₀).ForallQueries I (invSupp (runtimeR m₀) Q (Inv v)) (x v) (ρ v))
    (Hhv : ((s : Sv) → Dv s) → Set Z) (Hkv Hk'v : ((s : Sv) → Dv s) → Set X)
    (κ : ((s : Sv) → Dv s) → ℝ≥0∞) (src : SourcesW X Z S M' Sv Dv lab Inv Hhv Hkv Hk'v κ) {q : ℕ}
    (hq : ∀ v, IFreeM.IsChargeBound (x v) (portCharge fun i ↦ if Q i then 1 else 0) q) :
    ∑ v, (runtimeR m₀).totalWeight I (portMass Q (Hhv v) (Hkv v) (Hk'v v)) (x v) (ρ v) ≤
      ∑ v, κ v * (q * ENNReal.ofReal (ρ v).trace.re) := by
  refine (sum_totalWeight_le_of_forall_weighted (runtimeR m₀) I _ _ x ρ κ fun j ↦
    sum_queryWeight_portMass_runtimeR_le_inv_weighted I Q m₀ lab x ρ hρ j (hview j) Inv hinv Hhv
      Hkv Hk'v κ src).trans (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ zero_le)
  exact totalWeight_trace_le_of_isChargeBound' (runtimeR m₀) I Q (x v) (hq v) (hρ v)

end runtimeR

end leanSphincs.QuantumGame.Qrpm.Mass

end
