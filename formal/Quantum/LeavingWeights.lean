module

public import Quantum.LazyAgreement
public import Quantum.HiddenHybrid

@[expose] public section

/-!
# Weights at the leaving calls

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the program calls of the event bound
(`quantum-security/OPEN-DECISIONS.md` §2). `queryWeight_eq_of_agreeUntil`
(`Quantum/LazyAgreement.lean`) compares the weights of two programs agreeing until a leaving call
for weights that vanish at the leaving ports. The program calls of the event bound are charged at
the leaving calls themselves: the head call of a signing path is the call that discloses its
coins. Two runs at agreeing hidden values make their leaving calls from the same state, but
possibly with different ports (the programmed value is a hidden coin). This file compares the
weights when the weights of any two leaving calls agree on the same state
(`queryWeight_eq_of_agreeUntil_of_leaving`), for instance weights at the leaving ports that do
not look at the port.

Status: a toolkit result. No security statement about leanSphincs is proved in this file.
-/

open Matrix
open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

section closed

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} (R : QuantumRuntime spec)
  (I : L.Interp) {W : QReg → Type w}
  (Allowed : spec.Port → Prop) [DecidablePred Allowed]

/-- **The weights of programs agreeing until a leaving call, charged at the leaving calls.** As
`queryWeight_eq_of_agreeUntil`, but the weights at two leaving calls from the same state need
only agree, instead of vanishing. -/
theorem queryWeight_eq_of_agreeUntil_of_leaving (Inv Inv' Gone Gone' : Set R.D)
    (Allowed' : spec.Port → Prop) [DecidablePred Allowed']
    (hInv : ∀ port, Allowed port → ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Inv σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Inv ((R.step port).branch r σ))
    (hInv' : ∀ port, Allowed' port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Inv' σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Inv' ((R.step port).branch r σ))
    (hGone : ∀ port, Allowed port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone ((R.step port).branch r σ))
    (hGone' : ∀ port, Allowed' port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone' σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone' ((R.step port).branch r σ))
    (leaving : spec.Port → Prop)
    (hlands : ∀ port, leaving port → Allowed port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Inv σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone ((R.step port).branch r σ))
    (hlands' : ∀ port, leaving port → Allowed' port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Inv' σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone' ((R.step port).branch r σ))
    (w : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (hw : ∀ port (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone σ → w port σ = 0)
    (hw' : ∀ port (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone' σ → w port σ = 0)
    (hleaving : ∀ {A : QReg} (port port' : spec.Port) (E E' : QReg)
      (ℓ : A ≃ spec.In port × E) (ℓ' : A ≃ spec.In port' × E')
      (ρ : Matrix (A × R.D) (A × R.D) ℂ), leaving port → leaving port' →
        QuerySupportedOn (fun m : A × R.D ↦ m.2) Inv ρ →
        QuerySupportedOn (fun m : A × R.D ↦ m.2) Inv' ρ →
          w port (callInput ℓ R.D ρ) = w port' (callInput ℓ' R.D ρ))
    {A : QReg} {x x' : QuantumComp L spec W A} (h : AgreeUntil leaving x x')
    (hx : CallsOnly Allowed x) (hx' : CallsOnly Allowed' x')
    {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : QuerySupportedOn (fun m : A × R.D ↦ m.2) Inv ρ)
    (hρ' : QuerySupportedOn (fun m : A × R.D ↦ m.2) Inv' ρ) (j : ℕ) :
    R.queryWeight I w x ρ j = R.queryWeight I w x' ρ j := by
  induction h generalizing j with
  | pure y => rfl
  | primBind o k k' _ ih =>
    rw [callsOnly_primBind_iff] at hx hx'
    rw [R.queryWeight_primBind, R.queryWeight_primBind]
    exact tsum_congr fun b ↦ ih b (hx b) (hx' b)
      (QuerySupportedOn.amplify_snd (q := fun d : R.D ↦ d) hρ _)
      (QuerySupportedOn.amplify_snd (q := fun d : R.D ↦ d) hρ' _) j
  | queryBind port E ℓ k k' _ ih =>
    rw [callsOnly_queryBind_iff] at hx hx'
    cases j with
    | zero => rfl
    | succ j =>
      rw [R.queryWeight_queryBind_succ, R.queryWeight_queryBind_succ]
      exact tsum_congr fun r ↦ ih r (hx.2 r) (hx'.2 r)
        (querySupportedOn_queryStep_of_step R Inv Inv port (hInv port hx.1) E ℓ r hρ)
        (querySupportedOn_queryStep_of_step R Inv' Inv' port (hInv' port hx'.1) E ℓ r hρ') j
  | leave port port' E E' ℓ ℓ' k k' hport hport' =>
    rw [callsOnly_queryBind_iff] at hx hx'
    cases j with
    | zero =>
      rw [R.queryWeight_queryBind_zero, R.queryWeight_queryBind_zero]
      exact hleaving port port' E E' ℓ ℓ' _ hport hport' hρ hρ'
    | succ j =>
      rw [R.queryWeight_queryBind_succ, R.queryWeight_queryBind_succ,
        tsum_eq_zero_iff.mpr fun r ↦ queryWeight_eq_zero_of_supportedOn R I Allowed Gone hGone
          w hw (k r) (hx.2 r) (querySupportedOn_queryStep_of_step R Inv Gone port
            (hlands port hport hx.1) E ℓ r hρ) j,
        tsum_eq_zero_iff.mpr fun r ↦ queryWeight_eq_zero_of_supportedOn R I Allowed' Gone' hGone'
          w hw' (k' r) (hx'.2 r) (querySupportedOn_queryStep_of_step R Inv' Gone' port'
            (hlands' port' hport' hx'.1) E' ℓ' r hρ') j]

end closed

section callInput

variable {A J E D : Type} [Fintype A] [Fintype J] [Fintype E] [Fintype D] [DecidableEq A]
  [DecidableEq J] [DecidableEq E] [DecidableEq D]

/-- **The mass of runtime states at a call input** is their mass in the state before the call:
it does not depend on the call. -/
theorem diagonalMass_callInput_runtime (ℓ : A ≃ J × E) (S : Set D)
    {ρ : Matrix (A × D) (A × D) ℂ} (hρ : ρ.PosSemidef) :
    diagonalMass {p : J × D | p.2 ∈ S} (callInput ℓ D ρ) =
      diagonalMass {m : A × D | m.2 ∈ S} ρ := by
  have hdiag : ∀ m, 0 ≤ (ρ m m).re := fun m ↦ (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := m))).1
  have hentry : ∀ p : J × D, (callInput ℓ D ρ p p).re =
      ∑ e : E, (ρ ((queryEquivIn ℓ D).symm (p, e)) ((queryEquivIn ℓ D).symm (p, e))).re := by
    intro p
    rw [callInput, LinearMap.comp_apply, MatrixMap.traceRight_apply,
      SubInstrument.relabel_branch_apply, Complex.re_sum]
    rfl
  have hsnd : ∀ (p : J × D) (e : E), ((queryEquivIn ℓ D).symm (p, e)).2 = p.2 := by
    intro p e
    simp [queryEquivIn]
  unfold diagonalMass
  calc ∑ p : J × D, {p : J × D | p.2 ∈ S}.indicator
          (fun p ↦ ENNReal.ofReal (callInput ℓ D ρ p p).re) p
      = ∑ p : J × D, ∑ e : E, {m : A × D | m.2 ∈ S}.indicator
          (fun m ↦ ENNReal.ofReal (ρ m m).re) ((queryEquivIn ℓ D).symm (p, e)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : p.2 ∈ S
        · rw [Set.indicator_of_mem (show p ∈ {p : J × D | p.2 ∈ S} from hp), hentry,
            ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ hdiag _)]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Set.indicator_of_mem (show (queryEquivIn ℓ D).symm (p, e) ∈ {m : A × D | m.2 ∈ S}
            from show ((queryEquivIn ℓ D).symm (p, e)).2 ∈ S by rw [hsnd]; exact hp)]
        · rw [Set.indicator_of_notMem (show p ∉ {p : J × D | p.2 ∈ S} from hp)]
          refine (Finset.sum_eq_zero fun e _ ↦ ?_).symm
          exact Set.indicator_of_notMem (show (queryEquivIn ℓ D).symm (p, e) ∉
            {m : A × D | m.2 ∈ S} from fun h ↦ hp (by
              have h' : ((queryEquivIn ℓ D).symm (p, e)).2 ∈ S := h
              rwa [hsnd] at h')) _
    _ = ∑ q : (J × D) × E, {m : A × D | m.2 ∈ S}.indicator
          (fun m ↦ ENNReal.ofReal (ρ m m).re) ((queryEquivIn ℓ D).symm q) :=
        (Fintype.sum_prod_type' _).symm
    _ = _ := Equiv.sum_comp (queryEquivIn ℓ D).symm _

end callInput

end leanSphincs.Quantum

end
