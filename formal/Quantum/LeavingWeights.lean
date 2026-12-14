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
possibly with different ports (the programmed value is a hidden coin, and the input itself may
differ outside its label).

* **Programs agreeing until paired leaving calls** (`AgreeUntilPaired paired x x'`): as
  `AgreeUntil`, but the two leaving calls are related by `paired`, for instance programming
  head cells of the same label. Reflexive, closed under sequencing (`AgreeUntilPaired.bind`), and
  giving `AgreeUntil` once paired ports leave (`AgreeUntilPaired.toAgreeUntil`).
* **The weights of such programs** (`queryWeight_eq_of_agreeUntilPaired`): as
  `queryWeight_eq_of_agreeUntil`, but the weights at two paired leaving calls from the same
  positive state need only agree, instead of vanishing.
* **The mass of runtime states at a call input** (`diagonalMass_callInput_runtime`) does not
  depend on the call: weights at the leaving ports that look only at the runtime state, through a
  set depending on the port only through what `paired` keeps, agree at paired leaving calls.

Status: a toolkit result. No security statement about leanSphincs is proved in this file.
-/

open Matrix
open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Programs agreeing until paired leaving calls -/

section agree

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {W : QReg → Type w}

/-- **Two programs agree until paired leaving calls**: they stop with the same leaf, make the
same local operation with continuations agreeing at every outcome, make the same call with
continuations agreeing at every result, or make calls of two ports related by `paired`, with no
condition after them. -/
inductive AgreeUntilPaired (paired : spec.Port → spec.Port → Prop) :
    {A : QReg} → QuantumComp L spec W A → QuantumComp L spec W A → Prop
  /-- Both programs stop with the same leaf. -/
  | pure {A : QReg} (y : W A) : AgreeUntilPaired paired (QuantumComp.pure y) (QuantumComp.pure y)
  /-- The same local operation, continuations agreeing at every outcome. -/
  | primBind {A : QReg} (o : L.Op A)
    (k k' : (b : L.Outcome o) → QuantumComp L spec W (L.next o b))
    (h : ∀ b, AgreeUntilPaired paired (k b) (k' b)) :
    AgreeUntilPaired paired (QuantumComp.primBind o k) (QuantumComp.primBind o k')
  /-- The same call, continuations agreeing at every result. -/
  | queryBind {A : QReg} (port : spec.Port) (E : QReg) (ℓ : A ≃ spec.In port × E)
    (k k' : spec.Result port → QuantumComp L spec W (QReg.of (spec.Out port × E)))
    (h : ∀ r, AgreeUntilPaired paired (k r) (k' r)) :
    AgreeUntilPaired paired (QuantumComp.queryBind port E ℓ k) (QuantumComp.queryBind port E ℓ k')
  /-- Two paired leaving calls, with no condition after them. -/
  | leave {A : QReg} (port port' : spec.Port) (E E' : QReg) (ℓ : A ≃ spec.In port × E)
    (ℓ' : A ≃ spec.In port' × E')
    (k : spec.Result port → QuantumComp L spec W (QReg.of (spec.Out port × E)))
    (k' : spec.Result port' → QuantumComp L spec W (QReg.of (spec.Out port' × E')))
    (hpaired : paired port port') :
    AgreeUntilPaired paired (QuantumComp.queryBind port E ℓ k)
      (QuantumComp.queryBind port' E' ℓ' k')

/-- Paired agreement is reflexive. -/
theorem agreeUntilPaired_refl (paired : spec.Port → spec.Port → Prop) {A : QReg}
    (x : QuantumComp L spec W A) : AgreeUntilPaired paired x x := by
  induction x using QuantumComp.inductionOn with
  | pure _ y => exact .pure y
  | primBind _ o k ih => exact .primBind o k k ih
  | queryBind _ port E ℓ k ih => exact .queryBind port E ℓ k k ih

/-- Paired agreement gives agreement once both ports of a pair leave. -/
theorem AgreeUntilPaired.toAgreeUntil {paired : spec.Port → spec.Port → Prop}
    {leaving : spec.Port → Prop} (hleaving : ∀ port port', paired port port' →
      leaving port ∧ leaving port') {A : QReg} {x x' : QuantumComp L spec W A}
    (h : AgreeUntilPaired paired x x') : AgreeUntil leaving x x' := by
  induction h with
  | pure y => exact .pure y
  | primBind o k k' _ ih => exact .primBind o k k' ih
  | queryBind port E ℓ k k' _ ih => exact .queryBind port E ℓ k k' ih
  | leave port port' E E' ℓ ℓ' k k' hpaired =>
    exact .leave port port' E E' ℓ ℓ' k k' (hleaving port port' hpaired).1
      (hleaving port port' hpaired).2

/-- Paired agreement passes to larger relations. -/
theorem AgreeUntilPaired.mono {paired paired' : spec.Port → spec.Port → Prop}
    (hle : ∀ port port', paired port port' → paired' port port') {A : QReg}
    {x x' : QuantumComp L spec W A} (h : AgreeUntilPaired paired x x') :
    AgreeUntilPaired paired' x x' := by
  induction h with
  | pure y => exact .pure y
  | primBind o k k' _ ih => exact .primBind o k k' ih
  | queryBind port E ℓ k k' _ ih => exact .queryBind port E ℓ k k' ih
  | leave port port' E E' ℓ ℓ' k k' hpaired =>
    exact .leave port port' E E' ℓ ℓ' k k' (hle port port' hpaired)

/-- Paired-agreeing programs followed by continuations agreeing at every leaf agree. -/
theorem AgreeUntilPaired.bind {paired : spec.Port → spec.Port → Prop} {Y : QReg → Type w}
    {A : QReg} {x x' : QuantumComp L spec W A} (h : AgreeUntilPaired paired x x')
    {g g' : ∀ u, W u → QuantumComp L spec Y u}
    (hg : ∀ u y, AgreeUntilPaired paired (g u y) (g' u y)) :
    AgreeUntilPaired paired (x.bind g) (x'.bind g') := by
  induction h with
  | pure y =>
    rw [QuantumComp.pure_bind, QuantumComp.pure_bind]
    exact hg _ y
  | primBind o k k' _ ih =>
    rw [QuantumComp.primBind_bind, QuantumComp.primBind_bind]
    exact .primBind o _ _ ih
  | queryBind port E ℓ k k' _ ih =>
    rw [QuantumComp.queryBind_bind, QuantumComp.queryBind_bind]
    exact .queryBind port E ℓ _ _ ih
  | leave port port' E E' ℓ ℓ' k k' hpaired =>
    rw [QuantumComp.queryBind_bind, QuantumComp.queryBind_bind]
    exact .leave port port' E E' ℓ ℓ' _ _ hpaired

end agree

section closed

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} (R : QuantumRuntime spec)
  (I : L.Interp) {W : QReg → Type w}
  (Allowed : spec.Port → Prop) [DecidablePred Allowed]

/-- **The weights of programs agreeing until paired leaving calls, charged at the leaving
calls.** As `queryWeight_eq_of_agreeUntil`, but the weights at two paired leaving calls from the
same positive state need only agree, instead of vanishing. -/
theorem queryWeight_eq_of_agreeUntilPaired (Inv Inv' Gone Gone' : Set R.D)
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
    (paired : spec.Port → spec.Port → Prop)
    (hlands : ∀ port port', paired port port' → Allowed port →
      ∀ r (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Inv σ →
          QuerySupportedOn (fun m : spec.Out port × R.D ↦ m.2) Gone ((R.step port).branch r σ))
    (hlands' : ∀ port port', paired port port' → Allowed' port' →
      ∀ r (σ : Matrix (spec.In port' × R.D) (spec.In port' × R.D) ℂ),
        QuerySupportedOn (fun m : spec.In port' × R.D ↦ m.2) Inv' σ →
          QuerySupportedOn (fun m : spec.Out port' × R.D ↦ m.2) Gone' ((R.step port').branch r σ))
    (w : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (hw : ∀ port (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone σ → w port σ = 0)
    (hw' : ∀ port (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ m.2) Gone' σ → w port σ = 0)
    (hpaired : ∀ {A : QReg} (port port' : spec.Port) (E E' : QReg)
      (ℓ : A ≃ spec.In port × E) (ℓ' : A ≃ spec.In port' × E')
      (ρ : Matrix (A × R.D) (A × R.D) ℂ), paired port port' → ρ.PosSemidef →
        QuerySupportedOn (fun m : A × R.D ↦ m.2) Inv ρ →
        QuerySupportedOn (fun m : A × R.D ↦ m.2) Inv' ρ →
          w port (callInput ℓ R.D ρ) = w port' (callInput ℓ' R.D ρ))
    {A : QReg} {x x' : QuantumComp L spec W A} (h : AgreeUntilPaired paired x x')
    (hx : CallsOnly Allowed x) (hx' : CallsOnly Allowed' x')
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρpos : ρ.PosSemidef)
    (hρ : QuerySupportedOn (fun m : A × R.D ↦ m.2) Inv ρ)
    (hρ' : QuerySupportedOn (fun m : A × R.D ↦ m.2) Inv' ρ) (j : ℕ) :
    R.queryWeight I w x ρ j = R.queryWeight I w x' ρ j := by
  induction h generalizing j with
  | pure y => rfl
  | primBind o k k' _ ih =>
    rw [callsOnly_primBind_iff] at hx hx'
    rw [R.queryWeight_primBind, R.queryWeight_primBind]
    exact tsum_congr fun b ↦ ih b (hx b) (hx' b)
      (((I o).frame R.D).posSemidef_branch_apply b hρpos)
      (QuerySupportedOn.amplify_snd (q := fun d : R.D ↦ d) hρ _)
      (QuerySupportedOn.amplify_snd (q := fun d : R.D ↦ d) hρ' _) j
  | queryBind port E ℓ k k' _ ih =>
    rw [callsOnly_queryBind_iff] at hx hx'
    cases j with
    | zero => rfl
    | succ j =>
      rw [R.queryWeight_queryBind_succ, R.queryWeight_queryBind_succ]
      exact tsum_congr fun r ↦ ih r (hx.2 r) (hx'.2 r)
        ((R.queryStep port E ℓ).posSemidef_branch_apply r hρpos)
        (querySupportedOn_queryStep_of_step R Inv Inv port (hInv port hx.1) E ℓ r hρ)
        (querySupportedOn_queryStep_of_step R Inv' Inv' port (hInv' port hx'.1) E ℓ r hρ') j
  | leave port port' E E' ℓ ℓ' k k' hpp =>
    rw [callsOnly_queryBind_iff] at hx hx'
    cases j with
    | zero =>
      rw [R.queryWeight_queryBind_zero, R.queryWeight_queryBind_zero]
      exact hpaired port port' E E' ℓ ℓ' _ hpp hρpos hρ hρ'
    | succ j =>
      rw [R.queryWeight_queryBind_succ, R.queryWeight_queryBind_succ,
        tsum_eq_zero_iff.mpr fun r ↦ queryWeight_eq_zero_of_supportedOn R I Allowed Gone hGone
          w hw (k r) (hx.2 r) (querySupportedOn_queryStep_of_step R Inv Gone port
            (hlands port port' hpp hx.1) E ℓ r hρ) j,
        tsum_eq_zero_iff.mpr fun r ↦ queryWeight_eq_zero_of_supportedOn R I Allowed' Gone' hGone'
          w hw' (k' r) (hx'.2 r) (querySupportedOn_queryStep_of_step R Inv' Gone' port'
            (hlands' port port' hpp hx'.1) E' ℓ' r hρ') j]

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
