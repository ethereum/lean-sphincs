module

public import VCVio.Quantum.Comp.Potential
public import VCVio.Quantum.Comp.GradedRuntime
public import VCVio.Quantum.Oracle.Emulated

@[expose] public section

/-!
# Event bounds for runtimes with quantum and classical ports

Slice T3 of `quantum-security/qrpm-design.md` (§3.3, G3), a generic tool. The hardwired runtime
has two kinds of ports: the sponge ports the adversary calls on superpositions, and the classical
read and program ports the challenger calls on basis states. This file generalizes VCVio's
square-root hybrid event bound (`Quantum.QuantumRuntime.rpow_inv_two_eventWeight_le_commutators`)
to runtimes whose ports are of two kinds, told apart by `isClassical : spec.Port → Bool`.

* A **quantum** port (`isClassical port = false`) may change the weight of the event
  amplitude-wise: at the `n`-th quantum call, `√w' ≤ √w + √(ε n · tr σ)` on inputs `σ`
  supported on grades at most `n + classicalCalls`.
* A **classical** port (`isClassical port = true`) changes it additively:
  `w' ≤ w + classicalCost port σ`.

Here `w σ = tr ((1 ⊗ Q) σ (1 ⊗ Q)ᴴ)` is `Quantum.QuantumRuntime.potential Q`. If every step
raises a grade of the runtime register by at most one, a program making at most `quantumCalls`
quantum and `classicalCalls` classical calls on every path ends with
`√w ≤ ∑_{n < quantumCalls} √(ε n · tr ρ) + √(w ρ + ∑ classicalCost)`, where the last sum is the
classical cost summed over all calls (`Quantum.QuantumRuntime.totalWeight`)
(`rpow_inv_two_eventWeight_le_mixed`). The classical steps cost one square root in total, not one
per call: a classical step uses `(A + √B)² + δ ≤ (A + √(B + δ))²`.

Budgets on the two kinds of calls are charge bounds (`portCharge`). Nothing in this file depends
on the scheme.
-/

open IPFunctor Matrix
open scoped ENNReal ComplexOrder Kronecker

universe u v u₁ v₁ w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Charges of calls -/

section charge

variable {L : LocalSig.{u, v}} {spec : QuantumOracleSpec.{u₁, v₁}} {W : QReg → Type w}
  {A : QReg}

/-- The charge `charge port` of a call of `port`; local operations are free. -/
def portCharge (charge : spec.Port → ℕ) (A : QReg) : QuantumComp.Cmd L spec A → ℕ
  | .prim _ => 0
  | .query port _ _ => charge port

/-- A local operation followed by a continuation is within a charge budget when every
continuation is. -/
theorem isChargeBound_portCharge_primBind_iff (charge : spec.Port → ℕ) (o : L.Op A)
    (k : (b : L.Outcome o) → QuantumComp L spec W (L.next o b)) (n : ℕ) :
    IFreeM.IsChargeBound (QuantumComp.primBind o k) (portCharge charge) n ↔
      ∀ b, IFreeM.IsChargeBound (k b) (portCharge charge) n := by
  refine (IFreeM.isChargeBound_liftBind_iff (P := QuantumComp.toIPFunctor L spec) (X := W)
    (c := portCharge charge) (.prim o) (QuantumComp.onDown k) n).trans ?_
  simp only [portCharge, Nat.zero_le, Nat.sub_zero, true_and]
  exact ULift.forall

/-- A call of `port` followed by a continuation uses `charge port` of the budget. -/
theorem isChargeBound_portCharge_queryBind_iff (charge : spec.Port → ℕ) (port : spec.Port)
    (E : QReg) (ℓ : A ≃ spec.In port × E)
    (k : spec.Result port → QuantumComp L spec W (QReg.of (spec.Out port × E))) (n : ℕ) :
    IFreeM.IsChargeBound (QuantumComp.queryBind port E ℓ k) (portCharge charge) n ↔
      charge port ≤ n ∧ ∀ r, IFreeM.IsChargeBound (k r) (portCharge charge) (n - charge port) := by
  refine (IFreeM.isChargeBound_liftBind_iff (P := QuantumComp.toIPFunctor L spec) (X := W)
    (c := portCharge charge) (.query port E ℓ) (QuantumComp.onDown k) n).trans ?_
  exact and_congr Iff.rfl ULift.forall

end charge

/-! ## Scalar and potential lemmas -/

/-- If `√a ≤ √b + √c`, then `√(a + C) ≤ √c + √(b + C)`. -/
theorem rpow_inv_two_add_le_of_le {a b c C : ℝ≥0∞}
    (h : a ^ (2⁻¹ : ℝ) ≤ b ^ (2⁻¹ : ℝ) + c ^ (2⁻¹ : ℝ)) :
    (a + C) ^ (2⁻¹ : ℝ) ≤ c ^ (2⁻¹ : ℝ) + (b + C) ^ (2⁻¹ : ℝ) := by
  have h' := rpow_inv_two_tsum_le_of_le_add (K := Bool) (t := fun k ↦ if k then a else C)
    (a := fun k ↦ if k then c else 0) (b := fun k ↦ if k then b else C) fun k ↦ by
      cases k
      · simp only [Bool.false_eq_true, ↓reduceIte,
          ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), zero_add, le_refl]
      · simpa only [↓reduceIte, add_comm (b ^ (2⁻¹ : ℝ))] using h
  simpa only [tsum_fintype, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero] using h'

/-- The potential is countably additive on summable families of positive semidefinite
operators. -/
theorem potential_tsum {D Z : Type*} [Fintype D] [Fintype Z] (K : Matrix Z D ℂ) {A ι : Type*}
    [Fintype A] [DecidableEq A] {f : ι → Matrix (A × D) (A × D) ℂ} (hf : Summable f)
    (hpos : ∀ b, (f b).PosSemidef) :
    potential K (∑' b, f b) = ∑' b, potential K (f b) := by
  simp only [potential]
  rw [MatrixMap.map_tsum _ hf]
  refine ofReal_trace_re_tsum (MatrixMap.summable_comp _ hf) fun b ↦ ?_
  rw [MatrixMap.amplifyLeft_conj]
  exact (hpos b).mul_mul_conjTranspose_same _

/-! ## The mixed event bound -/

section mixed

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {W : QReg → Type w} (Q : Matrix R.D R.D ℂ) (isClassical : spec.Port → Bool)
  (grade : R.D → ℕ)

/-- The event weight is the summed potential of the leaves. -/
theorem eventWeight_eq_tsum_potential {A : QReg} (x : QuantumComp L spec W A)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    R.eventWeight I Q x ρ = ∑' p, potential Q ((R.run I x).branch p ρ) := by
  simp only [eventWeight, potential, MatrixMap.amplifyLeft_conj]

/-- **The mixed bound, by induction on the program.** From a state `ρ` supported on grades at
most `t`, with `n₀` quantum calls already made and at most `quantumLeft` quantum and
`classicalLeft` classical calls left (`n₀ + quantumLeft ≤ quantumCalls`,
`t + classicalLeft ≤ n₀ + classicalCalls`), the summed potential of the leaves satisfies
`√w ≤ ∑' n, √(e n · tr ρ) + √(w ρ + ∑ classicalCost)` for every `e` dominating `ε (n₀ + n)` below
`quantumLeft`. -/
theorem rpow_inv_two_tsum_potential_run_le_mixed
    (hgrade : ∀ port r t (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ grade m.2) (Set.Iic t) σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ grade m.2) (Set.Iic (t + 1))
          ((R.step port).branch r σ))
    (ε : ℕ → ℝ≥0∞)
    (classicalCost : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (quantumCalls classicalCalls : ℕ)
    (hquantum : ∀ n < quantumCalls, ∀ port, isClassical port = false →
      ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ, σ.PosSemidef →
        QuerySupportedOn (fun m : spec.In port × R.D ↦ grade m.2)
          (Set.Iic (n + classicalCalls)) σ →
        (∑' r, potential Q ((R.step port).branch r σ)) ^ (2⁻¹ : ℝ) ≤
          potential Q σ ^ (2⁻¹ : ℝ) + (ε n * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ))
    (hclassical : ∀ port, isClassical port = true →
      ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ, σ.PosSemidef →
        ∑' r, potential Q ((R.step port).branch r σ) ≤ potential Q σ + classicalCost port σ)
    {A : QReg} (x : QuantumComp L spec W A) (n₀ quantumLeft t classicalLeft : ℕ) (e : ℕ → ℝ≥0∞)
    (he : ∀ n < quantumLeft, ε (n₀ + n) ≤ e n)
    (hxq : IFreeM.IsChargeBound x (portCharge fun port ↦ if isClassical port then 0 else 1)
      quantumLeft)
    (hxK : IFreeM.IsChargeBound x (portCharge fun port ↦ if isClassical port then 1 else 0)
      classicalLeft)
    (hqq : n₀ + quantumLeft ≤ quantumCalls) (htK : t + classicalLeft ≤ n₀ + classicalCalls)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef)
    (hρg : QuerySupportedOn (fun m : A × R.D ↦ grade m.2) (Set.Iic t) ρ) :
    (∑' p, potential Q ((R.run I x).branch p ρ)) ^ (2⁻¹ : ℝ) ≤
      ∑' n, (e n * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
        (potential Q ρ + R.totalWeight I classicalCost x ρ) ^ (2⁻¹ : ℝ) := by
  classical
  induction x using QuantumComp.inductionOn generalizing n₀ quantumLeft t classicalLeft e with
  | pure B y =>
    rw [run_pure, tsum_eq_single (⟨_, y⟩ : Σ u, W u) fun p hp ↦ by
        rw [DSubInstrument.branch_ret_of_ne _ hp, LinearMap.zero_apply]
        simp [potential],
      DSubInstrument.branch_ret_self, LinearMap.id_apply]
    exact le_add_left (ENNReal.rpow_le_rpow le_self_add (by norm_num))
  | primBind B o k ih =>
    have hρb := fun b ↦ ((I o).frame R.D).posSemidef_branch_apply b hρ
    have hL : ∀ p, potential Q ((R.run I (QuantumComp.primBind o k)).branch p ρ) =
        ∑' b, potential Q ((R.run I (k b)).branch p (((I o).frame R.D).branch b ρ)) :=
      fun p ↦ by
        rw [run_primBind, DSubInstrument.branch_bind_apply]
        exact potential_tsum Q ((((I o).frame R.D).isCPTNIFamily.comp_eval
          (fun b ↦ (R.run I (k b)).isCPTNIFamily) p).summable_apply ρ)
          fun b ↦ (R.run I (k b)).posSemidef_branch_apply p (hρb b)
    simp only [hL]
    rw [tsum_comm]
    rw [isChargeBound_portCharge_primBind_iff] at hxq hxK
    refine (rpow_inv_two_tsum_le_of_le_add_tsum
      (L := fun b ↦ ∑' p, potential Q ((R.run I (k b)).branch p (((I o).frame R.D).branch b ρ)))
      (t := fun b ↦ potential Q (((I o).frame R.D).branch b ρ) +
        R.totalWeight I classicalCost (k b) (((I o).frame R.D).branch b ρ))
      (m := fun j b ↦ e j * ENNReal.ofReal (((I o).frame R.D).branch b ρ).trace.re)
      fun b ↦ (ih b n₀ quantumLeft t classicalLeft e he (hxq b) (hxK b) hqq htK (hρb b)
        (hρg.amplify_snd _)).trans_eq (add_comm _ _)).trans ?_
    rw [add_comm]
    gcongr with j
    · rw [ENNReal.tsum_mul_left]
      gcongr
      exact ((I o).frame R.D).isCPTNIFamily.tsum_ofReal_trace_re_le hρ
    · rw [tsum_add, totalWeight_primBind]
      gcongr
      exact tsum_potential_frame_le Q (I o) hρ
  | queryBind B port E ℓ k ih =>
    have hρr := fun r ↦ (R.queryStep port E ℓ).posSemidef_branch_apply r hρ
    have hL : ∀ p, potential Q ((R.run I (QuantumComp.queryBind port E ℓ k)).branch p ρ) =
        ∑' r, potential Q ((R.run I (k r)).branch p ((R.queryStep port E ℓ).branch r ρ)) :=
      fun p ↦ by
        rw [run_queryBind, DSubInstrument.branch_bind_apply]
        exact potential_tsum Q (((R.queryStep port E ℓ).isCPTNIFamily.comp_eval
          (fun r ↦ (R.run I (k r)).isCPTNIFamily) p).summable_apply ρ)
          fun r ↦ (R.run I (k r)).posSemidef_branch_apply p (hρr r)
    simp only [hL]
    rw [tsum_comm]
    rw [isChargeBound_portCharge_queryBind_iff] at hxq hxK
    have hσ := posSemidef_callInput ℓ hρ
    have hσg : QuerySupportedOn (fun m : spec.In port × R.D ↦ grade m.2) (Set.Iic t)
        (callInput ℓ R.D ρ) := hρg.callInput ℓ
    have hρrg := fun r ↦ QuerySupportedOn.queryStep_of_step R grade hgrade port E ℓ r hρg
    have hpot : ∑' r, potential Q ((R.queryStep port E ℓ).branch r ρ) =
        ∑' r, potential Q ((R.step port).branch r (callInput ℓ R.D ρ)) :=
      tsum_congr fun r ↦ potential_queryStep R Q port E ℓ r ρ
    have htr : ∑' r, ENNReal.ofReal ((R.queryStep port E ℓ).branch r ρ).trace.re ≤
        ENNReal.ofReal ρ.trace.re :=
      (R.queryStep port E ℓ).isCPTNIFamily.tsum_ofReal_trace_re_le hρ
    rw [totalWeight_queryBind]
    cases hport : isClassical port
    · -- A quantum call.
      simp only [hport, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hxq hxK
      have hk := fun r ↦ ih r (n₀ + 1) (quantumLeft - 1) (t + 1) classicalLeft
        (fun n ↦ e (n + 1))
        (fun n hn ↦ by
          rw [show n₀ + 1 + n = n₀ + (n + 1) by omega]
          exact he (n + 1) (by omega))
        (hxq.2 r) (hxK.2 r) (by omega) (by omega) (hρr r) (hρrg r)
      refine (rpow_inv_two_tsum_le_of_le_add_tsum
        (L := fun r ↦ ∑' p, potential Q ((R.run I (k r)).branch p
          ((R.queryStep port E ℓ).branch r ρ)))
        (t := fun r ↦ potential Q ((R.queryStep port E ℓ).branch r ρ) +
          R.totalWeight I classicalCost (k r) ((R.queryStep port E ℓ).branch r ρ))
        (m := fun j r ↦ e (j + 1) *
          ENNReal.ofReal ((R.queryStep port E ℓ).branch r ρ).trace.re)
        fun r ↦ (hk r).trans_eq (add_comm _ _)).trans ?_
      have hq0 := hquantum n₀ (by omega) port hport _ hσ
        (hσg.mono (Set.Iic_subset_Iic.mpr (by omega)))
      rw [potential_callInput, trace_callInput, ← hpot] at hq0
      have hε0 : ε n₀ ≤ e 0 := by simpa using he 0 (by omega)
      have hq0' : (∑' r, potential Q ((R.queryStep port E ℓ).branch r ρ)) ^ (2⁻¹ : ℝ) ≤
          potential Q ρ ^ (2⁻¹ : ℝ) + (e 0 * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) :=
        hq0.trans (by gcongr)
      rw [tsum_add]
      refine (add_le_add (rpow_inv_two_add_le_of_le hq0') le_rfl).trans ?_
      conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
      calc _ ≤ (e 0 * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
            (potential Q ρ + (classicalCost port (callInput ℓ R.D ρ) +
              ∑' r, R.totalWeight I classicalCost (k r)
                ((R.queryStep port E ℓ).branch r ρ))) ^ (2⁻¹ : ℝ) +
            ∑' j, (e (j + 1) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) := by
            gcongr with j
            · exact le_add_self
            · rw [ENNReal.tsum_mul_left]
              gcongr
        _ = _ := by ring
    · -- A classical call.
      simp only [hport, ↓reduceIte, Nat.sub_zero] at hxq hxK
      have hk := fun r ↦ ih r n₀ quantumLeft (t + 1) (classicalLeft - 1) e he (hxq.2 r)
        (hxK.2 r) hqq (by omega) (hρr r) (hρrg r)
      refine (rpow_inv_two_tsum_le_of_le_add_tsum
        (L := fun r ↦ ∑' p, potential Q ((R.run I (k r)).branch p
          ((R.queryStep port E ℓ).branch r ρ)))
        (t := fun r ↦ potential Q ((R.queryStep port E ℓ).branch r ρ) +
          R.totalWeight I classicalCost (k r) ((R.queryStep port E ℓ).branch r ρ))
        (m := fun j r ↦ e j * ENNReal.ofReal ((R.queryStep port E ℓ).branch r ρ).trace.re)
        fun r ↦ (hk r).trans_eq (add_comm _ _)).trans ?_
      have hc0 := hclassical port hport _ hσ
      rw [potential_callInput, ← hpot] at hc0
      rw [add_comm]
      gcongr with j
      · rw [ENNReal.tsum_mul_left]
        gcongr
      · rw [tsum_add, ← add_assoc]
        gcongr

/-- **The mixed event bound.** Let every step of `R` raise the grade `grade` of the support by
at most one, let each quantum port satisfy `√w' ≤ √w + √(ε n · tr σ)` at its `n`-th call
(`n < quantumCalls`) on inputs of grade at most `n + classicalCalls`, and each classical port
`w' ≤ w + classicalCost port σ`. A program making at most `quantumCalls` quantum and
`classicalCalls` classical calls, run from a positive semidefinite `ρ` of grade `0`, ends with
event weight `√w ≤ ∑_{n < quantumCalls} √(ε n · tr ρ) + √(w ρ + ∑ classicalCost)`. -/
theorem rpow_inv_two_eventWeight_le_mixed
    (hgrade : ∀ port r t (σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In port × R.D ↦ grade m.2) (Set.Iic t) σ →
        QuerySupportedOn (fun m : spec.Out port × R.D ↦ grade m.2) (Set.Iic (t + 1))
          ((R.step port).branch r σ))
    (ε : ℕ → ℝ≥0∞)
    (classicalCost : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞)
    (quantumCalls classicalCalls : ℕ)
    (hquantum : ∀ n < quantumCalls, ∀ port, isClassical port = false →
      ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ, σ.PosSemidef →
        QuerySupportedOn (fun m : spec.In port × R.D ↦ grade m.2)
          (Set.Iic (n + classicalCalls)) σ →
        (∑' r, potential Q ((R.step port).branch r σ)) ^ (2⁻¹ : ℝ) ≤
          potential Q σ ^ (2⁻¹ : ℝ) + (ε n * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ))
    (hclassical : ∀ port, isClassical port = true →
      ∀ σ : Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ, σ.PosSemidef →
        ∑' r, potential Q ((R.step port).branch r σ) ≤ potential Q σ + classicalCost port σ)
    {A : QReg} (x : QuantumComp L spec W A)
    (hxq : IFreeM.IsChargeBound x (portCharge fun port ↦ if isClassical port then 0 else 1)
      quantumCalls)
    (hxK : IFreeM.IsChargeBound x (portCharge fun port ↦ if isClassical port then 1 else 0)
      classicalCalls)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef)
    (hρg : QuerySupportedOn (fun m : A × R.D ↦ grade m.2) (Set.Iic 0) ρ) :
    R.eventWeight I Q x ρ ^ (2⁻¹ : ℝ) ≤
      ∑ n ∈ Finset.range quantumCalls, (ε n * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
        (potential Q ρ + R.totalWeight I classicalCost x ρ) ^ (2⁻¹ : ℝ) := by
  classical
  rw [eventWeight_eq_tsum_potential]
  refine (rpow_inv_two_tsum_potential_run_le_mixed R I Q isClassical grade hgrade ε classicalCost
    quantumCalls classicalCalls hquantum hclassical x 0 quantumCalls 0 classicalCalls
    (fun n ↦ if n < quantumCalls then ε n else 0) (fun n hn ↦ by simp [hn]) hxq hxK (by omega)
    (by omega) hρ hρg).trans_eq ?_
  rw [tsum_eq_sum (s := Finset.range quantumCalls) fun n hn ↦ by
    simp only [show ¬ n < quantumCalls by simpa using hn, ↓reduceIte, zero_mul]
    exact ENNReal.zero_rpow_of_pos (by norm_num)]
  congr 1
  exact Finset.sum_congr rfl fun n hn ↦ by
    simp only [Finset.mem_range.mp hn, ↓reduceIte]

end mixed

end leanSphincs.Quantum

end
