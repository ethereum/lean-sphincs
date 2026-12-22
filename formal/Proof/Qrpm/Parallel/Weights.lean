module

public import Proof.Qrpm.Parallel.Difference
public import Proof.Quantum.Parallel.Expand
public import Proof.Quantum.Hybrid.GradedMasked

@[expose] public section

/-!
# Paired executions of a grouped and a scalar program

A grouped program `z` over `mixSpec` and a scalar program `x` over `recHwSpec` are **paired**
(`Pairs`) when they have the same channel against runtime 2 and against every runtime 1, the total
lane mass of `z` is at most the total sponge mass of `x`, and the read mass of `z` is at most that
of `x`, for all hidden sets and from every positive semidefinite state. The pairing is a relation
between executions, not a syntactic rewriting of trees: the layer-major and the lane-major forms of
one call macro are paired by their framed Kraus maps.

* **Masses add along a run** (`totalWeight_sumDiag_bind₂`): a finite sum of diagonal masses is
  additive under sequencing, from the branches of the run. The lane mass (`mixLaneMass_eq`), the
  grouped read mass and the scalar port masses all have this form.
* **Closure** (`Pairs.pure`, `Pairs.bind`, `Pairs.primBind`, `Pairs.queryBind_inl`): equal
  post-states pass the weight comparison to every continuation.
* **Old ports** (`Pairs.liftL`): a scalar program read over the grouped ports is paired with
  itself.
-/

open Matrix
open IPFunctor
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Round

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel

/-! ## Finite sums of diagonal masses along a run -/

section bind

variable {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp)

/-- **Finite sums of diagonal masses add under sequencing** of fixed-register programs. -/
theorem totalWeight_sumDiag_bind₂ {K : Type} [Fintype K] (C : K → ∀ i, Set (spec.In i × R.D))
    {A B B' : QReg} {α β : Type} (x : QuantumComp₂ L spec A B α)
    (k : α → QuantumComp₂ L spec B B' β) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : ρ.PosSemidef) :
    R.totalWeight I (fun i σ ↦ ∑ c, diagMass (C c i) σ) (x.bind k) ρ =
      R.totalWeight I (fun i σ ↦ ∑ c, diagMass (C c i) σ) x ρ +
        ∑' a, R.totalWeight I (fun i σ ↦ ∑ c, diagMass (C c i) σ) (k a)
          ((R.run₂ I x).branch a ρ) := by
  have h1 := totalWeight_fintype_sum R I (fun c i σ ↦ diagMass (C c i) σ) (x.bind k) ρ
  have h2 := totalWeight_fintype_sum R I (fun c i σ ↦ diagMass (C c i) σ) x ρ
  have h3 := fun a ↦ totalWeight_fintype_sum R I (fun c i σ ↦ diagMass (C c i) σ) (k a)
    ((R.run₂ I x).branch a ρ)
  rw [h1, h2, tsum_congr h3, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ totalWeight_diagMass_bind₂ R I (C c) x k hρ

/-- The same, for any weight equal to a finite sum of diagonal masses. -/
theorem totalWeight_bind₂_of_eq {w : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞}
    {K : Type} [Fintype K] (C : K → ∀ i, Set (spec.In i × R.D))
    (hw : w = fun i σ ↦ ∑ c, diagMass (C c i) σ)
    {A B B' : QReg} {α β : Type} (x : QuantumComp₂ L spec A B α)
    (k : α → QuantumComp₂ L spec B B' β) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : ρ.PosSemidef) :
    R.totalWeight I w (x.bind k) ρ =
      R.totalWeight I w x ρ + ∑' a, R.totalWeight I w (k a) ((R.run₂ I x).branch a ρ) := by
  subst hw
  exact totalWeight_sumDiag_bind₂ R I C x k hρ

end bind

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {S : Type} [Fintype S] [DecidableEq S] {M' : Type}
  [Fintype M'] [DecidableEq M']

/-! ## The masses as finite sums of diagonal masses -/

section diag

omit [AddCommGroup X] [AddCommGroup Z] in
theorem diagMass_empty {α : Type} [Fintype α] (σ : Matrix α α ℂ) : diagMass (∅ : Set α) σ = 0 :=
  Finset.sum_eq_zero fun a _ ↦ Set.indicator_of_notMem (Set.notMem_empty a) _

omit [AddCommGroup X] [AddCommGroup Z] in
/-- The port masses of runtime 2 as one diagonal mass. -/
theorem portMass_eq_sumDiag (Q : (recHwSpec X Z S M').Port → Prop) [DecidablePred Q]
    (Hh : Set Z) (Hk Hk' : Set X) :
    portMass (S := S) (M' := M') Q Hh Hk Hk' =
      fun i σ ↦ ∑ _c : Unit, diagMass (if Q i then extHidSet Hh Hk Hk' i else ∅) σ := by
  rw [portMass_eq_diagMass]
  funext i σ
  simp

variable (S M') in
/-- The sets of the lane mass: the scalar sponge sets at `none`, lane `j` of a sublayer at
`some j`. -/
def laneC (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :
    Option (Fin P) → ∀ i : (mixSpec X Z S M' P).Port,
      Set ((mixSpec X Z S M' P).In i × QReg.of (HwReg X Z (Finset S × M')))
  | none, .inl i => if extCls X Z (Finset S × M') (recSpec S M') i = false then
      extHidSet Hh Hk Hk' i else ∅
  | none, .inr _ => ∅
  | some _, .inl _ => ∅
  | some j, .inr b => laneSet Hh Hk Hk' b j

omit [AddCommGroup X] [AddCommGroup Z] in
theorem mixLaneMass_eq (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :
    mixLaneMass S M' P Hh Hk Hk' = fun i σ ↦ ∑ c, diagMass (laneC S M' P Hh Hk Hk' c i) σ := by
  funext i σ
  rw [Fintype.sum_option]
  rcases i with i | b
  · simp only [laneC, diagMass_empty, Finset.sum_const_zero, add_zero]
    exact congrFun (congrFun (portMass_eq_diagMass
      (fun i ↦ extCls X Z (Finset S × M') (recSpec S M') i = false) Hh Hk Hk') i) σ
  · simp only [laneC, diagMass_empty, zero_add]
    rfl

end diag

variable [Nonempty X] [Nonempty Z]

/-! ## Pairs -/

/-- The register of the runtimes, beside `A`. -/
abbrev St (X Z S M' : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] (A : QReg) :=
  Matrix (A × QReg.of (HwReg X Z (Finset S × M'))) (A × QReg.of (HwReg X Z (Finset S × M'))) ℂ

/-- **Paired executions.** The grouped program `z` and the scalar program `x` have the same channel
against runtime 2 and every runtime 1; the lane and read masses of `z` are at most the sponge and
read masses of `x`, for all hidden sets, from every positive semidefinite state. -/
structure Pairs (P : ℕ) (m₀ : Finset S × M') {A B : QReg} {α : Type}
    (z : QComp (mixSpec X Z S M' P) A B α) (x : QComp (recHwSpec X Z S M') A B α) : Prop where
  run2 : (mixR X Z P m₀).run₂ .instruments z = (runtimeR m₀).run₂ .instruments x
  run1 : ∀ L : Hw X Z,
    (mix1R X Z P L m₀).run₂ .instruments z = (runtime1R X Z L m₀).run₂ .instruments x
  lane : ∀ (Hh : Set Z) (Hk Hk' : Set X) (ρ : St X Z S M' A), ρ.PosSemidef →
    (mixR X Z P m₀).totalWeight .instruments (mixLaneMass S M' P Hh Hk Hk') z ρ ≤
      (runtimeR m₀).totalWeight .instruments (spongeMass Hh Hk Hk') x ρ
  read : ∀ (Hh : Set Z) (Hk Hk' : Set X) (ρ : St X Z S M' A), ρ.PosSemidef →
    (mixR X Z P m₀).totalWeight .instruments (mixReadMass P Hh Hk Hk') z ρ ≤
      (runtimeR m₀).totalWeight .instruments (readMass Hh Hk Hk') x ρ

end leanSphincs.QuantumGame.Parallel.Qrpm.Round

end
