module

public import VCVio.Quantum.Oracle.Model

@[expose] public section

/-!
# The quantum random-permutation model (QRPM)

The model of `quantum-security/qrpm-design.md`, §0 and §2. The permutation Keccak-f[1600] is
idealized as a permutation `π` of a finite state type `PermutationState`, drawn uniformly at random
among all `|PermutationState|!` permutations once, before the program runs. The program may evaluate
`π` and `π⁻¹` on superpositions of states: the forward port applies the unitary `|x, y⟩ ↦ |x, y + π
x⟩` and the inverse port `|x, y⟩ ↦ |x, y + π⁻¹ x⟩` on a register `PermutationState ×
PermutationState` (the query input, then the response register the answer is added into). This is
what a quantum computer that runs Keccak on a superposition of inputs does, and it is the only way
the model lets anyone touch `π`: the honest parties evaluate the same ports on basis states
(`Quantum/Game.lean`).

The response register is *added into*, so `PermutationState` must be a finite additive group. For
bit strings with XOR as the addition every element is its own inverse, and the two ports are their
own inverses; the intended `PermutationState` is the sponge state `SpongeState` of
`Quantum/SpongeState.lean`, the 1600 bits of the Keccak state split as rate and capacity. This file
is generic in `PermutationState`.

* `qrpmSpec PermutationState` is the signature of the oracle: the two ports `forward` and `inverse`,
  each on the register `PermutationState × PermutationState`, reporting no classical result.
* `permutationRuntime π` is the oracle of one fixed permutation `π`: the forward port applies
  the oracle unitary of `π`, the inverse port that of `π⁻¹`, and there is no private memory.
* `qrpmEvalDistMap I x ρ f` runs the program `x` from the substate `ρ` against the oracle of a
  uniformly random `π` and observes `f π leaf`: the average, over all permutations, of the
  observation of the leaf the program reaches (`qrpmEvalDist_eq_sum`). It is VCVio's
  `sampledEvalDistMap` for the family `permutationRuntime`; VCVio's QROM is the same construction
  for a random function. The observer may look at `π` (the challenger checks a forgery against
  it); the program receives `π` only through its calls.

The classical random-permutation model of `Model/RandomPermutation.lean` samples `π` lazily,
one edge per fresh query. The two models agree on classical programs: `Quantum/Classical.lean`.
-/

open MeasureTheory Quantum
open scoped ENNReal

universe u v w

namespace leanSphincs.Quantum

/-- The two ports of the permutation oracle. -/
inductive PermutationPort where
  /-- A call of `π`: `|x, y⟩ ↦ |x, y + π x⟩`. -/
  | forward
  /-- A call of `π⁻¹`: `|x, y⟩ ↦ |x, y + π⁻¹ x⟩`. -/
  | inverse
  deriving DecidableEq

variable {PermutationState : Type} [Fintype PermutationState] [DecidableEq PermutationState]

/-- **The signature of the permutation oracle on `PermutationState`**: a forward and an inverse
port, each acting on the register `PermutationState × PermutationState` (the query input, then the
response register), reporting nothing classical. The signature names no permutation;
`permutationRuntime` fixes one. It is reducible, so that its ports, registers and results unfold
when rewriting. -/
@[reducible]
def qrpmSpec (PermutationState : Type) [Fintype PermutationState]
    [DecidableEq PermutationState] : QuantumOracleSpec.{0, 0} where
  Port := PermutationPort
  In _ := QReg.of (PermutationState × PermutationState)
  Out _ := QReg.of (PermutationState × PermutationState)
  Result _ := Unit

/-- The permutation a port evaluates: `π` at the forward port, `π⁻¹` at the inverse port. -/
def portPermutation (π : Equiv.Perm PermutationState) : PermutationPort
    → Equiv.Perm PermutationState
  | .forward => π
  | .inverse => π.symm

variable [AddCommGroup PermutationState]

/-- **The oracle of a fixed permutation `π`**: the forward port applies the oracle unitary
`|x, y⟩ ↦ |x, y + π x⟩` of `π`, the inverse port the oracle unitary of `π⁻¹`. The oracle has no
private memory: its private register is `Unit`, in the basis state. -/
noncomputable def permutationRuntime (π : Equiv.Perm PermutationState) : QuantumRuntime
    (qrpmSpec PermutationState) where
  D := QReg.of Unit
  init := SubState.basis ()
  step
    | .forward => (oracleQuery π).frame Unit
    | .inverse => (oracleQuery π.symm).frame Unit

/-- The step of each port applies the oracle unitary of the port's permutation. -/
theorem step_permutationRuntime (π : Equiv.Perm PermutationState) (p : PermutationPort) :
    (permutationRuntime π).step p = (oracleQuery (portPermutation π p)).frame Unit := by
  cases p <;> rfl

/-- Both ports of the oracle are lossless: a unitary loses no trace. -/
theorem lossless_permutationRuntime_step (π : Equiv.Perm PermutationState) (p : PermutationPort) :
    ((permutationRuntime π).step p).Lossless := by
  cases p
  exacts [(lossless_oracleQuery π).frame Unit, (lossless_oracleQuery π.symm).frame Unit]

/-- The oracle's private register starts with trace one. -/
theorem trace_re_permutationRuntime_init (π : Equiv.Perm PermutationState) :
    (permutationRuntime π).init.matrix.trace.re = 1 :=
  (congrArg Complex.re (SubState.trace_basis (A := Unit) ())).trans Complex.one_re

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg} {β : Type*}

/-- **An observation in the QRPM.** The permutation `π` is drawn uniformly among all permutations of
`PermutationState`; the program `x` runs under the interpretation `I` of its local operations from
the substate `ρ` against `permutationRuntime π`; the observer sees `f π leaf` for the leaf `leaf`
the program reaches (its final register and the classical data it returns). The result is a measure
on the observations; for a lossless program from a normalized state it is a probability measure. -/
noncomputable def qrpmEvalDistMap [MeasurableSpace β] (I : L.Interp)
    (x : QuantumComp L (qrpmSpec PermutationState) W A) (ρ : SubState A)
      (f : Equiv.Perm PermutationState → (Σ u, W u) → β) :
    Measure β :=
  sampledEvalDistMap permutationRuntime I x ρ f

/-- The distribution of the leaf a program reaches in the QRPM, the permutation not observed. -/
noncomputable def qrpmEvalDist [MeasurableSpace (Σ u, W u)] (I : L.Interp)
    (x : QuantumComp L (qrpmSpec PermutationState) W A) (ρ : SubState A) : Measure (Σ u, W u) :=
  sampledEvalDist permutationRuntime I x ρ

/-- **The QRPM averages over the permutations**: the distribution of the leaf is the average, over
all `|PermutationState|!` permutations `π`, of the distribution of the run against the oracle of
`π`. -/
theorem qrpmEvalDist_eq_sum [MeasurableSpace (Σ u, W u)] (I : L.Interp)
    (x : QuantumComp L (qrpmSpec PermutationState) W A) (ρ : SubState A) :
    qrpmEvalDist I x ρ =
      ((Fintype.card PermutationState).factorial : ℝ≥0∞)⁻¹ •
        ∑ π : Equiv.Perm PermutationState, (permutationRuntime π).evalDist I x ρ := by
  rw [qrpmEvalDist, sampledEvalDist_eq_sum, Fintype.card_perm]

/-- A lossless program reaches some leaf with total mass the trace of its initial substate: the
oracle loses nothing. -/
theorem qrpmEvalDist_apply_univ_of_lossless [MeasurableSpace (Σ u, W u)] {I : L.Interp}
    {x : QuantumComp L (qrpmSpec PermutationState) W A} (hx : x.Lossless I) (ρ : SubState A) :
    qrpmEvalDist I x ρ Set.univ = ENNReal.ofReal ρ.matrix.trace.re := by
  rw [qrpmEvalDist, sampledEvalDist_apply_univ
    (fun π ↦ (permutationRuntime π).lossless_run I hx (lossless_permutationRuntime_step π))
    trace_re_permutationRuntime_init, mul_one]

end leanSphincs.Quantum

end
