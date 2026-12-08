module

public import leanSphincs.Quantum.SpongeOracle
public import VCVio.Quantum.Comp.TotalQueryBound

@[expose] public section

/-!
# Simulating the permutation oracle by the three key tables

Slice T4 of `quantum-security/qrpm-design.md` (§3.7). Lemma 6.2 of Alagic, Carolan, Majenz and
Tokat, *The Sponge is Quantum Indifferentiable* (ePrint 2025/731), for the oracle part: given
`π`, a program in the QRPM on `Rate × Capacity` becomes a program against the key tables
`capacityKeyIn`, `capacityKeyOut`, `rateKey` of `Quantum/SpongeOracle.lean` that runs exactly as
the original against `spongePerm keys π`, the decomposed permutation of
`Quantum/Decomposition.lean`.

* In place on a state register, `spongePerm keys π` is three calls and a local gate
  (`evalSpongePerm`): one call of the port `capacityKeyIn`, the basis permutation `π`, one call of
  `capacityKeyOut`, and one call of `rateKey` through the swap `Rate × Capacity ≃ Capacity × Rate`.
  Its inverse (`evalSpongePermInverse`) runs the inverse rounds in reverse order; each inverse
  round is the call conjugated by the local negation of its response
  (`|x, z⟩ ↦ |x, -z⟩ ↦ |x, -z + k x⟩ ↦ |x, z - k x⟩`).
* A call `|s, y⟩ ↦ |s, y + φ s⟩` of the forward port (`simulatedCall`) copies `s` into a fresh
  state register, evaluates `φ` in place on it, adds it into `y`, evaluates `φ⁻¹` in place, which
  returns the copy to `s`, and removes the copy by the adjoint of the copying isometry. The
  inverse port swaps `φ` and `φ⁻¹`. Each call costs six calls of the key tables, two of each.
* `simulate I π x` substitutes `simulatedCall` for every call of `x` and turns the local
  operations of `x` into the instruments that `I` gives them.

## Main statements

* `isQueryBound_simulate`: if every path of `x` makes at most `queries` calls, every path of
  `simulate I π x` calls each key table at most `2 * queries` times.
* `run_simulate`: against the key oracle of `keys`, `simulate I π x` runs to the same dependent
  subinstrument as `x` against `spongePerm keys π`; `evalDistMap_simulate` for observations.
* `qrpmEvalDistMap_eq_simulate`: the QRPM is the average over `π` of the uniform-key experiment
  of `simulate I π x`, with observations that may read `spongePerm keys π`.

The removal of the copy of `s` is a contraction, not a channel, so `simulate I π x` is not
syntactically lossless; it runs losslessly whenever `x` does (`lossless_run_simulate`). The
lockstep simulation of §3.7 (`Quantum/Lockstep.lean`) reorders the calls of this simulation
across the slots of a round.
-/

open MeasureTheory IPFunctor
open scoped ENNReal Kronecker Matrix

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## Programs that run as basis maps -/

section runsAs

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {A B C : QReg}

/-- A program over instruments, ending on `B` with the unit value, runs against `R` as the basis
map `f` of the joint register: its run is conjugation by the basis matrix of `f`. -/
def RunsAs (x : QuantumComp₂ LocalSig.instruments.{v} spec A B Unit)
    (f : A × R.D → B × R.D) : Prop :=
  (R.run₂ .instruments x).branch () = MatrixMap.conj (basisMatrix f)

variable {R}

theorem RunsAs.congr {x : QuantumComp₂ LocalSig.instruments.{v} spec A B Unit}
    {f g : A × R.D → B × R.D} (hx : RunsAs R x f) (h : ∀ q, f q = g q) : RunsAs R x g := by
  rwa [← funext h]

/-- Sequencing runs the composite basis map. -/
theorem RunsAs.bind {x : QuantumComp₂ LocalSig.instruments.{v} spec A B Unit}
    {y : Unit → QuantumComp₂ LocalSig.instruments.{v} spec B C Unit} {f : A × R.D → B × R.D}
    {g : B × R.D → C × R.D} (hx : RunsAs R x f) (hy : RunsAs R (y ()) g) :
    RunsAs R (x.bind y) (g ∘ f) := by
  rw [RunsAs, QuantumRuntime.run₂_bind, SubInstrument.bind, DSubInstrument.branch_bind_unit, hx,
    hy, ← MatrixMap.conj_mul, ← basisMatrix_comp]

/-- The local gate of a basis injection `f`: the isometry `|a⟩ ↦ |f a⟩`, as
`SubInstrument.ofMap` of conjugation by the basis matrix of `f`, with its one outcome in the
universe of the instruments. -/
noncomputable def isometryGate (f : A → B) (hf : Function.Injective f) :
    QuantumComp₂ LocalSig.instruments.{v} spec A B Unit :=
  QuantumComp₂.primBind (L := LocalSig.instruments.{v})
    ⟨PUnit, fun _ ↦ B, SubInstrument.ofMap (MatrixMap.conj (basisMatrix f))
      (MatrixMap.isCP_conj _) (MatrixMap.isTP_conj (conjTranspose_basisMatrix_mul_self hf)).isTNI⟩
    fun _ ↦ QuantumComp₂.pure ()

/-- The local contraction `⟨f b| ↦ ⟨b|` that reads the image of a basis injection `f` back: the
adjoint of `isometryGate f`. -/
noncomputable def contractionGate (f : B → A) (hf : Function.Injective f) :
    QuantumComp₂ LocalSig.instruments.{v} spec A B Unit :=
  QuantumComp₂.primBind (L := LocalSig.instruments.{v})
    ⟨PUnit, fun _ ↦ B, SubInstrument.ofMap (MatrixMap.conj (basisMatrix f)ᴴ)
      (MatrixMap.isCP_conj _)
      (MatrixMap.isTNI_conj (Matrix.posSemidef_one_sub_conjTranspose_mul_self (by
        rw [Matrix.conjTranspose_conjTranspose, conjTranspose_basisMatrix_mul_self hf])))⟩
    fun _ ↦ QuantumComp₂.pure ()

/-- A local operation with one outcome followed by `pure ()` runs as its branch, framed. -/
theorem branch_run₂_primBind_pure (p : SubInstrument A B PUnit.{v + 1}) :
    (R.run₂ .instruments (QuantumComp₂.primBind (L := LocalSig.instruments.{v})
      (spec := spec) ⟨PUnit, fun _ ↦ B, p⟩ fun _ ↦ QuantumComp₂.pure ())).branch () =
      (p.branch PUnit.unit).amplify R.D := by
  rw [QuantumRuntime.run₂_primBind, DSubInstrument.branch_bind_apply_univ, Fintype.sum_unique]
  simp only [QuantumRuntime.run₂_pure, SubInstrument.branch_pure_self, LinearMap.id_comp,
    DSubInstrument.branch_frame_apply, LocalSig.Interp.instruments_apply]

theorem runsAs_isometryGate (f : A → B) (hf : Function.Injective f) :
    RunsAs R (isometryGate.{v} (spec := spec) f hf) (Prod.map f id) := by
  rw [RunsAs, isometryGate, branch_run₂_primBind_pure, SubInstrument.branch_ofMap,
    MatrixMap.amplify_conj, basisMatrix_kronecker_one]

/-- A program that runs as `Prod.map g id ∘ G`, followed by the contraction of `g`, runs as
`G`. -/
theorem RunsAs.bind_contractionGate {x : QuantumComp₂ LocalSig.instruments.{v} spec A C Unit}
    {F : A × R.D → C × R.D} (hx : RunsAs R x F) (g : B → C) (hg : Function.Injective g)
    (G : A × R.D → B × R.D) (hG : ∀ q, F q = Prod.map g id (G q)) :
    RunsAs R (x.bind fun _ ↦ contractionGate g hg) G := by
  rw [RunsAs, QuantumRuntime.run₂_bind, SubInstrument.bind, DSubInstrument.branch_bind_unit, hx,
    contractionGate, branch_run₂_primBind_pure, SubInstrument.branch_ofMap, MatrixMap.amplify_conj,
    ← MatrixMap.conj_mul, ← Matrix.conjTranspose_one, ← Matrix.conjTranspose_kronecker,
    basisMatrix_kronecker_one, show F = Prod.map g id ∘ G from funext hG,
    basisMatrix_comp, ← Matrix.mul_assoc,
    conjTranspose_basisMatrix_mul_self (hg.prodMap Function.injective_id), Matrix.one_mul]

end runsAs

/-! ## Calls of fixed oracles as basis maps -/

/-- The framed query of `H` is conjugation by the basis permutation of `H` beside the frame. -/
theorem branch_frame_oracleQuery {Query Response : Type*} [Fintype Query] [DecidableEq Query]
    [Fintype Response] [DecidableEq Response] [AddCommGroup Response] (H : Query → Response)
    (Spectator : Type*) [Fintype Spectator] [DecidableEq Spectator] :
    ((oracleQuery H).frame Spectator).branch () =
      MatrixMap.conj (basisMatrix (Prod.map (oracleEquiv H) (id : Spectator → Spectator))) := by
  rw [DSubInstrument.branch_frame_apply, branch_oracleQuery_apply, MatrixMap.amplify_conj,
    oracleUnitary, basisMatrix_kronecker_one]

/-- A call against a step that is a basis map is the regrouped basis map. -/
theorem branch_queryStep_of_basis {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec)
    {port : spec.Port} {r : spec.Result port} (g : spec.In port × R.D → spec.Out port × R.D)
    (hg : (R.step port).branch r = MatrixMap.conj (basisMatrix g)) (remainder : QReg) {A : QReg}
    (split : A ≃ spec.In port × remainder) :
    (R.queryStep port remainder split).branch r =
      MatrixMap.conj (basisMatrix (QuantumRuntime.queryEquivOut (spec.Out port) R.D remainder ∘
        Prod.map g id ∘ QuantumRuntime.queryEquivIn split R.D)) := by
  rw [QuantumRuntime.queryStep_branch_eq_conj R hg, basisMatrix_kronecker_one,
    ← basisMatrix_comp, ← basisMatrix_comp]
  rfl

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Capacity]

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
/-- A call of a key port runs as its regrouped basis map, when the port's step is one. -/
theorem runsAs_query (R : QuantumRuntime (spongeKeySpec Rate Capacity)) (port : SpongeKeyPort)
    (g : spongeKeyRegister Rate Capacity port × R.D → spongeKeyRegister Rate Capacity port × R.D)
    (hg : (R.step port).branch () = MatrixMap.conj (basisMatrix g)) (remainder : QReg) {A : QReg}
    (split : A ≃ spongeKeyRegister Rate Capacity port × remainder) :
    RunsAs R (QuantumComp₂.query (L := LocalSig.instruments.{v})
      (spec := spongeKeySpec Rate Capacity) port remainder split)
      (QuantumRuntime.queryEquivOut (spongeKeyRegister Rate Capacity port) R.D remainder ∘
        Prod.map g id ∘ QuantumRuntime.queryEquivIn split R.D) := by
  rw [RunsAs, QuantumRuntime.run₂_query, SubInstrument.bind, DSubInstrument.branch_bind_unit,
    SubInstrument.branch_pure_self, LinearMap.id_comp]
  exact branch_queryStep_of_basis R g hg remainder split

/-! ## The decomposed permutation and its inverse, in place -/

/-- The register of an in-place evaluation: the state `Rate × Capacity`, beside a spectator
register. -/
abbrev stateRegister (Rate Capacity : Type) [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
    [DecidableEq Capacity] (Spectator : QReg) : QReg :=
  QReg.of ((Rate × Capacity) × Spectator)

/-- The basis map that applies the permutation `e` to the state and leaves the rest. -/
def onState {Spectator D : Type*} (e : Equiv.Perm (Rate × Capacity)) :
    ((Rate × Capacity) × Spectator) × D → ((Rate × Capacity) × Spectator) × D :=
  fun q ↦ ((e q.1.1, q.1.2), q.2)

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem capacityRound_inv_apply (capacityKey : Rate → Capacity) (s : Rate × Capacity) :
    (capacityRound capacityKey)⁻¹ s = (s.1, s.2 - capacityKey s.1) :=
  capacityRound_symm_apply capacityKey s

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem rateRound_inv_apply (rateKey : Capacity → Rate) (s : Rate × Capacity) :
    (rateRound rateKey)⁻¹ s = (s.1 - rateKey s.2, s.2) :=
  rateRound_symm_apply rateKey s

/-- The negation `(x, z) ↦ (-x, z)` of the rate part. -/
def negateRate (Rate Capacity : Type) [AddCommGroup Rate] : Equiv.Perm (Rate × Capacity) :=
  (Equiv.neg Rate).prodCongr (Equiv.refl Capacity)

/-- The negation `(x, z) ↦ (x, -z)` of the capacity part. -/
def negateCapacity (Rate Capacity : Type) [AddCommGroup Capacity] :
    Equiv.Perm (Rate × Capacity) :=
  (Equiv.refl Rate).prodCongr (Equiv.neg Capacity)

variable (Spectator : QReg)

/-- The local gate of a permutation of the state. -/
noncomputable def stateGate (e : Equiv.Perm (Rate × Capacity)) :
    QuantumComp₂ LocalSig.instruments.{v} (spongeKeySpec Rate Capacity)
      (stateRegister Rate Capacity Spectator) (stateRegister Rate Capacity Spectator) Unit :=
  isometryGate (Prod.map e (id : Spectator → Spectator))
    (e.injective.prodMap Function.injective_id)

/-- The first capacity round, `σ_k` of the paper: one call of the port `capacityKeyIn` on the
state. -/
noncomputable def capacityKeyInCall :
    QuantumComp₂ LocalSig.instruments.{v} (spongeKeySpec Rate Capacity)
      (stateRegister Rate Capacity Spectator) (stateRegister Rate Capacity Spectator) Unit :=
  QuantumComp₂.query (L := LocalSig.instruments.{v}) (spec := spongeKeySpec Rate Capacity)
    .capacityKeyIn Spectator (Equiv.refl _)

/-- The second capacity round, `σ_k'` of the paper: one call of the port `capacityKeyOut` on the
state. -/
noncomputable def capacityKeyOutCall :
    QuantumComp₂ LocalSig.instruments.{v} (spongeKeySpec Rate Capacity)
      (stateRegister Rate Capacity Spectator) (stateRegister Rate Capacity Spectator) Unit :=
  QuantumComp₂.query (L := LocalSig.instruments.{v}) (spec := spongeKeySpec Rate Capacity)
    .capacityKeyOut Spectator (Equiv.refl _)

/-- The rate round, `ω_h` of the paper: one call of the port `rateKey` on the state, read as
`Capacity × Rate` through the swap. -/
noncomputable def rateKeyCall :
    QuantumComp₂ LocalSig.instruments.{v} (spongeKeySpec Rate Capacity)
      (stateRegister Rate Capacity Spectator) (stateRegister Rate Capacity Spectator) Unit :=
  (QuantumComp₂.query (L := LocalSig.instruments.{v}) (spec := spongeKeySpec Rate Capacity)
    .rateKey Spectator ((Equiv.prodComm Rate Capacity).prodCongr (Equiv.refl Spectator))).bind
    fun _ ↦ isometryGate (A := QReg.of ((spongeKeySpec Rate Capacity).Out .rateKey × Spectator))
      (B := stateRegister Rate Capacity Spectator)
      (Prod.map Prod.swap (id : Spectator → Spectator))
      (Prod.swap_injective.prodMap Function.injective_id)

/-- The inverse of the first capacity round: the call of `capacityKeyIn` conjugated by the
negation of the capacity part. -/
noncomputable def capacityKeyInInverseCall :
    QuantumComp₂ LocalSig.instruments.{v} (spongeKeySpec Rate Capacity)
      (stateRegister Rate Capacity Spectator) (stateRegister Rate Capacity Spectator) Unit :=
  (stateGate Spectator (negateCapacity Rate Capacity)).bind fun _ ↦
    (capacityKeyInCall Spectator).bind fun _ ↦ stateGate Spectator (negateCapacity Rate Capacity)

/-- The inverse of the second capacity round: the call of `capacityKeyOut` conjugated by the
negation of the capacity part. -/
noncomputable def capacityKeyOutInverseCall :
    QuantumComp₂ LocalSig.instruments.{v} (spongeKeySpec Rate Capacity)
      (stateRegister Rate Capacity Spectator) (stateRegister Rate Capacity Spectator) Unit :=
  (stateGate Spectator (negateCapacity Rate Capacity)).bind fun _ ↦
    (capacityKeyOutCall Spectator).bind fun _ ↦ stateGate Spectator (negateCapacity Rate Capacity)

/-- The inverse of the rate round: the call of `rateKey` conjugated by the negation of the rate
part. -/
noncomputable def rateKeyInverseCall :
    QuantumComp₂ LocalSig.instruments.{v} (spongeKeySpec Rate Capacity)
      (stateRegister Rate Capacity Spectator) (stateRegister Rate Capacity Spectator) Unit :=
  (stateGate Spectator (negateRate Rate Capacity)).bind fun _ ↦
    (rateKeyCall Spectator).bind fun _ ↦ stateGate Spectator (negateRate Rate Capacity)

/-- **The decomposed permutation in place**: the first capacity round, the gate of `π`, the second
capacity round, the rate round; one call of each key table. -/
noncomputable def evalSpongePerm (π : Equiv.Perm (Rate × Capacity)) :
    QuantumComp₂ LocalSig.instruments.{v} (spongeKeySpec Rate Capacity)
      (stateRegister Rate Capacity Spectator) (stateRegister Rate Capacity Spectator) Unit :=
  (capacityKeyInCall Spectator).bind fun _ ↦ (stateGate Spectator π).bind fun _ ↦
    (capacityKeyOutCall Spectator).bind fun _ ↦ rateKeyCall Spectator

/-- **Its inverse in place**: the inverse rate round, the inverse second capacity round, the gate
of `π⁻¹`, the inverse first capacity round; one call of each key table. -/
noncomputable def evalSpongePermInverse (π : Equiv.Perm (Rate × Capacity)) :
    QuantumComp₂ LocalSig.instruments.{v} (spongeKeySpec Rate Capacity)
      (stateRegister Rate Capacity Spectator) (stateRegister Rate Capacity Spectator) Unit :=
  (rateKeyInverseCall Spectator).bind fun _ ↦ (capacityKeyOutInverseCall Spectator).bind fun _ ↦
    (stateGate Spectator π⁻¹).bind fun _ ↦ capacityKeyInInverseCall Spectator

/-- The in-place evaluation of the permutation behind a port of the permutation oracle: the
decomposed permutation for the forward port, its inverse for the inverse port. -/
noncomputable def evalPortPermutation (π : Equiv.Perm (Rate × Capacity)) :
    PermutationPort → QuantumComp₂ LocalSig.instruments.{v} (spongeKeySpec Rate Capacity)
      (stateRegister Rate Capacity Spectator) (stateRegister Rate Capacity Spectator) Unit
  | .forward => evalSpongePerm Spectator π
  | .inverse => evalSpongePermInverse Spectator π

section semantics

variable (keys : SpongeKeys Rate Capacity)

theorem runsAs_stateGate (e : Equiv.Perm (Rate × Capacity)) :
    RunsAs (spongeKeysRuntime keys) (stateGate.{v} Spectator e) (onState e) :=
  (runsAs_isometryGate _ _).congr fun _ ↦ rfl

theorem runsAs_capacityKeyInCall :
    RunsAs (spongeKeysRuntime keys) (capacityKeyInCall.{v} Spectator)
      (onState (capacityRound keys.capacityKeyIn)) := by
  unfold capacityKeyInCall
  exact (runsAs_query (spongeKeysRuntime keys) .capacityKeyIn _
    (branch_frame_oracleQuery keys.capacityKeyIn Unit) Spectator _).congr fun _ ↦ rfl

theorem runsAs_capacityKeyOutCall :
    RunsAs (spongeKeysRuntime keys) (capacityKeyOutCall.{v} Spectator)
      (onState (capacityRound keys.capacityKeyOut)) := by
  unfold capacityKeyOutCall
  exact (runsAs_query (spongeKeysRuntime keys) .capacityKeyOut _
    (branch_frame_oracleQuery keys.capacityKeyOut Unit) Spectator _).congr fun _ ↦ rfl

theorem runsAs_rateKeyCall :
    RunsAs (spongeKeysRuntime keys) (rateKeyCall.{v} Spectator)
      (onState (rateRound keys.rateKey)) := by
  unfold rateKeyCall
  exact ((runsAs_query (spongeKeysRuntime keys) .rateKey _
    (branch_frame_oracleQuery keys.rateKey Unit) Spectator _).bind
    (runsAs_isometryGate _ _)).congr fun _ ↦ rfl

theorem runsAs_capacityKeyInInverseCall :
    RunsAs (spongeKeysRuntime keys) (capacityKeyInInverseCall.{v} Spectator)
      (onState (capacityRound keys.capacityKeyIn)⁻¹) := by
  unfold capacityKeyInInverseCall
  exact ((runsAs_stateGate Spectator keys _).bind ((runsAs_capacityKeyInCall Spectator keys).bind
    (runsAs_stateGate Spectator keys _))).congr fun q ↦ by
      simp [onState, negateCapacity, capacityRound_inv_apply, sub_eq_add_neg, add_comm]

theorem runsAs_capacityKeyOutInverseCall :
    RunsAs (spongeKeysRuntime keys) (capacityKeyOutInverseCall.{v} Spectator)
      (onState (capacityRound keys.capacityKeyOut)⁻¹) := by
  unfold capacityKeyOutInverseCall
  exact ((runsAs_stateGate Spectator keys _).bind ((runsAs_capacityKeyOutCall Spectator keys).bind
    (runsAs_stateGate Spectator keys _))).congr fun q ↦ by
      simp [onState, negateCapacity, capacityRound_inv_apply, sub_eq_add_neg, add_comm]

theorem runsAs_rateKeyInverseCall :
    RunsAs (spongeKeysRuntime keys) (rateKeyInverseCall.{v} Spectator)
      (onState (rateRound keys.rateKey)⁻¹) := by
  unfold rateKeyInverseCall
  exact ((runsAs_stateGate Spectator keys _).bind ((runsAs_rateKeyCall Spectator keys).bind
    (runsAs_stateGate Spectator keys _))).congr fun q ↦ by
      simp [onState, negateRate, rateRound_inv_apply, sub_eq_add_neg, add_comm]

theorem runsAs_evalSpongePerm (π : Equiv.Perm (Rate × Capacity)) :
    RunsAs (spongeKeysRuntime keys) (evalSpongePerm.{v} Spectator π)
      (onState (spongePerm keys π)) := by
  unfold evalSpongePerm
  exact ((runsAs_capacityKeyInCall Spectator keys).bind ((runsAs_stateGate Spectator keys π).bind
    ((runsAs_capacityKeyOutCall Spectator keys).bind
      (runsAs_rateKeyCall Spectator keys)))).congr fun _ ↦ rfl

theorem runsAs_evalSpongePermInverse (π : Equiv.Perm (Rate × Capacity)) :
    RunsAs (spongeKeysRuntime keys) (evalSpongePermInverse.{v} Spectator π)
      (onState (spongePerm keys π)⁻¹) := by
  have hinv : (spongePerm keys π)⁻¹ =
      (capacityRound keys.capacityKeyIn)⁻¹ * π⁻¹ * (capacityRound keys.capacityKeyOut)⁻¹ *
        (rateRound keys.rateKey)⁻¹ := by
    simp only [spongePerm, mul_inv_rev, mul_assoc]
  unfold evalSpongePermInverse
  rw [hinv]
  exact ((runsAs_rateKeyInverseCall Spectator keys).bind
    ((runsAs_capacityKeyOutInverseCall Spectator keys).bind
      ((runsAs_stateGate Spectator keys π⁻¹).bind
        (runsAs_capacityKeyInInverseCall Spectator keys)))).congr fun _ ↦ rfl

end semantics

/-! ## One call of the permutation oracle -/

/-- The other port of the permutation oracle. -/
def oppositePort : PermutationPort → PermutationPort
  | .forward => .inverse
  | .inverse => .forward

omit [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Capacity] in
theorem portPermutation_oppositePort_apply (φ : Equiv.Perm (Rate × Capacity))
    (port : PermutationPort) (s : Rate × Capacity) :
    portPermutation φ (oppositePort port) (portPermutation φ port s) = s := by
  cases port <;> simp [portPermutation, oppositePort]

variable {remainder : QReg}

/-- The register of the response of a call of the permutation oracle beside its remainder. -/
abbrev callRegister (Rate Capacity : Type) [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
    [DecidableEq Capacity] (port : PermutationPort) (remainder : QReg) : QReg :=
  QReg.of ((qrpmSpec (Rate × Capacity)).Out port × remainder)

/-- Copy the query input `s` of a call into a fresh state register:
`|s, y, e⟩ ↦ |s⟩|s, y, e⟩`. -/
def copyQueryIn {port : PermutationPort} {A : QReg}
    (split : A ≃ (qrpmSpec (Rate × Capacity)).In port × remainder) :
    A → stateRegister Rate Capacity (callRegister Rate Capacity port remainder) :=
  fun a ↦ (((split a).1 : (Rate × Capacity) × (Rate × Capacity)).1, split a)

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
theorem copyQueryIn_injective {port : PermutationPort} {A : QReg}
    (split : A ≃ (qrpmSpec (Rate × Capacity)).In port × remainder) :
    Function.Injective (copyQueryIn split) :=
  fun _ _ hab ↦ split.injective (congrArg Prod.snd hab)

/-- The basis map `|a⟩|s, y, e⟩ ↦ |a⟩|s, y + a, e⟩` that adds the state register into the
response. -/
def addStateInto (port : PermutationPort) (remainder : QReg) :
    stateRegister Rate Capacity (callRegister Rate Capacity port remainder) ≃
      stateRegister Rate Capacity (callRegister Rate Capacity port remainder) where
  toFun q := (q.1, ((q.2.1.1, q.2.1.2 + q.1), q.2.2))
  invFun q := (q.1, ((q.2.1.1, q.2.1.2 - q.1), q.2.2))
  left_inv q := by simp
  right_inv q := by simp

/-- The copy of the query input, which the contraction `contractionGate` removes. -/
def copyQueryOut (port : PermutationPort) (remainder : QReg) :
    callRegister Rate Capacity port remainder →
      stateRegister Rate Capacity (callRegister Rate Capacity port remainder) :=
  fun r ↦ ((r.1 : (Rate × Capacity) × (Rate × Capacity)).1, r)

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
theorem copyQueryOut_injective (port : PermutationPort) (remainder : QReg) :
    Function.Injective (copyQueryOut (Rate := Rate) (Capacity := Capacity) port remainder) :=
  fun _ _ hab ↦ congrArg Prod.snd hab

/-- **One call of the permutation oracle**, by the three key tables: copy the query input `s`
into a fresh state register, evaluate the port's permutation on it in place, add it into the
response, evaluate the inverse permutation in place, which returns the copy to `s`, and remove the
copy. Six calls: two of each key table. -/
noncomputable def simulatedCall (π : Equiv.Perm (Rate × Capacity)) (port : PermutationPort)
    (remainder : QReg) {A : QReg}
    (split : A ≃ (qrpmSpec (Rate × Capacity)).In port × remainder) :
    QuantumComp₂ LocalSig.instruments.{v} (spongeKeySpec Rate Capacity) A
      (callRegister Rate Capacity port remainder) Unit :=
  ((isometryGate (copyQueryIn split) (copyQueryIn_injective split)).bind fun _ ↦
    (evalPortPermutation (callRegister Rate Capacity port remainder) π port).bind fun _ ↦
      (isometryGate (addStateInto port remainder) (addStateInto port remainder).injective).bind
        fun _ ↦ evalPortPermutation (callRegister Rate Capacity port remainder) π
          (oppositePort port)).bind fun _ ↦
    contractionGate (copyQueryOut port remainder) (copyQueryOut_injective port remainder)

/-- The basis map of a call of `port` of the oracle of `φ`: `|s, y, e⟩ ↦ |s, y + φ s, e⟩`, with
`φ⁻¹` for the inverse port. -/
def permutationCallMap (φ : Equiv.Perm (Rate × Capacity)) (port : PermutationPort) {A D : QReg}
    (split : A ≃ (qrpmSpec (Rate × Capacity)).In port × remainder) :
    A × D → callRegister Rate Capacity port remainder × D :=
  fun q ↦ ((((split q.1).1.1, (split q.1).1.2 + portPermutation φ port (split q.1).1.1),
    (split q.1).2), q.2)

theorem runsAs_evalPortPermutation (keys : SpongeKeys Rate Capacity)
    (π : Equiv.Perm (Rate × Capacity)) (port : PermutationPort) :
    RunsAs (spongeKeysRuntime keys) (evalPortPermutation.{v} Spectator π port)
      (onState (portPermutation (spongePerm keys π) port)) := by
  cases port
  exacts [runsAs_evalSpongePerm Spectator keys π, runsAs_evalSpongePermInverse Spectator keys π]

/-- **The simulated call runs as the call of the decomposed permutation.** -/
theorem runsAs_simulatedCall (keys : SpongeKeys Rate Capacity) (π : Equiv.Perm (Rate × Capacity))
    (port : PermutationPort) {A : QReg}
    (split : A ≃ (qrpmSpec (Rate × Capacity)).In port × remainder) :
    RunsAs (spongeKeysRuntime keys) (simulatedCall.{v} π port remainder split)
      (permutationCallMap (spongePerm keys π) port split) := by
  unfold simulatedCall
  refine ((runsAs_isometryGate _ _).bind ((runsAs_evalPortPermutation _ keys π port).bind
    ((runsAs_isometryGate _ _).bind
      (runsAs_evalPortPermutation _ keys π (oppositePort port))))).bind_contractionGate _ _ _
    fun q ↦ ?_
  simp [onState, copyQueryIn, addStateInto, copyQueryOut, permutationCallMap,
    portPermutation_oppositePort_apply]

/-- The permutation oracle's call of `port` is the basis map `permutationCallMap`. -/
theorem branch_queryStep_permutationRuntime (φ : Equiv.Perm (Rate × Capacity))
    (port : PermutationPort) {A : QReg}
    (split : A ≃ (qrpmSpec (Rate × Capacity)).In port × remainder) :
    ((permutationRuntime φ).queryStep port remainder split).branch () =
      MatrixMap.conj (basisMatrix (permutationCallMap φ port split)) := by
  have hstep : ((permutationRuntime φ).step port).branch () =
      MatrixMap.conj (basisMatrix (Prod.map (oracleEquiv (portPermutation φ port))
        (id : Unit → Unit))) := by
    cases port
    exacts [branch_frame_oracleQuery φ Unit, branch_frame_oracleQuery φ.symm Unit]
  rw [branch_queryStep_of_basis _ _ hstep]
  rfl

/-! ## The substitution -/

variable {L : LocalSig.{u, v}} {W : QReg → Type w}

/-- The tree that replaces a call of `port` through `split`: `simulatedCall`, ending at the
call's response. -/
noncomputable def simulatedCallTree (π : Equiv.Perm (Rate × Capacity)) (port : PermutationPort)
    (remainder : QReg) {A : QReg}
    (split : A ≃ (qrpmSpec (Rate × Capacity)).In port × remainder) :
    QuantumComp LocalSig.instruments.{v} (spongeKeySpec Rate Capacity)
      (fun t ↦ Subtype fun _ : ULift.{v} Unit ↦ callRegister Rate Capacity port remainder = t)
      A :=
  QuantumComp.bind (simulatedCall π port remainder split) fun _ leaf ↦
    QuantumComp.pure ⟨ULift.up (), leaf.1.symm⟩

/-- The substitution: a local operation becomes the instrument that `I` gives it, and a call
becomes `simulatedCallTree`. -/
noncomputable def simulationSubstitution (I : L.Interp) (π : Equiv.Perm (Rate × Capacity)) :
    CommandSubstitution (QuantumComp.toIPFunctor L (qrpmSpec (Rate × Capacity)))
      (QuantumComp.toIPFunctor LocalSig.instruments.{v} (spongeKeySpec Rate Capacity))
  | _, .prim o => QuantumComp.primBind (L := LocalSig.instruments.{v})
      ⟨L.Outcome o, fun b ↦ L.next o b, I o⟩ fun b ↦ QuantumComp.pure ⟨ULift.up b, rfl⟩
  | _, .query port remainder split => simulatedCallTree π port remainder split

/-- **The simulation of a permutation-oracle program** by the three key tables, given `π`: every
local operation becomes the instrument that `I` gives it, and every call of the permutation or
its inverse becomes `simulatedCall`. -/
noncomputable def simulate (I : L.Interp) (π : Equiv.Perm (Rate × Capacity)) {A : QReg}
    (x : QuantumComp L (qrpmSpec (Rate × Capacity)) W A) :
    QuantumComp LocalSig.instruments.{v} (spongeKeySpec Rate Capacity) W A :=
  IFreeM.substitute (simulationSubstitution I π) x

/-! ## Query budget -/

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
theorem isQueryBound_isometryGate {A B : QReg} (f : A → B) (hf : Function.Injective f)
    (budget : SpongeKeyPort → ℕ) :
    (isometryGate.{v} (spec := spongeKeySpec Rate Capacity) f hf).IsQueryBound budget :=
  fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ trivial⟩

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
theorem isQueryBound_contractionGate {A B : QReg} (f : B → A) (hf : Function.Injective f)
    (budget : SpongeKeyPort → ℕ) :
    (contractionGate.{v} (spec := spongeKeySpec Rate Capacity) f hf).IsQueryBound budget :=
  fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ trivial⟩

/-- The budget of one call of the port `port`. -/
def singlePortBudget (port : SpongeKeyPort) : SpongeKeyPort → ℕ :=
  fun port' ↦ if port' = port then 1 else 0

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
theorem isQueryBound_rateKeyCall :
    (rateKeyCall.{v} (Rate := Rate) (Capacity := Capacity) Spectator).IsQueryBound
      (singlePortBudget .rateKey + 0) :=
  QuantumComp₂.isQueryBound_bind
    ((QuantumComp₂.isQueryBound_query_iff _ _ _ _).mpr (by simp [singlePortBudget]))
    fun _ ↦ isQueryBound_isometryGate _ _ _

theorem isQueryBound_evalPortPermutation (π : Equiv.Perm (Rate × Capacity))
    (port : PermutationPort) :
    (evalPortPermutation.{v} Spectator π port).IsQueryBound fun _ ↦ 1 := by
  have hin := (QuantumComp₂.isQueryBound_query_iff (L := LocalSig.instruments.{v})
    (spec := spongeKeySpec Rate Capacity) (A := stateRegister Rate Capacity Spectator)
    .capacityKeyIn Spectator (Equiv.refl _) (singlePortBudget .capacityKeyIn)).mpr
    (by simp [singlePortBudget])
  have hout := (QuantumComp₂.isQueryBound_query_iff (L := LocalSig.instruments.{v})
    (spec := spongeKeySpec Rate Capacity) (A := stateRegister Rate Capacity Spectator)
    .capacityKeyOut Spectator (Equiv.refl _) (singlePortBudget .capacityKeyOut)).mpr
    (by simp [singlePortBudget])
  have hgate := fun e : Equiv.Perm (Rate × Capacity) ↦ isQueryBound_isometryGate (Rate := Rate)
    (Capacity := Capacity) (A := stateRegister Rate Capacity Spectator)
    (B := stateRegister Rate Capacity Spectator)
    (Prod.map e (id : Spectator → Spectator)) ((Equiv.injective e).prodMap Function.injective_id) 0
  cases port
  · refine (QuantumComp₂.isQueryBound_bind hin fun _ ↦ QuantumComp₂.isQueryBound_bind (hgate π)
      fun _ ↦ QuantumComp₂.isQueryBound_bind hout fun _ ↦
        isQueryBound_rateKeyCall Spectator).mono ?_
    intro port
    cases port <;> simp [singlePortBudget]
  · refine (QuantumComp₂.isQueryBound_bind (QuantumComp₂.isQueryBound_bind (hgate _) fun _ ↦
      QuantumComp₂.isQueryBound_bind (isQueryBound_rateKeyCall Spectator) fun _ ↦ hgate _) fun _ ↦
      QuantumComp₂.isQueryBound_bind (QuantumComp₂.isQueryBound_bind (hgate _) fun _ ↦
        QuantumComp₂.isQueryBound_bind hout fun _ ↦ hgate _) fun _ ↦
      QuantumComp₂.isQueryBound_bind (hgate π⁻¹) fun _ ↦
        QuantumComp₂.isQueryBound_bind (hgate _) fun _ ↦
          QuantumComp₂.isQueryBound_bind hin fun _ ↦ hgate _).mono ?_
    intro port
    cases port <;> simp [singlePortBudget]

/-- A simulated call makes two calls of each key table. -/
theorem isQueryBound_simulatedCall (π : Equiv.Perm (Rate × Capacity)) (port : PermutationPort)
    {A : QReg} (split : A ≃ (qrpmSpec (Rate × Capacity)).In port × remainder) :
    (simulatedCall.{v} π port remainder split).IsQueryBound fun _ ↦ 2 := by
  refine (QuantumComp₂.isQueryBound_bind (QuantumComp₂.isQueryBound_bind
    (isQueryBound_isometryGate _ _ 0) fun _ ↦ QuantumComp₂.isQueryBound_bind
      (isQueryBound_evalPortPermutation _ π port) fun _ ↦ QuantumComp₂.isQueryBound_bind
        (isQueryBound_isometryGate _ _ 0) fun _ ↦
          isQueryBound_evalPortPermutation _ π (oppositePort port))
    fun _ ↦ isQueryBound_contractionGate _ _ 0).mono ?_
  intro port
  simp

/-- **Query budget.** If every path of `x` makes at most `queries` calls of the permutation and
its inverse together, every path of the simulation calls each key table at most `2 * queries`
times. -/
theorem isQueryBound_simulate (I : L.Interp) (π : Equiv.Perm (Rate × Capacity)) {A : QReg}
    {x : QuantumComp L (qrpmSpec (Rate × Capacity)) W A} {queries : ℕ}
    (hx : x.IsTotalQueryBound queries) :
    (simulate I π x).IsQueryBound fun _ ↦ 2 * queries := by
  intro port
  refine IFreeM.IsChargeBound.substitute_mul (simulationSubstitution I π) 2 (fun B c ↦ ?_) hx
  cases c with
  | prim o =>
    exact (QuantumComp.isQueryBoundAt_primBind_iff (L := LocalSig.instruments.{v}) _ _ port
      _).mpr fun _ ↦ trivial
  | query p remainder split =>
    show (simulatedCallTree π p remainder split).IsQueryBoundAt port (2 + 0)
    exact QuantumComp.IsQueryBoundAt.bind (isQueryBound_simulatedCall π p split port)
      fun _ _ ↦ trivial

/-! ## Semantics -/

/-- Running a fixed-register program with unit value followed by a continuation runs the program,
then the continuation at its unique leaf. -/
theorem branch_run_bind_unit {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec)
    {L' : LocalSig.{u, v}} (I : L'.Interp) {Y : QReg → Type w} {A B : QReg}
    (x : QuantumComp L' spec (QuantumComp₂.Leaf B Unit) A)
    (g : ∀ u, QuantumComp₂.Leaf B Unit u → QuantumComp L' spec Y u) (q : Σ u, Y u) :
    (R.run I (x.bind g)).branch q =
      (R.run I (g B ⟨rfl, ()⟩)).branch q ∘ₗ (R.run₂ I x).branch () := by
  refine LinearMap.ext fun ρ ↦ ?_
  rw [QuantumRuntime.run_bind, DSubInstrument.branch_bind_apply,
    ← (QuantumComp₂.leafEquiv B Unit).tsum_eq, tsum_fintype, Fintype.sum_unique]
  rfl

theorem branch_run_simulatedCallTree_bind (R : QuantumRuntime (spongeKeySpec Rate Capacity))
    (π : Equiv.Perm (Rate × Capacity)) (port : PermutationPort) {A : QReg}
    (split : A ≃ (qrpmSpec (Rate × Capacity)).In port × remainder)
    (g : ∀ t, (Subtype fun _ : ULift.{v} Unit ↦ callRegister Rate Capacity port remainder = t) →
      QuantumComp LocalSig.instruments.{v} (spongeKeySpec Rate Capacity) W t) (q : Σ u, W u) :
    (R.run .instruments ((simulatedCallTree π port remainder split).bind g)).branch q =
      (R.run .instruments (g _ ⟨ULift.up (), rfl⟩)).branch q ∘ₗ
        (R.run₂ .instruments (simulatedCall.{v} π port remainder split)).branch () :=
  (congrArg (fun y ↦ (R.run .instruments y).branch q)
    (QuantumComp.bind_assoc (simulatedCall π port remainder split) _ g)).trans
    (branch_run_bind_unit R .instruments _ _ q)

/-- **The simulation runs as the permutation oracle.** Against the key oracle of `keys`, the
simulation of `x` given `π` runs to the same dependent subinstrument as `x` against
`spongePerm keys π`. -/
theorem run_simulate (I : L.Interp) (π : Equiv.Perm (Rate × Capacity))
    (keys : SpongeKeys Rate Capacity) {A : QReg}
    (x : QuantumComp L (qrpmSpec (Rate × Capacity)) W A) :
    (spongeKeysRuntime keys).run .instruments (simulate I π x) =
      (permutationRuntime (spongePerm keys π)).run I x := by
  induction x using QuantumComp.inductionOn with
  | pure _ _ => rfl
  | primBind _ o k ih =>
    rw [QuantumRuntime.run_primBind]
    exact congrArg (((I o).frame _).bind) (funext ih)
  | queryBind _ port remainder split k ih =>
    refine DSubInstrument.ext (funext fun q ↦ ?_)
    refine (branch_run_simulatedCallTree_bind _ π port split _ q).trans ?_
    have hs := runsAs_simulatedCall.{v} keys π port split
    rw [RunsAs] at hs
    rw [hs, QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_unit,
      branch_queryStep_permutationRuntime, ← ih ()]
    rfl

/-- The simulation is observed as the original program against the decomposed permutation. -/
theorem evalDistMap_simulate {β : Type*} [MeasurableSpace β] (I : L.Interp)
    (π : Equiv.Perm (Rate × Capacity)) (keys : SpongeKeys Rate Capacity) {A : QReg}
    (x : QuantumComp L (qrpmSpec (Rate × Capacity)) W A) (ρ : SubState A)
    (f : (Σ u, W u) → β) :
    (spongeKeysRuntime keys).evalDistMap .instruments (simulate I π x) ρ f =
      (permutationRuntime (spongePerm keys π)).evalDistMap I x ρ f := by
  simp only [QuantumRuntime.evalDistMap, QuantumRuntime.jointPost, run_simulate]
  rfl

/-- The simulation of a lossless program runs losslessly. -/
theorem lossless_run_simulate (I : L.Interp) (π : Equiv.Perm (Rate × Capacity))
    (keys : SpongeKeys Rate Capacity) {A : QReg}
    {x : QuantumComp L (qrpmSpec (Rate × Capacity)) W A} (hx : x.Lossless I) :
    ((spongeKeysRuntime keys).run .instruments (simulate I π x)).Lossless := by
  rw [run_simulate]
  exact (permutationRuntime _).lossless_run I hx (lossless_permutationRuntime_step _)

/-- **The reduction.** The QRPM is the average over `π` of the experiment against uniform keys of
the simulation, observed through `spongePerm keys π` and the leaf. -/
theorem qrpmEvalDistMap_eq_simulate {β : Type*} [MeasurableSpace β] (I : L.Interp) {A : QReg}
    (x : QuantumComp L (qrpmSpec (Rate × Capacity)) W A) (ρ : SubState A)
    (f : Equiv.Perm (Rate × Capacity) → (Σ u, W u) → β) :
    qrpmEvalDistMap I x ρ f =
      (Fintype.card (Equiv.Perm (Rate × Capacity)) : ℝ≥0∞)⁻¹ •
        ∑ π, spongeKeysEvalDistMap .instruments (simulate I π x) ρ
          fun keys ↦ f (spongePerm keys π) := by
  rw [← qrpmEvalDistMap_eq_spongePerm, sampledEvalDistMap_eq_sum, Fintype.sum_prod_type,
    Finset.sum_comm, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm, ← smul_smul, Finset.smul_sum]
  simp only [spongeKeysEvalDistMap_eq_sum, evalDistMap_simulate]

/-- The reduction for observations of the leaf alone. -/
theorem qrpmEvalDistMap_eq_simulate_leaf {β : Type*} [MeasurableSpace β] (I : L.Interp)
    {A : QReg} (x : QuantumComp L (qrpmSpec (Rate × Capacity)) W A) (ρ : SubState A)
    (f : (Σ u, W u) → β) :
    qrpmEvalDistMap I x ρ (fun _ ↦ f) =
      (Fintype.card (Equiv.Perm (Rate × Capacity)) : ℝ≥0∞)⁻¹ •
        ∑ π, spongeKeysEvalDistMap .instruments (simulate I π x) ρ fun _ ↦ f :=
  qrpmEvalDistMap_eq_simulate I x ρ fun _ ↦ f

end leanSphincs.Quantum

end
