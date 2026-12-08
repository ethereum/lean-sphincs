module

public import leanSphincs.Quantum.ParallelSpec
public import leanSphincs.Quantum.SpongeSimulation

@[expose] public section

/-!
# The lockstep simulation of a round of permutation calls

Slice T4 of `quantum-security/qrpm-design.md`, §3.7. A round of `width` calls of the permutation
oracle, simulated slot by slot (`simulate` of `seqCalls`), makes `6 · width` sequential calls of
the key tables. In both directions the calls of a slot are separated only by local gates, so the
`width` slots can be run in lockstep (`lockstepRound`): a round of `width` permutation calls
becomes two rounds of `rateKey` on all slots and eight rounds of `capacityKeyIn` or
`capacityKeyOut`, each on the slots of one direction, with local gates in between. Every call of
the key tables is then a call of a round, so the parallel transition lemma charges every call
through its round. The two programs have the same run against every runtime whose key ports, in
a basis given by a unitary `U` of its register, add tables read off the basis state
(`IsReadRuntime`): the compressed and the hardwired runtimes, and the oracles of fixed keys.

* **Read runtimes** (`readRuntime`): the ports add the tables `readKeys s` of the basis state
  `s` and keep `s`. The building blocks of `simulatedCall` run as basis maps against them (as in
  `Quantum/SpongeSimulation.lean` for fixed keys), so `simulate` runs as the permutation oracle
  that reads `spongePerm (readKeys s) π` (`run_simulate_read`).
* **Rounds of basis steps** (`roundKraus_basis`, `branch_run₂_seqCalls_basis`): a round of steps
  that are basis maps keeping the runtime register is the basis map of all calls at once.
* **The lockstep round** (`lockstepRound`) runs as the same basis map (`runsAs_lockstepRound`),
  hence `branch_run₂_simulate_seqCalls_eq_lockstepRound` for every read runtime, by the
  simulation through `U`.

Only the version with rounds of every key port is written: the parallel event bound of
`Quantum/ParallelEventBound.lean` and its port split count every key call as a call of a round.
-/

open IPFunctor Matrix
open scoped ENNReal Kronecker

universe u

namespace leanSphincs.Quantum.Parallel

open _root_.Quantum QuantumRuntime SubInstrument leanSphincs.Quantum leanSphincs.Quantum.Rounds

/-! ## Rounds of basis steps -/

section basis

variable {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec)
  (basisStep : ∀ port, R.D → spec.In port → spec.Out port)

/-- The basis map of a step that maps the input by `basisStep port s` at the runtime state `s`. -/
def stepMap (port : spec.Port) : spec.In port × R.D → spec.Out port × R.D :=
  fun q ↦ (basisStep port q.2 q.1, q.2)

/-- **A round of basis steps** is the basis map of all its calls at once. -/
theorem roundKraus_basis :
    ∀ {width : ℕ} (calls : Fin width → spec.Port) (results : RoundResult spec calls),
      R.roundKraus (fun port _ ↦ basisMatrix (stepMap R basisStep port)) calls results =
        basisMatrix (fun q : roundIn spec calls × R.D ↦
          ((fun i ↦ basisStep (calls i) q.2 (q.1 i) : ∀ i, spec.Out (calls i)), q.2))
  | 0, calls, results => by
    simp only [QuantumRuntime.roundKraus]
    congr 1
    funext q
    exact Prod.ext (funext fun i ↦ i.elim0) rfl
  | width + 1, calls, results => by
    simp only [QuantumRuntime.roundKraus]
    rw [roundKraus_basis (fun i ↦ calls i.succ) (Fin.tail results), basisMatrix_kronecker_one,
      basisMatrix_kronecker_one, ← basisMatrix_comp, ← basisMatrix_comp, ← basisMatrix_comp,
      ← basisMatrix_comp]
    congr 1
    funext q
    refine Prod.ext (funext fun i ↦ ?_) rfl
    cases i using Fin.cases <;> rfl

variable {R basisStep}

/-- **The step of a round of basis steps.** -/
theorem branch_roundStep_basis
    (hstep : ∀ port r, (R.step port).branch r =
      MatrixMap.conj (basisMatrix (stepMap R basisStep port)))
    {width : ℕ} (calls : Fin width → spec.Port) (results : RoundResult spec calls) :
    (R.roundStep calls).branch results =
      MatrixMap.conj (basisMatrix (fun q : roundIn spec calls × R.D ↦
        ((fun i ↦ basisStep (calls i) q.2 (q.1 i) : ∀ i, spec.Out (calls i)), q.2))) := by
  rw [R.branch_roundStep_of_conj (fun port _ ↦ basisMatrix (stepMap R basisStep port)) hstep
    calls results, roundKraus_basis]

/-- Three basis maps in a row. -/
theorem conj_basisMatrix_comp₃ {A B C D' : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D'] [DecidableEq B] [DecidableEq C] [DecidableEq D'] (h : C → D') (g : B → C)
    (f : A → B) (ρ : Matrix A A ℂ) :
    MatrixMap.conj (basisMatrix h) (MatrixMap.conj (basisMatrix g) (MatrixMap.conj
      (basisMatrix f) ρ)) = MatrixMap.conj (basisMatrix (h ∘ g ∘ f)) ρ := by
  rw [basisMatrix_comp, basisMatrix_comp, MatrixMap.conj_mul, MatrixMap.conj_mul]
  rfl

/-- **The calls of a round, against basis steps**: the basis map of all calls at once. -/
theorem branch_run₂_seqCalls_basis
    (hstep : ∀ port r, (R.step port).branch r =
      MatrixMap.conj (basisMatrix (stepMap R basisStep port)))
    {width : ℕ} (calls : Fin width → spec.Port) (remainder : QReg) {A B : QReg}
    (split : A ≃ roundIn spec calls × remainder) (post : roundOut spec calls × remainder ≃ B)
    (results : RoundResult spec calls) :
    (R.run₂ .instruments (seqCalls calls remainder split post)).branch results =
      MatrixMap.conj (basisMatrix (fun q : A × R.D ↦
        (post ((fun i ↦ basisStep (calls i) q.2 ((split q.1).1 i) : ∀ i, spec.Out (calls i)),
          (split q.1).2), q.2))) := by
  refine LinearMap.ext fun ρ ↦ ?_
  rw [R.run₂_seqCalls, DSubInstrument.branch_bind_unit, LinearMap.comp_apply,
    DSubInstrument.branch_bind_apply, tsum_eq_single results fun results' h ↦ ?_]
  · rw [DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self, LinearMap.id_comp,
      DSubInstrument.branch_frame_apply, branch_roundStep_basis hstep, MatrixMap.amplify_conj,
      basisMatrix_kronecker_one, branch_relabel, branch_relabel, conj_basisMatrix_comp₃]
    rfl
  · rw [DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_of_ne (Ne.symm h),
      LinearMap.zero_comp, LinearMap.zero_apply]

end basis

/-! ## Programs that run as basis maps, over any signature -/

section runsAs

variable {spec : QuantumOracleSpec.{0, 0}} {R : QuantumRuntime spec}

/-- A call with a single result, then a continuation, runs as the call's basis map, then the
continuation's. -/
theorem RunsAs.queryBind {port : spec.Port} [Unique (spec.Result port)]
    (g : spec.In port × R.D → spec.Out port × R.D)
    (hg : ∀ r, (R.step port).branch r = MatrixMap.conj (basisMatrix g)) (remainder : QReg)
    {A C : QReg} (split : A ≃ spec.In port × remainder)
    {y : spec.Result port → QuantumComp₂ LocalSig.instruments.{0} spec
      (QReg.of (spec.Out port × remainder)) C Unit}
    {F : (spec.Out port × remainder) × R.D → C × R.D} (hy : ∀ r, RunsAs R (y r) F) :
    RunsAs R (QuantumComp₂.queryBind port remainder split y)
      (F ∘ QuantumRuntime.queryEquivOut (spec.Out port) R.D remainder ∘ Prod.map g id ∘
        QuantumRuntime.queryEquivIn split R.D) := by
  unfold RunsAs
  refine LinearMap.ext fun ρ ↦ ?_
  have hy' := hy default
  unfold RunsAs at hy'
  rw [QuantumRuntime.run₂_queryBind, DSubInstrument.branch_bind_apply, tsum_fintype,
    Fintype.sum_unique, hy', branch_queryStep_of_basis R g (hg default) remainder split,
    ← LinearMap.comp_apply, ← MatrixMap.conj_mul, ← basisMatrix_comp]

/-- `pure ()` runs as the identity. -/
theorem runsAs_pure {A : QReg} :
    RunsAs R (QuantumComp₂.pure () : QuantumComp₂ LocalSig.instruments.{0} spec A A Unit) id := by
  rw [RunsAs, QuantumRuntime.run₂_pure, SubInstrument.branch_pure_self, basisMatrix_id,
    MatrixMap.conj_one]

end runsAs

/-! ## Read runtimes -/

section read

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Capacity]

/-- The oracle bijection of the port `port` of the key tables `keys` on its register. -/
def spongeKeyEquiv (keys : SpongeKeys Rate Capacity) :
    (port : SpongeKeyPort) →
      (spongeKeyRegister Rate Capacity port ≃ spongeKeyRegister Rate Capacity port)
  | .capacityKeyIn => oracleEquiv keys.capacityKeyIn
  | .capacityKeyOut => oracleEquiv keys.capacityKeyOut
  | .rateKey => oracleEquiv keys.rateKey

variable {D : QReg}

/-- A port that adds the tables read off the basis state of the register. -/
def readEquiv (readKeys : D → SpongeKeys Rate Capacity) (port : SpongeKeyPort) :
    spongeKeyRegister Rate Capacity port × D ≃ spongeKeyRegister Rate Capacity port × D where
  toFun q := (spongeKeyEquiv (readKeys q.2) port q.1, q.2)
  invFun q := ((spongeKeyEquiv (readKeys q.2) port).symm q.1, q.2)
  left_inv q := by simp
  right_inv q := by simp

variable (D) in
/-- **A read runtime**: each port adds the tables `readKeys s` read off the basis state `s` of
the register, which it keeps. -/
noncomputable def readRuntime (σ₀ : SubState D) (readKeys : D → SpongeKeys Rate Capacity) :
    QuantumRuntime (spongeKeySpec Rate Capacity) where
  D := D
  init := σ₀
  step port := relabel (readEquiv readKeys port)

variable {σ₀ : SubState D} {readKeys : D → SpongeKeys Rate Capacity}

theorem readRuntime_branch (port : SpongeKeyPort) (r : Unit) :
    ((readRuntime D σ₀ readKeys).step port).branch r = MatrixMap.conj (basisMatrix
      (stepMap (readRuntime D σ₀ readKeys) (fun port s ↦ spongeKeyEquiv (readKeys s) port)
        port)) :=
  branch_relabel _ r

/-- **A runtime that reads its tables off its register**, in the basis given by the unitary `U`:
every port is `(1 ⊗ Uᴴ) T (1 ⊗ U)` with `T` the port of the read runtime. -/
def IsReadRuntime (R : QuantumRuntime (spongeKeySpec Rate Capacity)) (U : Matrix R.D R.D ℂ)
    (readKeys : R.D → SpongeKeys Rate Capacity) : Prop :=
  ∀ port, (R.step port).branch () = MatrixMap.conj
    (((1 : Matrix (spongeKeyRegister Rate Capacity port)
        (spongeKeyRegister Rate Capacity port) ℂ) ⊗ₖ Uᴴ) *
      basisMatrix (readEquiv readKeys port) *
      ((1 : Matrix (spongeKeyRegister Rate Capacity port)
        (spongeKeyRegister Rate Capacity port) ℂ) ⊗ₖ U))

/-- The state register of an in-place evaluation, with the permutation `e s` at the runtime
state `s`. -/
def onStateRead {Spectator : Type*} (e : D → Equiv.Perm (Rate × Capacity)) :
    ((Rate × Capacity) × Spectator) × D → ((Rate × Capacity) × Spectator) × D :=
  fun q ↦ ((e q.2 q.1.1, q.1.2), q.2)

variable (Spectator : QReg) (σ₀ readKeys)

theorem runsAs_stateGate_read (e : Equiv.Perm (Rate × Capacity)) :
    RunsAs (readRuntime D σ₀ readKeys) (stateGate.{0} Spectator e) (onStateRead fun _ ↦ e) :=
  (runsAs_isometryGate _ _).congr fun _ ↦ rfl

theorem runsAs_capacityKeyInCall_read :
    RunsAs (readRuntime D σ₀ readKeys) (capacityKeyInCall.{0} Spectator)
      (onStateRead fun s ↦ capacityRound (readKeys s).capacityKeyIn) := by
  unfold capacityKeyInCall
  exact (runsAs_query _ .capacityKeyIn _ (readRuntime_branch .capacityKeyIn ()) Spectator
    _).congr fun _ ↦ rfl

theorem runsAs_capacityKeyOutCall_read :
    RunsAs (readRuntime D σ₀ readKeys) (capacityKeyOutCall.{0} Spectator)
      (onStateRead fun s ↦ capacityRound (readKeys s).capacityKeyOut) := by
  unfold capacityKeyOutCall
  exact (runsAs_query _ .capacityKeyOut _ (readRuntime_branch .capacityKeyOut ()) Spectator
    _).congr fun _ ↦ rfl

theorem runsAs_rateKeyCall_read :
    RunsAs (readRuntime D σ₀ readKeys) (rateKeyCall.{0} Spectator)
      (onStateRead fun s ↦ rateRound (readKeys s).rateKey) := by
  unfold rateKeyCall
  exact ((runsAs_query _ .rateKey _ (readRuntime_branch .rateKey ()) Spectator _).bind
    (runsAs_isometryGate _ _)).congr fun _ ↦ rfl

theorem runsAs_capacityKeyInInverseCall_read :
    RunsAs (readRuntime D σ₀ readKeys) (capacityKeyInInverseCall.{0} Spectator)
      (onStateRead fun s ↦ (capacityRound (readKeys s).capacityKeyIn)⁻¹) := by
  unfold capacityKeyInInverseCall
  exact ((runsAs_stateGate_read σ₀ readKeys Spectator _).bind
    ((runsAs_capacityKeyInCall_read σ₀ readKeys Spectator).bind
      (runsAs_stateGate_read σ₀ readKeys Spectator _))).congr fun q ↦ by
      simp [onStateRead, negateCapacity, capacityRound_inv_apply, sub_eq_add_neg, add_comm]

theorem runsAs_capacityKeyOutInverseCall_read :
    RunsAs (readRuntime D σ₀ readKeys) (capacityKeyOutInverseCall.{0} Spectator)
      (onStateRead fun s ↦ (capacityRound (readKeys s).capacityKeyOut)⁻¹) := by
  unfold capacityKeyOutInverseCall
  exact ((runsAs_stateGate_read σ₀ readKeys Spectator _).bind
    ((runsAs_capacityKeyOutCall_read σ₀ readKeys Spectator).bind
      (runsAs_stateGate_read σ₀ readKeys Spectator _))).congr fun q ↦ by
      simp [onStateRead, negateCapacity, capacityRound_inv_apply, sub_eq_add_neg, add_comm]

theorem runsAs_rateKeyInverseCall_read :
    RunsAs (readRuntime D σ₀ readKeys) (rateKeyInverseCall.{0} Spectator)
      (onStateRead fun s ↦ (rateRound (readKeys s).rateKey)⁻¹) := by
  unfold rateKeyInverseCall
  exact ((runsAs_stateGate_read σ₀ readKeys Spectator _).bind
    ((runsAs_rateKeyCall_read σ₀ readKeys Spectator).bind
      (runsAs_stateGate_read σ₀ readKeys Spectator _))).congr fun q ↦ by
      simp [onStateRead, negateRate, rateRound_inv_apply, sub_eq_add_neg, add_comm]

theorem runsAs_evalSpongePerm_read (π : Equiv.Perm (Rate × Capacity)) :
    RunsAs (readRuntime D σ₀ readKeys) (evalSpongePerm.{0} Spectator π)
      (onStateRead fun s ↦ spongePerm (readKeys s) π) := by
  unfold evalSpongePerm
  exact ((runsAs_capacityKeyInCall_read σ₀ readKeys Spectator).bind
    ((runsAs_stateGate_read σ₀ readKeys Spectator π).bind
      ((runsAs_capacityKeyOutCall_read σ₀ readKeys Spectator).bind
        (runsAs_rateKeyCall_read σ₀ readKeys Spectator)))).congr fun _ ↦ rfl

theorem runsAs_evalSpongePermInverse_read (π : Equiv.Perm (Rate × Capacity)) :
    RunsAs (readRuntime D σ₀ readKeys) (evalSpongePermInverse.{0} Spectator π)
      (onStateRead fun s ↦ (spongePerm (readKeys s) π)⁻¹) := by
  unfold evalSpongePermInverse
  refine ((runsAs_rateKeyInverseCall_read σ₀ readKeys Spectator).bind
    ((runsAs_capacityKeyOutInverseCall_read σ₀ readKeys Spectator).bind
      ((runsAs_stateGate_read σ₀ readKeys Spectator π⁻¹).bind
        (runsAs_capacityKeyInInverseCall_read σ₀ readKeys Spectator)))).congr fun q ↦ ?_
  simp only [onStateRead, Function.comp_apply, spongePerm, _root_.mul_inv_rev,
    Equiv.Perm.mul_apply]

theorem runsAs_evalPortPermutation_read (π : Equiv.Perm (Rate × Capacity))
    (port : PermutationPort) :
    RunsAs (readRuntime D σ₀ readKeys) (evalPortPermutation.{0} Spectator π port)
      (onStateRead fun s ↦ portPermutation (spongePerm (readKeys s) π) port) := by
  cases port
  exacts [runsAs_evalSpongePerm_read σ₀ readKeys Spectator π,
    runsAs_evalSpongePermInverse_read σ₀ readKeys Spectator π]

variable {remainder : QReg}

/-- **The simulated call reads its permutation off the register.** -/
theorem runsAs_simulatedCall_read (π : Equiv.Perm (Rate × Capacity)) (port : PermutationPort)
    {A : QReg} (split : A ≃ (qrpmSpec (Rate × Capacity)).In port × remainder) :
    RunsAs (readRuntime D σ₀ readKeys) (simulatedCall.{0} π port remainder split)
      (fun q ↦ permutationCallMap (spongePerm (readKeys q.2) π) port split q) := by
  unfold simulatedCall
  refine ((runsAs_isometryGate _ _).bind ((runsAs_evalPortPermutation_read σ₀ readKeys _ π
    port).bind ((runsAs_isometryGate _ _).bind
      (runsAs_evalPortPermutation_read σ₀ readKeys _ π (oppositePort port))))).bind_contractionGate
    _ _ _ fun q ↦ ?_
  simp [onStateRead, copyQueryIn, addStateInto, copyQueryOut, permutationCallMap,
    portPermutation_oppositePort_apply]

/-- The permutation oracle that reads `spongePerm (readKeys s) π` off the register. -/
def permutationReadEquiv (π : Equiv.Perm (Rate × Capacity))
    (readKeys : D → SpongeKeys Rate Capacity) (port : PermutationPort) :
    (qrpmSpec (Rate × Capacity)).In port × D ≃ (qrpmSpec (Rate × Capacity)).Out port × D where
  toFun q := (oracleEquiv (portPermutation (spongePerm (readKeys q.2) π) port) q.1, q.2)
  invFun q := ((oracleEquiv (portPermutation (spongePerm (readKeys q.2) π) port)).symm q.1, q.2)
  left_inv q := by simp
  right_inv q := by simp

variable (D) in
/-- **The permutation oracle of a read runtime.** -/
noncomputable def permutationReadRuntime (σ₀ : SubState D) (π : Equiv.Perm (Rate × Capacity))
    (readKeys : D → SpongeKeys Rate Capacity) : QuantumRuntime (qrpmSpec (Rate × Capacity)) where
  D := D
  init := σ₀
  step port := relabel (permutationReadEquiv π readKeys port)

theorem permutationReadRuntime_branch (π : Equiv.Perm (Rate × Capacity)) (port : PermutationPort)
    (r : Unit) :
    ((permutationReadRuntime D σ₀ π readKeys).step port).branch r = MatrixMap.conj (basisMatrix
      (stepMap (permutationReadRuntime D σ₀ π readKeys)
        (fun port s ↦ oracleEquiv (portPermutation (spongePerm (readKeys s) π) port)) port)) :=
  branch_relabel _ r

theorem branch_queryStep_permutationReadRuntime (π : Equiv.Perm (Rate × Capacity))
    (port : PermutationPort) {A : QReg}
    (split : A ≃ (qrpmSpec (Rate × Capacity)).In port × remainder) :
    ((permutationReadRuntime D σ₀ π readKeys).queryStep port remainder split).branch () =
      MatrixMap.conj (basisMatrix
        (fun q ↦ permutationCallMap (spongePerm (readKeys q.2) π) port split q)) := by
  rw [branch_queryStep_of_basis _ _ (permutationReadRuntime_branch σ₀ readKeys π port ())]
  rfl

/-- **The simulation runs as the permutation oracle read off the register.** -/
theorem run_simulate_read {L : LocalSig.{u, 0}} {W : QReg → Type} (I : L.Interp)
    (π : Equiv.Perm (Rate × Capacity)) {A : QReg}
    (x : QuantumComp L (qrpmSpec (Rate × Capacity)) W A) :
    (readRuntime D σ₀ readKeys).run .instruments (simulate I π x) =
      (permutationReadRuntime D σ₀ π readKeys).run I x := by
  induction x using QuantumComp.inductionOn with
  | pure _ _ => rfl
  | primBind _ o k ih =>
    rw [QuantumRuntime.run_primBind]
    exact congrArg (((I o).frame _).bind) (funext ih)
  | queryBind _ port remainder split k ih =>
    refine DSubInstrument.ext (funext fun q ↦ ?_)
    refine (branch_run_simulatedCallTree_bind _ π port split _ q).trans ?_
    have hs := runsAs_simulatedCall_read σ₀ readKeys π port split
    rw [RunsAs] at hs
    rw [hs, QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_unit,
      branch_queryStep_permutationReadRuntime, ← ih ()]
    rfl

end read

/-! ## The lockstep round -/

section lock

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Capacity]

variable (Rate Capacity) in
/-- The signature of the lockstep simulation: single calls of the key ports and rounds of
them. -/
abbrev lockstepSpec : QuantumOracleSpec.{0, 0} :=
  parallelSpec (spongeKeySpec Rate Capacity) (id : SpongeKeyPort → SpongeKeyPort)

variable (Rate Capacity) in
/-- The register of a slot: the state of the in-place evaluation, then the call's input and
response. -/
abbrev SlotRegister : Type := (Rate × Capacity) × ((Rate × Capacity) × (Rate × Capacity))

variable {width : ℕ} {remainder : QReg}

/-- Decidable equality of the slots, named so that instance search stays small. -/
instance instDecidableEqSlots : DecidableEq (Fin width → SlotRegister Rate Capacity) :=
  inferInstance

/-- Decidable equality of the slots outside a set. -/
instance instDecidableEqSlotsOutside (slots : Fin width → Prop) [DecidablePred slots] :
    DecidableEq ({i // ¬ slots i} → SlotRegister Rate Capacity) :=
  inferInstance

/-- Decidable equality of the call registers of the slots. -/
instance instDecidableEqSlotCalls :
    DecidableEq (Fin width → (Rate × Capacity) × (Rate × Capacity)) :=
  inferInstance

variable (Rate Capacity width remainder) in
/-- The register of a round in lockstep: the slots, beside the remainder. -/
abbrev lockstepRegister : QReg := QReg.of ((Fin width → SlotRegister Rate Capacity) × remainder)

variable (Rate Capacity) in
/-- The rest of the lockstep register beside the states of the slots in `slots`. -/
abbrev subRoundRest (slots : Fin width → Prop) [DecidablePred slots] (count : ℕ)
    (remainder : QReg) : QReg :=
  QReg.of (((Fin count → (Rate × Capacity) × (Rate × Capacity)) ×
    ({i // ¬ slots i} → SlotRegister Rate Capacity)) × remainder)

/-- The states of the slots in `slots`, enumerated by `enumeration`, split off the lockstep
register. -/
def subRoundSplit (slots : Fin width → Prop) [DecidablePred slots] {count : ℕ}
    (enumeration : Fin count ≃ {i // slots i}) :
    (Fin width → SlotRegister Rate Capacity) × remainder ≃
      (Fin count → Rate × Capacity) × (((Fin count → (Rate × Capacity) × (Rate × Capacity)) ×
        ({i // ¬ slots i} → SlotRegister Rate Capacity)) × remainder) where
  toFun x := (fun j ↦ (x.1 (enumeration j)).1,
    ((fun j ↦ (x.1 (enumeration j)).2, fun i ↦ x.1 i.1), x.2))
  invFun y := (fun i ↦ if h : slots i then
    (y.1 (enumeration.symm ⟨i, h⟩), y.2.1.1 (enumeration.symm ⟨i, h⟩)) else y.2.1.2 ⟨i, h⟩, y.2.2)
  left_inv x := by
    refine Prod.ext (funext fun i ↦ ?_) rfl
    by_cases h : slots i
    · simp [h]
    · simp [h]
  right_inv y := by
    refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (Prod.ext (funext fun j ↦ ?_)
      (funext fun i ↦ ?_)) rfl)
    · simp [(enumeration j).2]
    · simp [(enumeration j).2]
    · simp [i.2]

omit [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Capacity] in
theorem subRoundSplit_symm_apply (slots : Fin width → Prop) [DecidablePred slots] {count : ℕ}
    (enumeration : Fin count ≃ {i // slots i})
    (y : (Fin count → Rate × Capacity) × (((Fin count → (Rate × Capacity) × (Rate × Capacity)) ×
      ({i // ¬ slots i} → SlotRegister Rate Capacity)) × remainder)) :
    (subRoundSplit slots enumeration).symm y =
      (fun i ↦ if h : slots i then
        (y.1 (enumeration.symm ⟨i, h⟩), y.2.1.1 (enumeration.symm ⟨i, h⟩))
        else y.2.1.2 ⟨i, h⟩, y.2.2) :=
  rfl

/-- The enumeration of the slots in `slots`. -/
noncomputable def slotEnumeration (slots : Fin width → Prop) [DecidablePred slots] :
    Fin (Fintype.card {i // slots i}) ≃ {i // slots i} :=
  (Fintype.equivFin {i // slots i}).symm

/-- The split of the lockstep register for a round of `port` on the slots in `slots`, the states
read as inputs of `port` through `stateEquiv`. -/
noncomputable def subRoundEquiv (port : SpongeKeyPort)
    (stateEquiv : (Rate × Capacity) ≃ spongeKeyRegister Rate Capacity port)
    (slots : Fin width → Prop) [DecidablePred slots] :
    (Fin width → SlotRegister Rate Capacity) × remainder ≃
      (Fin (Fintype.card {i // slots i}) → spongeKeyRegister Rate Capacity port) ×
        (((Fin (Fintype.card {i // slots i}) → (Rate × Capacity) × (Rate × Capacity)) ×
          ({i // ¬ slots i} → SlotRegister Rate Capacity)) × remainder) :=
  (subRoundSplit slots (slotEnumeration slots)).trans
    ((Equiv.arrowCongr (Equiv.refl _) stateEquiv).prodCongr (Equiv.refl _))

/-- **A round of `port` on the slots in `slots`**, the states read as inputs of `port` through
`stateEquiv`. -/
noncomputable def subRound (port : SpongeKeyPort)
    (stateEquiv : (Rate × Capacity) ≃ spongeKeyRegister Rate Capacity port)
    (slots : Fin width → Prop) [DecidablePred slots] :
    QComp (lockstepSpec Rate Capacity) (lockstepRegister Rate Capacity width remainder)
      (lockstepRegister Rate Capacity width remainder) Unit :=
  QuantumComp₂.queryBind (spec := lockstepSpec Rate Capacity)
    (.inr (.round (Fintype.card {i // slots i}) fun _ ↦ port))
    (subRoundRest Rate Capacity slots _ remainder) (subRoundEquiv port stateEquiv slots)
    fun _ ↦ isometryGate (fun y ↦ (subRoundEquiv port stateEquiv slots).symm y)
      (subRoundEquiv port stateEquiv slots).symm.injective

/-- The local gate of permutations of the registers of all slots. -/
noncomputable def gateAll (g : Fin width → Equiv.Perm (SlotRegister Rate Capacity)) :
    QComp (lockstepSpec Rate Capacity) (lockstepRegister Rate Capacity width remainder)
      (lockstepRegister Rate Capacity width remainder) Unit :=
  isometryGate (Prod.map (Equiv.piCongrRight g) (id : remainder → remainder))
    ((Equiv.piCongrRight g).injective.prodMap Function.injective_id)

/-- A permutation of the state of a slot. -/
def onSlotState (e : Equiv.Perm (Rate × Capacity)) : Equiv.Perm (SlotRegister Rate Capacity) :=
  e.prodCongr (Equiv.refl _)

/-- Adding the state of a slot into its response. -/
def addSlotState : Equiv.Perm (SlotRegister Rate Capacity) where
  toFun t := (t.1, (t.2.1, t.2.2 + t.1))
  invFun t := (t.1, (t.2.1, t.2.2 - t.1))
  left_inv t := by simp
  right_inv t := by simp

/-- The permutation of a slot by its direction: `forwardCase` on a forward slot, `inverseCase`
on an inverse slot. -/
def byDirection (port : PermutationPort)
    (forwardCase inverseCase : Equiv.Perm (SlotRegister Rate Capacity)) :
    Equiv.Perm (SlotRegister Rate Capacity) :=
  match port with
  | .forward => forwardCase
  | .inverse => inverseCase

variable (directions : Fin width → PermutationPort)

/-- Copy the query input of every slot into its state. -/
def copyAllQueriesIn {A : QReg}
    (split : A ≃ roundIn (qrpmSpec (Rate × Capacity)) directions × remainder) :
    A → (Fin width → SlotRegister Rate Capacity) × remainder :=
  fun a ↦ (fun i ↦ ((((split a).1 i : (Rate × Capacity) × (Rate × Capacity))).1, (split a).1 i),
    (split a).2)

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
theorem copyAllQueriesIn_injective {A : QReg}
    (split : A ≃ roundIn (qrpmSpec (Rate × Capacity)) directions × remainder) :
    Function.Injective (copyAllQueriesIn directions split) := fun _ _ h ↦
  split.injective (Prod.ext (funext fun i ↦ (Prod.ext_iff.1 (congrFun (Prod.ext_iff.1 h).1 i)).2)
    (Prod.ext_iff.1 h).2)

/-- The copies of the query inputs, which the last contraction removes. -/
def copyAllQueriesOut {B : QReg}
    (post : roundOut (qrpmSpec (Rate × Capacity)) directions × remainder ≃ B) :
    B → (Fin width → SlotRegister Rate Capacity) × remainder :=
  fun b ↦ (fun i ↦ ((((post.symm b).1 i : (Rate × Capacity) × (Rate × Capacity))).1,
    (post.symm b).1 i), (post.symm b).2)

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
theorem copyAllQueriesOut_injective {B : QReg}
    (post : roundOut (qrpmSpec (Rate × Capacity)) directions × remainder ≃ B) :
    Function.Injective (copyAllQueriesOut directions post) := fun _ _ h ↦
  post.symm.injective (Prod.ext (funext fun i ↦
    (Prod.ext_iff.1 (congrFun (Prod.ext_iff.1 h).1 i)).2) (Prod.ext_iff.1 h).2)

variable (π : Equiv.Perm (Rate × Capacity))

/-- **The lockstep round**: copy the query inputs; two rounds of `rateKey` on all slots and
eight rounds of `capacityKeyIn` or `capacityKeyOut` on the slots of one direction, with local
gates in between; remove the copies. The forward slots evaluate the decomposed permutation
before the first `rateKey` round and its inverse after the second; the inverse slots do the
opposite, so that both directions call `rateKey` at the same two places. -/
noncomputable def lockstepRound {A B : QReg}
    (split : A ≃ roundIn (qrpmSpec (Rate × Capacity)) directions × remainder)
    (post : roundOut (qrpmSpec (Rate × Capacity)) directions × remainder ≃ B) :
    QComp (lockstepSpec Rate Capacity) A B Unit :=
  ((isometryGate (copyAllQueriesIn directions split)
      (copyAllQueriesIn_injective directions split)).bind fun _ ↦
    (subRound .capacityKeyIn (Equiv.refl _) fun i ↦ directions i = .forward).bind fun _ ↦
    (gateAll fun i ↦ byDirection (directions i) (onSlotState π)
      (onSlotState (negateRate Rate Capacity))).bind fun _ ↦
    (subRound .capacityKeyOut (Equiv.refl _) fun i ↦ directions i = .forward).bind fun _ ↦
    (subRound .rateKey (Equiv.prodComm Rate Capacity) fun _ ↦ True).bind fun _ ↦
    (gateAll fun i ↦ byDirection (directions i)
      (onSlotState (negateRate Rate Capacity) * addSlotState)
      (onSlotState (negateCapacity Rate Capacity) *
        onSlotState (negateRate Rate Capacity))).bind fun _ ↦
    (subRound .capacityKeyOut (Equiv.refl _) fun i ↦ directions i = .inverse).bind fun _ ↦
    (gateAll fun i ↦ byDirection (directions i) 1
      (onSlotState (negateCapacity Rate Capacity) * onSlotState π⁻¹ *
        onSlotState (negateCapacity Rate Capacity))).bind fun _ ↦
    (subRound .capacityKeyIn (Equiv.refl _) fun i ↦ directions i = .inverse).bind fun _ ↦
    (gateAll fun i ↦ byDirection (directions i) 1
      (addSlotState * onSlotState (negateCapacity Rate Capacity))).bind fun _ ↦
    (subRound .capacityKeyIn (Equiv.refl _) fun i ↦ directions i = .inverse).bind fun _ ↦
    (gateAll fun i ↦ byDirection (directions i) 1 (onSlotState π)).bind fun _ ↦
    (subRound .capacityKeyOut (Equiv.refl _) fun i ↦ directions i = .inverse).bind fun _ ↦
    (subRound .rateKey (Equiv.prodComm Rate Capacity) fun _ ↦ True).bind fun _ ↦
    (gateAll fun i ↦ byDirection (directions i)
      (onSlotState (negateCapacity Rate Capacity) * onSlotState (negateRate Rate Capacity))
      1).bind fun _ ↦
    (subRound .capacityKeyOut (Equiv.refl _) fun i ↦ directions i = .forward).bind fun _ ↦
    (gateAll fun i ↦ byDirection (directions i)
      (onSlotState (negateCapacity Rate Capacity) * onSlotState π⁻¹ *
        onSlotState (negateCapacity Rate Capacity)) 1).bind fun _ ↦
    (subRound .capacityKeyIn (Equiv.refl _) fun i ↦ directions i = .forward).bind fun _ ↦
    gateAll fun i ↦ byDirection (directions i) (onSlotState (negateCapacity Rate Capacity)) 1).bind
  fun _ ↦ contractionGate (copyAllQueriesOut directions post)
    (copyAllQueriesOut_injective directions post)

end lock

/-! ## The lockstep round against a read runtime -/

section lockSemantics

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Capacity] {width : ℕ}
  {remainder D : QReg} (σ₀ : SubState D) (readKeys : D → SpongeKeys Rate Capacity)

/-- Permutations of the registers of all slots, depending on the runtime state. -/
def allMap (g : Fin width → D → Equiv.Perm (SlotRegister Rate Capacity)) :
    ((Fin width → SlotRegister Rate Capacity) × remainder) × D →
      ((Fin width → SlotRegister Rate Capacity) × remainder) × D :=
  fun q ↦ ((fun i ↦ g i q.2 (q.1.1 i), q.1.2), q.2)

variable (D) in
/-- The parallel read runtime, with rounds of every key port. -/
noncomputable abbrev readParallelRuntime : QuantumRuntime (lockstepSpec Rate Capacity) :=
  (readRuntime D σ₀ readKeys).parallel id

theorem runsAs_gateAll (g : Fin width → Equiv.Perm (SlotRegister Rate Capacity)) :
    RunsAs (readParallelRuntime D σ₀ readKeys) (gateAll (remainder := remainder) g)
      (allMap fun i _ ↦ g i) :=
  (runsAs_isometryGate _ _).congr fun _ ↦ rfl

theorem runsAs_subRound (port : SpongeKeyPort)
    (stateEquiv : (Rate × Capacity) ≃ spongeKeyRegister Rate Capacity port)
    (slots : Fin width → Prop) [DecidablePred slots] :
    RunsAs (readParallelRuntime D σ₀ readKeys)
      (subRound (remainder := remainder) port stateEquiv slots)
      (allMap fun i s ↦ if slots i then
        onSlotState (stateEquiv.trans ((spongeKeyEquiv (readKeys s) port).trans stateEquiv.symm))
        else 1) := by
  unfold subRound
  have : Unique ((lockstepSpec Rate Capacity).Result
      (.inr (.round (Fintype.card {i // slots i}) fun _ ↦ port))) :=
    inferInstanceAs (Unique (Fin _ → Unit))
  refine (RunsAs.queryBind (R := readParallelRuntime D σ₀ readKeys)
    (port := .inr (.round (Fintype.card {i // slots i}) fun _ ↦ port)) _
    (fun r ↦ branch_roundStep_basis (R := readRuntime D σ₀ readKeys)
      (basisStep := fun port s ↦ spongeKeyEquiv (readKeys s) port)
      (fun port r ↦ readRuntime_branch port r) _ r) _ _
    fun _ ↦ runsAs_isometryGate _ _).congr fun q ↦ ?_
  refine Prod.ext (Prod.ext (funext fun i ↦ ?_) rfl) rfl
  change ((subRoundSplit slots (slotEnumeration slots)).symm
    ((fun j ↦ stateEquiv.symm (spongeKeyEquiv (readKeys q.2) port
      (stateEquiv (q.1.1 (slotEnumeration slots j)).1))),
      (((fun j ↦ (q.1.1 (slotEnumeration slots j)).2), fun i ↦ q.1.1 i.1), q.1.2))).1 i = _
  rw [subRoundSplit_symm_apply]
  by_cases h : slots i
  · simp only [h, ↓reduceDIte, ↓reduceIte, allMap, Equiv.apply_symm_apply]
    rfl
  · simp [h, allMap]

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem negateCapacity_capacityRound_negateCapacity_apply (capacityKey : Rate → Capacity)
    (u : Rate × Capacity) :
    negateCapacity Rate Capacity (capacityRound capacityKey (negateCapacity Rate Capacity u)) =
      (capacityRound capacityKey)⁻¹ u := by
  rw [capacityRound_inv_apply]
  simp [negateCapacity, sub_eq_add_neg, add_comm]

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem negateRate_rateRound_negateRate_apply (rateKey : Capacity → Rate) (u : Rate × Capacity) :
    negateRate Rate Capacity (rateRound rateKey (negateRate Rate Capacity u)) =
      (rateRound rateKey)⁻¹ u := by
  rw [rateRound_inv_apply]
  simp [negateRate, sub_eq_add_neg, add_comm]

theorem runsAs_subRound_capacityKeyIn (slots : Fin width → Prop) [DecidablePred slots] :
    RunsAs (readParallelRuntime D σ₀ readKeys)
      (subRound (remainder := remainder) .capacityKeyIn (Equiv.refl _) slots)
      (allMap fun i s ↦ if slots i then onSlotState (capacityRound (readKeys s).capacityKeyIn)
        else 1) :=
  (runsAs_subRound σ₀ readKeys .capacityKeyIn (Equiv.refl _) slots).congr fun q ↦
    congrArg (fun g ↦ allMap g q)
      (funext fun _ ↦ funext fun _ ↦ by congr 1; exact Equiv.ext fun _ ↦ rfl)

theorem runsAs_subRound_capacityKeyOut (slots : Fin width → Prop) [DecidablePred slots] :
    RunsAs (readParallelRuntime D σ₀ readKeys)
      (subRound (remainder := remainder) .capacityKeyOut (Equiv.refl _) slots)
      (allMap fun i s ↦ if slots i then onSlotState (capacityRound (readKeys s).capacityKeyOut)
        else 1) :=
  (runsAs_subRound σ₀ readKeys .capacityKeyOut (Equiv.refl _) slots).congr fun q ↦
    congrArg (fun g ↦ allMap g q)
      (funext fun _ ↦ funext fun _ ↦ by congr 1; exact Equiv.ext fun _ ↦ rfl)

theorem runsAs_subRound_rateKey (slots : Fin width → Prop) [DecidablePred slots] :
    RunsAs (readParallelRuntime D σ₀ readKeys)
      (subRound (remainder := remainder) .rateKey (Equiv.prodComm Rate Capacity) slots)
      (allMap fun i s ↦ if slots i then onSlotState (rateRound (readKeys s).rateKey) else 1) :=
  (runsAs_subRound σ₀ readKeys .rateKey (Equiv.prodComm Rate Capacity) slots).congr fun q ↦
    congrArg (fun g ↦ allMap g q)
      (funext fun _ ↦ funext fun _ ↦ by congr 1; exact Equiv.ext fun _ ↦ rfl)

omit [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Capacity] in
theorem onSlotState_apply (e : Equiv.Perm (Rate × Capacity)) (u : SlotRegister Rate Capacity) :
    onSlotState e u = (e u.1, u.2) :=
  rfl

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem addSlotState_apply (u : SlotRegister Rate Capacity) :
    addSlotState u = (u.1, (u.2.1, u.2.2 + u.1)) :=
  rfl

variable (π : Equiv.Perm (Rate × Capacity)) (directions : Fin width → PermutationPort)

/-- **The lockstep round runs as the round of the permutation oracle read off the register.** -/
theorem runsAs_lockstepRound {A B : QReg}
    (split : A ≃ roundIn (qrpmSpec (Rate × Capacity)) directions × remainder)
    (post : roundOut (qrpmSpec (Rate × Capacity)) directions × remainder ≃ B) :
    RunsAs (readParallelRuntime D σ₀ readKeys) (lockstepRound directions π split post)
      (fun q : A × D ↦
        (post ((fun i ↦ oracleEquiv (portPermutation (spongePerm (readKeys q.2) π) (directions i))
          ((split q.1).1 i) : ∀ i, (qrpmSpec (Rate × Capacity)).Out (directions i)),
          (split q.1).2), q.2)) := by
  unfold lockstepRound
  refine RunsAs.bind_contractionGate ((runsAs_isometryGate _ _).bind
    ((runsAs_subRound_capacityKeyIn σ₀ readKeys _).bind ((runsAs_gateAll σ₀ readKeys _).bind
    ((runsAs_subRound_capacityKeyOut σ₀ readKeys _).bind
    ((runsAs_subRound_rateKey σ₀ readKeys _).bind
    ((runsAs_gateAll σ₀ readKeys _).bind ((runsAs_subRound_capacityKeyOut σ₀ readKeys _).bind
    ((runsAs_gateAll σ₀ readKeys _).bind ((runsAs_subRound_capacityKeyIn σ₀ readKeys _).bind
    ((runsAs_gateAll σ₀ readKeys _).bind ((runsAs_subRound_capacityKeyIn σ₀ readKeys _).bind
    ((runsAs_gateAll σ₀ readKeys _).bind ((runsAs_subRound_capacityKeyOut σ₀ readKeys _).bind
    ((runsAs_subRound_rateKey σ₀ readKeys _).bind ((runsAs_gateAll σ₀ readKeys _).bind
    ((runsAs_subRound_capacityKeyOut σ₀ readKeys _).bind ((runsAs_gateAll σ₀ readKeys _).bind
    ((runsAs_subRound_capacityKeyIn σ₀ readKeys _).bind
      (runsAs_gateAll σ₀ readKeys _)))))))))))))))))))
    _ _ _ fun q ↦ ?_
  refine Prod.ext (Prod.ext (funext fun i ↦ ?_) ?_) rfl
  · simp only [Function.comp_apply, Prod.map, allMap, copyAllQueriesIn, copyAllQueriesOut, id,
      Equiv.symm_apply_apply]
    cases hd : directions i
    · simp only [byDirection, ↓reduceIte, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
        reduceCtorEq, onSlotState_apply, addSlotState_apply,
        negateCapacity_capacityRound_negateCapacity_apply,
        negateRate_rateRound_negateRate_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      rfl
    · simp only [byDirection, ↓reduceIte, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
        reduceCtorEq, onSlotState_apply, addSlotState_apply,
        negateCapacity_capacityRound_negateCapacity_apply,
        negateRate_rateRound_negateRate_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      rfl
  · simp [Function.comp_apply, Prod.map, allMap, copyAllQueriesIn, copyAllQueriesOut]

/-- **Lockstep = serialized simulation, against a read runtime.** -/
theorem branch_run₂_simulate_seqCalls_read {A B : QReg}
    (split : A ≃ roundIn (qrpmSpec (Rate × Capacity)) directions × remainder)
    (post : roundOut (qrpmSpec (Rate × Capacity)) directions × remainder ≃ B)
    (results : RoundResult (qrpmSpec (Rate × Capacity)) directions) :
    ((readRuntime D σ₀ readKeys).run₂ .instruments
        (simulate LocalSig.Interp.instruments π
          (seqCalls directions remainder split post))).branch results =
      ((readParallelRuntime D σ₀ readKeys).run₂ .instruments
        (lockstepRound directions π split post)).branch () := by
  have h1 : (readRuntime D σ₀ readKeys).run₂ .instruments
      (simulate LocalSig.Interp.instruments π (seqCalls directions remainder split post)) =
        (permutationReadRuntime D σ₀ π readKeys).run₂ .instruments
          (seqCalls directions remainder split post) :=
    congrArg (fun P ↦ DSubInstrument.comap (QuantumComp₂.leafEquiv B
      (RoundResult (qrpmSpec (Rate × Capacity)) directions))
      (QuantumComp₂.leafEquiv B _).injective P)
      (run_simulate_read σ₀ readKeys (L := LocalSig.instruments.{0})
        (W := QuantumComp₂.Leaf B (RoundResult (qrpmSpec (Rate × Capacity)) directions))
        LocalSig.Interp.instruments π (seqCalls directions remainder split post))
  rw [h1, branch_run₂_seqCalls_basis
    (fun port r ↦ permutationReadRuntime_branch σ₀ readKeys π port r)]
  exact (runsAs_lockstepRound σ₀ readKeys π directions split post).symm

end lockSemantics

/-! ## Runtimes that read their tables in a unitary basis -/

section transfer

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Capacity]
  (R : QuantumRuntime (spongeKeySpec Rate Capacity)) (U : Matrix R.D R.D ℂ)
  (hU : U ∈ unitaryGroup R.D ℂ) (readKeys : R.D → SpongeKeys Rate Capacity)
  (hR : IsReadRuntime R U readKeys)

include hU hR in
/-- A read runtime in the basis of `U` runs every program as the read runtime, conjugated. -/
theorem branch_run₂_eq_conj_read {A B : QReg} {α : Type}
    (x : QuantumComp₂ LocalSig.instruments.{0} (spongeKeySpec Rate Capacity) A B α) (a : α) :
    (R.run₂ .instruments x).branch a =
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Uᴴ) ∘ₗ
        ((readRuntime R.D R.init readKeys).run₂ .instruments x).branch a ∘ₗ
          MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ U) := by
  have hUU : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  have hsim : ∀ port r, (R.step port).branch r ∘ₗ (MatrixMap.conj Uᴴ).amplifyLeft
      ((spongeKeySpec Rate Capacity).In port) =
      (MatrixMap.conj Uᴴ).amplifyLeft ((spongeKeySpec Rate Capacity).Out port) ∘ₗ
        ((readRuntime R.D R.init readKeys).step port).branch r := fun port r ↦ by
    rw [show r = () from rfl, hR port, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul]
    refine (congrArg MatrixMap.conj ?_).trans ((MatrixMap.conj_mul _ _).trans
      (congrArg (MatrixMap.conj _ ∘ₗ ·) (branch_relabel (readEquiv readKeys port) ()).symm))
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hUU, one_kronecker_one,
      Matrix.mul_one]
  have h := QuantumRuntime.simulation₂ .instruments (R₁ := readRuntime R.D R.init readKeys)
    (R₂ := R) (V := MatrixMap.conj Uᴴ) hsim x a
  rw [MatrixMap.amplifyLeft_conj, MatrixMap.amplifyLeft_conj] at h
  refine LinearMap.ext fun ρ ↦ ?_
  have hρ : MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ Uᴴ)
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ U) ρ) = ρ := by
    rw [← LinearMap.comp_apply, ← MatrixMap.conj_mul, ← mul_kronecker_mul, Matrix.one_mul, hUU',
      one_kronecker_one, MatrixMap.conj_one, LinearMap.id_apply]
  have h' : (R.run₂ .instruments x).branch a (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ Uᴴ)
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ U) ρ)) =
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Uᴴ)
        (((readRuntime R.D R.init readKeys).run₂ .instruments x).branch a
          (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ U) ρ)) :=
    LinearMap.congr_fun h _
  rw [hρ] at h'
  exact h'

include hU hR in
/-- **Lockstep = serialized simulation**, against every runtime that reads its tables in the
basis of a unitary: the serialized simulation of a round of permutation calls and the lockstep
round have the same run. -/
theorem branch_run₂_simulate_seqCalls_eq_lockstepRound (π : Equiv.Perm (Rate × Capacity))
    {width : ℕ} (directions : Fin width → PermutationPort) (remainder : QReg) {A B : QReg}
    (split : A ≃ roundIn (qrpmSpec (Rate × Capacity)) directions × remainder)
    (post : roundOut (qrpmSpec (Rate × Capacity)) directions × remainder ≃ B)
    (results : RoundResult (qrpmSpec (Rate × Capacity)) directions) :
    (R.run₂ .instruments (simulate LocalSig.Interp.instruments π
        (seqCalls directions remainder split post))).branch results =
      ((R.parallel id).run₂ .instruments (lockstepRound directions π split post)).branch () := by
  have hpar : (R.parallel id).run₂ .instruments (lockstepRound directions π split post) =
      R.run₂ .instruments (IFreeM.substitute
        (serializeRounds (spec := spongeKeySpec Rate Capacity) id)
        (lockstepRound directions π split post)) :=
    congrArg (fun P ↦ DSubInstrument.comap (QuantumComp₂.leafEquiv B Unit)
      (QuantumComp₂.leafEquiv B Unit).injective P)
      (R.run_substitute_serializeRounds id (lockstepRound directions π split post)).symm
  have hpar' : (readParallelRuntime R.D R.init readKeys).run₂ .instruments
      (lockstepRound directions π split post) =
      (readRuntime R.D R.init readKeys).run₂ .instruments
        (IFreeM.substitute (serializeRounds (spec := spongeKeySpec Rate Capacity) id)
          (lockstepRound directions π split post)) :=
    congrArg (fun P ↦ DSubInstrument.comap (QuantumComp₂.leafEquiv B Unit)
      (QuantumComp₂.leafEquiv B Unit).injective P)
      ((readRuntime R.D R.init readKeys).run_substitute_serializeRounds id
        (lockstepRound directions π split post)).symm
  have e1 := branch_run₂_eq_conj_read R U hU readKeys hR
    (simulate LocalSig.Interp.instruments π (seqCalls directions remainder split post)) results
  have e2 := branch_run₂_eq_conj_read R U hU readKeys hR
    (IFreeM.substitute (serializeRounds (spec := spongeKeySpec Rate Capacity) id)
      (lockstepRound directions π split post)) ()
  have e3 := branch_run₂_simulate_seqCalls_read R.init readKeys π directions split post results
  refine e1.trans (Eq.trans ?_ (e2.symm.trans (congrArg (fun P ↦ P.branch ()) hpar.symm)))
  exact congrArg (fun L ↦ MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Uᴴ) ∘ₗ L ∘ₗ
    MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ U)) (e3.trans (congrArg (fun P ↦ P.branch ()) hpar'))

end transfer

end leanSphincs.Quantum.Parallel

end
