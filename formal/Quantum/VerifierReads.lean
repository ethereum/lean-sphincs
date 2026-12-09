module

public import Quantum.TraceEvents
public import Quantum.VerifierRounds
public import Quantum.HardwiredEvent
public import Quantum.HiddenHybrid

@[expose] public section

/-!
# The verifier through the read ports

Slice S4 of `quantum-security/qrpm-design.md` (§3.3, §3.5), part 6: after the adversary's run, the
challenger evaluates the verifier classically through the read ports of the hardwired runtime
(`Quantum/HardwiredRuntime.lean`). Each Keccak-256 round of a query is three read calls, of the
`capacityKeyIn` cell of the rate entering `π`, the `capacityKeyOut` cell of the rate leaving it
and the `rateKey` cell of the capacity reached: the three lookups of `databaseStep`
(`Quantum/UnionView.lean`). The program keeps a *log* of the cells it has read with their
outcomes, a `HardwiredCells` triple, and never reads a logged cell twice (`cachedRead`). Its
leaves carry their own specification, as subtypes:

* a round (`stepReads`) returns a log extending its log and the round's state read off that log,
  `databaseStep`; the blocks of an input (`absorbReads`) return the state `databaseAbsorbFrom`.
  A read whose outcome is the empty value, which happens with probability zero on the states the
  runtime reaches, ends the round undetermined;
* a query (`answerReads`) returns the union view's answer `unionKeccak π log'` at the log
  `log'` it reaches, and whether `log'` determines the input;
* a classical computation (`readEval`) returns the value `evalWithAnswerFn (unionKeccak π log')
  oa` at its final log `log'`, with every input it queries determined by `log'`
  (`Determines`), unless a read returned the empty outcome, after which the program answers the
  remaining queries off its log without reading (`EvalSpec`).

The verifier of the classification (`verifyReads`) is `readEval` at `Concrete.verify` from the
empty log: its leaf is `evalWithAnswerFn (unionKeccak π log') verify` with every input of the
verifier's trace determined by `log'` (`verifyReads_leaf`). It makes no sponge call and at most
`3 · verifyRoundBound ≤ 3 · 2^14` read calls (`isChargeBound_verifyReads_classicalCalls`,
`isChargeBound_verifyReads_quantumCalls`, `three_mul_verifyRoundBound_le`), from the round bound
of `Quantum/VerifierRounds.lean` through the queries of the one-oracle world
(`queries_simulateQ`, `hashRounds_queries_verify_le`): along every path of the program the
answers come from one log, so the path is the verifier's run against the answer function of
that log, whose rounds the round bound counts.

What this file does not do: relate the log to the databases of the register. A read of a cell
that is not hardwired projects the cell, in the decompressed basis, onto its outcome, so the
compressed databases hold the logged value except with probability `2 / |Value|` per read; the
bound of this *read error*, after which `hardwiredUnion hardwired databases` extends the log and
the classification applies at the union view, is `Quantum/HardwiredReadError.lean`.

**Status.** This file defines the verifier's program and its specification: no security bound is
stated. No theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## Extensions of databases: reflexive, transitive, by one recorded cell -/

section extension

variable {Rate Capacity : Type}

theorem extendsAll_refl (databases : SpongeDatabases Rate Capacity) :
    ExtendsAll databases databases :=
  ⟨⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩, fun _ _ h ↦ h⟩

theorem ExtendsAll.trans {databases databases' databases'' : SpongeDatabases Rate Capacity}
    (h : ExtendsAll databases databases') (h' : ExtendsAll databases' databases'') :
    ExtendsAll databases databases'' :=
  ⟨⟨fun block keyIn hk ↦ h.1.1 block keyIn (h'.1.1 block keyIn hk),
    fun rateMid keyOut hk ↦ h.1.2 rateMid keyOut (h'.1.2 rateMid keyOut hk)⟩,
    fun capacity keyRate hk ↦ h.2 capacity keyRate (h'.2 capacity keyRate hk)⟩

variable (register : SpongeDatabaseRegister Rate Capacity)

@[simp] theorem capacityKeyIn_toSpongeDatabases :
    register.toSpongeDatabases.capacityKeyIn = register.1 :=
  rfl

@[simp] theorem capacityKeyOut_toSpongeDatabases :
    register.toSpongeDatabases.capacityKeyOut = register.2.1 :=
  rfl

@[simp] theorem rateKey_toSpongeDatabases : register.toSpongeDatabases.rateKey = register.2.2 :=
  rfl

variable [DecidableEq Rate] [DecidableEq Capacity]

/-- The register with `value` recorded at the `capacityKeyIn` cell `block`. -/
def updateCapacityKeyIn (block : Rate) (value : Capacity) : SpongeDatabaseRegister Rate Capacity :=
  (Function.update register.1 block (some value), register.2.1, register.2.2)

/-- The register with `value` recorded at the `capacityKeyOut` cell `rateMid`. -/
def updateCapacityKeyOut (rateMid : Rate) (value : Capacity) :
    SpongeDatabaseRegister Rate Capacity :=
  (register.1, Function.update register.2.1 rateMid (some value), register.2.2)

/-- The register with `value` recorded at the `rateKey` cell `capacity`. -/
def updateRateKey (capacity : Capacity) (value : Rate) : SpongeDatabaseRegister Rate Capacity :=
  (register.1, register.2.1, Function.update register.2.2 capacity (some value))

@[simp] theorem fst_updateCapacityKeyIn (block : Rate) (value : Capacity) :
    (updateCapacityKeyIn register block value).1 = Function.update register.1 block (some value) :=
  rfl

@[simp] theorem snd_fst_updateCapacityKeyIn (block : Rate) (value : Capacity) :
    (updateCapacityKeyIn register block value).2.1 = register.2.1 :=
  rfl

@[simp] theorem snd_snd_updateCapacityKeyIn (block : Rate) (value : Capacity) :
    (updateCapacityKeyIn register block value).2.2 = register.2.2 :=
  rfl

@[simp] theorem fst_updateCapacityKeyOut (rateMid : Rate) (value : Capacity) :
    (updateCapacityKeyOut register rateMid value).1 = register.1 :=
  rfl

@[simp] theorem snd_fst_updateCapacityKeyOut (rateMid : Rate) (value : Capacity) :
    (updateCapacityKeyOut register rateMid value).2.1 =
      Function.update register.2.1 rateMid (some value) :=
  rfl

@[simp] theorem snd_snd_updateCapacityKeyOut (rateMid : Rate) (value : Capacity) :
    (updateCapacityKeyOut register rateMid value).2.2 = register.2.2 :=
  rfl

@[simp] theorem fst_updateRateKey (capacity : Capacity) (value : Rate) :
    (updateRateKey register capacity value).1 = register.1 :=
  rfl

@[simp] theorem snd_fst_updateRateKey (capacity : Capacity) (value : Rate) :
    (updateRateKey register capacity value).2.1 = register.2.1 :=
  rfl

@[simp] theorem snd_snd_updateRateKey (capacity : Capacity) (value : Rate) :
    (updateRateKey register capacity value).2.2 =
      Function.update register.2.2 capacity (some value) :=
  rfl

/-- Recording a value at a cell that holds no other value extends the register. -/
theorem extendsAll_updateCapacityKeyIn (block : Rate) (value : Capacity)
    (h : ∀ value', register.1 block = some value' → value = value') :
    ExtendsAll (updateCapacityKeyIn register block value).toSpongeDatabases
      register.toSpongeDatabases := by
  refine ⟨⟨fun block' keyIn hk ↦ ?_, fun _ _ hk ↦ hk⟩, fun _ _ hk ↦ hk⟩
  by_cases hb : block' = block
  · subst hb
    show Function.update register.1 block' (some value) block' = some keyIn
    rw [Function.update_self, h keyIn hk]
  · show Function.update register.1 block (some value) block' = some keyIn
    rw [Function.update_of_ne hb]
    exact hk

/-- Recording a value at a cell that holds no other value extends the register. -/
theorem extendsAll_updateCapacityKeyOut (rateMid : Rate) (value : Capacity)
    (h : ∀ value', register.2.1 rateMid = some value' → value = value') :
    ExtendsAll (updateCapacityKeyOut register rateMid value).toSpongeDatabases
      register.toSpongeDatabases := by
  refine ⟨⟨fun _ _ hk ↦ hk, fun rateMid' keyOut hk ↦ ?_⟩, fun _ _ hk ↦ hk⟩
  by_cases hb : rateMid' = rateMid
  · subst hb
    show Function.update register.2.1 rateMid' (some value) rateMid' = some keyOut
    rw [Function.update_self, h keyOut hk]
  · show Function.update register.2.1 rateMid (some value) rateMid' = some keyOut
    rw [Function.update_of_ne hb]
    exact hk

/-- Recording a value at a cell that holds no other value extends the register. -/
theorem extendsAll_updateRateKey (capacity : Capacity) (value : Rate)
    (h : ∀ value', register.2.2 capacity = some value' → value = value') :
    ExtendsAll (updateRateKey register capacity value).toSpongeDatabases
      register.toSpongeDatabases := by
  refine ⟨⟨fun _ _ hk ↦ hk, fun _ _ hk ↦ hk⟩, fun capacity' keyRate hk ↦ ?_⟩
  by_cases hb : capacity' = capacity
  · subst hb
    show Function.update register.2.2 capacity' (some value) capacity' = some keyRate
    rw [Function.update_self, h keyRate hk]
  · show Function.update register.2.2 capacity (some value) capacity' = some keyRate
    rw [Function.update_of_ne hb]
    exact hk

end extension

/-- An option that is `none` whenever it is `some` is `none`. -/
theorem eq_none_of_forall_none_eq {Value : Type} {outcome : Option Value}
    (h : ∀ value, outcome = some value → (none : Option Value) = some value) :
    outcome = none :=
  Option.eq_none_iff_forall_ne_some.2 fun value hv ↦ Option.some_ne_none value (h value hv).symm

/-! ## The charge of a program's pieces -/

section charge

variable {spec : QuantumOracleSpec.{0, 0}} {A B : QReg} {α β : Type}

/-- Relabelling the value of a program keeps its charge. -/
theorem isChargeBound_map (f : α → β) (charge : spec.Port → ℕ) {x : QComp spec A B α} {n : ℕ}
    (h : IPFunctor.IFreeM.IsChargeBound x (portCharge charge) n) :
    IPFunctor.IFreeM.IsChargeBound (x.map f) (portCharge charge) n := by
  rw [QuantumComp₂.map_eq_bind_pure]
  have h' := IPFunctor.FreeM₂.isChargeBound_bind (g := fun a ↦ QuantumComp₂.pure (f a))
    (n₂ := 0) h fun _ ↦ IPFunctor.IFreeM.isChargeBound_pure _ _
  rw [Nat.add_zero] at h'
  exact h'

end charge

/-! ## Read calls -/

section generic

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory] {B : QReg}

/-- A read that leaves the memory as it is. -/
def keepMemory {Value : Type} : Memory → Option Value → Memory := fun memory _ ↦ memory

/-- The program register, split as the trivial register of a read port beside itself. -/
def readSplit (port : ReadPort Rate Capacity Memory) :
    B ≃ (hardwiredSpec Rate Capacity Memory).In (.inl (.inr port)) × B :=
  (Equiv.punitProd B).symm

/-- **A read call**: the call of the read port `port` on the trivial register, then the
relabelling of the register back; its value is the port's classical result, the outcome and the
memory before the read. -/
noncomputable def readCall (port : ReadPort Rate Capacity Memory) :
    QComp (hardwiredSpec Rate Capacity Memory) B B port.Result :=
  (QuantumComp₂.query (L := LocalSig.instruments) (spec := hardwiredSpec Rate Capacity Memory)
    (.inl (.inr port)) B (readSplit port)).bind fun r ↦
    (QComp.act (A := QReg.of ((hardwiredSpec Rate Capacity Memory).Out (.inl (.inr port)) × B))
      (B := B) (SubInstrument.relabel (readSplit port).symm)).bind fun _ ↦ QuantumComp₂.pure r

/-- A read call of `port` is charged `charge (.inl (.inr port))`. -/
theorem isChargeBound_readCall (charge : (hardwiredSpec Rate Capacity Memory).Port → ℕ)
    (port : ReadPort Rate Capacity Memory) :
    IPFunctor.IFreeM.IsChargeBound (readCall (B := B) port) (portCharge charge)
      (charge (.inl (.inr port))) := by
  have hquery : IPFunctor.IFreeM.IsChargeBound (QuantumComp₂.query (L := LocalSig.instruments)
      (spec := hardwiredSpec Rate Capacity Memory) (.inl (.inr port)) B (readSplit port))
      (portCharge charge) (charge (.inl (.inr port))) :=
    (isChargeBound_portCharge_queryBind_iff charge _ B (readSplit port) _ _).2
      ⟨le_rfl, fun _ ↦ IPFunctor.IFreeM.isChargeBound_pure _ _⟩
  have hact : ∀ r : port.Result, IPFunctor.IFreeM.IsChargeBound ((QComp.act
      (A := QReg.of ((hardwiredSpec Rate Capacity Memory).Out (.inl (.inr port)) × B)) (B := B)
      (SubInstrument.relabel (readSplit port).symm)).bind fun _ ↦ QuantumComp₂.pure r)
      (portCharge charge) 0 := fun r ↦ by
    rw [QComp.act_bind]
    exact (isChargeBound_portCharge_primBind_iff charge _ _ 0).2 fun _ ↦
      IPFunctor.IFreeM.isChargeBound_pure _ _
  have h' := IPFunctor.FreeM₂.isChargeBound_bind hquery hact
  rw [Nat.add_zero] at h'
  exact h'

/-- The read of the `capacityKeyIn` cell `block`, keeping the memory: its outcome. -/
noncomputable def readCapacityKeyInCell (block : Rate) :
    QComp (hardwiredSpec Rate Capacity Memory) B B (Option Capacity) :=
  (readCall (B := B) (.readCapacityKeyIn block keepMemory)).map Prod.fst

/-- The read of the `capacityKeyOut` cell `rateMid`, keeping the memory: its outcome. -/
noncomputable def readCapacityKeyOutCell (rateMid : Rate) :
    QComp (hardwiredSpec Rate Capacity Memory) B B (Option Capacity) :=
  (readCall (B := B) (.readCapacityKeyOut rateMid keepMemory)).map Prod.fst

/-- The read of the `rateKey` cell `capacity`, keeping the memory: its outcome. -/
noncomputable def readRateKeyCell (capacity : Capacity) :
    QComp (hardwiredSpec Rate Capacity Memory) B B (Option Rate) :=
  (readCall (B := B) (.readRateKey capacity keepMemory)).map Prod.fst

variable (charge : (hardwiredSpec Rate Capacity Memory).Port → ℕ) {k : ℕ}
  (hk : ∀ port : ReadPort Rate Capacity Memory, charge (.inl (.inr port)) ≤ k)

include hk in
theorem isChargeBound_readCapacityKeyInCell (block : Rate) :
    IPFunctor.IFreeM.IsChargeBound (readCapacityKeyInCell (B := B) (Memory := Memory) block)
      (portCharge charge) k :=
  isChargeBound_map _ _ ((isChargeBound_readCall charge _).mono (hk _))

include hk in
theorem isChargeBound_readCapacityKeyOutCell (rateMid : Rate) :
    IPFunctor.IFreeM.IsChargeBound (readCapacityKeyOutCell (B := B) (Memory := Memory) rateMid)
      (portCharge charge) k :=
  isChargeBound_map _ _ ((isChargeBound_readCall charge _).mono (hk _))

include hk in
theorem isChargeBound_readRateKeyCell (capacity : Capacity) :
    IPFunctor.IFreeM.IsChargeBound (readRateKeyCell (B := B) (Memory := Memory) capacity)
      (portCharge charge) k :=
  isChargeBound_map _ _ ((isChargeBound_readCall charge _).mono (hk _))

/-- **A cached read**: the logged value when the log holds the cell, else the read `read`. The
value records that a logged cell is returned as logged. -/
noncomputable def cachedRead {Value : Type} (logged : Option Value)
    (read : QComp (hardwiredSpec Rate Capacity Memory) B B (Option Value)) :
    QComp (hardwiredSpec Rate Capacity Memory) B B
      {outcome : Option Value // ∀ value, logged = some value → outcome = some value} :=
  match logged with
  | some value => QuantumComp₂.pure ⟨some value, fun _ h ↦ h⟩
  | none => read.map fun outcome ↦ ⟨outcome, fun _ h ↦ (Option.some_ne_none _ h.symm).elim⟩

/-- A cached read is charged at most its read. -/
theorem isChargeBound_cachedRead {Value : Type} (logged : Option Value)
    {read : QComp (hardwiredSpec Rate Capacity Memory) B B (Option Value)} {n : ℕ}
    (hread : IPFunctor.IFreeM.IsChargeBound read (portCharge charge) n) :
    IPFunctor.IFreeM.IsChargeBound (cachedRead logged read) (portCharge charge) n := by
  cases logged with
  | none =>
    simp only [cachedRead]
    exact isChargeBound_map _ _ hread
  | some value =>
    simp only [cachedRead]
    exact IPFunctor.IFreeM.isChargeBound_pure _ _

/-! ## The rounds of an input -/

variable [AddCommGroup Rate] [AddCommGroup Capacity] (π : Equiv.Perm (Rate × Capacity))

/-- The leaves of a round's program from the log `log`: the round's result and the log after it,
extending `log`, with the result read off the log after it. -/
def StepResult (log : HardwiredCells Rate Capacity) (state : Rate × Capacity) (block : Rate) :
    Type :=
  {r : Option (Rate × Capacity) × HardwiredCells Rate Capacity //
    ExtendsAll r.2.toSpongeDatabases log.toSpongeDatabases ∧
      databaseStep π r.2.toSpongeDatabases state block = r.1}

variable {π}

theorem databaseStep_eq_none_of_capacityKeyIn {databases : SpongeDatabases Rate Capacity}
    {state : Rate × Capacity} {block : Rate}
    (hIn : databases.capacityKeyIn (state.1 + block) = none) :
    databaseStep π databases state block = none := by
  simp [databaseStep, hIn]

theorem databaseStep_eq_none_of_capacityKeyOut {databases : SpongeDatabases Rate Capacity}
    {state : Rate × Capacity} {block : Rate} {keyIn : Capacity}
    (hIn : databases.capacityKeyIn (state.1 + block) = some keyIn)
    (hOut : databases.capacityKeyOut (π (state.1 + block, state.2 + keyIn)).1 = none) :
    databaseStep π databases state block = none := by
  simp [databaseStep, hIn, hOut]

theorem databaseStep_eq_none_of_rateKey {databases : SpongeDatabases Rate Capacity}
    {state : Rate × Capacity} {block : Rate} {keyIn keyOut : Capacity}
    (hIn : databases.capacityKeyIn (state.1 + block) = some keyIn)
    (hOut : databases.capacityKeyOut (π (state.1 + block, state.2 + keyIn)).1 = some keyOut)
    (hRate : databases.rateKey ((π (state.1 + block, state.2 + keyIn)).2 + keyOut) = none) :
    databaseStep π databases state block = none := by
  simp [databaseStep, hIn, hOut, hRate]

variable (π)

/-- **One round through the read ports**: the three cells of `databaseStep`, each read unless
logged, recorded in the log; the round ends undetermined at the first empty outcome. -/
noncomputable def stepReads (log : HardwiredCells Rate Capacity) (state : Rate × Capacity)
    (block : Rate) :
    QComp (hardwiredSpec Rate Capacity Memory) B B (StepResult π log state block) :=
  (cachedRead (log.1 (state.1 + block)) (readCapacityKeyInCell (state.1 + block))).bind fun
    | ⟨none, hIn⟩ =>
      QuantumComp₂.pure ⟨(none, log), extendsAll_refl _,
        databaseStep_eq_none_of_capacityKeyIn (eq_none_of_forall_none_eq hIn)⟩
    | ⟨some keyIn, hIn⟩ =>
      (cachedRead ((updateCapacityKeyIn log (state.1 + block) keyIn).2.1
          (π (state.1 + block, state.2 + keyIn)).1)
        (readCapacityKeyOutCell (π (state.1 + block, state.2 + keyIn)).1)).bind fun
      | ⟨none, hOut⟩ =>
        QuantumComp₂.pure ⟨(none, updateCapacityKeyIn log (state.1 + block) keyIn),
          extendsAll_updateCapacityKeyIn _ _ _ fun _ hv ↦ Option.some.inj (hIn _ hv),
          databaseStep_eq_none_of_capacityKeyOut (by simp) (eq_none_of_forall_none_eq hOut)⟩
      | ⟨some keyOut, hOut⟩ =>
        (cachedRead ((updateCapacityKeyOut (updateCapacityKeyIn log (state.1 + block) keyIn)
            (π (state.1 + block, state.2 + keyIn)).1 keyOut).2.2
            ((π (state.1 + block, state.2 + keyIn)).2 + keyOut))
          (readRateKeyCell ((π (state.1 + block, state.2 + keyIn)).2 + keyOut))).bind fun
        | ⟨none, hRate⟩ =>
          QuantumComp₂.pure ⟨(none, updateCapacityKeyOut
              (updateCapacityKeyIn log (state.1 + block) keyIn)
              (π (state.1 + block, state.2 + keyIn)).1 keyOut),
            (extendsAll_updateCapacityKeyOut _ _ _ fun _ hv ↦ Option.some.inj (hOut _ hv)).trans
              (extendsAll_updateCapacityKeyIn _ _ _ fun _ hv ↦ Option.some.inj (hIn _ hv)),
            databaseStep_eq_none_of_rateKey (by simp) (by simp)
              (eq_none_of_forall_none_eq hRate)⟩
        | ⟨some keyRate, hRate⟩ =>
          QuantumComp₂.pure ⟨(some ((π (state.1 + block, state.2 + keyIn)).1 + keyRate,
              (π (state.1 + block, state.2 + keyIn)).2 + keyOut),
            updateRateKey (updateCapacityKeyOut (updateCapacityKeyIn log (state.1 + block) keyIn)
              (π (state.1 + block, state.2 + keyIn)).1 keyOut)
              ((π (state.1 + block, state.2 + keyIn)).2 + keyOut) keyRate),
            (extendsAll_updateRateKey _ _ _ fun _ hv ↦ Option.some.inj (hRate _ hv)).trans
              ((extendsAll_updateCapacityKeyOut _ _ _ fun _ hv ↦
                Option.some.inj (hOut _ hv)).trans
                (extendsAll_updateCapacityKeyIn _ _ _ fun _ hv ↦ Option.some.inj (hIn _ hv))),
            databaseStep_eq_some_iff.2 ⟨keyIn, keyOut, keyRate, by simp, by simp, by simp, rfl⟩⟩

include hk in
/-- A round makes at most three read calls. -/
theorem isChargeBound_stepReads (log : HardwiredCells Rate Capacity) (state : Rate × Capacity)
    (block : Rate) :
    IPFunctor.IFreeM.IsChargeBound (stepReads π (B := B) (Memory := Memory) log state block)
      (portCharge charge) (3 * k) := by
  rw [stepReads]
  refine (IPFunctor.FreeM₂.isChargeBound_bind (n₁ := k) (n₂ := k + k)
    (isChargeBound_cachedRead charge _ (isChargeBound_readCapacityKeyInCell charge hk _))
    ?_).mono (by omega)
  rintro ⟨_ | keyIn, hIn⟩
  · exact IPFunctor.IFreeM.isChargeBound_pure _ _
  refine IPFunctor.FreeM₂.isChargeBound_bind (n₁ := k) (n₂ := k)
    (isChargeBound_cachedRead charge _ (isChargeBound_readCapacityKeyOutCell charge hk _)) ?_
  rintro ⟨_ | keyOut, hOut⟩
  · exact IPFunctor.IFreeM.isChargeBound_pure _ _
  refine (IPFunctor.FreeM₂.isChargeBound_bind (n₁ := k) (n₂ := 0)
    (isChargeBound_cachedRead charge _ (isChargeBound_readRateKeyCell charge hk _)) ?_).mono
    (by omega)
  rintro ⟨_ | keyRate, hRate⟩
  · exact IPFunctor.IFreeM.isChargeBound_pure _ _
  · exact IPFunctor.IFreeM.isChargeBound_pure _ _

/-- The leaves of the program of a list of blocks from the log `log`: the state reached and the
log after, extending `log`, with the state read off the log after. -/
def AbsorbResult (log : HardwiredCells Rate Capacity) (state : Rate × Capacity)
    (blocks : List Rate) : Type :=
  {r : Option (Rate × Capacity) × HardwiredCells Rate Capacity //
    ExtendsAll r.2.toSpongeDatabases log.toSpongeDatabases ∧
      databaseAbsorbFrom π r.2.toSpongeDatabases state blocks = r.1}

/-- **The blocks of an input through the read ports**, round by round from `state`, stopping at
the first undetermined round. -/
noncomputable def absorbReads (log : HardwiredCells Rate Capacity) (state : Rate × Capacity) :
    (blocks : List Rate) →
      QComp (hardwiredSpec Rate Capacity Memory) B B (AbsorbResult π log state blocks)
  | [] => QuantumComp₂.pure ⟨(some state, log), extendsAll_refl _, rfl⟩
  | block :: rest =>
    (stepReads π log state block).bind fun
      | ⟨(none, log'), h⟩ =>
        QuantumComp₂.pure ⟨(none, log'), h.1, by rw [databaseAbsorbFrom_cons, h.2]; rfl⟩
      | ⟨(some state', log'), h⟩ =>
        (absorbReads log' state' rest).map fun q ↦
          ⟨q.1, q.2.1.trans h.1, by
            rw [databaseAbsorbFrom_cons, databaseStep_mono q.2.1 h.2, Option.bind_some]
            exact q.2.2⟩

include hk in
/-- The blocks of an input make at most three read calls per block. -/
theorem isChargeBound_absorbReads :
    ∀ (log : HardwiredCells Rate Capacity) (state : Rate × Capacity) (blocks : List Rate),
      IPFunctor.IFreeM.IsChargeBound (absorbReads π (B := B) (Memory := Memory) log state blocks)
        (portCharge charge) (3 * k * blocks.length)
  | _, _, [] => IPFunctor.IFreeM.isChargeBound_pure _ _
  | log, state, block :: rest => by
    rw [absorbReads]
    refine (IPFunctor.FreeM₂.isChargeBound_bind (n₁ := 3 * k) (n₂ := 3 * k * rest.length)
      (isChargeBound_stepReads charge hk π log state block) ?_).mono ?_
    · rintro ⟨⟨_ | state', log'⟩, h⟩
      · exact IPFunctor.IFreeM.isChargeBound_pure _ _
      · exact isChargeBound_map _ _ (isChargeBound_absorbReads log' state' rest)
    · rw [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

end generic

/-! ## The scheme: queries, computations, the verifier -/

section scheme

variable [Params] (π : Equiv.Perm SpongeState) {Memory : Type} [Fintype Memory]
  [DecidableEq Memory] {B : QReg}

/-- The log of the verifier: the cells it has read, with their outcomes. -/
abbrev ReadLog := HardwiredCells RateBits CapacityBits

/-- The specification of a query's leaf `(value, log', determined)` from the log `log`: `log'`
extends `log`, `value` is the union view's answer at `log'`, and `determined` only when `log'`
determines the input. -/
def AnswerSpec (log : ReadLog) (input : HashInput) (r : HashOutput × ReadLog × Bool) : Prop :=
  ExtendsAll r.2.1.toSpongeDatabases log.toSpongeDatabases ∧
    r.1 = (unionKeccak π r.2.1.toSpongeDatabases input).run ∧
    (r.2.2 = true → Determines π r.2.1.toSpongeDatabases input)

/-- The leaves of a query's program. -/
def AnswerResult (log : ReadLog) (input : HashInput) : Type :=
  {r : HashOutput × ReadLog × Bool // AnswerSpec π log input r}

/-- The leaf of a query from the leaf of its blocks: the output of the state reached, `0` when
undetermined, as `unionKeccak`. -/
theorem answerSpec_of_absorbResult {log : ReadLog} {input : HashInput}
    (q : AbsorbResult π log 0 (blocks padFirst input)) :
    AnswerSpec π log input
      ((q.1.1.map Prod.fst).elim 0 (rateOutput hashOutputBits (by decide)), q.1.2,
        q.1.1.isSome) := by
  obtain ⟨hext, habsorb⟩ := q.2
  refine ⟨hext, ?_, fun hok ↦ ?_⟩
  · rw [unionKeccak_apply, databaseOutput, databaseAbsorb, habsorb]
  · obtain ⟨state, hstate⟩ := Option.isSome_iff_exists.1 hok
    exact ⟨state.1, by rw [databaseOutput, databaseAbsorb, habsorb, hstate, Option.map_some]⟩

/-- **A Keccak-256 query through the read ports**: the padded blocks of the input, then the
output of the state reached. -/
noncomputable def answerReads (log : ReadLog) (input : HashInput) :
    QComp (hardwiredSpec RateBits CapacityBits Memory) B B (AnswerResult π log input) :=
  (absorbReads π log 0 (blocks padFirst input)).map fun q ↦
    ⟨((q.1.1.map Prod.fst).elim 0 (rateOutput hashOutputBits (by decide)), q.1.2, q.1.1.isSome),
      answerSpec_of_absorbResult π q⟩

variable (charge : (hardwiredSpec RateBits CapacityBits Memory).Port → ℕ) {k : ℕ}
  (hk : ∀ port : ReadPort RateBits CapacityBits Memory, charge (.inl (.inr port)) ≤ k)

include hk in
/-- A query makes at most three read calls per padded block. -/
theorem isChargeBound_answerReads (log : ReadLog) (input : HashInput) :
    IPFunctor.IFreeM.IsChargeBound (answerReads π (B := B) (Memory := Memory) log input)
      (portCharge charge) (3 * k * (blocks padFirst input).length) :=
  isChargeBound_map _ _ (isChargeBound_absorbReads charge hk π log 0 _)

/-! ### Classical computations -/

/-- A query followed by a continuation evaluates to the continuation at the answer. -/
theorem evalWithAnswerFn_liftBind {α : Type} (f : QueryImpl HashSpec Id) (input : HashInput)
    (continuation : HashOutput → OracleComp HashSpec α) :
    evalWithAnswerFn f (.liftBind input continuation) =
      evalWithAnswerFn f (continuation (f input).run) :=
  rfl

/-- A query followed by a continuation queries the input, then the continuation's inputs. -/
theorem queries_liftBind {α : Type} (f : QueryImpl HashSpec Id) (input : HashInput)
    (continuation : HashOutput → OracleComp HashSpec α) :
    queries f (.liftBind input continuation) = input :: queries f (continuation (f input).run) :=
  rfl

/-- The union view's answer is the same at an extension of databases that determine the input. -/
theorem unionKeccak_eq_of_extendsAll {databases databases' : SpongeDatabases RateBits CapacityBits}
    (hext : ExtendsAll databases databases') {input : HashInput}
    (hdet : Determines π databases' input) :
    (unionKeccak π databases input).run = (unionKeccak π databases' input).run := by
  obtain ⟨rate, hrate⟩ := hdet
  rw [unionKeccak_of_eq_some hrate, unionKeccak_of_eq_some]
  rw [databaseOutput, Option.map_eq_some_iff] at hrate ⊢
  obtain ⟨state, hstate, rfl⟩ := hrate
  exact ⟨state, databaseAbsorb_mono hext hstate, rfl⟩

/-- The specification of a computation's leaf `(value, log', reading)` from the log `log`,
reading when `ok`: `log'` extends `log`; `value` is the computation's evaluation at the union
view of `log'`; when `reading`, `log'` determines every input queried along that evaluation; and
when not `ok`, the log is `log` and `reading` is off. -/
def EvalSpec {α : Type} (log : ReadLog) (ok : Bool) (oa : OracleComp HashSpec α)
    (p : α × ReadLog × Bool) : Prop :=
  ExtendsAll p.2.1.toSpongeDatabases log.toSpongeDatabases ∧
    p.1 = evalWithAnswerFn (unionKeccak π p.2.1.toSpongeDatabases) oa ∧
    (p.2.2 = true → ∀ input ∈ queries (unionKeccak π p.2.1.toSpongeDatabases) oa,
      Determines π p.2.1.toSpongeDatabases input) ∧
    (ok = false → p.2.1 = log ∧ p.2.2 = false)

/-- The leaves of a computation's program. -/
def EvalResult {α : Type} (log : ReadLog) (ok : Bool) (oa : OracleComp HashSpec α) : Type :=
  {p : α × ReadLog × Bool // EvalSpec π log ok oa p}

/-- A computation that returns at once. -/
theorem evalSpec_pure {α : Type} (log : ReadLog) (ok : Bool) (value : α) :
    EvalSpec π log ok (.pure value) (value, log, ok) :=
  ⟨extendsAll_refl _, rfl, fun _ _ h ↦ (List.not_mem_nil h).elim, fun h ↦ ⟨rfl, h⟩⟩

/-- A query answered by reading, then the continuation at its leaf. -/
theorem evalSpec_liftBind {α : Type} {log : ReadLog} {input : HashInput}
    {continuation : HashOutput → OracleComp HashSpec α} {value : HashOutput} {log₁ : ReadLog}
    {ok₁ : Bool} (hr : AnswerSpec π log input (value, log₁, ok₁)) {a : α} {log₂ : ReadLog}
    {ok₂ : Bool} (hp : EvalSpec π log₁ ok₁ (continuation value) (a, log₂, ok₂)) :
    EvalSpec π log true (.liftBind input continuation) (a, log₂, ok₂) := by
  simp only [AnswerSpec, EvalSpec] at hr hp
  obtain ⟨hext₁, hvalue, hdet₁⟩ := hr
  obtain ⟨hext₂, hvalue₂, hdet₂, hstop⟩ := hp
  have hkey : (unionKeccak π log₂.toSpongeDatabases input).run = value := by
    cases ok₁ with
    | true =>
      rw [hvalue]
      exact unionKeccak_eq_of_extendsAll π hext₂ (hdet₁ rfl)
    | false =>
      obtain ⟨rfl, -⟩ := hstop rfl
      exact hvalue.symm
  refine ⟨hext₂.trans hext₁, ?_, ?_, fun h ↦ Bool.noConfusion h⟩
  · show a = evalWithAnswerFn (unionKeccak π log₂.toSpongeDatabases) (.liftBind input continuation)
    rw [hvalue₂, evalWithAnswerFn_liftBind, hkey]
  · intro hok₂ input' hmem
    replace hok₂ : ok₂ = true := hok₂
    replace hmem : input' ∈ queries (unionKeccak π log₂.toSpongeDatabases)
      (.liftBind input continuation) := hmem
    show Determines π log₂.toSpongeDatabases input'
    rw [queries_liftBind, hkey] at hmem
    rcases List.mem_cons.1 hmem with rfl | hmem
    · cases ok₁ with
      | true => exact Determines.mono hext₂ (hdet₁ rfl)
      | false =>
        have h := (hstop rfl).2
        rw [hok₂] at h
        exact Bool.noConfusion h
    · exact hdet₂ hok₂ input' hmem

/-- A query answered off the log without reading, then the continuation. -/
theorem evalSpec_liftBind_false {α : Type} {log : ReadLog} {input : HashInput}
    {continuation : HashOutput → OracleComp HashSpec α} {a : α} {log₂ : ReadLog} {ok₂ : Bool}
    (hp : EvalSpec π log false (continuation (unionKeccak π log.toSpongeDatabases input).run)
      (a, log₂, ok₂)) :
    EvalSpec π log false (.liftBind input continuation) (a, log₂, ok₂) := by
  simp only [EvalSpec] at hp
  obtain ⟨hext, hvalue, hdet, hstop⟩ := hp
  obtain ⟨hlog, hok⟩ := hstop trivial
  subst log₂
  subst ok₂
  refine ⟨hext, ?_, fun h ↦ Bool.noConfusion h, fun _ ↦ ⟨rfl, rfl⟩⟩
  show a = evalWithAnswerFn (unionKeccak π log.toSpongeDatabases) (.liftBind input continuation)
  rw [hvalue, evalWithAnswerFn_liftBind]

/-- **A classical computation through the read ports**: every Keccak-256 query is answered by
`answerReads` while `ok`; once a read has returned the empty outcome, the remaining queries are
answered off the log. -/
noncomputable def readEval {α : Type} :
    (ok : Bool) → (log : ReadLog) → (oa : OracleComp HashSpec α) →
      QComp (hardwiredSpec RateBits CapacityBits Memory) B B (EvalResult π log ok oa)
  | ok, log, .pure value => QuantumComp₂.pure ⟨(value, log, ok), evalSpec_pure π log ok value⟩
  | true, log, .liftBind input continuation =>
    (answerReads π log input).bind fun r ↦
      (readEval r.1.2.2 r.1.2.1 (continuation r.1.1)).map fun p ↦
        ⟨p.1, evalSpec_liftBind π r.2 p.2⟩
  | false, log, .liftBind input continuation =>
    (readEval false log (continuation (unionKeccak π log.toSpongeDatabases input).run)).map
      fun p ↦ ⟨p.1, evalSpec_liftBind_false π p.2⟩

/-- Without reading, a computation makes no call at all. -/
theorem isChargeBound_readEval_false
    (charge : (hardwiredSpec RateBits CapacityBits Memory).Port → ℕ) {α : Type} :
    ∀ (log : ReadLog) (oa : OracleComp HashSpec α),
      IPFunctor.IFreeM.IsChargeBound (readEval π (B := B) (Memory := Memory) false log oa)
        (portCharge charge) 0
  | _, .pure _ => IPFunctor.IFreeM.isChargeBound_pure _ _
  | log, .liftBind input continuation => by
    rw [readEval]
    exact isChargeBound_map _ _ (isChargeBound_readEval_false charge log (continuation _))

/-- A computation through the read ports makes no call charged `0` on the read ports. -/
theorem isChargeBound_readEval_zero
    (charge : (hardwiredSpec RateBits CapacityBits Memory).Port → ℕ)
    (hzero : ∀ port : ReadPort RateBits CapacityBits Memory, charge (.inl (.inr port)) = 0)
    {α : Type} :
    ∀ (ok : Bool) (log : ReadLog) (oa : OracleComp HashSpec α),
      IPFunctor.IFreeM.IsChargeBound (readEval π (B := B) (Memory := Memory) ok log oa)
        (portCharge charge) 0
  | _, _, .pure _ => IPFunctor.IFreeM.isChargeBound_pure _ _
  | false, log, .liftBind input continuation => isChargeBound_readEval_false π charge log _
  | true, log, .liftBind input continuation => by
    rw [readEval]
    have h := isChargeBound_answerReads π (B := B) charge (k := 0) (fun port ↦ (hzero port).le)
      log input
    rw [Nat.mul_zero, Nat.zero_mul] at h
    refine IPFunctor.FreeM₂.isChargeBound_bind (n₂ := 0) h fun r ↦ ?_
    exact isChargeBound_map _ _ (isChargeBound_readEval_zero charge hzero _ _ _)

/-- The Keccak-256 rounds of a list of inputs: the padded blocks of each. -/
def hashRounds (inputs : List HashInput) : ℕ :=
  (inputs.map fun input ↦ (blocks padFirst input).length).sum

@[simp] theorem hashRounds_nil : hashRounds [] = 0 := rfl

@[simp] theorem hashRounds_cons (input : HashInput) (inputs : List HashInput) :
    hashRounds (input :: inputs) = (blocks padFirst input).length + hashRounds inputs :=
  rfl

/-- An answer function agrees with the union view of `log` on the inputs `log` determines. -/
def ConsistentLog (log : ReadLog) (f : QueryImpl HashSpec Id) : Prop :=
  ∀ input, Determines π log.toSpongeDatabases input →
    (f input).run = (unionKeccak π log.toSpongeDatabases input).run

theorem consistentLog_unionKeccak (log : ReadLog) :
    ConsistentLog π log (unionKeccak π log.toSpongeDatabases) :=
  fun _ _ ↦ rfl

/-- An answer function consistent with a log is consistent with the logs it extends. -/
theorem ConsistentLog.of_extendsAll {log log' : ReadLog}
    (hext : ExtendsAll log'.toSpongeDatabases log.toSpongeDatabases) {f : QueryImpl HashSpec Id}
    (h : ConsistentLog π log' f) : ConsistentLog π log f := fun input hdet ↦ by
  rw [h input (Determines.mono hext hdet)]
  exact unionKeccak_eq_of_extendsAll π hext hdet

/-- **The read calls of a computation**: along every path, the answers come from one log, so the
path is the computation's run against an answer function consistent with the log, and the calls
are three per Keccak-256 round of that run. -/
theorem isChargeBound_readEval (charge : (hardwiredSpec RateBits CapacityBits Memory).Port → ℕ)
    (hone : ∀ port : ReadPort RateBits CapacityBits Memory, charge (.inl (.inr port)) ≤ 1)
    {α : Type} :
    ∀ (log : ReadLog) (oa : OracleComp HashSpec α) (bound : ℕ),
      (∀ f, ConsistentLog π log f → 3 * hashRounds (queries f oa) ≤ bound) →
      IPFunctor.IFreeM.IsChargeBound (readEval π (B := B) (Memory := Memory) true log oa)
        (portCharge charge) bound
  | _, .pure _, _, _ => IPFunctor.IFreeM.isChargeBound_pure _ _
  | log, .liftBind input continuation, bound, hbound => by
    rw [readEval]
    have hlen : 3 * (blocks padFirst input).length ≤ bound := by
      have := hbound _ (consistentLog_unionKeccak π log)
      rw [queries_liftBind, hashRounds_cons] at this
      omega
    have hanswer := isChargeBound_answerReads π (B := B) charge (k := 1) hone log input
    rw [Nat.mul_one] at hanswer
    refine (IPFunctor.FreeM₂.isChargeBound_bind
      (n₂ := bound - 3 * (blocks padFirst input).length) hanswer fun r ↦ ?_).mono (by omega)
    obtain ⟨⟨value, log₁, ok₁⟩, hr⟩ := r
    simp only [AnswerSpec] at hr
    obtain ⟨hext, hvalue, hdet⟩ := hr
    cases ok₁ with
    | false =>
      exact isChargeBound_map _ _
        ((isChargeBound_readEval_false π charge log₁ _).mono (Nat.zero_le _))
    | true =>
      refine isChargeBound_map _ _ (isChargeBound_readEval charge hone log₁ (continuation value) _
        fun f hf ↦ ?_)
      have hfin : (f input).run = value := by rw [hf input (hdet rfl), hvalue]
      have := hbound f (hf.of_extendsAll π hext)
      rw [queries_liftBind, hashRounds_cons, hfin] at this
      omega

/-! ### The verifier -/

/-- The queries of a simulated computation: those of the answer programs of its queries, in
order, along the evaluation of the computation at the answer programs' values. -/
theorem queries_simulateQ {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (f : QueryImpl spec' Id) (q : QueryImpl spec (OracleComp spec')) {α : Type}
    (oa : OracleComp spec α) :
    queries f (simulateQ q oa) =
      (queries (fun t ↦ evalWithAnswerFn f (q t)) oa).flatMap fun t ↦ queries f (q t) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    rw [simulateQ_pure, queries_pure, queries_pure]
    rfl
  | query_bind t continuation ih =>
    rw [simulateQ_bind, simulateQ_spec_query, queries_bind, queries_query_bind,
      List.flatMap_cons]
    exact congrArg _ (ih _)

/-- Each query of the two-oracle world queries Keccak-256 once in the one-oracle world, at its
input, whose padded blocks are among the rounds the round count charges it. -/
theorem hashRounds_queries_oneOracleImpl_le [ShakeTable] (φ : Equiv.Perm SpongeState)
    (f : QueryImpl HashSpec Id) (t : SchemeHashSpec.Domain) :
    hashRounds (queries f (oneOracleImpl t)) ≤ (roundsOf φ t).length := by
  rcases t with input | ⟨input, read⟩
  · show hashRounds [input] ≤ _
    rw [hashRounds_cons, hashRounds_nil, length_blocks, length_roundsOf_inl]
  · rw [length_roundsOf_inr, oneOracleImpl, queries_map]
    show hashRounds [input] ≤ _
    rw [hashRounds_cons, hashRounds_nil, length_blocks]
    omega

/-- **The Keccak-256 rounds of the verifier's run** against any answer function, in the
one-oracle world, are at most `verifyRoundBound`. -/
theorem hashRounds_queries_verify_le [ShakeTable] (f : QueryImpl HashSpec Id)
    (publicKey : PublicKey) (message : Message) (signature : Signature) :
    hashRounds (queries f (Concrete.verify publicKey message signature :
      OracleComp HashSpec Bool)) ≤ verifyRoundBound := by
  rw [← simulateQ_oneOracleImpl_verify, queries_simulateQ]
  have hrounds := roundsLE_verify (Equiv.refl SpongeState)
    (fun t ↦ evalWithAnswerFn f (oneOracleImpl t)) publicKey message signature
  rw [RoundsLE, roundsListWith] at hrounds
  refine le_trans ?_ hrounds
  generalize queries (fun t ↦ evalWithAnswerFn f (oneOracleImpl t))
    (Concrete.verify publicKey message signature : OracleComp SchemeHashSpec Bool) = ts
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, hashRounds, List.map_append,
      List.sum_append]
    exact Nat.add_le_add (hashRounds_queries_oneOracleImpl_le (Equiv.refl SpongeState) f t) ih

variable [ShakeTable]

/-- **The verifier through the read ports**: `Concrete.verify` from the empty log. -/
noncomputable def verifyReads (publicKey : PublicKey) (message : Message)
    (signature : Signature) :
    QComp (hardwiredSpec RateBits CapacityBits Memory) B B
      (EvalResult π (emptyHardwiredCells RateBits CapacityBits) true
        (Concrete.verify publicKey message signature : OracleComp HashSpec Bool)) :=
  readEval π true (emptyHardwiredCells RateBits CapacityBits) _

/-- The queried inputs of the classification are the queries. -/
theorem queriedInputs_eq_queries {α : Type} (f : QueryImpl HashSpec Id)
    (oa : OracleComp HashSpec α) : Security.queriedInputs f oa = queries f oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t continuation ih =>
    rw [Security.queriedInputs_query_bind, queries_query_bind]
    exact congrArg _ (ih _)

/-- **The leaf of the verifier**: the verifier's decision at the union view of the leaf's log,
and, when the leaf is still reading, every input of the verifier's trace at that view determined
by the log. -/
theorem verifyReads_leaf (publicKey : PublicKey) (message : Message) (signature : Signature)
    (leaf : EvalResult π (emptyHardwiredCells RateBits CapacityBits) true
      (Concrete.verify publicKey message signature : OracleComp HashSpec Bool)) :
    leaf.1.1 = evalWithAnswerFn (unionKeccak π leaf.1.2.1.toSpongeDatabases)
        (Concrete.verify publicKey message signature : OracleComp HashSpec Bool) ∧
      (leaf.1.2.2 = true → ∀ input ∈ Security.SignatureWitness.trace
        (unionKeccak π leaf.1.2.1.toSpongeDatabases) publicKey message signature,
        Determines π leaf.1.2.1.toSpongeDatabases input) :=
  ⟨leaf.2.2.1, fun hok ↦ by
    rw [Security.SignatureWitness.trace, queriedInputs_eq_queries]
    exact leaf.2.2.2.1 hok⟩

/-- **The verifier makes at most `3 · verifyRoundBound` classical calls.** -/
theorem isChargeBound_verifyReads_classicalCalls (publicKey : PublicKey) (message : Message)
    (signature : Signature) :
    IPFunctor.IFreeM.IsChargeBound (verifyReads π (B := B) (Memory := Memory) publicKey message
      signature) (portCharge fun port ↦ if hardwiredIsClassical port then 1 else 0)
      (3 * verifyRoundBound) :=
  isChargeBound_readEval π _ (fun _ ↦ by simp [hardwiredIsClassical]) _ _ _ fun f _ ↦
    Nat.mul_le_mul_left 3 (hashRounds_queries_verify_le f publicKey message signature)

/-- **The verifier makes no sponge call.** -/
theorem isChargeBound_verifyReads_quantumCalls (publicKey : PublicKey) (message : Message)
    (signature : Signature) :
    IPFunctor.IFreeM.IsChargeBound (verifyReads π (B := B) (Memory := Memory) publicKey message
      signature) (portCharge fun port ↦ if hardwiredIsClassical port then 0 else 1) 0 :=
  isChargeBound_readEval_zero π _ (fun _ ↦ by simp [hardwiredIsClassical]) _ _ _

/-- The verifier's classical calls, in the parameters: at most `3 · 2^14`. -/
theorem three_mul_verifyRoundBound_le : 3 * verifyRoundBound ≤ 3 * 2 ^ 14 :=
  Nat.mul_le_mul_left 3 verifyRoundBound_le

end scheme

end leanSphincs.Quantum

end
