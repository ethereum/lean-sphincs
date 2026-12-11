module

public import Quantum.FixedKeysGame
public import Quantum.SignerSeed
public import Quantum.ClassicalAdversary

@[expose] public section

/-!
# The hardwired game at fixed keys is the game

Slice S7 of `quantum-security/qrpm-design.md` (§3.3, §3.8), part 3: the game against the
hardwired challenger (`Quantum/HardwiredGame.lean`), played against the fixed-keys runtime of
`Quantum/FixedKeysGame.lean` at keys consistent with the honest cells, is the game of
`Quantum/Game.lean` played against the decomposed permutation of those keys
(`evalDistMap_hardwiredGame_eq_game`). This is the classical end of the comparison of the design
note's G2 and G3: the table runtime averages over the keys consistent with the honest cells (the
later part), and at each of those keys the hardwired challenger answers as the honest one.

* **Command by command.** The transcript-carrying adversary (`logRequests₂`, on fixed
  registers), the hardwired challenger and the game's challenger are unfolded on each command
  (`logRequests₂_withSigningLogFrom_*`, `hardwiredChallenged_*`, `challenged_*`); the
  adversary's permutation call simulated at the inner permutation (`liftedCall`) runs, through
  the column at any classical state, as the call of the decomposed permutation
  (`branch_run₂_liftedCall`, by `QuantumRuntime.simulation₂` on the key part of the runtime,
  `keyPart`); the signing answers of both challengers are deterministic
  (`branch_run₂_hardwiredSigningAnswer`, `branch_run₂_signingAnswer`), the hardwired one
  recording the batch of the request (`afterBatches`, `batchesFold`).
* **The invariant** (`intertwines_hardwiredChallenged`): from any transcript and any classical
  state, the two challenged runs intertwine through the column at the state
  (`DSubInstrument.Intertwines`), with the batches of the transcript recorded; the leaves not
  extending the transcript carry no weight (`branch_run₂_challenged_eq_zero`).
* **The game** (`evalDistMap_hardwiredGame_fixedKeys`): key generation, the verifier's tails
  (`detFrom_hardwiredTail`, `branch_run₂_gameTail`) and the winning condition give the same
  verdict (`gameVerdict`), and the column preserves the trace (`trace_columnR_amplifyLeft`), so
  the observed laws agree leaf by leaf (`trace_re_branch_bind`).
* **The hypotheses from consistency**: keys consistent with the honest log give the table's
  decomposed permutation at every honest round (`spongePerm_eq_of_consistent`), hence the same
  honest hashes, queries and keys (`hashes_eq_of_consistent`, `keys_eq_of_consistent`), and the
  signer through the read ports returns the table's answer at the keys
  (`signAnswerOf_tableData_eq`: the digest reads land as the table, `answerPhase` runs as at the
  table).

**Status.** `evalDistMap_hardwiredGame_eq_game` compares two games at fixed keys; it is not a
security bound. No theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open IPFunctor OracleComp OracleSpec Quantum Matrix
open scoped Kronecker

universe u v

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## A classical sampler's branches -/

/-- A program that runs as the sampler returning `v` has the branch at `v` the identity and the
other branches zero. -/
theorem ClassicalOn.branch_eq_pure {spec : QuantumOracleSpec.{0, 0}} {R : QuantumRuntime spec}
    {B : QReg} {α : Type} {x : QComp spec B B α} {v : α}
    (hx : ClassicalOn R x (pure v) LinearMap.id) (u : α) [Decidable (u = v)] :
    (R.run₂ .instruments x).branch u = if u = v then LinearMap.id else 0 := by
  rw [hx u, ← classicalOn_pure (R := R) (spec := spec) (B := B) v u, QuantumRuntime.run₂_pure]
  by_cases h : u = v
  · subst h
    rw [SubInstrument.branch_pure_self, ite_eq_left rfl]
  · rw [SubInstrument.branch_pure_of_ne h, ite_eq_right h]

namespace SufCma

open leanSphincs.Model

variable [Params]

/-! ## The key part of a hardwired runtime -/

/-- The key ports of a runtime of the hardwired signature, on its register. -/
def keyPart (R : QuantumRuntime HardwiredSpec) :
    QuantumRuntime (spongeKeySpec RateBits CapacityBits) where
  D := R.D
  init := R.init
  step port := R.step (.inl (.inl port))

/-- A program lifted through the key lens runs as against the key part. -/
theorem run_mapLens_keyLens (R : QuantumRuntime HardwiredSpec) {W : QReg → Type} {A : QReg}
    (z : QuantumComp LocalSig.instruments.{0} (spongeKeySpec RateBits CapacityBits) W A) :
    R.run .instruments (IFreeM.mapLens keyLens z) = (keyPart R).run .instruments z := by
  induction z using QuantumComp.inductionOn with
  | pure _ y => exact (R.run_pure _ y).trans ((keyPart R).run_pure _ y).symm
  | primBind _ o k ih =>
    exact congrArg (((LocalSig.Interp.instruments o).frame R.D).bind) (funext ih)
  | queryBind _ port remainder split k ih =>
    exact congrArg (DSubInstrument.bind ((keyPart R).queryStep port remainder split)) (funext ih)

theorem run₂_mapLens_keyLens (R : QuantumRuntime HardwiredSpec) {A B : QReg} {α : Type}
    (z : QuantumComp₂ LocalSig.instruments.{0} (spongeKeySpec RateBits CapacityBits) A B α) :
    R.run₂ .instruments (IFreeM.mapLens keyLens z) = (keyPart R).run₂ .instruments z :=
  congrArg (fun P ↦ DSubInstrument.comap (QuantumComp₂.leafEquiv B α)
    (QuantumComp₂.leafEquiv B α).injective P) (run_mapLens_keyLens R z)

variable (keys : SpongeKeys RateBits CapacityBits)

/-- The key part of the fixed-keys runtime simulates the key oracle through the column at any
classical state. -/
theorem keyPart_fixedKeysRuntime_step (d : FixedRegister RateBits CapacityBits Unit)
    (port : SpongeKeyPort) (r : Unit) :
    ((keyPart (fixedKeysRuntime keys ())).step port).branch r ∘ₗ
        (column (fixedKeysRuntime keys ()) d).amplifyLeft
          ((spongeKeySpec RateBits CapacityBits).In port) =
      (column (fixedKeysRuntime keys ()) d).amplifyLeft
          ((spongeKeySpec RateBits CapacityBits).Out port) ∘ₗ
        ((spongeKeysRuntime keys).step port).branch r := by
  rw [spongeKeysRuntime_step_eq_frame]
  exact DSubInstrument.Intertwines.frame_amplifyLeft (keyGate keys port)
    (column (fixedKeysRuntime keys ()) d) r

/-- The simulated call against the key oracle is the call of the permutation oracle of the
decomposed permutation. -/
theorem branch_run₂_simulatedCall_eq_queryStep (π : Equiv.Perm SpongeState) (p : PermutationPort)
    (E : QReg) {A : QReg} (ℓ : A ≃ (qrpmSpec SpongeState).In p × E) :
    ((spongeKeysRuntime keys).run₂ .instruments (simulatedCall.{0} π p E ℓ)).branch () =
      ((permutationRuntime (spongePerm keys π)).queryStep p E ℓ).branch () :=
  (runsAs_simulatedCall keys π p ℓ).trans (branch_queryStep_permutationRuntime _ p ℓ).symm

/-- **A simulated permutation call at fixed keys, from a classical state**: the call of the
decomposed permutation, the state unchanged. -/
theorem branch_run₂_mapLens_simulatedCall (π : Equiv.Perm SpongeState) (p : PermutationPort)
    (E : QReg) {A : QReg} (ℓ : A ≃ (qrpmSpec SpongeState).In p × E)
    (d : FixedRegister RateBits CapacityBits Unit) :
    ((fixedKeysRuntime keys ()).run₂ .instruments
        (IFreeM.mapLens keyLens (simulatedCall.{0} π p E ℓ))).branch () ∘ₗ
      (column (fixedKeysRuntime keys ()) d).amplifyLeft A =
      (column (fixedKeysRuntime keys ()) d).amplifyLeft
          (callRegister RateBits CapacityBits p E) ∘ₗ
        ((permutationRuntime (spongePerm keys π)).queryStep p E ℓ).branch () := by
  have h1 : ((fixedKeysRuntime keys ()).run₂ .instruments
      (IFreeM.mapLens keyLens (simulatedCall.{0} π p E ℓ))).branch () =
      ((keyPart (fixedKeysRuntime keys ())).run₂ .instruments
        (simulatedCall.{0} π p E ℓ)).branch () := by
    rw [run₂_mapLens_keyLens]
  have h2 := QuantumRuntime.simulation₂ .instruments (R₁ := spongeKeysRuntime keys)
    (R₂ := keyPart (fixedKeysRuntime keys ())) (V := column (fixedKeysRuntime keys ()) d)
    (keyPart_fixedKeysRuntime_step keys d) (simulatedCall.{0} π p E ℓ) ()
  rw [h1]
  exact h2.trans (congrArg _ (branch_run₂_simulatedCall_eq_queryStep keys π p E ℓ))

/-- **The adversary's permutation call simulated at the inner permutation `π`**, on fixed
registers. -/
noncomputable def liftedCall (π : Equiv.Perm SpongeState) (p : PermutationPort) (E : QReg)
    {A : QReg} (ℓ : A ≃ (qrpmSpec SpongeState).In p × E) :
    QComp HardwiredSpec A (callRegister RateBits CapacityBits p E) Unit :=
  IFreeM.mapLens keyLens (simulatedCall.{0} π p E ℓ)

theorem branch_run₂_liftedCall (π : Equiv.Perm SpongeState) (p : PermutationPort) (E : QReg)
    {A : QReg} (ℓ : A ≃ (qrpmSpec SpongeState).In p × E)
    (d : FixedRegister RateBits CapacityBits Unit) :
    ((fixedKeysRuntime keys ()).run₂ .instruments (liftedCall π p E ℓ)).branch () ∘ₗ
      (column (fixedKeysRuntime keys ()) d).amplifyLeft A =
      (column (fixedKeysRuntime keys ()) d).amplifyLeft
          (callRegister RateBits CapacityBits p E) ∘ₗ
        ((permutationRuntime (spongePerm keys π)).queryStep p E ℓ).branch () :=
  branch_run₂_mapLens_simulatedCall keys π p E ℓ d

/-- A classical state as a state of the fixed-keys runtime's register. -/
def toD (b : FixedRegister RateBits CapacityBits Unit) : (fixedKeysRuntime keys ()).D := b

/-- The column at a state of the fixed-keys runtime's register, from the register of the
permutation runtime of `φ`. -/
noncomputable def columnR (φ : Equiv.Perm SpongeState) (d : (fixedKeysRuntime keys ()).D) :
    MatrixMap (permutationRuntime φ).D (fixedKeysRuntime keys ()).D :=
  MatrixMap.conj (basisMatrix fun _ ↦ d)

theorem columnR_eq (φ : Equiv.Perm SpongeState) (b : FixedRegister RateBits CapacityBits Unit) :
    columnR keys φ (toD keys b) = column (fixedKeysRuntime keys ()) b :=
  rfl

theorem branch_run₂_liftedCall' (π : Equiv.Perm SpongeState) (p : PermutationPort) (E : QReg)
    {A : QReg} (ℓ : A ≃ (qrpmSpec SpongeState).In p × E)
    (b : FixedRegister RateBits CapacityBits Unit) :
    ((fixedKeysRuntime keys ()).run₂ .instruments (liftedCall π p E ℓ)).branch () ∘ₗ
      (columnR keys (spongePerm keys π) (toD keys b)).amplifyLeft A =
      (columnR keys (spongePerm keys π) (toD keys b)).amplifyLeft
          (callRegister RateBits CapacityBits p E) ∘ₗ
        ((permutationRuntime (spongePerm keys π)).queryStep p E ℓ).branch () :=
  branch_run₂_mapLens_simulatedCall keys π p E ℓ b

/-! ## The logged programs, command by command -/

variable {A B : QReg} {α : Type}

/-- The transcript-carrying program, on fixed registers. -/
def logRequests₂ (x : QComp SchemeSpec A B α) (log : SigningLog Message SigningAnswer) :
    QComp LoggedSpec A B α :=
  logRequests x log

theorem logRequests₂_withSigningLogFrom_pure (plain : SigningLog Message (Option Signature))
    (log : SigningLog Message SigningAnswer) (a : α) :
    logRequests₂ (withSigningLogFrom plain (QuantumComp₂.pure a : QComp SchemeSpec A A α)) log =
      QuantumComp₂.pure (a, plain) :=
  rfl

theorem logRequests₂_withSigningLogFrom_primBind (plain : SigningLog Message (Option Signature))
    (log : SigningLog Message SigningAnswer) (o : LocalSig.instruments.Op A)
    (k : (b : LocalSig.instruments.Outcome o) →
      QComp SchemeSpec (LocalSig.instruments.next o b) B α) :
    logRequests₂ (withSigningLogFrom plain (QuantumComp₂.primBind o k)) log =
      QuantumComp₂.primBind o fun b ↦ logRequests₂ (withSigningLogFrom plain (k b)) log :=
  rfl

theorem logRequests₂_withSigningLogFrom_permutation (plain : SigningLog Message (Option Signature))
    (log : SigningLog Message SigningAnswer) (p : PermutationPort) (E : QReg)
    (ℓ : A ≃ SchemeSpec.In (AdversaryPort.permutation p) × E)
    (k : Unit → QComp SchemeSpec (QReg.of (SchemeSpec.Out (AdversaryPort.permutation p) × E)) B α) :
    logRequests₂ (withSigningLogFrom plain
      (QuantumComp₂.queryBind (AdversaryPort.permutation p) E ℓ k)) log =
      QuantumComp₂.queryBind (spec := LoggedSpec) (AdversaryPort.permutation p) E ℓ fun u ↦
        (logRequests₂ (withSigningLogFrom plain (k u)) log :
          QComp LoggedSpec (QReg.of (LoggedSpec.Out (AdversaryPort.permutation p) × E)) B _) :=
  rfl

theorem logRequests₂_withSigningLogFrom_signing (plain : SigningLog Message (Option Signature))
    (log : SigningLog Message SigningAnswer) (r : Message) (E : QReg)
    (ℓ : A ≃ SchemeSpec.In (AdversaryPort.signing r) × E)
    (k : Option Signature →
      QComp SchemeSpec (QReg.of (SchemeSpec.Out (AdversaryPort.signing r) × E)) B α) :
    logRequests₂ (withSigningLogFrom plain
      (QuantumComp₂.queryBind (AdversaryPort.signing r) E ℓ k)) log =
      QuantumComp₂.queryBind (AdversaryPort.signing (log, r)) E ℓ fun a ↦
        logRequests₂ (withSigningLogFrom (plain ++ [⟨r, a.1⟩]) (k a.1)) (log ++ [⟨r, a⟩]) :=
  rfl

theorem withSigningLogFrom_primBind (plain : SigningLog Message (Option Signature))
    (o : LocalSig.instruments.Op A)
    (k : (b : LocalSig.instruments.Outcome o) →
      QComp SchemeSpec (LocalSig.instruments.next o b) B α) :
    withSigningLogFrom plain (QuantumComp₂.primBind o k) =
      QuantumComp₂.primBind o fun b ↦ withSigningLogFrom plain (k b) :=
  rfl

theorem withSigningLogFrom_permutation (plain : SigningLog Message (Option Signature))
    (p : PermutationPort) (E : QReg) (ℓ : A ≃ SchemeSpec.In (AdversaryPort.permutation p) × E)
    (k : Unit → QComp SchemeSpec (QReg.of (SchemeSpec.Out (AdversaryPort.permutation p) × E)) B α) :
    withSigningLogFrom plain (QuantumComp₂.queryBind (AdversaryPort.permutation p) E ℓ k) =
      QuantumComp₂.queryBind (AdversaryPort.permutation p) E ℓ fun u ↦
        withSigningLogFrom plain (k u) :=
  rfl

theorem withSigningLogFrom_signing (plain : SigningLog Message (Option Signature)) (r : Message)
    (E : QReg) (ℓ : A ≃ SchemeSpec.In (AdversaryPort.signing r) × E)
    (k : Option Signature →
      QComp SchemeSpec (QReg.of (SchemeSpec.Out (AdversaryPort.signing r) × E)) B α) :
    withSigningLogFrom plain (QuantumComp₂.queryBind (AdversaryPort.signing r) E ℓ k) =
      QuantumComp₂.queryBind (AdversaryPort.signing r) E ℓ fun u ↦
        withSigningLogFrom (plain ++ [⟨r, u⟩]) (k u) :=
  rfl

/-! ## The challengers, command by command -/

variable (θ : DecomposedTable)

theorem hardwiredChallenged_pure (a : α) :
    hardwiredChallenged (tableData θ) (QuantumComp₂.pure a : QComp LoggedSpec A A α) =
      QuantumComp₂.pure a :=
  rfl

theorem hardwiredChallenged_primBind (o : LocalSig.instruments.Op A)
    (k : (b : LocalSig.instruments.Outcome o) →
      QComp LoggedSpec (LocalSig.instruments.next o b) B α) :
    hardwiredChallenged (tableData θ) (QuantumComp₂.primBind o k) =
      QuantumComp₂.primBind o fun b ↦ hardwiredChallenged (tableData θ) (k b) :=
  rfl

/-- Transport along a lens respects sequencing. -/
theorem mapLens_bindQ {L : LocalSig.{u, v}} {spec spec' : QuantumOracleSpec.{0, 0}}
    (lens : IPFunctor.Lens (QuantumComp.toIPFunctor L spec) (QuantumComp.toIPFunctor L spec'))
    {W Y : QReg → Type} {A : QReg} (x : QuantumComp L spec W A)
    (k : ∀ u, W u → QuantumComp L spec Y u) :
    IFreeM.mapLens lens (x.bind k) =
      (IFreeM.mapLens lens x).bind fun u a ↦ IFreeM.mapLens lens (k u a) := by
  have h := IFreeM.substitute_bind lens.toSubstitution (x : IFreeM _ W A) k
  simp only [IFreeM.substitute_toSubstitution] at h
  exact h

/-- The simulated permutation call of the hardwired challenger, as the simulated call followed
by the leaf. -/
theorem hardwiredPermutationCall_eq (π : Equiv.Perm SpongeState) (p : PermutationPort) (E : QReg)
    (ℓ : A ≃ LoggedSpec.In (AdversaryPort.permutation p) × E) :
    hardwiredPermutationCall π p E ℓ =
      QuantumComp.bind (IFreeM.mapLens keyLens (simulatedCall.{0} π p E ℓ)) fun _ leaf ↦
        QuantumComp.pure ⟨ULift.up (), leaf.1.symm⟩ := by
  unfold hardwiredPermutationCall simulatedCallTree
  exact mapLens_bindQ keyLens _ _

theorem hardwiredChallenged_permutation (p : PermutationPort) (E : QReg)
    (ℓ : A ≃ LoggedSpec.In (AdversaryPort.permutation p) × E)
    (k : Unit → QComp LoggedSpec (QReg.of (LoggedSpec.Out (AdversaryPort.permutation p) × E)) B α) :
    hardwiredChallenged (tableData θ) (QuantumComp₂.queryBind (AdversaryPort.permutation p) E ℓ k) =
      (IFreeM.mapLens keyLens (simulatedCall.{0} θ.2.1 p E ℓ)).bind fun _ leaf ↦
        leaf.1.symm ▸ hardwiredChallenged (tableData θ) (k ()) := by
  show QuantumComp.bind (hardwiredPermutationCall θ.2.1 p E ℓ) _ = _
  rw [hardwiredPermutationCall_eq]
  exact QuantumComp.bind_assoc _ _ _

theorem hardwiredChallenged_signing (lr : LoggedRequest) (E : QReg)
    (ℓ : A ≃ LoggedSpec.In (AdversaryPort.signing lr) × E)
    (k : SigningAnswer →
      QComp LoggedSpec (QReg.of (LoggedSpec.Out (AdversaryPort.signing lr) × E)) B α) :
    hardwiredChallenged (tableData θ) (QuantumComp₂.queryBind (AdversaryPort.signing lr) E ℓ k) =
      (hardwiredSigningAnswer (tableData θ) lr E ℓ).bind fun a ↦
        hardwiredChallenged (tableData θ) (k a) := by
  refine (IFreeM.bind_assoc _ _ _).trans (congrArg (IFreeM.bind _) ?_)
  funext u l
  obtain ⟨rfl, a⟩ := l
  rfl

variable (sch : leanSphincs.Transfer.SchemeWithWin MasterSeed PublicKey Seeded.SecretKey Message
  (Option Signature) (Message × Signature)) (sk : Seeded.SecretKey)

theorem challenged_pure (a : α) :
    challenged sch keccakStateEquiv sk (QuantumComp₂.pure a : QComp SchemeSpec A A α) =
      QuantumComp₂.pure a :=
  rfl

theorem challenged_primBind (o : LocalSig.instruments.Op A)
    (k : (b : LocalSig.instruments.Outcome o) →
      QComp SchemeSpec (LocalSig.instruments.next o b) B α) :
    challenged sch keccakStateEquiv sk (QuantumComp₂.primBind o k) =
      QuantumComp₂.primBind o fun b ↦ challenged sch keccakStateEquiv sk (k b) :=
  rfl

theorem challenged_permutation (p : PermutationPort) (E : QReg)
    (ℓ : A ≃ SchemeSpec.In (AdversaryPort.permutation p) × E)
    (k : Unit → QComp SchemeSpec (QReg.of (SchemeSpec.Out (AdversaryPort.permutation p) × E)) B α) :
    challenged sch keccakStateEquiv sk
        (QuantumComp₂.queryBind (AdversaryPort.permutation p) E ℓ k) =
      QuantumComp₂.queryBind p E ℓ fun u ↦ challenged sch keccakStateEquiv sk (k u) :=
  rfl

theorem challenged_signing (r : Message) (E : QReg)
    (ℓ : A ≃ SchemeSpec.In (AdversaryPort.signing r) × E)
    (k : Option Signature →
      QComp SchemeSpec (QReg.of (SchemeSpec.Out (AdversaryPort.signing r) × E)) B α) :
    challenged sch keccakStateEquiv sk (QuantumComp₂.queryBind (AdversaryPort.signing r) E ℓ k) =
      (signingAnswer sch keccakStateEquiv sk r E ℓ).bind fun u ↦
        challenged sch keccakStateEquiv sk (k u) := by
  refine (IFreeM.bind_assoc _ _ _).trans (congrArg (IFreeM.bind _) ?_)
  funext u l
  obtain ⟨rfl, a⟩ := l
  rfl

/-! ## The transcript's answers and programmed cells at a table -/

/-- The table at the keys `keys` with the inner permutation and the seed of `θ`. -/
def tableAt (θ : DecomposedTable) (keys : SpongeKeys RateBits CapacityBits) : DecomposedTable :=
  (keys, θ.2.1, θ.2.2)

/-- **The honest answer to a request** at a table: the signature and the digest at its
randomness. -/
def answerAt (L : HonestTable) (message : Message) : SigningAnswer :=
  (L.signature message, (L.signature message).map fun sig ↦ L.messageDigest message sig.randomness)

/-- The transcript with the table's answers beside the signatures. -/
def enrich (L : HonestTable) (plain : SigningLog Message (Option Signature)) :
    SigningLog Message SigningAnswer :=
  plain.map fun entry ↦ ⟨entry.1, answerAt L entry.1⟩

theorem enrich_append (L : HonestTable) (plain : SigningLog Message (Option Signature))
    (message : Message) (sig : Option Signature) :
    enrich L (plain ++ [⟨message, sig⟩]) = enrich L plain ++ [⟨message, answerAt L message⟩] := by
  simp [enrich]

/-- **The programmed cells after the batches of a list of messages** signed after the transcript
`log`, from the classical state `b`. -/
noncomputable def batchesFold (θ : DecomposedTable) (L : HonestTable) :
    SigningLog Message SigningAnswer → List Message → FixedRegister RateBits CapacityBits Unit →
      FixedRegister RateBits CapacityBits Unit
  | _, [], b => b
  | log, message :: rest, b =>
    batchesFold θ L (log ++ [⟨message, answerAt L message⟩]) rest
      (programFold (batchPorts θ log message (answerAt L message)) b)

/-- The programmed cells at a leaf whose transcript is `final`, for a run started after the
transcript `plain` from the classical state `b`. -/
noncomputable def afterBatches (θ : DecomposedTable) (L : HonestTable)
    (plain final : SigningLog Message (Option Signature))
    (b : FixedRegister RateBits CapacityBits Unit) : FixedRegister RateBits CapacityBits Unit :=
  batchesFold θ L (enrich L plain) ((final.drop plain.length).map fun entry ↦ entry.1) b

theorem afterBatches_self (θ : DecomposedTable) (L : HonestTable)
    (plain : SigningLog Message (Option Signature)) (b : FixedRegister RateBits CapacityBits Unit) :
    afterBatches θ L plain plain b = b := by
  simp [afterBatches, batchesFold]

theorem afterBatches_append (θ : DecomposedTable) (L : HonestTable)
    {plain final : SigningLog Message (Option Signature)} (message : Message)
    (sig : Option Signature) (hpre : plain ++ [⟨message, sig⟩] <+: final)
    (b : FixedRegister RateBits CapacityBits Unit) :
    afterBatches θ L (plain ++ [⟨message, sig⟩]) final
        (programFold (batchPorts θ (enrich L plain) message (answerAt L message)) b) =
      afterBatches θ L plain final b := by
  obtain ⟨rest, rfl⟩ := hpre
  rw [afterBatches, afterBatches, enrich_append, List.drop_left, List.append_assoc,
    List.drop_left, List.singleton_append]
  rfl

/-! ## The signing steps at fixed keys -/

variable (keys' : SpongeKeys RateBits CapacityBits)

/-- **The hardwired signing answer at fixed keys**, from the classical state `b`: the table's
answer at the keys, the batch's cells recorded. -/
theorem branch_run₂_hardwiredSigningAnswer
    (hsign : ∀ message,
      signAnswerOf (tableData θ) (evalWithAnswerFn (keccakAt keys' θ.2.1)
        (digestComputation (tableData θ).secretKey message)) =
        answerAt (decomposedTable (tableAt θ keys')) message)
    (log : SigningLog Message SigningAnswer) (r : Message) (E : QReg)
    (ℓ : A ≃ LoggedSpec.In (AdversaryPort.signing (log, r)) × E)
    (b : FixedRegister RateBits CapacityBits Unit) (a : SigningAnswer) :
    ((fixedKeysRuntime keys' ()).run₂ .instruments
        (hardwiredSigningAnswer (tableData θ) (log, r) E ℓ)).branch a ∘ₗ
      (column (fixedKeysRuntime keys' ()) b).amplifyLeft A =
      if a = answerAt (decomposedTable (tableAt θ keys')) r then
        (column (fixedKeysRuntime keys' ()) (programFold
          (batchPorts θ log r (answerAt (decomposedTable (tableAt θ keys')) r)) b)).amplifyLeft
            (QReg.of (LoggedSpec.Out (AdversaryPort.signing (log, r)) × E)) ∘ₗ
          ((SubInstrument.relabel ℓ).frame Unit).branch ()
      else 0 := by
  have hdet : DetFrom (fixedKeysRuntime keys' ()) b
      ((digestReads (B := QReg.of (LoggedSpec.Out (AdversaryPort.signing (log, r)) × E))
        (tableData θ) r).bind fun digest ↦
          (programCalls (batchPorts θ log r (signAnswerOf (tableData θ) digest))).bind fun _ ↦
            QuantumComp₂.pure (signAnswerOf (tableData θ) digest))
      (answerAt (decomposedTable (tableAt θ keys')) r)
      (programFold (batchPorts θ log r (answerAt (decomposedTable (tableAt θ keys')) r)) b) := by
    refine (detFrom_digestReads keys' (tableData θ) r b).bind ?_
    have hd : signAnswerOf (tableData θ) (evalWithAnswerFn (keccakAt keys' (tableData θ).inner)
        (digestComputation (tableData θ).secretKey r)) =
        answerAt (decomposedTable (tableAt θ keys')) r := hsign r
    dsimp only
    rw [hd]
    exact (detFrom_programCalls keys' _ b).bind (detFrom_pure _ _)
  have h1 : ((fixedKeysRuntime keys' ()).run₂ .instruments
      (hardwiredSigningAnswer (tableData θ) (log, r) E ℓ)).branch a =
      ((fixedKeysRuntime keys' ()).run₂ .instruments
        ((digestReads (B := QReg.of (LoggedSpec.Out (AdversaryPort.signing (log, r)) × E))
          (tableData θ) r).bind fun digest ↦
            (programCalls (batchPorts θ log r (signAnswerOf (tableData θ) digest))).bind fun _ ↦
              QuantumComp₂.pure (signAnswerOf (tableData θ) digest))).branch a ∘ₗ
        ((SubInstrument.relabel ℓ).frame (fixedKeysRuntime keys' ()).D).branch () := by
    rw [hardwiredSigningAnswer, tableData_batch, QuantumRuntime.run₂_act_bind,
      DSubInstrument.branch_bind_unit]
  have h2 := DSubInstrument.Intertwines.frame_amplifyLeft (SubInstrument.relabel ℓ)
    (column (fixedKeysRuntime keys' ()) b) ()
  have h3 := hdet a
  rw [h1, LinearMap.comp_assoc, h2, ← LinearMap.comp_assoc, h3]
  by_cases h : a = answerAt (decomposedTable (tableAt θ keys')) r
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, LinearMap.zero_comp]

/-- `branch_run₂_hardwiredSigningAnswer` through the column from the game's register. -/
theorem branch_run₂_hardwiredSigningAnswer'
    (hsign : ∀ message,
      signAnswerOf (tableData θ) (evalWithAnswerFn (keccakAt keys' θ.2.1)
        (digestComputation (tableData θ).secretKey message)) =
        answerAt (decomposedTable (tableAt θ keys')) message)
    (log : SigningLog Message SigningAnswer) (r : Message) (E : QReg)
    (ℓ : A ≃ LoggedSpec.In (AdversaryPort.signing (log, r)) × E)
    (b : FixedRegister RateBits CapacityBits Unit) (a : SigningAnswer) :
    ((fixedKeysRuntime keys' ()).run₂ .instruments
        (hardwiredSigningAnswer (tableData θ) (log, r) E ℓ)).branch a ∘ₗ
      (columnR keys' (spongePerm keys' θ.2.1) (toD keys' b)).amplifyLeft A =
      if a = answerAt (decomposedTable (tableAt θ keys')) r then
        (columnR keys' (spongePerm keys' θ.2.1) (toD keys' (programFold
          (batchPorts θ log r (answerAt (decomposedTable (tableAt θ keys')) r)) b))).amplifyLeft
            (QReg.of (LoggedSpec.Out (AdversaryPort.signing (log, r)) × E)) ∘ₗ
          ((SubInstrument.relabel ℓ).frame
            (permutationRuntime (spongePerm keys' θ.2.1)).D).branch ()
      else 0 :=
  branch_run₂_hardwiredSigningAnswer θ keys' hsign log r E ℓ b a

/-- The permutation case of the hardwired challenger, as a sequencing of fixed-register
programs. -/
theorem hardwiredChallenged_permutation₂ (p : PermutationPort) (E : QReg)
    (ℓ : A ≃ LoggedSpec.In (AdversaryPort.permutation p) × E)
    (k : Unit → QComp LoggedSpec (QReg.of (LoggedSpec.Out (AdversaryPort.permutation p) × E)) B α) :
    hardwiredChallenged (tableData θ)
        (QuantumComp₂.queryBind (AdversaryPort.permutation p) E ℓ k) =
      QuantumComp₂.bind (liftedCall θ.2.1 p E ℓ) fun _ ↦
        hardwiredChallenged (tableData θ) (k ()) := by
  rw [hardwiredChallenged_permutation]
  congr 1

/-- **The signer of the game at fixed keys**: the table's signature at the keys, with
certainty. -/
theorem branch_run₂_signingAnswer (r : Message) (E : QReg)
    (ℓ : A ≃ SchemeSpec.In (AdversaryPort.signing r) × E) (u : Option Signature) :
    ((permutationRuntime (spongePerm keys' θ.2.1)).run₂ .instruments
        (signingAnswer (Rpm.rpmScheme.withWin signatureLimit) keccakStateEquiv
          (decomposedTable (tableAt θ keys')).secretKey r E ℓ)).branch u =
      if u = (decomposedTable (tableAt θ keys')).signature r then
        ((SubInstrument.relabel ℓ).frame (permutationRuntime (spongePerm keys' θ.2.1)).D).branch ()
      else 0 := by
  have hc : ClassicalOn (permutationRuntime (spongePerm keys' θ.2.1))
      (((Rpm.rpmScheme.withWin signatureLimit).sign (decomposedTable (tableAt θ keys')).secretKey
        r).toQuantumAt (permutationImpl keccakStateEquiv
          (QReg.of (SchemeSpec.Out (AdversaryPort.signing r) × E))))
      (pure ((decomposedTable (tableAt θ keys')).signature r)) LinearMap.id := by
    rw [permutationImpl_eq_qrpmImpl]
    refine (classicalOn_toQuantumAt_qrpmImpl keccakStateEquiv _ _ _).congr ?_ rfl
    exact ((decomposedTable (tableAt θ keys')).simulateQ_rpmScheme_sign
      (fixedPermutationOracles _) (keccakStateEquiv.symm.permCongr (spongePerm keys' θ.2.1))
      (fun _ ↦ rfl) (spongeView_permCongr_symm _).symm _ r).trans
      (by rw [(decomposedTable (tableAt θ keys')).run_sign])
  rw [signingAnswer, QuantumRuntime.run₂_act_bind, DSubInstrument.branch_bind_unit,
    hc.branch_eq_pure u]
  by_cases h : u = (decomposedTable (tableAt θ keys')).signature r
  · rw [ite_eq_left h, ite_eq_left h, LinearMap.id_comp]
  · rw [ite_eq_right h, ite_eq_right h, LinearMap.zero_comp]

/-- **The leaves of the game's run extend the transcript it starts from**: at any other leaf, the
branch is zero. -/
theorem branch_run₂_challenged_eq_zero (φ : Equiv.Perm SpongeState)
    (sch : leanSphincs.Transfer.SchemeWithWin MasterSeed PublicKey Seeded.SecretKey Message
      (Option Signature) (Message × Signature)) (sk : Seeded.SecretKey) :
    ∀ {A B : QReg} (y : QComp SchemeSpec A B α) (plain : SigningLog Message (Option Signature))
      (a : α × SigningLog Message (Option Signature)), ¬ plain <+: a.2 →
      ((permutationRuntime φ).run₂ .instruments
        (challenged sch keccakStateEquiv sk (withSigningLogFrom plain y))).branch a = 0 := by
  intro A B y
  induction y using QuantumComp₂.inductionOn with
  | pure A a₀ =>
    intro plain a ha
    rw [show withSigningLogFrom plain (QuantumComp₂.pure a₀ : QComp SchemeSpec A A α) =
      QuantumComp₂.pure (a₀, plain) from rfl, challenged_pure, QuantumRuntime.run₂_pure]
    refine SubInstrument.branch_pure_of_ne fun h ↦ ha ?_
    rw [h]
  | primBind A B o k ih =>
    intro plain a ha
    rw [withSigningLogFrom_primBind, challenged_primBind, QuantumRuntime.run₂_primBind]
    refine LinearMap.ext fun ρ ↦ ?_
    rw [DSubInstrument.branch_bind_apply]
    simp only [ih _ plain a ha, LinearMap.zero_apply, tsum_zero]
  | queryBind A B i E ℓ k ih =>
    cases i with
    | permutation p =>
      intro plain a ha
      rw [withSigningLogFrom_permutation, challenged_permutation, QuantumRuntime.run₂_queryBind,
        DSubInstrument.branch_bind_unit, ih () plain a ha, LinearMap.zero_comp]
    | signing r =>
      intro plain a ha
      rw [withSigningLogFrom_signing, challenged_signing, QuantumRuntime.run₂_bind]
      refine LinearMap.ext fun ρ ↦ ?_
      rw [DSubInstrument.branch_bind_apply]
      simp only [ih _ _ a fun h ↦ ha ((List.prefix_append plain _).trans h), LinearMap.zero_apply,
        tsum_zero]

/-- **The hardwired challenger at fixed keys consistent with the honest cells runs as the honest
challenger of the game**, from any transcript and any classical state: through the column at the
state, the two runs intertwine, with the batches of the transcript recorded. -/
theorem intertwines_hardwiredChallenged
    (hsign : ∀ message,
      signAnswerOf (tableData θ) (evalWithAnswerFn (keccakAt keys' θ.2.1)
        (digestComputation (tableData θ).secretKey message)) =
        answerAt (decomposedTable (tableAt θ keys')) message) :
    ∀ {A B : QReg} (y : QComp SchemeSpec A B α) (plain : SigningLog Message (Option Signature))
      (b : FixedRegister RateBits CapacityBits Unit),
      DSubInstrument.Intertwines
        ((columnR keys' (spongePerm keys' θ.2.1) (toD keys' b)).amplifyLeft A)
        (fun a : α × SigningLog Message (Option Signature) ↦
          (columnR keys' (spongePerm keys' θ.2.1) (toD keys'
            (afterBatches θ (decomposedTable (tableAt θ keys')) plain a.2 b))).amplifyLeft B)
        ((permutationRuntime (spongePerm keys' θ.2.1)).run₂ .instruments
          (challenged (Rpm.rpmScheme.withWin signatureLimit) keccakStateEquiv
            (decomposedTable (tableAt θ keys')).secretKey (withSigningLogFrom plain y)))
        ((fixedKeysRuntime keys' ()).run₂ .instruments
          (hardwiredChallenged (tableData θ) (logRequests₂ (withSigningLogFrom plain y)
            (enrich (decomposedTable (tableAt θ keys')) plain)))) := by
  intro A B y
  induction y using QuantumComp₂.inductionOn with
  | pure A a₀ =>
    intro plain b
    rw [logRequests₂_withSigningLogFrom_pure, show withSigningLogFrom plain
      (QuantumComp₂.pure a₀ : QComp SchemeSpec A A α) = QuantumComp₂.pure (a₀, plain) from rfl,
      challenged_pure, hardwiredChallenged_pure, QuantumRuntime.run₂_pure,
      QuantumRuntime.run₂_pure]
    have h := DSubInstrument.Intertwines.ret (fun a : α × SigningLog Message (Option Signature) ↦
      (columnR keys' (spongePerm keys' θ.2.1) (toD keys'
        (afterBatches θ (decomposedTable (tableAt θ keys')) plain a.2 b))).amplifyLeft A)
      (a₀, plain)
    simp only [afterBatches_self] at h
    exact h
  | primBind A B o k ih =>
    intro plain b
    rw [logRequests₂_withSigningLogFrom_primBind, withSigningLogFrom_primBind, challenged_primBind,
      hardwiredChallenged_primBind, QuantumRuntime.run₂_primBind, QuantumRuntime.run₂_primBind]
    exact (DSubInstrument.Intertwines.frame_amplifyLeft (LocalSig.Interp.instruments o)
      (columnR keys' (spongePerm keys' θ.2.1) (toD keys' b))).bind fun b' ↦ ih b' plain b
  | queryBind A B i E ℓ k ih =>
    cases i with
    | permutation p =>
      intro plain b a
      rw [logRequests₂_withSigningLogFrom_permutation, withSigningLogFrom_permutation,
        challenged_permutation, hardwiredChallenged_permutation₂,
        QuantumRuntime.run₂_queryBind, QuantumRuntime.run₂_bind, DSubInstrument.branch_bind_unit,
        DSubInstrument.branch_bind_unit, LinearMap.comp_assoc, branch_run₂_liftedCall',
        ← LinearMap.comp_assoc, ih () plain b a, LinearMap.comp_assoc]
    | signing r =>
      intro plain b a
      rw [logRequests₂_withSigningLogFrom_signing, withSigningLogFrom_signing, challenged_signing,
        hardwiredChallenged_signing, QuantumRuntime.run₂_bind, QuantumRuntime.run₂_bind]
      refine LinearMap.ext fun ρ ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, DSubInstrument.branch_bind_apply,
        DSubInstrument.branch_bind_apply]
      have hF : ∀ i : SigningAnswer, ((fixedKeysRuntime keys' ()).run₂ .instruments
          (hardwiredSigningAnswer (tableData θ)
            (enrich (decomposedTable (tableAt θ keys')) plain, r) E ℓ)).branch i
              ((columnR keys' (spongePerm keys' θ.2.1) (toD keys' b)).amplifyLeft A ρ) =
          if i = answerAt (decomposedTable (tableAt θ keys')) r then
            (columnR keys' (spongePerm keys' θ.2.1) (toD keys' (programFold (batchPorts θ
              (enrich (decomposedTable (tableAt θ keys')) plain) r
              (answerAt (decomposedTable (tableAt θ keys')) r)) b))).amplifyLeft
                (QReg.of (LoggedSpec.Out (AdversaryPort.signing
                  (enrich (decomposedTable (tableAt θ keys')) plain, r)) × E))
                (((SubInstrument.relabel ℓ).frame
                  (permutationRuntime (spongePerm keys' θ.2.1)).D).branch () ρ)
          else 0 := fun i ↦ by
        have h := LinearMap.congr_fun (branch_run₂_hardwiredSigningAnswer' θ keys' hsign
          (enrich (decomposedTable (tableAt θ keys')) plain) r E ℓ b i) ρ
        rw [LinearMap.comp_apply] at h
        by_cases hi : i = answerAt (decomposedTable (tableAt θ keys')) r
        · rw [ite_eq_left hi] at h ⊢
          exact h
        · rw [ite_eq_right hi] at h ⊢
          exact h.trans (LinearMap.zero_apply ρ)
      rw [tsum_eq_single (answerAt (decomposedTable (tableAt θ keys')) r) fun i hi ↦ by
        rw [hF i, ite_eq_right hi, map_zero]]
      rw [tsum_eq_single ((decomposedTable (tableAt θ keys')).signature r) fun u hu ↦ by
        rw [branch_run₂_signingAnswer, ite_eq_right hu, LinearMap.zero_apply, map_zero]]
      rw [hF _, ite_eq_left rfl, branch_run₂_signingAnswer, ite_eq_left rfl, ← enrich_append]
      have hih := LinearMap.congr_fun (ih (answerAt (decomposedTable (tableAt θ keys')) r).1
        (plain ++ [⟨r, (answerAt (decomposedTable (tableAt θ keys')) r).1⟩])
        (programFold (batchPorts θ (enrich (decomposedTable (tableAt θ keys')) plain) r
          (answerAt (decomposedTable (tableAt θ keys')) r)) b) a)
        (((SubInstrument.relabel ℓ).frame (permutationRuntime (spongePerm keys' θ.2.1)).D).branch
          () ρ)
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hih
      rw [show (decomposedTable (tableAt θ keys')).signature r =
        (answerAt (decomposedTable (tableAt θ keys')) r).1 from rfl, hih]
      dsimp only
      by_cases hpre : plain ++ [⟨r, (answerAt (decomposedTable (tableAt θ keys')) r).1⟩] <+: a.2
      · rw [afterBatches_append θ (decomposedTable (tableAt θ keys')) r _ hpre b]
      · rw [branch_run₂_challenged_eq_zero _ _ _ _ _ a hpre, LinearMap.zero_apply, map_zero,
          map_zero]

/-! ## The game at fixed keys -/

/-- Keccak-256 at the keys is the table's Keccak-256 at the keys. -/
theorem keccakAt_eq (input : HashInput) :
    keccakAt keys' θ.2.1 input =
      pure ((decomposedTable (tableAt θ keys')).keccakValue input) := by
  rw [keccakAt, (decomposedTable (tableAt θ keys')).keccakValue_eq]
  rfl

/-- **A one-oracle computation at the keys' Keccak-256** is the table's run of the computation
lifted to the two hashes. -/
theorem run_simulateQ_keccakOnly {β : Type} (X : OracleComp HashSpec β) :
    (decomposedTable (tableAt θ keys')).run (simulateQ Rpm.keccakOnly X) =
      evalWithAnswerFn (keccakAt keys' θ.2.1) X := by
  show evalWithAnswerFn (decomposedTable (tableAt θ keys')).hashes (simulateQ Rpm.keccakOnly X) = _
  rw [evalWithAnswerFn_simulateQ]
  exact congrArg (fun f ↦ evalWithAnswerFn f X)
    (funext fun input ↦ (keccakAt_eq θ keys' input).symm)

/-- The verdict of the game's verifier at fixed keys, with the winning condition. -/
noncomputable def gameVerdict
    (run : (Message × Signature) × SigningLog Message (Option Signature)) : Bool :=
  winning run.2 run.1 && evalWithAnswerFn (keccakAt keys' θ.2.1)
    (Concrete.verify (decomposedTable θ).publicKey run.1.1 run.1.2 : OracleComp HashSpec Bool)

/-- **The hardwired game's tail at fixed keys** runs deterministically to the verdict. -/
theorem detFrom_hardwiredTail (run : (Message × Signature) × SigningLog Message (Option Signature))
    (b : FixedRegister RateBits CapacityBits Unit) :
    DetFrom (fixedKeysRuntime keys' ()) b
      ((verifyReads θ.2.1 (B := QReg.of Unit) (Memory := Unit) (decomposedTable θ).publicKey
        run.1.1 run.1.2).bind fun result ↦ QuantumComp₂.pure (winning run.2 run.1 && result.1.1))
      (gameVerdict θ keys' run) b := by
  obtain ⟨leaf, hv, hd⟩ := detFrom_verifyReads keys' θ.2.1 (decomposedTable θ).publicKey
    run.1.1 run.1.2 b
  exact hd.bind ((detFrom_pure _ _).congr (by rw [hv]; rfl))

/-- `detFrom_hardwiredTail` through the column from the game's register. -/
theorem detFrom_hardwiredTail' (run : (Message × Signature) × SigningLog Message (Option Signature))
    (b : FixedRegister RateBits CapacityBits Unit) (v : Bool) :
    ((fixedKeysRuntime keys' ()).run₂ .instruments
        ((verifyReads θ.2.1 (B := QReg.of Unit) (Memory := Unit) (decomposedTable θ).publicKey
          run.1.1 run.1.2).bind fun result ↦
            QuantumComp₂.pure (winning run.2 run.1 && result.1.1))).branch v ∘ₗ
      (columnR keys' (spongePerm keys' θ.2.1) (toD keys' b)).amplifyLeft Unit =
      if v = gameVerdict θ keys' run then
        (columnR keys' (spongePerm keys' θ.2.1) (toD keys' b)).amplifyLeft Unit else 0 := by
  have h := detFrom_hardwiredTail θ keys' run b v
  by_cases hv : v = gameVerdict θ keys' run
  · rw [ite_eq_left hv] at h ⊢
    exact h
  · rw [ite_eq_right hv] at h ⊢
    exact h

/-- **The game's tail at fixed keys** returns the same verdict with certainty. -/
theorem branch_run₂_gameTail
    (run : (Message × Signature) × SigningLog Message (Option Signature)) (v : Bool) :
    ((permutationRuntime (spongePerm keys' θ.2.1)).run₂ .instruments
        ((((Rpm.rpmScheme.withWin signatureLimit).verify (decomposedTable θ).publicKey
          run.1).toQuantumAt (permutationImpl keccakStateEquiv (QReg.of Unit))).bind fun verified ↦
            QuantumComp₂.pure ((Rpm.rpmScheme.withWin signatureLimit).winningCondition run.2 run.1
              && verified))).branch v =
      if v = gameVerdict θ keys' run then LinearMap.id else 0 := by
  have hc : ClassicalOn (permutationRuntime (spongePerm keys' θ.2.1))
      (((Rpm.rpmScheme.withWin signatureLimit).verify (decomposedTable θ).publicKey
        run.1).toQuantumAt (permutationImpl keccakStateEquiv (QReg.of Unit)))
      (pure (evalWithAnswerFn (keccakAt keys' θ.2.1)
        (Concrete.verify (decomposedTable θ).publicKey run.1.1 run.1.2 : OracleComp HashSpec Bool)))
      LinearMap.id := by
    rw [permutationImpl_eq_qrpmImpl]
    refine (classicalOn_toQuantumAt_qrpmImpl keccakStateEquiv _ _ _).congr ?_ rfl
    refine ((decomposedTable (tableAt θ keys')).simulateQ_rpmScheme_verify
      (fixedPermutationOracles _) (keccakStateEquiv.symm.permCongr (spongePerm keys' θ.2.1))
      (fun _ ↦ rfl) (spongeView_permCongr_symm _).symm _ run.1.1 run.1.2).trans ?_
    rw [run_simulateQ_keccakOnly]
  have hc' := hc.bind_id fun verified ↦ classicalOn_pure (B := QReg.of Unit)
    (spec := qrpmSpec SpongeState)
    ((Rpm.rpmScheme.withWin signatureLimit).winningCondition run.2 run.1 && verified)
  rw [pure_bind] at hc'
  exact hc'.branch_eq_pure v

open scoped Classical in
/-- **Key generation of the game at fixed keys** returns the table's keys with certainty. -/
theorem branch_run₂_generateKeys (keys : PublicKey × Seeded.SecretKey) :
    ((permutationRuntime (spongePerm keys' θ.2.1)).run₂ .instruments
        (((Rpm.rpmScheme.withWin signatureLimit).generateKeys θ.2.2).toQuantumAt
          (permutationImpl keccakStateEquiv (QReg.of Unit)))).branch keys =
      if keys = ((decomposedTable (tableAt θ keys')).publicKey,
          (decomposedTable (tableAt θ keys')).secretKey) then LinearMap.id else 0 := by
  have hc : ClassicalOn (permutationRuntime (spongePerm keys' θ.2.1))
      (((Rpm.rpmScheme.withWin signatureLimit).generateKeys θ.2.2).toQuantumAt
        (permutationImpl keccakStateEquiv (QReg.of Unit)))
      (pure ((decomposedTable (tableAt θ keys')).publicKey,
        (decomposedTable (tableAt θ keys')).secretKey)) LinearMap.id := by
    rw [permutationImpl_eq_qrpmImpl]
    refine (classicalOn_toQuantumAt_qrpmImpl keccakStateEquiv _ _ _).congr ?_ rfl
    exact ((decomposedTable (tableAt θ keys')).simulateQ_rpmScheme_generateKeys
      (fixedPermutationOracles _) (keccakStateEquiv.symm.permCongr (spongePerm keys' θ.2.1))
      (fun _ ↦ rfl) (spongeView_permCongr_symm _).symm θ.2.2).trans
      (congrArg pure (decomposedTable (tableAt θ keys')).run_keygenFromSeed)
  exact hc.branch_eq_pure keys

/-- The initial classical state: no programmed cell. -/
def initialState : FixedRegister RateBits CapacityBits Unit :=
  (emptyHardwiredCells RateBits CapacityBits, ())

/-- The initial state of the fixed-keys runtime's register. -/
def initialD : (fixedKeysRuntime keys' ()).D := (emptyHardwiredCells RateBits CapacityBits, ())

theorem toD_initialState : toD keys' initialState = initialD keys' := rfl

/-- The column at the initial state sends the game's initial register to the fixed-keys
runtime's. -/
theorem columnR_amplifyLeft_init :
    (columnR keys' (spongePerm keys' θ.2.1) (initialD keys')).amplifyLeft Unit
        ((SubState.basis ()).matrix ⊗ₖ (permutationRuntime (spongePerm keys' θ.2.1)).init.matrix) =
      (SubState.basis ()).matrix ⊗ₖ (fixedKeysRuntime keys' ()).init.matrix := by
  rw [MatrixMap.amplifyLeft_kronecker, columnR]
  exact congrArg _ (conj_basisMatrix_single (fun _ ↦ initialD keys') ())

/-- The column at any state preserves the trace. -/
theorem trace_columnR_amplifyLeft (d : (fixedKeysRuntime keys' ()).D) {B : Type} [Fintype B]
    (N : Matrix (B × (permutationRuntime (spongePerm keys' θ.2.1)).D)
      (B × (permutationRuntime (spongePerm keys' θ.2.1)).D) ℂ) :
    ((columnR keys' (spongePerm keys' θ.2.1) d).amplifyLeft B N).trace = N.trace := by
  have : Subsingleton (permutationRuntime (spongePerm keys' θ.2.1)).D :=
    inferInstanceAs (Subsingleton Unit)
  have h := MatrixMap.sum_trace_amplifyLeft_conj (Ω := Unit)
    (fun _ ↦ basisMatrix fun _ : (permutationRuntime (spongePerm keys' θ.2.1)).D ↦ d)
    (by rw [Fintype.sum_unique]
        exact conjTranspose_basisMatrix_mul_self fun _ _ _ ↦ Subsingleton.elim _ _) N
  rw [Fintype.sum_unique] at h
  exact h

/-- The real trace of a branch of a sequence is the sum of the real traces of the continuations'
branches after the first step's. -/
theorem trace_re_branch_bind {A : Type} [Fintype A] {ι κ : Type} {B : ι → Type} {C : κ → Type}
    [∀ i, Fintype (B i)] [∀ c, Fintype (C c)] (p : DSubInstrument A ι B)
    (k : (i : ι) → DSubInstrument (B i) κ C) (c : κ) (ρ : Matrix A A ℂ) :
    ((p.bind k).branch c ρ).trace.re = ∑' i, ((k i).branch c (p.branch i ρ)).trace.re := by
  rw [DSubInstrument.branch_bind]
  exact MatrixMap.trace_re_familyBind_apply p.isCPTNIFamily (fun i ↦ (k i).isCPTNIFamily) c ρ

/-- **The hardwired game at fixed keys consistent with the honest cells is the game of
`Quantum/Game.lean` at the keys' decomposed permutation.** -/
theorem evalDistMap_hardwiredGame_fixedKeys
    (hsign : ∀ message,
      signAnswerOf (tableData θ) (evalWithAnswerFn (keccakAt keys' θ.2.1)
        (digestComputation (tableData θ).secretKey message)) =
        answerAt (decomposedTable (tableAt θ keys')) message)
    (hpk : (decomposedTable (tableAt θ keys')).publicKey = (decomposedTable θ).publicKey)
    (A : SchemeAdversary) :
    (fixedKeysRuntime keys' ()).evalDistMap .instruments (hardwiredGame (tableData θ) A)
        (SubState.basis ()) (fun p ↦ p.2.2) =
      (permutationRuntime (spongePerm keys' θ.2.1)).evalDistMap .instruments
        (game (Rpm.rpmScheme.withWin signatureLimit) keccakStateEquiv θ.2.2 A)
        (SubState.basis ()) (fun p ↦ p.2.2) := by
  have htrace : ∀ v : Bool,
      (((fixedKeysRuntime keys' ()).run₂ .instruments (hardwiredGame (tableData θ) A)).branch v
        ((SubState.basis ()).matrix ⊗ₖ (fixedKeysRuntime keys' ()).init.matrix)).trace.re =
      (((permutationRuntime (spongePerm keys' θ.2.1)).run₂ .instruments
        (game (Rpm.rpmScheme.withWin signatureLimit) keccakStateEquiv θ.2.2 A)).branch v
        ((SubState.basis ()).matrix ⊗ₖ
          (permutationRuntime (spongePerm keys' θ.2.1)).init.matrix)).trace.re := by
    intro v
    rw [hardwiredGame, tableData_inner, tableData_publicKey, game, QuantumRuntime.run₂_bind,
      QuantumRuntime.run₂_bind,
      trace_re_branch_bind, trace_re_branch_bind,
      tsum_eq_single ((decomposedTable (tableAt θ keys')).publicKey,
        (decomposedTable (tableAt θ keys')).secretKey) fun keys hk ↦ by
          rw [branch_run₂_generateKeys θ keys' keys, ite_eq_right hk, LinearMap.zero_apply,
            map_zero, Matrix.trace_zero, Complex.zero_re],
      branch_run₂_generateKeys θ keys' _, ite_eq_left rfl, LinearMap.id_apply,
      QuantumRuntime.run₂_bind, trace_re_branch_bind, ← columnR_amplifyLeft_init θ keys', hpk]
    dsimp only
    refine tsum_congr fun run ↦ ?_
    have hch : (((fixedKeysRuntime keys' ()).run₂ .instruments
        (hardwiredChallenged (tableData θ)
          (logRequests (withSigningLog (A (decomposedTable θ).publicKey)) []))).branch run
            ((columnR keys' (spongePerm keys' θ.2.1) (initialD keys')).amplifyLeft
            Unit ((SubState.basis ()).matrix ⊗ₖ
              (permutationRuntime (spongePerm keys' θ.2.1)).init.matrix))) =
        (columnR keys' (spongePerm keys' θ.2.1) (toD keys'
          (afterBatches θ (decomposedTable (tableAt θ keys')) [] run.2 initialState))).amplifyLeft
          Unit (((permutationRuntime (spongePerm keys' θ.2.1)).run₂ .instruments
            (challenged (Rpm.rpmScheme.withWin signatureLimit) keccakStateEquiv
              (decomposedTable (tableAt θ keys')).secretKey
              (withSigningLog (A (decomposedTable θ).publicKey)))).branch run
            ((SubState.basis ()).matrix ⊗ₖ
              (permutationRuntime (spongePerm keys' θ.2.1)).init.matrix)) := by
      have h := LinearMap.congr_fun (intertwines_hardwiredChallenged θ keys' hsign
        (A (decomposedTable θ).publicKey) [] initialState run)
        ((SubState.basis ()).matrix ⊗ₖ (permutationRuntime (spongePerm keys' θ.2.1)).init.matrix)
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
      exact h
    rw [hch]
    have hF := LinearMap.congr_fun (detFrom_hardwiredTail' θ keys' run
      (afterBatches θ (decomposedTable (tableAt θ keys')) [] run.2 initialState) v)
      (((permutationRuntime (spongePerm keys' θ.2.1)).run₂ .instruments
        (challenged (Rpm.rpmScheme.withWin signatureLimit) keccakStateEquiv
          (decomposedTable (tableAt θ keys')).secretKey
          (withSigningLog (A (decomposedTable θ).publicKey)))).branch run
        ((SubState.basis ()).matrix ⊗ₖ (permutationRuntime (spongePerm keys' θ.2.1)).init.matrix))
    rw [LinearMap.comp_apply] at hF
    have hR := LinearMap.congr_fun (branch_run₂_gameTail θ keys' run v)
      (((permutationRuntime (spongePerm keys' θ.2.1)).run₂ .instruments
        (challenged (Rpm.rpmScheme.withWin signatureLimit) keccakStateEquiv
          (decomposedTable (tableAt θ keys')).secretKey
          (withSigningLog (A (decomposedTable θ).publicKey)))).branch run
        ((SubState.basis ()).matrix ⊗ₖ (permutationRuntime (spongePerm keys' θ.2.1)).init.matrix))
    rw [hF, hR]
    by_cases h : v = gameVerdict θ keys' run
    · rw [ite_eq_left h, ite_eq_left h, LinearMap.id_apply, trace_columnR_amplifyLeft]
    · rw [ite_eq_right h, ite_eq_right h, LinearMap.zero_apply, LinearMap.zero_apply,
        Matrix.trace_zero, Matrix.trace_zero]
  refine (QuantumRuntime.evalDist₂_map_eq_evalDistMap (R := fixedKeysRuntime keys' ())
    .instruments id (hardwiredGame (tableData θ) A) (SubState.basis ())).symm.trans ?_
  refine Eq.trans ?_ (QuantumRuntime.evalDist₂_map_eq_evalDistMap
    (R := permutationRuntime (spongePerm keys' θ.2.1)) .instruments id
    (game (Rpm.rpmScheme.withWin signatureLimit) keccakStateEquiv θ.2.2 A) (SubState.basis ()))
  rw [QuantumRuntime.evalDist₂, QuantumRuntime.evalDist₂, QuantumRuntime.run₂_map,
    QuantumRuntime.run₂_map, DSubInstrument.outcomeMeasure_map, DSubInstrument.outcomeMeasure_map]
  exact congrArg MeasureTheory.Measure.sum (funext fun v ↦ by
    rw [SubState.matrix_prod, SubState.matrix_prod, htrace v])

/-- **Keys consistent with the honest log give the table's decomposed permutation at every
honest round.** -/
theorem spongePerm_eq_of_consistent (hcons : ConsistentKeys keys' (honestLog θ).toSpongeDatabases)
    {x : SpongeState} (hx : x ∈ honestRoundSet (decomposedTable θ)) :
    spongePerm keys' θ.2.1 x = spongePerm θ.1 θ.2.1 x := by
  obtain ⟨⟨hIn, hOut⟩, hRate⟩ := holdsFullRound_cellsOf (keys := θ.1) (π := θ.2.1) hx
  have h1 := (hcons.1 _ _ hIn).symm
  have h2 := (hcons.2.1 _ _ hOut).symm
  have h3 := (hcons.2.2 _ _ hRate).symm
  unfold roundPair at h2 h3
  rw [spongePerm_apply, spongePerm_apply, h1, h2, h3]

/-- The honest hashes agree at keys consistent with the honest log. -/
theorem hashes_eq_of_consistent (hcons : ConsistentKeys keys' (honestLog θ).toSpongeDatabases)
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (decomposedTable θ).hashes (honestCallsOf (decomposedTable θ).seed)) :
    (decomposedTable (tableAt θ keys')).hashes t = (decomposedTable θ).hashes t :=
  viewHashes_eq_of_agree (spongePerm θ.1 θ.2.1) (spongePerm keys' θ.2.1) t fun _ hx ↦
    spongePerm_eq_of_consistent θ keys' hcons ⟨t, ht, hx⟩

/-- The honest calls make the same queries at consistent keys. -/
theorem queries_honestCallsOf_eq_of_consistent
    (hcons : ConsistentKeys keys' (honestLog θ).toSpongeDatabases) :
    queries (decomposedTable (tableAt θ keys')).hashes (honestCallsOf θ.2.2) =
      queries (decomposedTable θ).hashes (honestCallsOf θ.2.2) :=
  queries_eq_of_forall_mem_queries _ _ _ fun _ ht ↦ hashes_eq_of_consistent θ keys' hcons ht

/-- The queries of key generation are honest queries. -/
theorem mem_queries_honestCallsOf_of_keygen (L : HonestTable) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.keygenFromSeed L.seed : OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (honestCallsOf L.seed) := by
  unfold honestCallsOf
  rw [queries_bind]
  exact List.mem_append_left _ ht

/-- The queries of the signer's message-independent calls at the honest key are honest
queries. -/
theorem mem_queries_honestCallsOf_of_signerCalls (L : HonestTable) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (signerCalls L.secretKey)) :
    t ∈ queries L.hashes (honestCallsOf L.seed) := by
  unfold honestCallsOf
  rw [queries_bind]
  refine List.mem_append_right _ ?_
  have h : (simulateQ L.hashes (Seeded.keygenFromSeed L.seed : OracleComp SchemeHashSpec _)).run =
      (L.publicKey, L.secretKey) := L.run_keygenFromSeed
  rw [h]
  exact ht

/-- **Key generation at consistent keys** gives the table's keys. -/
theorem keys_eq_of_consistent (hcons : ConsistentKeys keys' (honestLog θ).toSpongeDatabases) :
    (decomposedTable (tableAt θ keys')).publicKey = (decomposedTable θ).publicKey ∧
      (decomposedTable (tableAt θ keys')).secretKey = (decomposedTable θ).secretKey := by
  have h : (decomposedTable (tableAt θ keys')).run
      (Seeded.keygenFromSeed θ.2.2 : OracleComp SchemeHashSpec _) =
      (decomposedTable θ).run (Seeded.keygenFromSeed θ.2.2) := by
    unfold SeededHashes.run
    rw [simulateQ_eq_of_forall_mem_queries (decomposedTable θ).hashes
      (decomposedTable (tableAt θ keys')).hashes
      (Seeded.keygenFromSeed θ.2.2 : OracleComp SchemeHashSpec _) fun t ht ↦
        hashes_eq_of_consistent θ keys' hcons
          (mem_queries_honestCallsOf_of_keygen (decomposedTable θ) ht)]
  have h' : ((decomposedTable (tableAt θ keys')).publicKey,
      (decomposedTable (tableAt θ keys')).secretKey) =
      ((decomposedTable θ).publicKey, (decomposedTable θ).secretKey) :=
    (decomposedTable (tableAt θ keys')).run_keygenFromSeed.symm.trans
      (h.trans (decomposedTable θ).run_keygenFromSeed)
  exact Prod.mk.inj h'

/-- **A query of the answer phase at the honest key is an honest query**, at a landed index: the
FORS opening and the layers are among the index's calls. -/
theorem mem_queries_honestCallsOf_of_answerPhase (L : HonestTable)
    (digest : Randomness × MessageDigest) (hland : Landed (Concrete.digestIndex digest.2))
    {t : SchemeHashSpec.Domain} (ht : t ∈ queries L.hashes (answerPhase L.secretKey digest)) :
    t ∈ queries L.hashes (honestCallsOf L.seed) := by
  refine mem_queries_honestCallsOf_of_signerCalls L
    (mem_queries_signerCalls_of_landed _ _ hland ?_)
  simp only [answerPhase, queries_bind, List.mem_append] at ht
  rcases ht with ht | ht | ht
  · exact mem_queries_indexCalls_of_forsOpen _ L.secretKey _ _ ht
  · exact mem_queries_indexCalls_of_layers _ L.secretKey _ ht
  · exfalso
    rcases hlayers : (simulateQ L.hashes (Concrete.sequenceLayers fun lay ↦
        Seeded.signLayer L.secretKey (Concrete.digestIndex digest.2) lay :
      OracleComp SchemeHashSpec _)).run with _ | layers
    · rw [hlayers] at ht
      exact absurd ht (by simp [queries_pure])
    · rw [hlayers] at ht
      exact absurd ht (by simp [queries_pure])

/-- **The digest through the keys' Keccak-256 at consistent keys is the table's landing** at the
keys: the digest phase reads only outside the honest data. -/
theorem evalWithAnswerFn_digestComputation_eq
    (hcons : ConsistentKeys keys' (honestLog θ).toSpongeDatabases) (message : Message) :
    evalWithAnswerFn (keccakAt keys' θ.2.1) (digestComputation (tableData θ).secretKey message) =
      ((decomposedTable (tableAt θ keys')).landing message).map fun landed ↦
        (landed.1, (decomposedTable (tableAt θ keys')).messageDigest message landed.1) := by
  have hsk := (keys_eq_of_consistent θ keys' hcons).2
  rw [digestComputation, tableData_secretKey, digestPhase_unseeded, ← hsk,
    evalWithAnswerFn_simulateQ]
  have hagree : ∀ t ∈ queries (decomposedTable (tableAt θ keys')).hashes
      (digestPhase (decomposedTable (tableAt θ keys')).secretKey message),
      (fun t ↦ evalWithAnswerFn (keccakAt keys' θ.2.1)
        (splitImpl (fun input ↦ liftM (HashSpec.query input)) (fun _ _ ↦ 0) t)) t =
        (decomposedTable (tableAt θ keys')).hashes t := by
    intro t ht
    rcases mem_queries_digestPhase _ message ht with rfl | ⟨randomness, rfl⟩
    · show evalWithAnswerFn (keccakAt keys' θ.2.1) (liftM (HashSpec.query _)) = _
      rw [evalWithAnswerFn_liftM_query, keccakAt_eq]
      rfl
    · show evalWithAnswerFn (keccakAt keys' θ.2.1) (liftM (HashSpec.query _)) = _
      rw [evalWithAnswerFn_liftM_query, keccakAt_eq]
      rfl
  rw [show evalWithAnswerFn (fun t ↦ evalWithAnswerFn (keccakAt keys' θ.2.1)
      (splitImpl (fun input ↦ liftM (HashSpec.query input)) (fun _ _ ↦ 0) t))
      (digestPhase (decomposedTable (tableAt θ keys')).secretKey message) =
      (decomposedTable (tableAt θ keys')).run
        (digestPhase (decomposedTable (tableAt θ keys')).secretKey message) from
    simulateQ_eq_of_forall_mem_queries (decomposedTable (tableAt θ keys')).hashes _ _ hagree,
    run_digestPhase]

/-- **The answer phase with the honest answers at consistent keys runs as at the table of the
keys**, at a landed index: every call is an honest call, in the pool or the SHAKE list, with the
same value at the keys. -/
theorem answerValue_tableData_eq
    (hcons : ConsistentKeys keys' (honestLog θ).toSpongeDatabases)
    (digest : Randomness × MessageDigest) (hland : Landed (Concrete.digestIndex digest.2)) :
    answerValue (tableData θ) digest =
      (decomposedTable (tableAt θ keys')).run
        (answerPhase (decomposedTable (tableAt θ keys')).secretKey digest) := by
  have hsk := (keys_eq_of_consistent θ keys' hcons).2
  rw [answerValue_tableData, ← hsk, evalWithAnswerFn_simulateQ]
  refine simulateQ_eq_of_forall_mem_queries (decomposedTable (tableAt θ keys')).hashes _ _
    fun t ht ↦ ?_
  · have hmem := queries_honestCallsOf_eq_of_consistent θ keys' hcons ▸
      mem_queries_honestCallsOf_of_answerPhase _ digest hland ht
    cases t with
    | inl input =>
      have hpool : input ∈ honestPool (decomposedTable θ) :=
        List.mem_filterMap.2 ⟨.inl input, hmem, rfl⟩
      show evalWithAnswerFn (fun _ : HashSpec.Domain ↦ (pure (0 : HashOutput) : Id _))
        (poolKeccak (honestValues (decomposedTable θ)) input) = _
      rw [poolKeccak_honestValues _ hpool, evalWithAnswerFn_pure,
        hashes_eq_of_consistent θ keys' hcons hmem]
      rfl
    | inr call =>
      show evalWithAnswerFn (fun _ : HashSpec.Domain ↦ (pure (0 : HashOutput) : Id _))
        (pure (listShake (honestShakes (decomposedTable θ)) call.1 call.2)) = _
      rw [evalWithAnswerFn_pure, listShake_honestShakes (decomposedTable θ) hmem,
        hashes_eq_of_consistent θ keys' hcons hmem]
      rfl

/-- **The signing answer of the signer through the read ports at consistent keys is the table's
answer at the keys**: the digest is the table's landing, the answer phase the table's signature. -/
theorem signAnswerOf_tableData_eq
    (hcons : ConsistentKeys keys' (honestLog θ).toSpongeDatabases) (message : Message) :
    signAnswerOf (tableData θ) (evalWithAnswerFn (keccakAt keys' θ.2.1)
      (digestComputation (tableData θ).secretKey message)) =
      answerAt (decomposedTable (tableAt θ keys')) message := by
  rw [evalWithAnswerFn_digestComputation_eq θ keys' hcons message, answerAt,
    signature_eq_run_answerPhase]
  rcases hland : (decomposedTable (tableAt θ keys')).landing message with _ | landed
  · rfl
  simp only [Option.map_some]
  have hlanded : Landed (Concrete.digestIndex
      ((decomposedTable (tableAt θ keys')).messageDigest message landed.1)) :=
    (decomposedTable (tableAt θ keys')).landed_of_walkSearch' message digestAttemptLimit _ hland
  have hans := answerValue_tableData_eq θ keys' hcons
    (landed.1, (decomposedTable (tableAt θ keys')).messageDigest message landed.1) hlanded
  rcases hrun : (decomposedTable (tableAt θ keys')).run (answerPhase
      (decomposedTable (tableAt θ keys')).secretKey
      (landed.1, (decomposedTable (tableAt θ keys')).messageDigest message landed.1)) with _ | sig
  · rw [hrun] at hans
    simp only [signAnswerOf, hans, Option.map_none]
  · rw [hrun] at hans
    simp only [signAnswerOf, hans, Option.map_some, randomness_of_run_answerPhase _ _ hrun]

/-- **The hardwired game at keys consistent with the honest cells is the game of
`Quantum/Game.lean` at the keys' decomposed permutation**: the hypotheses of
`evalDistMap_hardwiredGame_fixedKeys` discharged by the agreement of the honest values. -/
theorem evalDistMap_hardwiredGame_eq_game
    (hcons : ConsistentKeys keys' (honestLog θ).toSpongeDatabases) (A : SchemeAdversary) :
    (fixedKeysRuntime keys' ()).evalDistMap .instruments (hardwiredGame (tableData θ) A)
        (SubState.basis ()) (fun p ↦ p.2.2) =
      (permutationRuntime (spongePerm keys' θ.2.1)).evalDistMap .instruments
        (game (Rpm.rpmScheme.withWin signatureLimit) keccakStateEquiv θ.2.2 A)
        (SubState.basis ()) (fun p ↦ p.2.2) :=
  evalDistMap_hardwiredGame_fixedKeys θ keys'
    (signAnswerOf_tableData_eq θ keys' hcons) (keys_eq_of_consistent θ keys' hcons).1 A

end SufCma

end leanSphincs.Quantum

end
