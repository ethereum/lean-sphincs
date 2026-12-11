module

public import Quantum.Game
public import Quantum.VerifierReads
public import Quantum.SpongeSimulation
public import Quantum.HardwiredRounds
public import Quantum.HonestDisclosure
public import Quantum.SignerCalls
public import Proof.Transfer.StatementGame

@[expose] public section

/-!
# The SUF-CMA game against the hardwired challenger

Slice S7 of `quantum-security/qrpm-design.md` (§3.3, §3.4, §3.8), part 1: the game of
`Quantum/Game.lean` rebuilt over the hardwired runtime (`Quantum/HardwiredRuntime.lean`), the
design note's G3 and G4 played by one program. The adversary is the adversary of
`Quantum/Game.lean`, unchanged; the challenger is built directly over it, as a command
substitution like `SufCma.challenge`:

* **The transcript-carrying adversary.** `logRequests`: the adversary's program with every
  signing request carrying the transcript before it (`LoggedRequest`), the same commands
  otherwise; the challenger reads the disclosure schedule off the transcript. The transcript's
  answers (`SigningAnswer`) carry, beside the signature, the message digest at its randomness,
  the landing the challenger discloses.
* **The adversary's permutation calls** are simulated by the three key tables of the
  decomposition (`simulatedCallTree`, `Quantum/SpongeSimulation.lean`) at the table's inner
  permutation, lifted to the sponge ports of the hardwired signature (`keyLens`,
  `hardwiredPermutationCall`).
* **The honest data** (`HardwiredData`): the challenger is a program of a package of honest
  data, the keys, the honest Keccak-256 inputs with their values (`pool`), the honest SHAKE256
  calls with their values (`shakes`), the inner permutation and the disclosure batches
  (`batch`). `tableData θ` reads the package off a decomposed table; the ideal game of the later
  parts reads it off the coins of the honest cells instead, so that the two challengers are one
  program of the package.
* **The signing requests** are answered in three steps: the signer's digest phase run through
  the read ports (`digestReads`, by `readEval` of `Quantum/VerifierReads.lean`) from an empty
  cache, the program calls of the request's disclosure batch, and the answer. The
  specification's signer is its digest phase, the randomizer and the walk to a kept index with
  the digest at the landing, then its answer phase at the digest, the FORS opening and the
  layers' signatures (`digestPhase`, `answerPhase`, `sign_eq_phases`). The digest phase is a
  function of `SK.prf`, the parameter and the root alone and makes Keccak-256 calls only, left
  as queries that the read ports answer (`digestComputation`; the design note's §3.3: the
  searches are classical read ports; decided 2026-12-10, the walk's digest cells stay read
  cells). The answer is the answer phase at the package's secret key with its calls answered off
  the package (`answerValue`, `signAnswerOf`, `honestAnswers`): a Keccak-256 call at an input of
  the pool by the pool's value, without a call (`poolKeccak`), a SHAKE256 call by the list's
  value at the input without its seed (`listShake`, `unseed`), the signer running at the secret
  key with the seed `0` (`unseeded`); the honest data answer every call of the answer phase, so
  the answer is computed from the data without a read, and it comes after the batch of the
  cells it discloses (decided 2026-12-11: the agreement of the ideal game's runs at hidden coins
  agreeing on the disclosed coins asks that the leaves of the signer's reads be public). At
  `tableData θ` the pool is
  the honest pool (`honestPool`, the Keccak-256 inputs of the message-independent computation
  `honestCallsOf` of `Quantum/SignerCalls.lean`) with the table's values (`honestValues`) and the
  list the honest SHAKE256 calls with the table's values (`honestShakes`). Then the **program
  calls** of the request's disclosure batch (`programCalls`), at `tableData θ` the cells of the
  rounds of every honest input that the transcript so far did not make public and the transcript
  with this answer does (`batchInputs`, read off `Public` and the positions the answers' landings
  disclose, `disclosedAt`, `disclosedLog`, the schedule of §3.4; the encoding calls of a key at
  every counter it tried are public once its message is, `EncodingInput`,
  `keyMessagePosition`). Nothing is programmed at key generation.
* **The game** (`hardwiredGame Δ A`): the public key of the package, the adversary against the
  hardwired challenger with its transcript kept, the verification of the forgery through the
  read ports (`verifyReads`, `Quantum/VerifierReads.lean`) at the package's inner permutation,
  and the winning condition of the classical statement's game on the transcript.

The budgets: `isChargeBound_logRequests`, the transcript changes no budget;
`isChargeBound_programCalls`, a batch costs its length in program calls;
`isChargeBound_digestReads_classical`, a signing request costs three read calls per Keccak-256
round of the signer's digest phase.

**Status.** This file defines the game and its budgets. The comparison with the game of
`Quantum/Game.lean` (the decomposition, the compressed oracle, the honest cells hardwired) and
the hybrid to the programmed runtime are later parts. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open IPFunctor OracleComp OracleSpec Quantum
open leanSphincs.Keccak (padFirst)
open leanSphincs.Concrete (treeIndexAt leafIndexAt digestIndex digestLeaves)

universe u v

namespace leanSphincs.Quantum.SufCma

open leanSphincs.Model

variable [Params]

/-! ## The transcript-carrying adversary -/

/-- **The answer to a signing request**: the signature and, when the walk landed, the message
digest at its randomness (`none` otherwise); the challenger reads the disclosure batch off the
digest's index and leaves. -/
abbrev SigningAnswer : Type := Option Signature × Option MessageDigest

/-- A signing request with the transcript before it. -/
abbrev LoggedRequest : Type := SigningLog Message SigningAnswer × Message

/-- The adversary's signature with the transcript on the signing ports and the digest beside
the signature in the answers. -/
abbrev LoggedSpec : QuantumOracleSpec.{0, 0} :=
  adversarySpec LoggedRequest SigningAnswer SpongeState

/-- The adversary's signature of `Quantum/Game.lean` at leanSphincs's types. -/
abbrev SchemeSpec : QuantumOracleSpec.{0, 0} :=
  adversarySpec Message (Option Signature) SpongeState

/-- **The adversary's program with every signing request carrying the transcript before it**:
the same commands, the signing port `.signing r` after the transcript `log` becoming
`.signing (log, r)`, the adversary continuing with the signature of the answer, and the
transcript extended by the request and its answer. -/
def logRequests {L : LocalSig.{u, v}} {X : QReg → Type} :
    {A : QReg} → QuantumComp L SchemeSpec X A → SigningLog Message SigningAnswer →
      QuantumComp L LoggedSpec X A
  | _, .pure x, _ => .pure x
  | _, .liftBind (.prim o) next, log => .liftBind (.prim o) fun b ↦ logRequests (next b) log
  | _, .liftBind (.query (.permutation p) E ℓ) next, log =>
    .liftBind (.query (.permutation p) E ℓ) fun b ↦ logRequests (next b) log
  | _, .liftBind (.query (.signing r) E ℓ) next, log =>
    .liftBind (.query (.signing (log, r)) E ℓ) fun b ↦
      logRequests (next (ULift.up b.down.1)) (log ++ [⟨r, b.down⟩])

/-- The charge of a command of the transcript-carrying program, read off the original ports. -/
def loggedCharge (c : AdversaryPort Message → ℕ) : AdversaryPort LoggedRequest → ℕ
  | .permutation p => c (.permutation p)
  | .signing lr => c (.signing lr.2)

/-- **The transcript changes no budget**: a charge on the ports of the original program bounds
the transcript-carrying program by the same number. -/
theorem isChargeBound_logRequests {L : LocalSig.{u, v}} {X : QReg → Type}
    (c : AdversaryPort Message → ℕ) :
    ∀ {A : QReg} (x : QuantumComp L SchemeSpec X A) (log : SigningLog Message SigningAnswer)
      {n : ℕ}, IFreeM.IsChargeBound x (cmdCharge c) n →
      IFreeM.IsChargeBound (logRequests x log) (cmdCharge (loggedCharge c)) n
  | _, .pure _, _, _, _ => IFreeM.isChargeBound_pure _ _
  | _, .liftBind (.prim o) next, log, n, h => by
    rw [logRequests]
    have h' := (IFreeM.isChargeBound_liftBind_iff (P := QuantumComp.toIPFunctor L SchemeSpec)
      (X := X) (c := cmdCharge c) (.prim o) next n).1 h
    exact (IFreeM.isChargeBound_liftBind_iff (P := QuantumComp.toIPFunctor L LoggedSpec)
      (X := X) (c := cmdCharge (loggedCharge c)) (.prim o) _ n).2
      ⟨h'.1, fun b ↦ isChargeBound_logRequests c (next b) log (h'.2 b)⟩
  | _, .liftBind (.query (.permutation p) E ℓ) next, log, n, h => by
    rw [logRequests]
    have h' := (IFreeM.isChargeBound_liftBind_iff (P := QuantumComp.toIPFunctor L SchemeSpec)
      (X := X) (c := cmdCharge c) (.query (.permutation p) E ℓ) next n).1 h
    exact (IFreeM.isChargeBound_liftBind_iff (P := QuantumComp.toIPFunctor L LoggedSpec)
      (X := X) (c := cmdCharge (loggedCharge c)) (.query (.permutation p) E ℓ) _ n).2
      ⟨h'.1, fun b ↦ isChargeBound_logRequests c (next b) log (h'.2 b)⟩
  | _, .liftBind (.query (.signing r) E ℓ) next, log, n, h => by
    rw [logRequests]
    have h' := (IFreeM.isChargeBound_liftBind_iff (P := QuantumComp.toIPFunctor L SchemeSpec)
      (X := X) (c := cmdCharge c) (.query (.signing r) E ℓ) next n).1 h
    exact (IFreeM.isChargeBound_liftBind_iff (P := QuantumComp.toIPFunctor L LoggedSpec)
      (X := X) (c := cmdCharge (loggedCharge c)) (.query (.signing (log, r)) E ℓ) _ n).2
      ⟨h'.1, fun b ↦ isChargeBound_logRequests c (next _) _ (h'.2 _)⟩

/-! ## The hardwired signature -/

/-- The hardwired signature at leanSphincs's sponge state, with no memory. -/
abbrev HardwiredSpec : QuantumOracleSpec.{0, 0} := hardwiredSpec RateBits CapacityBits Unit

/-- A sponge call costs one, a read or program call nothing: the quantum calls. -/
def quantumCharge (port : HardwiredSpec.Port) : ℕ := if hardwiredIsClassical port then 0 else 1

/-- A read or program call costs one, a sponge call nothing: the classical calls. -/
def classicalCharge (port : HardwiredSpec.Port) : ℕ := if hardwiredIsClassical port then 1 else 0

/-- The key ports as the sponge ports of the hardwired signature. -/
def keyLens :
    IPFunctor.Lens
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} (spongeKeySpec RateBits CapacityBits))
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} HardwiredSpec) where
  toFunA _
    | .prim o => .prim o
    | .query port remainder split => .query (.inl (.inl port)) remainder split
  toFunB _ c := by cases c <;> exact id
  src_eq _ c _ := by cases c <;> rfl

/-- **A permutation call of the adversary**, simulated by the key tables at the inner
permutation `π` and lifted to the sponge ports. -/
noncomputable def hardwiredPermutationCall (π : Equiv.Perm SpongeState) (p : PermutationPort)
    (E : QReg) {A : QReg} (ℓ : A ≃ LoggedSpec.In (.permutation p) × E) :
    QuantumComp LocalSig.instruments.{0} HardwiredSpec
      (fun t ↦ Subtype fun _ : ULift.{0} (LoggedSpec.Result (.permutation p)) ↦
        QReg.of (LoggedSpec.Out (.permutation p) × E) = t) A :=
  IFreeM.mapLens keyLens (simulatedCallTree.{0} π p E ℓ)

/-! ## The program calls of a disclosure batch -/

/-- The register of a program call, split as the trivial register of the port beside itself. -/
def unitSplit (B : QReg) (port : ProgramPort RateBits CapacityBits) :
    B ≃ HardwiredSpec.In (.inr port) × B :=
  (Equiv.punitProd B).symm

/-- **A program call**: the call of the program port `port` on the trivial register, then the
relabelling of the register back; its result is discarded. -/
noncomputable def programCall {B : QReg} (port : ProgramPort RateBits CapacityBits) :
    QComp HardwiredSpec B B Unit :=
  (QuantumComp₂.query (L := LocalSig.instruments) (spec := HardwiredSpec) (.inr port) B
    (unitSplit B port)).bind fun _ ↦
    (QComp.act (A := QReg.of (HardwiredSpec.Out (.inr port) × B)) (B := B)
      (SubInstrument.relabel (unitSplit B port).symm)).bind fun _ ↦ QuantumComp₂.pure ()

/-- **The program calls of a list of ports**, in order. -/
noncomputable def programCalls {B : QReg} :
    List (ProgramPort RateBits CapacityBits) → QComp HardwiredSpec B B Unit
  | [] => QuantumComp₂.pure ()
  | port :: rest => (programCall port).bind fun _ ↦ programCalls rest

/-- A program call of `port` is charged `charge (.inr port)`. -/
theorem isChargeBound_programCall {B : QReg} (charge : HardwiredSpec.Port → ℕ)
    (port : ProgramPort RateBits CapacityBits) :
    IFreeM.IsChargeBound (programCall (B := B) port) (portCharge charge) (charge (.inr port)) := by
  have hquery : IFreeM.IsChargeBound (QuantumComp₂.query (L := LocalSig.instruments)
      (spec := HardwiredSpec) (.inr port) B (unitSplit B port)) (portCharge charge)
      (charge (.inr port)) :=
    (isChargeBound_portCharge_queryBind_iff charge _ B (unitSplit B port) _ _).2
      ⟨le_rfl, fun _ ↦ IFreeM.isChargeBound_pure _ _⟩
  have hact : ∀ r : HardwiredSpec.Result (.inr port), IFreeM.IsChargeBound ((QComp.act
      (A := QReg.of (HardwiredSpec.Out (.inr port) × B)) (B := B)
      (SubInstrument.relabel (unitSplit B port).symm)).bind fun _ ↦ QuantumComp₂.pure ())
      (portCharge charge) 0 := fun _ ↦ by
    rw [QComp.act_bind]
    exact (isChargeBound_portCharge_primBind_iff charge _ _ 0).2 fun _ ↦
      IFreeM.isChargeBound_pure _ _
  have h' := FreeM₂.isChargeBound_bind hquery hact
  rw [Nat.add_zero] at h'
  exact h'

/-- **A batch costs its length**, for a charge of at most `k` per program port. -/
theorem isChargeBound_programCalls {B : QReg} (charge : HardwiredSpec.Port → ℕ) {k : ℕ}
    (hk : ∀ port : ProgramPort RateBits CapacityBits, charge (.inr port) ≤ k) :
    ∀ ports : List (ProgramPort RateBits CapacityBits),
      IFreeM.IsChargeBound (programCalls (B := B) ports) (portCharge charge) (ports.length * k)
  | [] => IFreeM.isChargeBound_pure _ _
  | port :: rest => by
    rw [programCalls, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact FreeM₂.isChargeBound_bind ((isChargeBound_programCall charge port).mono (hk port))
      fun _ ↦ isChargeBound_programCalls charge hk rest

/-! ## The disclosure batch of a signing request -/

section table

variable (keys : SpongeKeys RateBits CapacityBits) (π : Equiv.Perm SpongeState)

/-- **The three cells of a round** under the keys and the inner permutation, as program ports
with the keys' values: `capacityKeyIn` at the rate entering `π`, `capacityKeyOut` at the rate
`π` leaves, `rateKey` at the capacity reached (the cells of `cellsOf`). -/
noncomputable def roundPorts (round : SpongeState) : List (ProgramPort RateBits CapacityBits) :=
  [.programCapacityKeyIn round.1 (keys.capacityKeyIn round.1),
    .programCapacityKeyOut (roundPair keys π round.1 round.2).1
      (keys.capacityKeyOut (roundPair keys π round.1 round.2).1),
    .programRateKey (roundCapacityOut keys π round) (keys.rateKey (roundCapacityOut keys π round))]

/-- **The program ports of a Keccak-256 input**: the cells of the rounds of its padded blocks
under the decomposed permutation. -/
noncomputable def inputPorts (input : HashInput) : List (ProgramPort RateBits CapacityBits) :=
  (absorbRounds (spongePerm keys π) (blocks padFirst input)).flatMap (roundPorts keys π)

theorem length_flatMap_roundPorts :
    ∀ (state : SpongeState) (blocks : List RateBits),
      ((absorbRoundsFrom (spongePerm keys π) state blocks).flatMap (roundPorts keys π)).length =
        3 * blocks.length
  | _, [] => rfl
  | state, block :: rest => by
    rw [absorbRoundsFrom, List.flatMap_cons, List.length_append,
      length_flatMap_roundPorts _ rest, List.length_cons,
      show (roundPorts keys π (state.1 + block, state.2)).length = 3 from rfl]
    omega

theorem length_inputPorts (input : HashInput) :
    (inputPorts keys π input).length = 3 * (blocks padFirst input).length :=
  length_flatMap_roundPorts keys π 0 _

end table

/-- A Keccak-256 query's input. -/
def keccakInputOf : SchemeHashSpec.Domain → Option HashInput
  | .inl input => some input
  | .inr _ => none

/-- Two implementations agreeing on the queries of a computation make the same queries. -/
theorem queries_eq_of_forall_mem_queries {ι : Type} {spec : OracleSpec ι} {α : Type}
    (impl impl' : QueryImpl spec Id) (computation : OracleComp spec α)
    (h : ∀ t ∈ queries impl computation, impl' t = impl t) :
    queries impl' computation = queries impl computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind t next ih =>
    rw [queries_query_bind] at h
    rw [queries_query_bind, queries_query_bind, h t (List.mem_cons_self ..)]
    exact congrArg _ (ih _ fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht'))

/-- An honest table is its two hashes with its seed. -/
instance : Coe HonestTable SeededHashes := ⟨HonestTable.toSeededHashes⟩

/-- **The pool of the honest inputs**: the Keccak-256 inputs of the honest calls (key generation
and the signer's message-independent calls, `Quantum/SignerCalls.lean`) at the two hashes. -/
noncomputable def honestPool (L : SeededHashes) : List HashInput :=
  (queries L.hashes (honestCallsOf L.seed)).filterMap keccakInputOf

/-- The answer `0` to a query. -/
def zeroAnswer : (t : SchemeHashSpec.Domain) → Id (SchemeHashSpec.Range t)
  | .inl _ => pure (0 : HashOutput)
  | .inr _ => pure (0 : ShakeOutput)

/-- **The honest answers alone**: the two hashes at the honest queries, `0` elsewhere. The
disclosure schedule is read off this, so that it is a function of the honest answers alone,
whatever the answers are asked at (the schedule is evaluated at every answer the signer's
reads may return). -/
noncomputable def honestSeeded (L : SeededHashes) : SeededHashes where
  hashes t := if t ∈ queries L.hashes (honestCallsOf L.seed) then L.hashes t else zeroAnswer t
  seed := L.seed

theorem honestSeeded_seed (L : SeededHashes) : (honestSeeded L).seed = L.seed := rfl

theorem honestSeeded_hashes_of_mem (L : SeededHashes) {t : SchemeHashSpec.Domain}
    (h : t ∈ queries L.hashes (honestCallsOf L.seed)) : (honestSeeded L).hashes t = L.hashes t :=
  ite_eq_left h

/-- The honest answers alone make the honest queries. -/
theorem queries_honestCallsOf_honestSeeded (L : SeededHashes) :
    queries (honestSeeded L).hashes (honestCallsOf L.seed) =
      queries L.hashes (honestCallsOf L.seed) :=
  queries_eq_of_forall_mem_queries _ _ _ fun _ ht ↦ honestSeeded_hashes_of_mem L ht

theorem honestPool_honestSeeded (L : SeededHashes) :
    honestPool (honestSeeded L) = honestPool L := by
  unfold honestPool
  rw [honestSeeded_seed, queries_honestCallsOf_honestSeeded]

/-- **The positions a landed signature discloses**, from the landing's index and the digest's
leaves: the FORS opening's positions and each layer's opened chain positions and path, with the
layer's digits from the table's selection; nothing when a layer has no selection, where no
signature is returned. `SeededHashes.disclosedBy` is this at the honest landing
(`disclosedBy_eq_disclosedAt`). -/
def disclosedAt (L : SeededHashes) (index : Index) (leaves : FTree → FLeaf) :
    Set ValuePosition :=
  if hlayers : ∀ lay, (L.layerSelect index lay).isSome then
    forsDisclosed index leaves ∪
      ⋃ lay, layerDisclosed lay (treeIndexAt index lay) (leafIndexAt index lay)
        ((L.layerSelect index lay).get (hlayers lay)).2
  else ∅

theorem disclosedBy_eq_disclosedAt (L : SeededHashes) (message : Message) :
    L.disclosedBy message =
      match L.landing message with
      | none => ∅
      | some (randomness, _) =>
        disclosedAt L (L.index message randomness) (L.leaves message randomness) := by
  unfold SeededHashes.disclosedBy disclosedAt
  rcases L.landing message with _ | ⟨randomness, index⟩ <;> rfl

/-- The positions an answer discloses: its landing's, when it carries a signature and a digest. -/
def disclosedOf (L : SeededHashes) : SigningAnswer → Set ValuePosition
  | (some _, some digest) => disclosedAt L (digestIndex digest) (digestLeaves digest)
  | _ => ∅

/-- **The positions disclosed after a transcript**: the root, which the public key gives, and
each answer's. -/
def disclosedLog (L : SeededHashes) (log : SigningLog Message SigningAnswer) :
    Set ValuePosition :=
  {rootPosition} ∪ ⋃ entry ∈ log, disclosedOf L entry.2

/-- **The position of the value a one-time key signs**: the root of the tree below, the FORS key
of its instance at the bottom layer (`SeededHashes.keyMessage`). -/
def keyMessagePosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : ValuePosition :=
  if hbelow : lay.val + 1 < numLayers then
    treePosition ⟨lay.val + 1, hbelow⟩ (Concrete.childTree lay tree leaf)
      (layerHeight ⟨lay.val + 1, hbelow⟩) 0
  else .forsKey (Concrete.childTree lay tree leaf)

/-- **The encoding inputs public at `D`**: the WOTS+C encoding calls of a key at any counter
whose message is computable from `D`. The counter search's calls at the counters it tried are
honest calls (in `honestPool`); once the message is public, every one of them is computable, and
the hiding hybrid must program them all (a cell computable from the transcript that stays an
ordinary random cell would carry the adversary's whole mass). -/
def EncodingInput (L : SeededHashes) (D : Set ValuePosition) (input : HashInput) : Prop :=
  ∃ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (counter : Counter),
    input = tweakableHashInput L.parameter (.encoding lay tree leaf)
      (L.keyMessage lay tree leaf ++ bytesBE 4 counter) ∧
      Known D (keyMessagePosition lay tree leaf)

/-- **The public inputs at the disclosed positions `D`**: the honest inputs of the public slots
(`Public`, `Quantum/HonestDisclosure.lean`) and the encoding inputs of the keys whose message is
computable (`EncodingInput`). -/
def PublicInput (L : SeededHashes) (D : Set ValuePosition) (input : HashInput) : Prop :=
  (∃ s ∈ Public D, L.honestInput s = some input) ∨ EncodingInput L D input

/-- **The disclosure batch** from the positions `D` to the positions `D'`: the pool inputs public
at `D'` that were not public at `D`. -/
noncomputable def batchInputs (L : SeededHashes) (D D' : Set ValuePosition) : List HashInput :=
  open scoped Classical in
  (honestPool L).filter fun input ↦ PublicInput L D' input ∧ ¬ PublicInput L D input

/-- **The program ports of a batch** at the two hashes `L` with the ports of an input given by
`ports`: the batch of a request answered `answer` after the transcript `log`. -/
noncomputable def batchPortsOf (L : SeededHashes)
    (ports : HashInput → List (ProgramPort RateBits CapacityBits))
    (log : SigningLog Message SigningAnswer) (message : Message) (answer : SigningAnswer) :
    List (ProgramPort RateBits CapacityBits) :=
  (batchInputs L (disclosedLog L log) (disclosedLog L (log ++ [⟨message, answer⟩]))).flatMap ports

/-- **The table the disclosure schedule is read off**: the honest answers of the decomposed
table alone. -/
noncomputable def disclosureTable (θ : DecomposedTable) : SeededHashes :=
  honestSeeded (decomposedTable θ)

/-- The program ports of the batch of a request answered `answer` after the transcript `log`:
the batch at the disclosure table with the ports of the inputs under the decomposed
permutation. -/
noncomputable def batchPorts (θ : DecomposedTable) :
    SigningLog Message SigningAnswer → Message → SigningAnswer →
      List (ProgramPort RateBits CapacityBits) :=
  batchPortsOf (disclosureTable θ) (inputPorts θ.1 θ.2.1)

/-! ## The signer through the read ports -/

/-- **The digest phase of the signer**: the randomizer, the walk to a kept index and the digest
at the landing (`Seeded.sign` up to its digest). It is a function of `SK.prf`, the parameter and
the root of the secret key alone, and makes Keccak-256 calls only. -/
def digestPhase (secretKey : Seeded.SecretKey) (message : Message) :
    OracleComp SchemeHashSpec (Option (Randomness × MessageDigest)) := do
  let base ← deriveRandomizer secretKey.prf secretKey.parameter message
  match ← (Seeded.signDigestLoop secretKey message digestAttemptLimit base :
      OracleComp SchemeHashSpec _) with
  | none => return none
  | some landed =>
    let digest ← (Concrete.messageDigest secretKey.parameter secretKey.root message landed.1 :
      OracleComp SchemeHashSpec MessageDigest)
    return some (landed.1, digest)

/-- **The answer phase of the signer** at a digest: the FORS opening at the digest's leaves and
the signature of every layer on the path of the digest's index (`Seeded.sign` after its digest);
its calls are message-independent calls of the honest signer at the index. -/
def answerPhase (secretKey : Seeded.SecretKey) (digest : Randomness × MessageDigest) :
    OracleComp SchemeHashSpec (Option Signature) := do
  let opening ← (Seeded.forsOpen secretKey.parameter (digestIndex digest.2)
    (digestLeaves digest.2) secretKey.seed : OracleComp SchemeHashSpec _)
  let some layers ← (Concrete.sequenceLayers fun lay ↦
      Seeded.signLayer secretKey (digestIndex digest.2) lay : OracleComp SchemeHashSpec _)
    | return none
  return some ⟨digest.1, opening, layers⟩

/-- **The signer is its digest phase, then its answer phase at the digest.** -/
theorem sign_eq_phases (secretKey : Seeded.SecretKey) (message : Message) :
    (Seeded.sign secretKey message : OracleComp SchemeHashSpec _) =
      digestPhase secretKey message >>= fun digest ↦
        match digest with
        | none => pure none
        | some digest => answerPhase secretKey digest := by
  unfold Seeded.sign digestPhase answerPhase
  simp only [bind_assoc]
  refine congrArg (_ >>= ·) (funext fun base ↦ ?_)
  refine congrArg (_ >>= ·) (funext fun landed ↦ ?_)
  cases landed with
  | none => simp only [pure_bind]
  | some landed =>
    obtain ⟨randomness, index⟩ := landed
    simp only [bind_assoc, pure_bind]
    refine congrArg (_ >>= ·) (funext fun digest ↦ congrArg (_ >>= ·) (funext fun opening ↦
      congrArg (_ >>= ·) (funext fun layers ↦ ?_)))
    cases layers <;> rfl

/-- The digest phase at a table: its landing, with the digest at it. -/
theorem run_digestPhase (L : SeededHashes) (message : Message) :
    L.run (digestPhase L.secretKey message) =
      (L.landing message).map fun landed ↦ (landed.1, L.messageDigest message landed.1) := by
  simp only [digestPhase, SeededHashes.secretKey_prf, SeededHashes.secretKey_parameter,
    SeededHashes.run_bind, SeededHashes.run_deriveRandomizer, SeededHashes.run_signDigestLoop,
    SeededHashes.landing]
  cases L.walkSearch message digestAttemptLimit (L.walkStart message) with
  | none => rfl
  | some landed =>
    simp only [SeededHashes.run_bind, SeededHashes.secretKey_root,
      SeededHashes.run_messageDigest, SeededHashes.run_pure, Option.map_some]

/-- **The signature at a table is its answer phase at its landing.** -/
theorem signature_eq_run_answerPhase (L : SeededHashes) (message : Message) :
    L.signature message =
      match L.landing message with
      | none => none
      | some landed =>
        L.run (answerPhase L.secretKey (landed.1, L.messageDigest message landed.1)) := by
  rw [← L.run_sign, sign_eq_phases, SeededHashes.run_bind, run_digestPhase]
  cases L.landing message with
  | none => rfl
  | some landed => rfl

/-- A signature of the answer phase carries the digest's randomness. -/
theorem randomness_of_run_answerPhase (L : SeededHashes) (digest : Randomness × MessageDigest)
    {sig : Signature} (h : L.run (answerPhase L.secretKey digest) = some sig) :
    sig.randomness = digest.1 := by
  simp only [answerPhase, SeededHashes.run_bind, SeededHashes.run_sequenceLayers] at h
  split_ifs at h with hlayers
  · simp only [SeededHashes.run_pure, Option.some.injEq] at h
    rw [← h]
  · exact absurd h (by simp [SeededHashes.run_pure])

/-- The digest phase makes the randomizer call and digest calls only. -/
theorem mem_queries_digestPhase (L : SeededHashes) (message : Message)
    {t : SchemeHashSpec.Domain} (ht : t ∈ queries L.hashes (digestPhase L.secretKey message)) :
    t = .inl (randomizerHashInput L.prf L.parameter message) ∨
      ∃ randomness, t = .inl (messageDigestInput L.parameter L.root message randomness) := by
  simp only [digestPhase, SeededHashes.secretKey_prf, SeededHashes.secretKey_parameter,
    SeededHashes.secretKey_root, queries_bind, List.mem_append] at ht
  rcases ht with ht | ht
  · left
    simp only [deriveRandomizer, queries_bind, queries_oracleHash, queries_pure, List.append_nil,
      List.mem_singleton] at ht
    exact ht
  right
  rw [show (simulateQ L.hashes (deriveRandomizer L.prf L.parameter message :
    OracleComp SchemeHashSpec _)).run = L.walkStart message from L.run_deriveRandomizer message,
    show (simulateQ L.hashes (Seeded.signDigestLoop L.secretKey message digestAttemptLimit
      (L.walkStart message) : OracleComp SchemeHashSpec _)).run =
      L.walkSearch message digestAttemptLimit (L.walkStart message) from
      L.run_signDigestLoop message _ _] at ht
  rcases ht with ht | ht
  · exact L.mem_queries_signDigestLoop message _ _ ht
  cases hwalk : L.walkSearch message digestAttemptLimit (L.walkStart message) with
  | none =>
    rw [hwalk] at ht
    exact absurd ht (by simp [queries_pure])
  | some landed =>
    rw [hwalk] at ht
    simp only [queries_bind, queries_pure, List.append_nil] at ht
    exact ⟨landed.1, L.mem_queries_messageDigest message landed.1 ht⟩

/-- **A split implementation**: the Keccak-256 calls answered by `keccak`, as one-oracle
computations, the SHAKE256 calls by `shake`, without a call. -/
def splitImpl (keccak : HashInput → OracleComp HashSpec HashOutput)
    (shake : HashInput → ShakeRead → ShakeOutput) :
    QueryImpl SchemeHashSpec (OracleComp HashSpec)
  | .inl input => keccak input
  | .inr call => pure (shake call.1 call.2)

/-- **An input without its seed**: its bytes but the last 32, where a derivation's input carries
the seed. -/
def unseed (input : HashInput) : HashInput := input.take (input.length - 32)

/-- **An input with the seed replaced**: the input without its seed, then `seed`. -/
def reseed (seed : MasterSeed) (input : HashInput) : HashInput :=
  unseed input ++ bytesLE 32 seed

/-- A derivation's input without its seed is the parameter and the domain's fields. -/
theorem unseed_keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    unseed (keygenHashInput parameter domain seed) =
      bytesLE hashBytes parameter ++ fieldBytes (keygenDomainFields domain) := by
  unfold unseed keygenHashInput
  rw [List.length_append, length_bytesLE_seed, Nat.add_sub_cancel, List.take_left' rfl]

/-- A derivation's input reseeded is the derivation's input at the seed. -/
theorem reseed_keygenHashInput (seed : MasterSeed) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed' : MasterSeed) :
    reseed seed (keygenHashInput parameter domain seed') =
      keygenHashInput parameter domain seed := by
  rw [reseed, unseed_keygenHashInput]
  rfl

/-- A pool input is an honest query. -/
theorem mem_queries_honestCallsOf_of_mem_honestPool (L : SeededHashes) {input : HashInput}
    (h : input ∈ honestPool L) : .inl input ∈ queries L.hashes (honestCallsOf L.seed) := by
  obtain ⟨t, ht, hinput⟩ := List.mem_filterMap.1 h
  cases t with
  | inl input' =>
    cases hinput
    exact ht
  | inr call => exact absurd hinput (by simp [keccakInputOf])

/-! ## The honest data -/

/-- **The honest data a hardwired challenger is built from.** `tableData θ` reads it off a
decomposed table; the ideal game of the later parts reads it off the coins of the honest cells
instead, so that the two challengers are one program of the data. -/
structure HardwiredData where
  /-- The public key the adversary receives. -/
  publicKey : PublicKey
  /-- The secret key the signer runs at: its seed `0`, the derivations answered off `shakes`. -/
  secretKey : Seeded.SecretKey
  /-- The honest Keccak-256 inputs with their values, in the honest order. -/
  pool : List (HashInput × HashOutput)
  /-- The honest SHAKE256 calls, keyed by the input without its seed and the read, with their
  values. -/
  shakes : List ((HashInput × ShakeRead) × ShakeOutput)
  /-- The inner permutation of the sponge ports. -/
  inner : Equiv.Perm SpongeState
  /-- The program ports of the batch of a request answered `answer` after a transcript. -/
  batch : SigningLog Message SigningAnswer → Message → SigningAnswer →
    List (ProgramPort RateBits CapacityBits)

/-- **The Keccak-256 calls answered off a pool**: an input of the pool by the value of its first
entry, without a call; any other input is left as a query, which the read ports answer. -/
def poolKeccak (pool : List (HashInput × HashOutput)) (input : HashInput) :
    OracleComp HashSpec HashOutput :=
  match pool.find? fun entry ↦ entry.1 = input with
  | some entry => pure entry.2
  | none => liftM (HashSpec.query input)

/-- **The SHAKE256 calls answered off a list**, keyed by the input without its seed and the
read, whatever seed the input carries: `0` where the list has no entry. -/
def listShake (shakes : List ((HashInput × ShakeRead) × ShakeOutput)) (input : HashInput)
    (read : ShakeRead) : ShakeOutput :=
  match shakes.find? fun entry ↦ entry.1 = (unseed input, read) with
  | some entry => entry.2
  | none => 0

/-- **The honest answers** of the data: the Keccak-256 calls off the pool, the SHAKE256 calls
off the list. -/
def honestAnswers (Δ : HardwiredData) : QueryImpl SchemeHashSpec (OracleComp HashSpec) :=
  splitImpl (poolKeccak Δ.pool) (listShake Δ.shakes)

/-- **The digest phase as a one-oracle computation**: its Keccak-256 calls left as queries, a
SHAKE256 call (it makes none) answered `0`. It consults no honest data, so the signer's reads are
the same at any data with the same `SK.prf`, parameter and root. -/
def digestComputation (secretKey : Seeded.SecretKey) (message : Message) :
    OracleComp HashSpec (Option (Randomness × MessageDigest)) :=
  simulateQ (splitImpl (fun input ↦ liftM (HashSpec.query input)) fun _ _ ↦ 0)
    (digestPhase secretKey message)

/-- **The signer's digest through the read ports** from an empty cache: `readEval` of the
digest phase at the data's inner permutation, its value. -/
noncomputable def digestReads {B : QReg} (Δ : HardwiredData) (message : Message) :
    QComp HardwiredSpec B B (Option (Randomness × MessageDigest)) :=
  (readEval Δ.inner (B := B) (Memory := Unit) true (emptyHardwiredCells RateBits CapacityBits)
    (digestComputation Δ.secretKey message)).map fun r ↦ r.1.1

/-- **The signer's answer at a digest from the data**: the answer phase at the data's secret key
with the honest answers (`honestAnswers`), a Keccak-256 call outside the pool answered `0`; the
honest data make none, so the answer is a function of the data alone, computed without a
read. -/
def answerValue (Δ : HardwiredData) (digest : Randomness × MessageDigest) : Option Signature :=
  evalWithAnswerFn (fun _ ↦ pure (0 : HashOutput))
    (simulateQ (honestAnswers Δ) (answerPhase Δ.secretKey digest))

/-- **The signing answer from the digest**: none when the walk fails or the answer phase does,
else the signature with the digest. -/
def signAnswerOf (Δ : HardwiredData) : Option (Randomness × MessageDigest) → SigningAnswer
  | none => (none, none)
  | some digest =>
    match answerValue Δ digest with
    | none => (none, none)
    | some sig => (some sig, some digest.2)

/-- **The signer's digest makes no sponge call.** -/
theorem isChargeBound_digestReads_quantum {B : QReg} (Δ : HardwiredData) (message : Message) :
    IFreeM.IsChargeBound (digestReads (B := B) Δ message) (portCharge quantumCharge) 0 :=
  isChargeBound_map _ _
    (isChargeBound_readEval_zero Δ.inner quantumCharge
      (fun _ ↦ rfl) true _ _)

/-- **The signer's read calls**: three per Keccak-256 round of its digest phase against any
answer function, at most `signBound` when `hrounds` bounds those. -/
theorem isChargeBound_digestReads_classical {B : QReg} (Δ : HardwiredData) (message : Message)
    {signBound : ℕ}
    (hrounds : ∀ f,
      3 * hashRounds (queries f (digestComputation Δ.secretKey message)) ≤ signBound) :
    IFreeM.IsChargeBound (digestReads (B := B) Δ message) (portCharge classicalCharge)
      signBound :=
  isChargeBound_map _ _
    (isChargeBound_readEval Δ.inner classicalCharge
      (fun _ ↦ le_rfl) _ _ signBound fun f _ ↦ hrounds f)

/-! ## The data of a decomposed table -/

/-- A SHAKE256 query's call. -/
def shakeCallOf : SchemeHashSpec.Domain → Option (HashInput × ShakeRead)
  | .inl _ => none
  | .inr call => some call

/-- **The honest values**: the pool's inputs with the table's values. -/
noncomputable def honestValues (L : SeededHashes) : List (HashInput × HashOutput) :=
  (honestPool L).map fun input ↦ (input, L.keccakValue input)

/-- **The honest SHAKE256 calls** of the table, keyed by the input without its seed and the
read, with the table's values. -/
noncomputable def honestShakes (L : SeededHashes) :
    List ((HashInput × ShakeRead) × ShakeOutput) :=
  ((queries L.hashes (honestCallsOf L.seed)).filterMap shakeCallOf).map fun call ↦
    ((unseed call.1, call.2), L.shakeValue call.1 call.2)

/-- **The secret key without its seed**: the seed `0` in its place. The signer's derivations
carry it, and `listShake` answers them without it. -/
def unseeded (secretKey : Seeded.SecretKey) : Seeded.SecretKey := { secretKey with seed := 0 }

/-- **The honest data of a decomposed table**: the keys of its honest table
(`decomposedTable`), the secret key unseeded, the honest values and SHAKE256 calls of the
table, its inner permutation, and the batches `batchPorts`. The signer's program is then a
function of the honest values alone, the same at every seed, which the lazy sampling of the
later parts needs with the seed a hidden coordinate; and whether a call is answered without
reading is decided by the input, not by the cells it visits, so that the signer's reads are the
same at any two tables with the same honest values. -/
noncomputable def tableData (θ : DecomposedTable) : HardwiredData where
  publicKey := (decomposedTable θ).publicKey
  secretKey := unseeded (decomposedTable θ).secretKey
  pool := honestValues (decomposedTable θ)
  shakes := honestShakes (decomposedTable θ)
  inner := θ.2.1
  batch := batchPorts θ

@[simp] theorem tableData_publicKey (θ : DecomposedTable) :
    (tableData θ).publicKey = (decomposedTable θ).publicKey := rfl

@[simp] theorem tableData_secretKey (θ : DecomposedTable) :
    (tableData θ).secretKey = unseeded (decomposedTable θ).secretKey := rfl

@[simp] theorem tableData_inner (θ : DecomposedTable) : (tableData θ).inner = θ.2.1 := rfl

@[simp] theorem tableData_batch (θ : DecomposedTable) : (tableData θ).batch = batchPorts θ := rfl

/-- The honest values answer a pool input by the table's value. -/
theorem poolKeccak_honestValues (L : SeededHashes) {input : HashInput} (h : input ∈ honestPool L) :
    poolKeccak (honestValues L) input = pure (L.keccakValue input) := by
  unfold poolKeccak
  rcases hfind : (honestValues L).find? (fun entry ↦ entry.1 = input) with _ | entry
  · exact absurd (List.find?_eq_none.1 hfind (input, L.keccakValue input)
      (List.mem_map.2 ⟨input, h, rfl⟩)) (by simp)
  · obtain ⟨input', -, hentry⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hfind)
    have hkey := List.find?_some hfind
    simp only [decide_eq_true_eq] at hkey
    rw [hfind]
    dsimp only
    rw [← hentry] at hkey ⊢
    dsimp only at hkey ⊢
    rw [hkey]

/-- The honest values leave an input outside the pool as a query. -/
theorem poolKeccak_honestValues_of_not_mem (L : SeededHashes) {input : HashInput}
    (h : input ∉ honestPool L) :
    poolKeccak (honestValues L) input = liftM (HashSpec.query input) := by
  have hnone : (honestValues L).find? (fun entry ↦ entry.1 = input) = none := by
    rw [List.find?_eq_none]
    intro entry hentry heq
    obtain ⟨input', hpool, rfl⟩ := List.mem_map.1 hentry
    simp only [decide_eq_true_eq] at heq
    exact h (heq ▸ hpool)
  unfold poolKeccak
  rw [hnone]

/-- **The rounds of the honest calls** at a table: the rounds of every query of key generation
and of the signer's message-independent calls, Keccak-256 and SHAKE256 (`roundsOf`,
`Quantum/ComputationFraction.lean`). -/
def honestRoundSet (L : HonestTable) : Set SpongeState :=
  {round | ∃ t ∈ queries L.hashes (honestCallsOf L.seed), round ∈ roundsOf L.view t}

/-- **The honest cells as a read log**: the cells of the honest rounds with the table's values
(`cellsOf`, `Quantum/HardwiredRounds.lean`), the log the signer starts from and the table the
later parts hardwire. A call whose rounds the log holds is answered off it (`cachedRead`), so
from this log only the signer's message-dependent calls read. -/
noncomputable def honestLog (θ : DecomposedTable) : ReadLog :=
  cellsOf θ.1 θ.2.1 (honestRoundSet (decomposedTable θ))

/-! ## The hardwired challenger -/

/-- **The answer to a signing request** with the adversary's register `A ≃ Unit × E` held:
relabel the register, run the signer's digest phase through the read ports, make the program
calls of the batch of the answer at the digest, and return the answer (`signAnswerOf`, computed
from the data without a read). The batch comes between the reads and the answer: the reads are
a function of the signer's public data and their outcomes, the answer of the data the batch
discloses. -/
noncomputable def hardwiredSigningAnswer (Δ : HardwiredData) (lr : LoggedRequest) (E : QReg)
    {A : QReg} (ℓ : A ≃ LoggedSpec.In (.signing lr) × E) :
    QComp HardwiredSpec A (QReg.of (LoggedSpec.Out (.signing lr) × E)) SigningAnswer :=
  (QComp.act (B := QReg.of (LoggedSpec.Out (.signing lr) × E)) (SubInstrument.relabel ℓ)).bind
    fun _ ↦ (digestReads Δ lr.2).bind fun digest ↦
      (programCalls (Δ.batch lr.1 lr.2 (signAnswerOf Δ digest))).bind fun _ ↦
        QuantumComp₂.pure (signAnswerOf Δ digest)

/-- **The hardwired challenger** of the data `Δ`: a local operation is itself, a permutation
call is simulated by the key tables at the data's inner permutation, a signing request is
answered by the signer through the read ports, then the program calls of its batch. -/
noncomputable def hardwiredChallenge (Δ : HardwiredData) :
    CommandSubstitution (QuantumComp.toIPFunctor LocalSig.instruments.{0} LoggedSpec)
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} HardwiredSpec)
  | _, .prim o => QuantumComp.primBind o fun b ↦ QuantumComp.pure ⟨ULift.up b, rfl⟩
  | _, .query (.permutation p) E ℓ => hardwiredPermutationCall Δ.inner p E ℓ
  | _, .query (.signing lr) E ℓ =>
    QuantumComp.bind (hardwiredSigningAnswer Δ lr E ℓ) fun _ l ↦
      QuantumComp.pure ⟨ULift.up l.2, l.1.symm⟩

/-- The adversary's program with the hardwired challenger substituted. -/
noncomputable def hardwiredChallenged (Δ : HardwiredData) {A B : QReg} {α : Type}
    (x : QComp LoggedSpec A B α) : QComp HardwiredSpec A B α :=
  IFreeM.substitute (hardwiredChallenge Δ) x

/-- The adversary of the statement, at leanSphincs's types. -/
abbrev SchemeAdversary : Type 1 :=
  Adversary PublicKey Message (Option Signature) (Message × Signature) SpongeState

/-- The winning condition of the classical statement's game (`SignatureScheme.withWin` at the
limit `signatureLimit`): at most `signatureLimit` signatures, none of them the forgery. -/
noncomputable def winning (log : SigningLog Message (Option Signature))
    (forgery : Message × Signature) : Bool :=
  (Rpm.rpmScheme.withWin signatureLimit).winningCondition log forgery

/-- **The SUF-CMA game against the hardwired challenger** of the data `Δ`: the data's public
key, the adversary with the transcript kept against the hardwired challenger, the verification
of the forgery through the read ports at the data's inner permutation, and the winning
condition on the transcript. -/
noncomputable def hardwiredGame (Δ : HardwiredData) (A : SchemeAdversary) :
    QComp HardwiredSpec (QReg.of Unit) (QReg.of Unit) Bool :=
  (hardwiredChallenged Δ
    (logRequests (withSigningLog (A Δ.publicKey)) [])).bind fun run ↦
    (verifyReads Δ.inner (B := QReg.of Unit) (Memory := Unit) Δ.publicKey
      run.1.1 run.1.2).bind fun result ↦
      QuantumComp₂.pure (winning run.2 run.1 && result.1.1)

/-! ## The budgets of the hardwired challenger -/

/-- A smaller charge keeps a budget. -/
theorem isChargeBound_of_le {P : IPFunctor.Endo QReg} {c c' : (A : QReg) → P.A A → ℕ}
    (hc : ∀ A a, c' A a ≤ c A a) {Y : QReg → Type} {A : QReg} {x : IFreeM P Y A} {n : ℕ}
    (h : IFreeM.IsChargeBound x c n) : IFreeM.IsChargeBound x c' n := by
  induction x using IFreeM.inductionOn generalizing n with
  | pure _ _ => trivial
  | liftBind s a next ih =>
    rw [IFreeM.isChargeBound_liftBind_iff] at h ⊢
    refine ⟨(hc s a).trans h.1, fun b ↦ (ih b (h.2 b)).mono ?_⟩
    have := hc s a
    omega

/-- A program whose every command is charged nothing is within the budget `0`. -/
theorem isChargeBound_of_charge_eq_zero {P : IPFunctor.Endo QReg} {c : (A : QReg) → P.A A → ℕ}
    (hc : ∀ A a, c A a = 0) {Y : QReg → Type} {A : QReg} (x : IFreeM P Y A) :
    IFreeM.IsChargeBound x c 0 := by
  induction x using IFreeM.inductionOn with
  | pure _ _ => trivial
  | liftBind s a next ih =>
    rw [IFreeM.isChargeBound_liftBind_iff, hc]
    exact ⟨le_rfl, fun b ↦ ih b⟩

/-- **A simulated permutation call makes six key calls**: two of each key port. -/
theorem isChargeBound_simulatedCall (π : Equiv.Perm SpongeState) (p : PermutationPort)
    (E : QReg) {A : QReg} (ℓ : A ≃ (qrpmSpec SpongeState).In p × E) :
    IFreeM.IsChargeBound (simulatedCall.{0} π p E ℓ)
      (portCharge fun _ : SpongeKeyPort ↦ 1) (2 + 2 + 2) := by
  have h := isQueryBound_simulatedCall π p ℓ
  refine isChargeBound_of_le (fun A c ↦ ?_)
    ((h .capacityKeyIn).add (h .capacityKeyOut) |>.add (h .rateKey))
  rcases c with o | ⟨port, remainder, split⟩
  · exact le_rfl
  · rcases port <;> simp [portCharge, QuantumComp.queryCharge]

/-- The sponge charge of a key-port command, read through the key lens, is one per call. -/
theorem quantumCharge_keyLens {A : QReg}
    (c : QuantumComp.Cmd LocalSig.instruments.{0} (spongeKeySpec RateBits CapacityBits) A) :
    portCharge (fun _ : SpongeKeyPort ↦ 1) A c =
      portCharge quantumCharge A (keyLens.toFunA A c) := by
  rcases c with o | ⟨port, remainder, split⟩ <;> rfl

/-- The classical charge of a key-port command, read through the key lens, is zero. -/
theorem classicalCharge_keyLens {A : QReg}
    (c : QuantumComp.Cmd LocalSig.instruments.{0} (spongeKeySpec RateBits CapacityBits) A) :
    portCharge classicalCharge A (keyLens.toFunA A c) = 0 := by
  rcases c with o | ⟨port, remainder, split⟩ <;> rfl

/-- **A permutation call of the adversary makes six sponge calls** of the hardwired runtime. -/
theorem isChargeBound_hardwiredPermutationCall_quantum (π : Equiv.Perm SpongeState)
    (p : PermutationPort) (E : QReg) {A : QReg} (ℓ : A ≃ LoggedSpec.In (.permutation p) × E) :
    IFreeM.IsChargeBound (hardwiredPermutationCall π p E ℓ) (portCharge quantumCharge) 6 := by
  refine IFreeM.IsChargeBound.mapLens keyLens ?_
  rw [simulatedCallTree]
  refine (IFreeM.isChargeBound_bind (n₂ := 0) ?_ fun _ _ ↦ IFreeM.isChargeBound_pure _ _).mono
    le_rfl
  exact isChargeBound_of_le (c := portCharge fun _ : SpongeKeyPort ↦ 1)
    (c' := fun s a ↦ portCharge quantumCharge s (keyLens.toFunA s a))
    (fun _ c ↦ (quantumCharge_keyLens c).symm.le) (isChargeBound_simulatedCall π p E ℓ)

/-- **A permutation call of the adversary makes no classical call.** -/
theorem isChargeBound_hardwiredPermutationCall_classical (π : Equiv.Perm SpongeState)
    (p : PermutationPort) (E : QReg) {A : QReg} (ℓ : A ≃ LoggedSpec.In (.permutation p) × E) :
    IFreeM.IsChargeBound (hardwiredPermutationCall π p E ℓ) (portCharge classicalCharge) 0 :=
  IFreeM.IsChargeBound.mapLens keyLens
    (isChargeBound_of_charge_eq_zero
      (c := fun s a ↦ portCharge classicalCharge s (keyLens.toFunA s a))
      (fun _ c ↦ classicalCharge_keyLens c) _)

/-- **A signing answer makes no sponge call.** -/
theorem isChargeBound_hardwiredSigningAnswer_quantum (Δ : HardwiredData) (lr : LoggedRequest)
    (E : QReg) {A : QReg} (ℓ : A ≃ LoggedSpec.In (.signing lr) × E) :
    IFreeM.IsChargeBound (hardwiredSigningAnswer Δ lr E ℓ) (portCharge quantumCharge) 0 := by
  rw [hardwiredSigningAnswer, QComp.act_bind]
  refine (isChargeBound_portCharge_primBind_iff _ _ _ 0).2 fun _ ↦ ?_
  refine (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
    (isChargeBound_digestReads_quantum Δ lr.2) fun digest ↦ ?_).mono le_rfl
  refine (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) ?_ fun _ ↦
    IFreeM.isChargeBound_pure _ _).mono le_rfl
  have h := isChargeBound_programCalls (B := QReg.of (LoggedSpec.Out (.signing lr) × E))
    quantumCharge (k := 0) (fun _ ↦ le_rfl) (Δ.batch lr.1 lr.2 (signAnswerOf Δ digest))
  rw [Nat.mul_zero] at h
  exact h

/-- **A signing answer makes the signer's reads and the program calls of its batch**, at most
`signBound + batchBound` classical calls when `hrounds` and `hbatch` bound those. -/
theorem isChargeBound_hardwiredSigningAnswer_classical (Δ : HardwiredData) (lr : LoggedRequest)
    (E : QReg) {A : QReg} (ℓ : A ≃ LoggedSpec.In (.signing lr) × E) {signBound batchBound : ℕ}
    (hrounds : ∀ message f,
      3 * hashRounds (queries f (digestComputation Δ.secretKey message)) ≤ signBound)
    (hbatch : ∀ log message answer, (Δ.batch log message answer).length ≤ batchBound) :
    IFreeM.IsChargeBound (hardwiredSigningAnswer Δ lr E ℓ) (portCharge classicalCharge)
      (signBound + batchBound) := by
  rw [hardwiredSigningAnswer, QComp.act_bind]
  refine (isChargeBound_portCharge_primBind_iff _ _ _ _).2 fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (isChargeBound_digestReads_classical Δ lr.2 (hrounds lr.2))
    fun digest ↦ ?_
  refine (FreeM₂.isChargeBound_bind (n₂ := 0) ?_ fun _ ↦
    IFreeM.isChargeBound_pure _ _).mono le_rfl
  have h := isChargeBound_programCalls (B := QReg.of (LoggedSpec.Out (.signing lr) × E))
    classicalCharge (k := 1) (fun _ ↦ le_rfl) (Δ.batch lr.1 lr.2 (signAnswerOf Δ digest))
  rw [Nat.mul_one] at h
  exact h.mono (hbatch lr.1 lr.2 _)

/-- **The challenged adversary's sponge calls**: six per permutation call of the adversary. -/
theorem isChargeBound_hardwiredChallenged_quantum (Δ : HardwiredData) {A B : QReg} {α : Type}
    {x : QComp LoggedSpec A B α} {queries : ℕ}
    (hperm : IFreeM.IsChargeBound x (cmdCharge (loggedCharge permutationCharge)) queries) :
    IFreeM.IsChargeBound (hardwiredChallenged Δ x) (portCharge quantumCharge) (6 * queries) := by
  refine IFreeM.IsChargeBound.substitute_mul (hardwiredChallenge Δ) 6 (fun A c ↦ ?_) hperm
  rcases c with o | ⟨p | lr, E, ℓ⟩
  · exact (isChargeBound_portCharge_primBind_iff _ _ _ _).2 fun _ ↦
      IFreeM.isChargeBound_pure _ _
  · exact (isChargeBound_hardwiredPermutationCall_quantum Δ.inner p E ℓ).mono
      (by simp [cmdCharge, loggedCharge, permutationCharge])
  · refine (IFreeM.isChargeBound_bind (n₂ := 0)
      (isChargeBound_hardwiredSigningAnswer_quantum Δ lr E ℓ) fun _ _ ↦
        IFreeM.isChargeBound_pure _ _).mono ?_
    simp [cmdCharge, loggedCharge, permutationCharge]

/-- **The challenged adversary's classical calls**: the signer's reads and the program calls of
the batches, at most `signBound + batchBound` per signing request. -/
theorem isChargeBound_hardwiredChallenged_classical (Δ : HardwiredData) {A B : QReg}
    {α : Type} {x : QComp LoggedSpec A B α} {num_signatures signBound batchBound : ℕ}
    (hrounds : ∀ message f,
      3 * hashRounds (queries f (digestComputation Δ.secretKey message)) ≤ signBound)
    (hbatch : ∀ log message answer, (Δ.batch log message answer).length ≤ batchBound)
    (hsign : IFreeM.IsChargeBound x (cmdCharge (loggedCharge signingCharge)) num_signatures) :
    IFreeM.IsChargeBound (hardwiredChallenged Δ x) (portCharge classicalCharge)
      ((signBound + batchBound) * num_signatures) := by
  refine IFreeM.IsChargeBound.substitute_mul (hardwiredChallenge Δ) (signBound + batchBound)
    (fun A c ↦ ?_) hsign
  rcases c with o | ⟨p | lr, E, ℓ⟩
  · exact (isChargeBound_portCharge_primBind_iff _ _ _ _).2 fun _ ↦
      IFreeM.isChargeBound_pure _ _
  · exact (isChargeBound_hardwiredPermutationCall_classical Δ.inner p E ℓ).mono (Nat.zero_le _)
  · refine (IFreeM.isChargeBound_bind (n₂ := 0)
      (isChargeBound_hardwiredSigningAnswer_classical Δ lr E ℓ hrounds hbatch) fun _ _ ↦
        IFreeM.isChargeBound_pure _ _).mono ?_
    simp [cmdCharge, loggedCharge, signingCharge]

/-- **The sponge calls of the hardwired game**: six per permutation call of the adversary. -/
theorem isChargeBound_hardwiredGame_quantum (Δ : HardwiredData) (A : SchemeAdversary)
    {queries : ℕ} (hperm : ∀ pk, CallsAtMost (A pk) queries) :
    IFreeM.IsChargeBound (hardwiredGame Δ A) (portCharge quantumCharge) (6 * queries) := by
  let _ : ShakeTable := shakeTableOfView Δ.inner
  rw [hardwiredGame]
  refine (FreeM₂.isChargeBound_bind (n₂ := 0) ?_ fun run ↦ ?_).mono le_rfl
  · exact isChargeBound_hardwiredChallenged_quantum Δ (isChargeBound_logRequests permutationCharge
      _ [] (isChargeBound_withSigningLog (hperm _)))
  · exact FreeM₂.isChargeBound_bind (n₂ := 0)
      (isChargeBound_verifyReads_quantumCalls Δ.inner _ _ _) fun _ ↦
        IFreeM.isChargeBound_pure _ _

/-- **The classical calls of the hardwired game**: the signer's reads, the program calls of the
batches and the verifier's reads. -/
theorem isChargeBound_hardwiredGame_classical (Δ : HardwiredData) (A : SchemeAdversary)
    {num_signatures signBound batchBound : ℕ}
    (hrounds : ∀ message f,
      3 * hashRounds (queries f (digestComputation Δ.secretKey message)) ≤ signBound)
    (hbatch : ∀ log message answer, (Δ.batch log message answer).length ≤ batchBound)
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) :
    IFreeM.IsChargeBound (hardwiredGame Δ A) (portCharge classicalCharge)
      ((signBound + batchBound) * num_signatures + 3 * verifyRoundBound) := by
  let _ : ShakeTable := shakeTableOfView Δ.inner
  rw [hardwiredGame]
  refine FreeM₂.isChargeBound_bind ?_ fun run ↦ ?_
  · exact isChargeBound_hardwiredChallenged_classical Δ hrounds hbatch
      (isChargeBound_logRequests signingCharge _ [] (isChargeBound_withSigningLog (hsign _)))
  · exact (FreeM₂.isChargeBound_bind (n₂ := 0)
      (isChargeBound_verifyReads_classicalCalls Δ.inner _ _ _) fun _ ↦
        IFreeM.isChargeBound_pure _ _).mono le_rfl

end leanSphincs.Quantum.SufCma
