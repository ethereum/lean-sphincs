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
* **The signing requests** are answered by the signer run through the read ports
  (`signReads`, by `readEval` of `Quantum/VerifierReads.lean`) from the cache of the honest
  Keccak-256 cells (`keccakLog`: the cells of the rounds of every honest Keccak-256 call with
  the table's values, the part of the honest log `honestLog`, the cells of the rounds of every
  honest call, that the later parts hardwire): the signer's structural Keccak-256 calls, those
  of the message-independent computation `honestCallsOf` of `Quantum/SignerCalls.lean`, are
  answered off the cache, and only its message-dependent calls, the digest calls of the walk's
  attempts, read their cells (the design note's §3.3: the searches are classical read ports;
  decided 2026-12-10, the walk's digest cells stay read cells). The SHAKE256 calls are the
  table's (`tableShake`), so the cache needs none of the SHAKE256 rounds' cells, whose
  addresses carry the seed: free of them, the signer's program is a function of the honest
  values alone, which the lazy sampling of the later parts needs with the seed a hidden
  coordinate; a read of the signer at a SHAKE256 cell of the honest log is a read at a hidden
  cell, charged as such. Then the **program
  calls** of the request's disclosure batch (`programCalls`): the cells of the rounds of every
  honest input that the transcript so far did not make public and the transcript with this
  answer does (`batchInputs`, read off `Public` and the positions the answers' landings
  disclose, `disclosedAt`, `disclosedLog`, the schedule of §3.4; the encoding calls of a key at
  every counter it tried are public once its message is, `EncodingInput`,
  `keyMessagePosition`). Nothing is programmed at key generation.
* **The game** (`hardwiredGame θ A`): the honest keys from the table, the adversary against the
  hardwired challenger with its transcript kept, the verification of the forgery through the
  read ports (`verifyReads`, `Quantum/VerifierReads.lean`), and the winning condition of the
  classical statement's game on the transcript.

The budgets: `isChargeBound_logRequests`, the transcript changes no budget;
`isChargeBound_programCalls`, a batch costs its length in program calls;
`isChargeBound_signReads_classical`, a signing request costs three read calls per Keccak-256
round of the signer's run.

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

/-- **The pool of the honest inputs**: the Keccak-256 inputs of the honest calls (key generation
and the signer's message-independent calls, `Quantum/SignerCalls.lean`) at the table. -/
noncomputable def honestPool (L : HonestTable) : List HashInput :=
  (queries L.hashes (honestCallsOf L.seed)).filterMap keccakInputOf

/-- **The positions a landed signature discloses**, from the landing's index and the digest's
leaves: the FORS opening's positions and each layer's opened chain positions and path, with the
layer's digits from the table's selection; nothing when a layer has no selection, where no
signature is returned. `HonestTable.disclosedBy` is this at the honest landing
(`disclosedBy_eq_disclosedAt`). -/
def disclosedAt (L : HonestTable) (index : Index) (leaves : FTree → FLeaf) :
    Set ValuePosition :=
  if hlayers : ∀ lay, (L.layerSelect index lay).isSome then
    forsDisclosed index leaves ∪
      ⋃ lay, layerDisclosed lay (treeIndexAt index lay) (leafIndexAt index lay)
        ((L.layerSelect index lay).get (hlayers lay)).2
  else ∅

theorem disclosedBy_eq_disclosedAt (L : HonestTable) (message : Message) :
    L.disclosedBy message =
      match L.landing message with
      | none => ∅
      | some (randomness, _) =>
        disclosedAt L (L.index message randomness) (L.leaves message randomness) := by
  unfold HonestTable.disclosedBy disclosedAt
  rcases L.landing message with _ | ⟨randomness, index⟩ <;> rfl

/-- The positions an answer discloses: its landing's, when it carries a signature and a digest. -/
def disclosedOf (L : HonestTable) : SigningAnswer → Set ValuePosition
  | (some _, some digest) => disclosedAt L (digestIndex digest) (digestLeaves digest)
  | _ => ∅

/-- **The positions disclosed after a transcript**: the root, which the public key gives, and
each answer's. -/
def disclosedLog (L : HonestTable) (log : SigningLog Message SigningAnswer) :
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
def EncodingInput (L : HonestTable) (D : Set ValuePosition) (input : HashInput) : Prop :=
  ∃ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (counter : Counter),
    input = tweakableHashInput L.parameter (.encoding lay tree leaf)
      (L.keyMessage lay tree leaf ++ bytesBE 4 counter) ∧
      Known D (keyMessagePosition lay tree leaf)

/-- **The public inputs at the disclosed positions `D`**: the honest inputs of the public slots
(`Public`, `Quantum/HonestDisclosure.lean`) and the encoding inputs of the keys whose message is
computable (`EncodingInput`). -/
def PublicInput (L : HonestTable) (D : Set ValuePosition) (input : HashInput) : Prop :=
  (∃ s ∈ Public D, L.honestInput s = some input) ∨ EncodingInput L D input

/-- **The disclosure batch** from the positions `D` to the positions `D'`: the pool inputs public
at `D'` that were not public at `D`. -/
noncomputable def batchInputs (L : HonestTable) (D D' : Set ValuePosition) : List HashInput :=
  open scoped Classical in
  (honestPool L).filter fun input ↦ PublicInput L D' input ∧ ¬ PublicInput L D input

/-- The program ports of the batch of a request answered `answer` after the transcript `log`. -/
noncomputable def batchPorts (θ : DecomposedTable) (log : SigningLog Message SigningAnswer)
    (message : Message) (answer : SigningAnswer) : List (ProgramPort RateBits CapacityBits) :=
  (batchInputs (decomposedTable θ) (disclosedLog (decomposedTable θ) log)
    (disclosedLog (decomposedTable θ) (log ++ [⟨message, answer⟩]))).flatMap
    (inputPorts θ.1 θ.2.1)

/-! ## The signer through the read ports -/

/-- **The signer, then the digest at the signature's randomness**: a second query of a cell the
signer queried, so no new read; the digest's index and leaves are the landing the batch
discloses. -/
def signAndDigest (secretKey : Seeded.SecretKey) (message : Message) :
    OracleComp SchemeHashSpec SigningAnswer := do
  match ← (Seeded.sign secretKey message : OracleComp SchemeHashSpec (Option Signature)) with
  | none => return (none, none)
  | some sig =>
    let digest ← (Concrete.messageDigest secretKey.parameter secretKey.root message
      sig.randomness : OracleComp SchemeHashSpec MessageDigest)
    return (some sig, some digest)

/-- **The SHAKE256 calls answered by the table**, the Keccak-256 calls left as queries: a
two-oracle computation as a one-oracle computation whose calls are its Keccak-256 calls, those
the read ports answer. -/
def tableShake (L : SeededHashes) : QueryImpl SchemeHashSpec (OracleComp HashSpec)
  | .inl input => liftM (HashSpec.query input)
  | .inr call => pure (L.shakeValue call.1 call.2)

/-- **The signer's one-oracle computation** at the table: `signAndDigest` with its SHAKE256
calls answered by the table. -/
noncomputable def signComputation (θ : DecomposedTable) (message : Message) :
    OracleComp HashSpec SigningAnswer :=
  simulateQ (tableShake (decomposedTable θ).toSeededHashes)
    (signAndDigest (decomposedTable θ).secretKey message)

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

/-- **The rounds of the honest Keccak-256 calls** at a table: the rounds of every Keccak-256
query of key generation and of the signer's message-independent calls. -/
def keccakRoundSet (L : HonestTable) : Set SpongeState :=
  {round | ∃ input, .inl input ∈ queries L.hashes (honestCallsOf L.seed) ∧
    round ∈ roundsOf L.view (.inl input)}

/-- The honest Keccak-256 rounds are honest rounds. -/
theorem keccakRoundSet_subset_honestRoundSet (L : HonestTable) :
    keccakRoundSet L ⊆ honestRoundSet L :=
  fun _ ⟨input, hinput, hround⟩ ↦ ⟨.inl input, hinput, hround⟩

/-- **The signer's cache**: the cells of the honest Keccak-256 rounds with the table's values,
the part of the honest log without the cells of the SHAKE256 rounds, whose addresses carry the
seed. -/
noncomputable def keccakLog (θ : DecomposedTable) : ReadLog :=
  cellsOf θ.1 θ.2.1 (keccakRoundSet (decomposedTable θ))

open Classical in
/-- The cells of a smaller set of rounds are consistent with any keys consistent with those of
the larger. -/
theorem consistentKeys_cellsOf_of_subset {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate]
    [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity]
    (keys keys' : SpongeKeys Rate Capacity) (π : Equiv.Perm (Rate × Capacity))
    {rounds rounds' : Set (Rate × Capacity)} (hsub : rounds ⊆ rounds')
    (hcons : ConsistentKeys keys (cellsOf keys' π rounds').toSpongeDatabases) :
    ConsistentKeys keys (cellsOf keys' π rounds).toSpongeDatabases := by
  refine ⟨fun block keyIn h ↦ ?_, fun rateMid keyOut h ↦ ?_, fun capacity keyRate h ↦ ?_⟩
  · change (if ∃ round ∈ rounds, round.1 = block then some (keys'.capacityKeyIn block)
      else none) = some keyIn at h
    split_ifs at h with hc
    refine hcons.1 block keyIn ?_
    change (if ∃ round ∈ rounds', round.1 = block then some (keys'.capacityKeyIn block)
      else none) = some keyIn
    obtain ⟨round, hround, hblock⟩ := hc
    rw [ite_eq_left ⟨round, hsub hround, hblock⟩]
    exact h
  · change (if ∃ round ∈ rounds, (roundPair keys' π round.1 round.2).1 = rateMid then
      some (keys'.capacityKeyOut rateMid) else none) = some keyOut at h
    split_ifs at h with hc
    refine hcons.2.1 rateMid keyOut ?_
    change (if ∃ round ∈ rounds', (roundPair keys' π round.1 round.2).1 = rateMid then
      some (keys'.capacityKeyOut rateMid) else none) = some keyOut
    obtain ⟨round, hround, hmid⟩ := hc
    rw [ite_eq_left ⟨round, hsub hround, hmid⟩]
    exact h
  · change (if ∃ round ∈ rounds, roundCapacityOut keys' π round = capacity then
      some (keys'.rateKey capacity) else none) = some keyRate at h
    split_ifs at h with hc
    refine hcons.2.2 capacity keyRate ?_
    change (if ∃ round ∈ rounds', roundCapacityOut keys' π round = capacity then
      some (keys'.rateKey capacity) else none) = some keyRate
    obtain ⟨round, hround, hcap⟩ := hc
    rw [ite_eq_left ⟨round, hsub hround, hcap⟩]
    exact h

/-- Keys consistent with the honest log are consistent with the signer's cache. -/
theorem consistentKeys_keccakLog_of_honestLog (θ : DecomposedTable)
    {keys : SpongeKeys RateBits CapacityBits}
    (hcons : ConsistentKeys keys (honestLog θ).toSpongeDatabases) :
    ConsistentKeys keys (keccakLog θ).toSpongeDatabases :=
  consistentKeys_cellsOf_of_subset keys θ.1 θ.2.1
    (keccakRoundSet_subset_honestRoundSet (decomposedTable θ)) hcons

/-- **The signer through the read ports** from the signer's cache: `readEval` of the signer's
one-oracle computation, its value. -/
noncomputable def signReads {B : QReg} (θ : DecomposedTable) (message : Message) :
    QComp HardwiredSpec B B SigningAnswer :=
  (readEval θ.2.1 (B := B) (Memory := Unit) true (keccakLog θ) (signComputation θ message)).map
    fun r ↦ r.1.1

/-- **The signer makes no sponge call.** -/
theorem isChargeBound_signReads_quantum {B : QReg} (θ : DecomposedTable) (message : Message) :
    IFreeM.IsChargeBound (signReads (B := B) θ message) (portCharge quantumCharge) 0 :=
  isChargeBound_map _ _
    (isChargeBound_readEval_zero θ.2.1 quantumCharge
      (fun _ ↦ rfl) true _ _)

/-- **The signer's read calls**: three per Keccak-256 round of its run against any answer
function consistent with the signer's cache, at most `signBound` when `hrounds` bounds those. -/
theorem isChargeBound_signReads_classical {B : QReg} (θ : DecomposedTable) (message : Message)
    {signBound : ℕ} (hrounds : ∀ f, ConsistentLog θ.2.1 (keccakLog θ) f →
      3 * hashRounds (queries f (signComputation θ message)) ≤ signBound) :
    IFreeM.IsChargeBound (signReads (B := B) θ message) (portCharge classicalCharge) signBound :=
  isChargeBound_map _ _
    (isChargeBound_readEval θ.2.1 classicalCharge
      (fun _ ↦ le_rfl) (keccakLog θ) _ signBound hrounds)

/-! ## The hardwired challenger -/

/-- **The answer to a signing request** with the adversary's register `A ≃ Unit × E` held:
relabel the register, run the signer through the read ports, make the program calls of the
answer's batch, and return the answer. -/
noncomputable def hardwiredSigningAnswer (θ : DecomposedTable) (lr : LoggedRequest) (E : QReg)
    {A : QReg} (ℓ : A ≃ LoggedSpec.In (.signing lr) × E) :
    QComp HardwiredSpec A (QReg.of (LoggedSpec.Out (.signing lr) × E)) SigningAnswer :=
  (QComp.act (B := QReg.of (LoggedSpec.Out (.signing lr) × E)) (SubInstrument.relabel ℓ)).bind
    fun _ ↦ (signReads θ lr.2).bind fun answer ↦
      (programCalls (batchPorts θ lr.1 lr.2 answer)).bind fun _ ↦ QuantumComp₂.pure answer

/-- **The hardwired challenger**: a local operation is itself, a permutation call is simulated
by the key tables at the table's inner permutation, a signing request is answered by the signer
through the read ports, then the program calls of its batch. -/
noncomputable def hardwiredChallenge (θ : DecomposedTable) :
    CommandSubstitution (QuantumComp.toIPFunctor LocalSig.instruments.{0} LoggedSpec)
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} HardwiredSpec)
  | _, .prim o => QuantumComp.primBind o fun b ↦ QuantumComp.pure ⟨ULift.up b, rfl⟩
  | _, .query (.permutation p) E ℓ => hardwiredPermutationCall θ.2.1 p E ℓ
  | _, .query (.signing lr) E ℓ =>
    QuantumComp.bind (hardwiredSigningAnswer θ lr E ℓ) fun _ l ↦
      QuantumComp.pure ⟨ULift.up l.2, l.1.symm⟩

/-- The adversary's program with the hardwired challenger substituted. -/
noncomputable def hardwiredChallenged (θ : DecomposedTable) {A B : QReg} {α : Type}
    (x : QComp LoggedSpec A B α) : QComp HardwiredSpec A B α :=
  IFreeM.substitute (hardwiredChallenge θ) x

/-- The adversary of the statement, at leanSphincs's types. -/
abbrev SchemeAdversary : Type 1 :=
  Adversary PublicKey Message (Option Signature) (Message × Signature) SpongeState

/-- The winning condition of the classical statement's game (`SignatureScheme.withWin` at the
limit `signatureLimit`): at most `signatureLimit` signatures, none of them the forgery. -/
noncomputable def winning (log : SigningLog Message (Option Signature))
    (forgery : Message × Signature) : Bool :=
  (Rpm.rpmScheme.withWin signatureLimit).winningCondition log forgery

/-- **The SUF-CMA game against the hardwired challenger** at the table `θ`: the honest keys from
the table, the adversary with the transcript kept against the hardwired challenger, the
verification of the forgery through the read ports at the table's inner permutation, and the
winning condition on the transcript. -/
noncomputable def hardwiredGame (θ : DecomposedTable) (A : SchemeAdversary) :
    QComp HardwiredSpec (QReg.of Unit) (QReg.of Unit) Bool :=
  (hardwiredChallenged θ
    (logRequests (withSigningLog (A (decomposedTable θ).publicKey)) [])).bind fun run ↦
    (verifyReads θ.2.1 (B := QReg.of Unit) (Memory := Unit) (decomposedTable θ).publicKey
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
theorem isChargeBound_hardwiredSigningAnswer_quantum (θ : DecomposedTable) (lr : LoggedRequest)
    (E : QReg) {A : QReg} (ℓ : A ≃ LoggedSpec.In (.signing lr) × E) :
    IFreeM.IsChargeBound (hardwiredSigningAnswer θ lr E ℓ) (portCharge quantumCharge) 0 := by
  rw [hardwiredSigningAnswer, QComp.act_bind]
  refine (isChargeBound_portCharge_primBind_iff _ _ _ 0).2 fun _ ↦ ?_
  refine (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
    (isChargeBound_signReads_quantum θ lr.2) fun answer ↦ ?_).mono le_rfl
  refine (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) ?_ fun _ ↦
    IFreeM.isChargeBound_pure _ _).mono le_rfl
  have h := isChargeBound_programCalls (B := QReg.of (LoggedSpec.Out (.signing lr) × E))
    quantumCharge (k := 0) (fun _ ↦ le_rfl) (batchPorts θ lr.1 lr.2 answer)
  rw [Nat.mul_zero] at h
  exact h

/-- **A signing answer makes the signer's reads and the program calls of its batch**, at most
`signBound + batchBound` classical calls when `hrounds` and `hbatch` bound those. -/
theorem isChargeBound_hardwiredSigningAnswer_classical (θ : DecomposedTable) (lr : LoggedRequest)
    (E : QReg) {A : QReg} (ℓ : A ≃ LoggedSpec.In (.signing lr) × E) {signBound batchBound : ℕ}
    (hrounds : ∀ message f, ConsistentLog θ.2.1 (keccakLog θ) f →
      3 * hashRounds (queries f (signComputation θ message)) ≤ signBound)
    (hbatch : ∀ log message answer, (batchPorts θ log message answer).length ≤ batchBound) :
    IFreeM.IsChargeBound (hardwiredSigningAnswer θ lr E ℓ) (portCharge classicalCharge)
      (signBound + batchBound) := by
  rw [hardwiredSigningAnswer, QComp.act_bind]
  refine (isChargeBound_portCharge_primBind_iff _ _ _ _).2 fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (isChargeBound_signReads_classical θ lr.2 (hrounds lr.2))
    fun answer ↦ ?_
  refine (FreeM₂.isChargeBound_bind (n₂ := 0) ?_ fun _ ↦
    IFreeM.isChargeBound_pure _ _).mono le_rfl
  have h := isChargeBound_programCalls (B := QReg.of (LoggedSpec.Out (.signing lr) × E))
    classicalCharge (k := 1) (fun _ ↦ le_rfl) (batchPorts θ lr.1 lr.2 answer)
  rw [Nat.mul_one] at h
  exact h.mono (hbatch lr.1 lr.2 answer)

/-- **The challenged adversary's sponge calls**: six per permutation call of the adversary. -/
theorem isChargeBound_hardwiredChallenged_quantum (θ : DecomposedTable) {A B : QReg} {α : Type}
    {x : QComp LoggedSpec A B α} {queries : ℕ}
    (hperm : IFreeM.IsChargeBound x (cmdCharge (loggedCharge permutationCharge)) queries) :
    IFreeM.IsChargeBound (hardwiredChallenged θ x) (portCharge quantumCharge) (6 * queries) := by
  refine IFreeM.IsChargeBound.substitute_mul (hardwiredChallenge θ) 6 (fun A c ↦ ?_) hperm
  rcases c with o | ⟨p | lr, E, ℓ⟩
  · exact (isChargeBound_portCharge_primBind_iff _ _ _ _).2 fun _ ↦
      IFreeM.isChargeBound_pure _ _
  · exact (isChargeBound_hardwiredPermutationCall_quantum θ.2.1 p E ℓ).mono
      (by simp [cmdCharge, loggedCharge, permutationCharge])
  · refine (IFreeM.isChargeBound_bind (n₂ := 0)
      (isChargeBound_hardwiredSigningAnswer_quantum θ lr E ℓ) fun _ _ ↦
        IFreeM.isChargeBound_pure _ _).mono ?_
    simp [cmdCharge, loggedCharge, permutationCharge]

/-- **The challenged adversary's classical calls**: the signer's reads and the program calls of
the batches, at most `signBound + batchBound` per signing request. -/
theorem isChargeBound_hardwiredChallenged_classical (θ : DecomposedTable) {A B : QReg}
    {α : Type} {x : QComp LoggedSpec A B α} {num_signatures signBound batchBound : ℕ}
    (hrounds : ∀ message f, ConsistentLog θ.2.1 (keccakLog θ) f →
      3 * hashRounds (queries f (signComputation θ message)) ≤ signBound)
    (hbatch : ∀ log message answer, (batchPorts θ log message answer).length ≤ batchBound)
    (hsign : IFreeM.IsChargeBound x (cmdCharge (loggedCharge signingCharge)) num_signatures) :
    IFreeM.IsChargeBound (hardwiredChallenged θ x) (portCharge classicalCharge)
      ((signBound + batchBound) * num_signatures) := by
  refine IFreeM.IsChargeBound.substitute_mul (hardwiredChallenge θ) (signBound + batchBound)
    (fun A c ↦ ?_) hsign
  rcases c with o | ⟨p | lr, E, ℓ⟩
  · exact (isChargeBound_portCharge_primBind_iff _ _ _ _).2 fun _ ↦
      IFreeM.isChargeBound_pure _ _
  · exact (isChargeBound_hardwiredPermutationCall_classical θ.2.1 p E ℓ).mono (Nat.zero_le _)
  · refine (IFreeM.isChargeBound_bind (n₂ := 0)
      (isChargeBound_hardwiredSigningAnswer_classical θ lr E ℓ hrounds hbatch) fun _ _ ↦
        IFreeM.isChargeBound_pure _ _).mono ?_
    simp [cmdCharge, loggedCharge, signingCharge]

/-- **The sponge calls of the hardwired game**: six per permutation call of the adversary. -/
theorem isChargeBound_hardwiredGame_quantum (θ : DecomposedTable) (A : SchemeAdversary)
    {queries : ℕ} (hperm : ∀ pk, CallsAtMost (A pk) queries) :
    IFreeM.IsChargeBound (hardwiredGame θ A) (portCharge quantumCharge) (6 * queries) := by
  let _ : ShakeTable := (decomposedTable θ).shakeTable
  rw [hardwiredGame]
  refine (FreeM₂.isChargeBound_bind (n₂ := 0) ?_ fun run ↦ ?_).mono le_rfl
  · exact isChargeBound_hardwiredChallenged_quantum θ (isChargeBound_logRequests permutationCharge
      _ [] (isChargeBound_withSigningLog (hperm _)))
  · exact FreeM₂.isChargeBound_bind (n₂ := 0)
      (isChargeBound_verifyReads_quantumCalls θ.2.1 _ _ _) fun _ ↦
        IFreeM.isChargeBound_pure _ _

/-- **The classical calls of the hardwired game**: the signer's reads, the program calls of the
batches and the verifier's reads. -/
theorem isChargeBound_hardwiredGame_classical (θ : DecomposedTable) (A : SchemeAdversary)
    {num_signatures signBound batchBound : ℕ}
    (hrounds : ∀ message f, ConsistentLog θ.2.1 (keccakLog θ) f →
      3 * hashRounds (queries f (signComputation θ message)) ≤ signBound)
    (hbatch : ∀ log message answer, (batchPorts θ log message answer).length ≤ batchBound)
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) :
    IFreeM.IsChargeBound (hardwiredGame θ A) (portCharge classicalCharge)
      ((signBound + batchBound) * num_signatures + 3 * verifyRoundBound) := by
  let _ : ShakeTable := (decomposedTable θ).shakeTable
  rw [hardwiredGame]
  refine FreeM₂.isChargeBound_bind ?_ fun run ↦ ?_
  · exact isChargeBound_hardwiredChallenged_classical θ hrounds hbatch
      (isChargeBound_logRequests signingCharge _ [] (isChargeBound_withSigningLog (hsign _)))
  · exact (FreeM₂.isChargeBound_bind (n₂ := 0)
      (isChargeBound_verifyReads_classicalCalls θ.2.1 _ _ _) fun _ ↦
        IFreeM.isChargeBound_pure _ _).mono le_rfl

end leanSphincs.Quantum.SufCma
