module

public import Quantum.CoverageNumbers
public import Quantum.FinalAgreement

@[expose] public section

/-!
# The ideal game with programmed walk digests

Slice S5 of `quantum-security/qrpm-design.md` (§3.5, the event `CoverageHit`), step 4 of route
(a) of `quantum-security/OPEN-DECISIONS.md` §2, "The other cases of a win": the game the hop
from the ideal game with read digests leads to. Its signer computes nothing from `SK.prf` and
reads no cell: the `i`-th distinct signed message gets the randomizer `R_0` of the rate coin at
its randomizer slot (address type `254`, key pair `i`), and its walk's `j`-th attempt the output
of the rate coin at the walk slot (`walkSlot i j`, `Quantum/DigestCoins.lean`). The signer
programs the ideal records of every attempt it tries (`idealRound` at the walk slot, from the
zero state, at the attempt's one block), so that the attempt's input hashes to that output at
the hardwired cells, and then makes the program calls of the batch as before. So the landings
of the signer are those of the walks on the coins' streams, a function of the coins fixed in
advance.

* **The slots.** `startFields`, `startSlot`; `programmedStart coins i`, the `R_0` of
  the `i`-th message; `signingSlot log message`, the position of a message among the distinct
  messages of a transcript and itself.
* **The signer's digest.** `programmedLanding coins i`, the walk on the stream of the `i`-th
  slot (`walkLanding`, `Quantum/WalkLanding.lean`); `programmedDigest coins i`, the randomness of
  the landing attempt and its digest; `triedAttempts`, the attempts the walk tries.
* **The programmed attempts.** `attemptBlock`, the one block of a digest input;
  `attemptPorts`, the program ports of the ideal records of an attempt; `walkPorts`, those of
  the tried attempts.
* **The game.** `programmedSigningAnswer`, `programmedChallenge`, `programmedChallenged`,
  `programmedGameOutcome`, as the hardwired challenger and the outcome of the ideal game
  (`hardwiredSigningAnswer`, `hardwiredGameOutcome`) with the digest reads replaced by the
  programmed walk.

* **The signer's landings are covered** (`covered_walkCover_of_requestDigest`): every digest a
  request is answered with lands on a landing `walkCover coins` covers
  (`Quantum/CoverageNumbers.lean`).

**Status.** Definitions, with the landing of the programmed signer. The hop from the ideal game
and the reduction of a canonical opening to `CoverBad` in this game are later parts.
-/

open IPFunctor OracleComp OracleSpec
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum SufCma

variable [Params]

/-! ## The slots of the programmed signer -/

/-- The address fields of the randomizer slot of the `i`-th distinct signed message: address type
`254`, which no tweakable hash has, key pair `i`. -/
def startFields (i : Fin signatureLimit) : TweakFields :=
  ⟨0, 0, BitVec.ofNat 8 254, BitVec.ofNat 32 i, 0, 0⟩

/-- The randomizer slot of the `i`-th distinct signed message. -/
def startSlot (i : Fin signatureLimit) : CoinSlot :=
  (startFields i, ⟨0, zero_lt_maxRounds⟩, ⟨0, zero_lt_maxVisits⟩)

/-- **The programmed `R_0`** of the `i`-th distinct signed message: the randomizer read off the
rate coin at its randomizer slot, as `deriveRandomizer` reads it off a hash output. -/
def programmedStart (coins : Coins) (i : Fin signatureLimit) : Randomness :=
  truncateHashBE (rateOutput hashOutputBits (by decide) (coins ⟨.rateKey, startSlot i⟩))

/-- **The signing slot of a request**: the position of its message among the distinct messages
of the transcript and itself, in the order first met. -/
def signingSlot (log : SigningLog Message SigningAnswer) (message : Message) : ℕ :=
  (firstOccurrences (log.map (·.1) ++ [message])).idxOf message

/-! ## The programmed walk -/

/-- **The landing of the programmed walk** of the `i`-th slot: the first attempt whose output
on the coins' stream lands in the kept subtree, with its landing. -/
def programmedLanding (coins : Coins) (i : Fin signatureLimit) :
    Option (Fin digestAttemptLimit × Landing (Fin (2 ^ subtreeHeight)) FTree FLeaf) :=
  walkLanding attemptLanding (streamOf (walkSlotsOf coins) i)

/-- **The programmed digest** of the `i`-th slot: the randomness of the landing attempt and the
digest its output gives, none when no attempt lands. -/
def programmedDigest (coins : Coins) (i : Fin signatureLimit) :
    Option (Randomness × MessageDigest) :=
  (programmedLanding coins i).map fun p ↦
    (attemptRandomness (programmedStart coins i) p.1,
      BitVec.ofNat messageDigestBits (streamOf (walkSlotsOf coins) i p.1).toNat)

/-- The number of attempts the programmed walk of the `i`-th slot tries: up to the landing, or
all of them. -/
def triedAttempts (coins : Coins) (i : Fin signatureLimit) : ℕ :=
  match programmedLanding coins i with
  | some p => p.1.val + 1
  | none => digestAttemptLimit

/-- **The landing of the programmed walk is the walk on the coins' stream.** -/
theorem programmedLanding_map_snd (coins : Coins) (i : Fin signatureLimit) :
    (programmedLanding coins i).map Prod.snd =
      walkValue attemptLanding (streamOf (walkSlotsOf coins) i) :=
  rfl

/-- The landing of a walk is the landing of the attempt it stops at. -/
theorem attemptLanding_of_walkLanding {V : Type} [Fintype V] [DecidableEq V]
    (landingOf : HashOutput → Option V) :
    ∀ {limit : ℕ} (attempts : Fin limit → HashOutput) {p : Fin limit} {v : V},
      walkLanding landingOf attempts = some (p, v) → landingOf (attempts p) = some v
  | 0, _, p, _, _ => p.elim0
  | limit + 1, attempts, p, v, h => by
    unfold walkLanding at h
    rcases hfirst : landingOf (attempts 0) with _ | w
    · rw [hfirst] at h
      obtain ⟨⟨q, w'⟩, hq, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.map, id_eq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact attemptLanding_of_walkLanding landingOf (Fin.tail attempts) hq
    · rw [hfirst] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact hfirst

/-- **The programmed digest lands where the walk on the coins' stream lands**: its index and
leaves are the walk's kept landing. -/
theorem digestLanding_of_programmedDigest {coins : Coins} {i : Fin signatureLimit}
    {randomness : Randomness} {digest : MessageDigest}
    (h : programmedDigest coins i = some (randomness, digest)) :
    ∃ v, walkValue attemptLanding (streamOf (walkSlotsOf coins) i) = some v ∧
      digestLanding digest = (keptIndex v.1, v.2) := by
  obtain ⟨⟨p, v⟩, hp, he⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, rfl⟩ := Prod.mk.inj he
  refine ⟨v, ?_, ?_⟩
  · rw [← programmedLanding_map_snd, hp]
    rfl
  · have hland := attemptLanding_of_walkLanding attemptLanding _ hp
    exact (attemptLanding_eq_some_iff _ v).1 hland

/-- **The walk cover covers every programmed digest's landing.** -/
theorem covered_walkCover_of_programmedDigest {coins : Coins} {i : Fin signatureLimit}
    {randomness : Randomness} {digest : MessageDigest}
    (h : programmedDigest coins i = some (randomness, digest)) :
    Covered (walkCover coins) (digestLanding digest) := by
  obtain ⟨v, hv, hd⟩ := digestLanding_of_programmedDigest h
  intro κ
  rw [hd, walkCover, keptDisclosures_keptIndex, mem_disclosedSome]
  exact ⟨i, v, hv, rfl, rfl⟩

/-! ## The programmed attempts -/

/-- The one block of a digest input (the input is `132` bytes, one block of the rate). -/
def attemptBlock (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) : RateBits :=
  (blocks padFirst (messageDigestInput parameter root message randomness)).headD 0

/-- **The program ports of an attempt**: the ports of the ideal records of its one round at the
walk slot, from the zero state, at the attempt's block. -/
def attemptPorts (π : Equiv.Perm SpongeState) (coins : Coins) (pk : PublicKey) (message : Message)
    (i : Fin signatureLimit) (j : Fin digestAttemptLimit) :
    List (ProgramPort RateBits CapacityBits) :=
  (idealRound π coins (walkSlot i j) 0
    (attemptBlock pk.parameter pk.root message
      (attemptRandomness (programmedStart coins i) j))).map recordPort

/-- **The program ports of the programmed walk**: those of every attempt it tries, in order. -/
def walkPorts (π : Equiv.Perm SpongeState) (coins : Coins) (pk : PublicKey) (message : Message)
    (i : Fin signatureLimit) : List (ProgramPort RateBits CapacityBits) :=
  ((List.finRange digestAttemptLimit).filter fun j ↦ j.val < triedAttempts coins i).flatMap
    (attemptPorts π coins pk message i)

/-! ## The game -/

/-- The programmed digest of a request, none when its slot is beyond the signature limit. -/
def requestDigest (coins : Coins) (lr : LoggedRequest) : Option (Randomness × MessageDigest) :=
  if h : signingSlot lr.1 lr.2 < signatureLimit then programmedDigest coins ⟨_, h⟩ else none

/-- **The walk cover covers every digest a request is answered with.** -/
theorem covered_walkCover_of_requestDigest {coins : Coins} {lr : LoggedRequest}
    {randomness : Randomness} {digest : MessageDigest}
    (h : requestDigest coins lr = some (randomness, digest)) :
    Covered (walkCover coins) (digestLanding digest) := by
  unfold requestDigest at h
  split_ifs at h
  exact covered_walkCover_of_programmedDigest h

/-- The walk ports of a request, none when its slot is beyond the signature limit. -/
def requestPorts (π : Equiv.Perm SpongeState) (coins : Coins) (pk : PublicKey)
    (lr : LoggedRequest) : List (ProgramPort RateBits CapacityBits) :=
  if h : signingSlot lr.1 lr.2 < signatureLimit then walkPorts π coins pk lr.2 ⟨_, h⟩ else []

/-- **The answer to a signing request with programmed walk digests**: relabel the register,
program the walk's tried attempts, make the program calls of the batch of the answer at the
programmed digest, and return the answer (`signAnswerOf`). -/
noncomputable def programmedSigningAnswer (Δ : HardwiredData) (coins : Coins) (lr : LoggedRequest)
    (E : QReg) {A : QReg} (ℓ : A ≃ LoggedSpec.In (.signing lr) × E) :
    QComp HardwiredSpec A (QReg.of (LoggedSpec.Out (.signing lr) × E)) SigningAnswer :=
  (QComp.act (B := QReg.of (LoggedSpec.Out (.signing lr) × E)) (SubInstrument.relabel ℓ)).bind
    fun _ ↦ (programCalls (requestPorts Δ.inner coins Δ.publicKey lr)).bind fun _ ↦
      (programCalls (Δ.batch lr.1 lr.2 (signAnswerOf Δ (requestDigest coins lr)))).bind fun _ ↦
        QuantumComp₂.pure (signAnswerOf Δ (requestDigest coins lr))

/-- **The challenger with programmed walk digests**: as the hardwired challenger, with the
signing requests answered by `programmedSigningAnswer`. -/
noncomputable def programmedChallenge (Δ : HardwiredData) (coins : Coins) :
    CommandSubstitution (QuantumComp.toIPFunctor LocalSig.instruments.{0} LoggedSpec)
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} HardwiredSpec)
  | _, .prim o => QuantumComp.primBind o fun b ↦ QuantumComp.pure ⟨ULift.up b, rfl⟩
  | _, .query (.permutation p) E ℓ => hardwiredPermutationCall Δ.inner p E ℓ
  | _, .query (.signing lr) E ℓ =>
    QuantumComp.bind (programmedSigningAnswer Δ coins lr E ℓ) fun _ l ↦
      QuantumComp.pure ⟨ULift.up l.2, l.1.symm⟩

/-- The adversary's program with the programmed challenger substituted. -/
noncomputable def programmedChallenged (Δ : HardwiredData) (coins : Coins) {A B : QReg}
    {α : Type} (x : QComp LoggedSpec A B α) : QComp HardwiredSpec A B α :=
  IFreeM.substitute (programmedChallenge Δ coins) x

/-- **The outcome of the game with programmed walk digests**: as `hardwiredGameOutcome`, with the
programmed challenger. -/
noncomputable def programmedGameOutcome (Δ : HardwiredData) (coins : Coins)
    (A : SchemeAdversary) :
    QComp HardwiredSpec (QReg.of Unit) (QReg.of Unit)
      (((Message × Signature) × SigningLog Message (Option Signature)) × (Bool × ReadLog × Bool)) :=
  (programmedChallenged Δ coins (logRequests (withSigningLog (A Δ.publicKey)) [])).bind
    fun run ↦
    (verifyReads Δ.inner (B := QReg.of Unit) (Memory := Unit) Δ.publicKey run.1.1 run.1.2).bind
      fun result ↦ QuantumComp₂.pure (run, result.1)

end leanSphincs.Quantum

end
