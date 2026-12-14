module

public import Proof.Quantum.Games.HashBridge
public import Proof.Quantum.RomClassical.Calls
public import Proof.Quantum.RomAverage.Game
public import Proof.Quantum.RomAverage.Cost

@[expose] public section

/-!
# Classical adversaries of the QROM game

An adversary of the classical game of `Proof/Rom/Game.lean` (`Game.Adversary`, at the parameters of a
profile) is an adversary of the QROM game `romWin` (`embed`): it keeps its long Keccak-256 and
SHAKE256 inputs in its own lazy table and asks the short ones at their addresses
(`RomAverage.internalize`), decodes the public key and the signing answers, encodes its requests and
forgery, and stops with a losing forgery before a request beyond `signatureLimit` (`byteAdversary`);
every query is asked classically (`romCalls`).

At fixed tables `H`, `X` and seed `s` it wins the QROM game with the probability that the internalized
adversary wins the typed game at `romKeccak address H`, `romShake address X p` (`embed_win`). Its
budgets are those of `Bounded` (`embed_bounded`): the adversary's own hash calls are direct calls,
and at most `signatureLimit = p.limit` signing requests are asked on every path.

Its law is the encoded law of the typed forgery and transcript on transcripts of at most
`signatureLimit` requests, at fixed tables and averaged against the lazy two-oracle game
(`embed_law`, `embed_law_image`, `avg_embed_law`, `avg_embed_law_image`). Without the cutoff,
`embedAll` has the encoded law of the forgery and the whole transcript for every event, over-limit
transcripts included (`embedAll_law`, `embedAll_law_image`, `avg_embedAll_law`,
`avg_embedAll_law_image`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumGame.RomClassical

open Spec QuantumBridge _root_.Quantum.Qrom Quantum.Codec _root_.leanSphincs.QuantumGame.Embedding
open Quantum.RomAverage (ShortSpec)

variable (p : Profile)

/-- The internalized typed adversary at the bit orders of the codec. -/
noncomputable def internalized (adv : @Game.Adversary p.params) : TypedAdversary p ShortSpec :=
  @Quantum.RomAverage.internalize p.params digestEquiv (expansionEquiv p) adv

/-- **The QROM adversary of a classical adversary.** -/
noncomputable def embed (adv : @Game.Adversary p.params) : Adversary (romReg Address) :=
  romCalls.embed (byteAdversary p (internalized p adv))

theorem signatureLimit_eq : @signatureLimit p.params = p.limit := by
  cases p <;> rfl

variable {p}

/-- **The embedded adversary at fixed tables.** -/
theorem embed_win (adv : @Game.Adversary p.params) (H : Address → DigestResponse)
    (X : Address → ExpansionResponse) (s : Seed) :
    win (romAct H X) (honest p s (romHashes address H X)) (embed p adv) =
      Pr{let z ← simulateQ (Quantum.RomAverage.answerImpl H X)
          (phase (signOf p (romKeccak address H) (romShake address X p) (romKeys p address H X s).2)
            (internalized p adv (romKeys p address H X s).1))}[
        typedWin p (verifyOf p (romKeccak address H)) (romKeys p address H X s).1 z = true] := by
  rw [embed, win_embed_byteAdversary (romAct H X) romCalls (romAnswer H X) (romCalls_answer H X)
    (hashesAgree_rom address H X p) s, answerImpl_romAnswer]

/-- **The law of the embedded adversary at fixed tables**: a typed event on transcripts of at
most `signatureLimit` requests, which may read whether the forgery verifies, has the mass of its
encoded image. -/
theorem embed_law_image (adv : @Game.Adversary p.params) (H : Address → DigestResponse)
    (X : Address → ExpansionResponse) (s : Seed)
    (E : (@SignedMessage p.params × QueryLog (@SigningSpec p.params)) × Bool → Prop) :
    law (romAct H X) (honest p s (romHashes address H X)) (embed p adv)
        {o | ∃ z, @SigningTranscript.Valid p.params z.2 ∧
          E (z, verifyOf p (romKeccak address H) (romKeys p address H X s).1
            (@SignedMessage.message p.params z.1) (@SignedMessage.signature p.params z.1)) ∧
          encOutput z = o} =
      Pr{let z ← @Quantum.RomAverage.internalRun p.params digestEquiv (expansionEquiv p) H X s adv}[
        @SigningTranscript.Valid p.params z.2 ∧
          E (z, @Quantum.RomAverage.verifyAt p.params digestEquiv (expansionEquiv p) H X s z.1)] := by
  rw [embed, law_embed_byteAdversary_image (romAct H X) romCalls (romAnswer H X)
    (romCalls_answer H X) (hashesAgree_rom address H X p) s, answerImpl_romAnswer]
  rfl

/-- The law of the embedded adversary at fixed tables on a set of outputs without the cutoff's
forgery. -/
theorem embed_law (adv : @Game.Adversary p.params) (H : Address → DigestResponse)
    (X : Address → ExpansionResponse) (s : Seed) (S : Set Output) (hS : ∀ log, (dummy, log) ∉ S) :
    law (romAct H X) (honest p s (romHashes address H X)) (embed p adv) S =
      Pr{let z ← @Quantum.RomAverage.internalRun p.params digestEquiv (expansionEquiv p) H X s adv}[
        @SigningTranscript.Valid p.params z.2 ∧ encOutput z ∈ S] := by
  rw [embed, law_embed_byteAdversary (romAct H X) romCalls (romAnswer H X)
    (romCalls_answer H X) (hashesAgree_rom address H X p) s _ S hS, answerImpl_romAnswer]
  rfl

theorem bound_le (p : Profile) : @Security.Short.bound p.params ≤ 842 := by
  cases p <;> decide

/-- **The QROM game of a classical adversary is the classical game**: the embedded adversary wins
`romWin` with the probability that the adversary wins the game of `Proof/Rom/Game.lean`. -/
theorem romWin_embed (adv : @Game.Adversary p.params) :
    romWin p (embed p adv) = @Game.forgeAdvantage p.params adv := by
  rw [romWin, romAt, @Quantum.RomAverage.forgeAdvantage_eq p.params digestEquiv (expansionEquiv p) (bound_le p) adv]
  refine avg_congr fun H ↦ avg_congr fun X ↦ avg_congr fun s ↦ ?_
  rw [hashScheme_eq, embed_win]
  rfl

/-- **The transcript law of the embedded adversary, averaged**: over uniform tables and seed, the
law of the QROM game on the encoded image of a typed event of the forgery, the signing transcript
and the verification bit is the probability, in the lazy two-oracle game of `Proof/Rom/Game.lean`,
that the transcript has at most `signatureLimit` requests and the event holds. -/
theorem avg_embed_law_image (adv : @Game.Adversary p.params)
    (E : (@SignedMessage p.params × QueryLog (@SigningSpec p.params)) × Bool → Prop) :
    (avg fun H : Address → DigestResponse ↦ avg fun X : Address → ExpansionResponse ↦
      avg fun s : Seed ↦ law (romAct H X) (honest p s (romHashes address H X)) (embed p adv)
        {o | ∃ z, @SigningTranscript.Valid p.params z.2 ∧
          E (z, verifyOf p (romKeccak address H) (romKeys p address H X s).1
            (@SignedMessage.message p.params z.1) (@SignedMessage.signature p.params z.1)) ∧
          encOutput z = o}) =
      Pr{let z ← (simulateQ (@Quantum.RomAverage.lazyImpl p.params)
          (@Quantum.RomAverage.transcriptGame p.params adv)).run' ∅}[
        @SigningTranscript.Valid p.params z.1.2 ∧ E z] := by
  rw [@Quantum.RomAverage.transcript_eq p.params digestEquiv (expansionEquiv p) (bound_le p) adv]
  exact avg_congr fun H ↦ avg_congr fun X ↦ avg_congr fun s ↦ embed_law_image adv H X s E

/-- The averaged law of the embedded adversary on a set of outputs without the cutoff's forgery:
the probability, in the lazy two-oracle game, of a transcript of at most `signatureLimit` requests
whose encoding lies in the set. -/
theorem avg_embed_law (adv : @Game.Adversary p.params) (S : Set Output)
    (hS : ∀ log, (dummy, log) ∉ S) :
    (avg fun H : Address → DigestResponse ↦ avg fun X : Address → ExpansionResponse ↦
      avg fun s : Seed ↦ law (romAct H X) (honest p s (romHashes address H X)) (embed p adv) S) =
      Pr{let z ← (simulateQ (@Quantum.RomAverage.lazyImpl p.params)
          (@Quantum.RomAverage.transcriptGame p.params adv)).run' ∅}[
        @SigningTranscript.Valid p.params z.1.2 ∧ encOutput z.1 ∈ S] := by
  rw [@Quantum.RomAverage.transcript_eq p.params digestEquiv (expansionEquiv p) (bound_le p) adv]
  exact avg_congr fun H ↦ avg_congr fun X ↦ avg_congr fun s ↦ embed_law adv H X s S hS

/-! ## Without a signing cutoff -/

variable (p) in
/-- **The QROM adversary of a classical adversary, without a signing cutoff.** -/
noncomputable def embedAll (adv : @Game.Adversary p.params) : Adversary (romReg Address) :=
  romCalls.embed (byteAdversaryAll p (internalized p adv))

/-- **The law of the uncapped embedded adversary at fixed tables**: every typed event of the
forgery, the whole signing transcript and the verification bit has the mass of its encoded image. -/
theorem embedAll_law_image (adv : @Game.Adversary p.params) (H : Address → DigestResponse)
    (X : Address → ExpansionResponse) (s : Seed)
    (E : (@SignedMessage p.params × QueryLog (@SigningSpec p.params)) × Bool → Prop) :
    law (romAct H X) (honest p s (romHashes address H X)) (embedAll p adv)
        {o | ∃ z, E (z, verifyOf p (romKeccak address H) (romKeys p address H X s).1
            (@SignedMessage.message p.params z.1) (@SignedMessage.signature p.params z.1)) ∧
          encOutput z = o} =
      Pr{let z ← @Quantum.RomAverage.internalRun p.params digestEquiv (expansionEquiv p) H X s adv}[
        E (z, @Quantum.RomAverage.verifyAt p.params digestEquiv (expansionEquiv p) H X s z.1)] := by
  rw [embedAll, law_embed_byteAdversaryAll_image (romAct H X) romCalls (romAnswer H X)
    (romCalls_answer H X) (hashesAgree_rom address H X p) s, answerImpl_romAnswer]
  rfl

/-- The law of the uncapped embedded adversary at fixed tables, on every set of outputs. -/
theorem embedAll_law (adv : @Game.Adversary p.params) (H : Address → DigestResponse)
    (X : Address → ExpansionResponse) (s : Seed) (S : Set Output) :
    law (romAct H X) (honest p s (romHashes address H X)) (embedAll p adv) S =
      Pr{let z ← @Quantum.RomAverage.internalRun p.params digestEquiv (expansionEquiv p) H X s adv}[
        encOutput z ∈ S] := by
  rw [embedAll, law_embed_byteAdversaryAll (romAct H X) romCalls (romAnswer H X)
    (romCalls_answer H X) (hashesAgree_rom address H X p) s _ S, answerImpl_romAnswer]
  rfl

/-- **The transcript law of the uncapped embedded adversary, averaged**: over uniform tables and
seed, the law of the QROM game on the encoded image of any typed event of the forgery, the signing
transcript and the verification bit is its probability in the lazy two-oracle game of
`Proof/Rom/Game.lean`, over-limit transcripts included. -/
theorem avg_embedAll_law_image (adv : @Game.Adversary p.params)
    (E : (@SignedMessage p.params × QueryLog (@SigningSpec p.params)) × Bool → Prop) :
    (avg fun H : Address → DigestResponse ↦ avg fun X : Address → ExpansionResponse ↦
      avg fun s : Seed ↦ law (romAct H X) (honest p s (romHashes address H X)) (embedAll p adv)
        {o | ∃ z, E (z, verifyOf p (romKeccak address H) (romKeys p address H X s).1
            (@SignedMessage.message p.params z.1) (@SignedMessage.signature p.params z.1)) ∧
          encOutput z = o}) =
      Pr{let z ← (simulateQ (@Quantum.RomAverage.lazyImpl p.params)
          (@Quantum.RomAverage.transcriptGame p.params adv)).run' ∅}[E z] := by
  rw [@Quantum.RomAverage.transcript_eq p.params digestEquiv (expansionEquiv p) (bound_le p) adv]
  exact avg_congr fun H ↦ avg_congr fun X ↦ avg_congr fun s ↦ embedAll_law_image adv H X s E

/-- The averaged law of the uncapped embedded adversary on every set of outputs: the probability,
in the lazy two-oracle game, that the encoded forgery and transcript lie in the set. -/
theorem avg_embedAll_law (adv : @Game.Adversary p.params) (S : Set Output) :
    (avg fun H : Address → DigestResponse ↦ avg fun X : Address → ExpansionResponse ↦
      avg fun s : Seed ↦ law (romAct H X) (honest p s (romHashes address H X)) (embedAll p adv) S) =
      Pr{let z ← (simulateQ (@Quantum.RomAverage.lazyImpl p.params)
          (@Quantum.RomAverage.transcriptGame p.params adv)).run' ∅}[encOutput z.1 ∈ S] := by
  rw [@Quantum.RomAverage.transcript_eq p.params digestEquiv (expansionEquiv p) (bound_le p) adv]
  exact avg_congr fun H ↦ avg_congr fun X ↦ avg_congr fun s ↦ embedAll_law adv H X s S

/-- **The budgets of the embedded adversary**: an adversary of `Proof/Rom/Game.lean` that itself
makes at most `q` hash calls on every path makes at most `q` direct calls in the QROM game and at
most `p.limit` signing requests. -/
theorem embed_bounded (adv : @Game.Adversary p.params) {q : ℕ}
    (h : @Game.HasOwnQueryBound p.params adv q) : Bounded (embed p adv) q p.limit := by
  rw [← signatureLimit_eq]
  exact bounded_embed_byteAdversary romCalls (internalized p adv)
    (@Quantum.RomAverage.shortCost p.params)
    (fun t ↦ by rcases t with _ | _ <;> exact le_rfl)
    (@Quantum.RomAverage.internalize_cost p.params digestEquiv (expansionEquiv p) adv q h)

end leanSphincs.QuantumGame.RomClassical
