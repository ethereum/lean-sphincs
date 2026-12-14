module

public import Proof.Quantum.RomAverage.Internal
public import Proof.Spec.Decode

@[expose] public section

/-!
# The random-oracle game as an average over tables, seeds and fixed functions

`forgeAdvantage_eq`: the advantage of any adversary in the lazy two-oracle game of
`Proof/Rom/Game.lean` is the average, over two uniform tables `H : Address → DigestResponse`,
`X : Address → ExpansionResponse` and a uniform 32-byte seed `s`, of the probability that `gameAt` returns
`true`. In `gameAt` the keys, the signer and the verifier are evaluated at the fixed functions
`keccakAt eH H` and `shakeAt eX X`, and the adversary is internalized (`internalize`): its long hash inputs
are answered from its own coins, its short ones by the two short ports, answered by the tables
(`answerImpl`). Every hash query of the internalized adversary is a query to a short port
(`internalize_cost`), so its short-port charge is at most its own hash-query count.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Quantum.RomAverage

open QuantumBridge Rpm QuantumGame

variable [Params] (eH : _root_.Quantum.Qrom.DigestResponse ≃ HashOutput)
  (eX : _root_.Quantum.Qrom.ExpansionResponse ≃ ShakeOutput)

/-- The internalized adversary's run, through `swap_run`. -/
theorem internal_run_eq (H : Address → _root_.Quantum.Qrom.DigestResponse)
    (X : Address → _root_.Quantum.Qrom.ExpansionResponse) (adv : Game.Adversary) (pk : PublicKey)
    (sk : Seeded.SecretKey) :
    simulateQ (answerImpl H X) ((simulateQ (signImpl fun m =>
        @Seeded.sign _ Id _ (idHash (keccakAt eH H)) (idShake (shakeAt eX X)) sk m)
      (internalize eH eX adv pk)).run) =
      (fun r => r.1) <$> leftRun eH eX H X sk (adv.main pk) ∅ := by
  have h := swap_run eH eX H X sk (adv.main pk) ∅
  have h' := congrArg (fun z => (fun r : (SignedMessage × Cache) × Log => (r.1.1, r.2)) <$> z) h
  simp only [Functor.map_map] at h'
  rw [h']
  simp only [rightRun, internalize, StateT.run'_eq, simulateQ_map, WriterT.run_map']
  rfl

/-- The game of `Proof/Rom/Game.lean` up to the verification: the forgery, the signing log and
whether the forgery verifies. -/
noncomputable def transcriptGame (adv : Game.Adversary) :
    OracleComp HashWorld ((SignedMessage × QueryLog SigningSpec) × Bool) := do
  let seed ← liftM sampleMasterSeed
  let (pk, sk) ← liftM (Seeded.keygenFromSeed seed :
    OracleComp HashesSpec (PublicKey × Seeded.SecretKey))
  let ((forgery, log) : SignedMessage × QueryLog SigningSpec) ←
    (simulateQ (QueryImpl.ofLift HashWorld
      (WriterT (QueryLog SigningSpec) (OracleComp HashWorld)) + Game.signingOracle sk)
      (adv.main pk)).run
  let verified ← liftM (Concrete.verify pk forgery.message forgery.signature :
    OracleComp HashSpec Bool)
  return ((forgery, log), verified)

/-- The win of the game is read from its transcript. -/
def winOf (z : (SignedMessage × QueryLog SigningSpec) × Bool) : Bool :=
  decide (SigningTranscript.Valid z.1.2 ∧ ¬SigningTranscript.Contains z.1.2 z.1.1) && z.2

theorem gameCore_eq (adv : Game.Adversary) : Game.gameCore adv = winOf <$> transcriptGame adv := by
  simp only [Game.gameCore, transcriptGame, map_bind, map_pure, winOf]

/-- The keys at the fixed functions of the tables and a seed. -/
noncomputable def keysAt (H : Address → _root_.Quantum.Qrom.DigestResponse)
    (X : Address → _root_.Quantum.Qrom.ExpansionResponse) (s : QuantumGame.Seed) :
    PublicKey × Seeded.SecretKey :=
  @Seeded.keygenFromSeed _ Id _ (idHash (keccakAt eH H)) (idShake (shakeAt eX X)) (Spec.decSeed s)

/-- The internalized run at fixed tables and seed: the forgery and the signing log, the short ports
answered by the tables and the signer at the fixed functions. -/
noncomputable def internalRun (H : Address → _root_.Quantum.Qrom.DigestResponse)
    (X : Address → _root_.Quantum.Qrom.ExpansionResponse) (s : QuantumGame.Seed)
    (adv : Game.Adversary) : ProbComp (SignedMessage × QueryLog SigningSpec) :=
  simulateQ (answerImpl H X) ((simulateQ (signImpl fun m =>
      @Seeded.sign _ Id _ (idHash (keccakAt eH H)) (idShake (shakeAt eX X)) (keysAt eH eX H X s).2 m)
    (internalize eH eX adv (keysAt eH eX H X s).1)).run)

/-- Whether a forgery verifies at the fixed functions under the keys of a seed. -/
noncomputable def verifyAt (H : Address → _root_.Quantum.Qrom.DigestResponse)
    (X : Address → _root_.Quantum.Qrom.ExpansionResponse) (s : QuantumGame.Seed)
    (forgery : SignedMessage) : Bool :=
  @Concrete.verify _ Id _ (idHash (keccakAt eH H)) (keysAt eH eX H X s).1 forgery.message
    forgery.signature

/-- The transcript game against the split oracles after the seed. -/
theorem split_transcript_seed (H : Address → _root_.Quantum.Qrom.DigestResponse)
    (X : Address → _root_.Quantum.Qrom.ExpansionResponse) (adv : Game.Adversary)
    (s : QuantumGame.Seed) :
    (simulateQ (splitImpl (keccakAt eH H) (shakeAt eX X)) (do
        let (pk, sk) ← liftM (Seeded.keygenFromSeed (Spec.decSeed s) :
          OracleComp HashesSpec (PublicKey × Seeded.SecretKey))
        let ((forgery, log) : SignedMessage × QueryLog SigningSpec) ←
          (simulateQ (QueryImpl.ofLift HashWorld
            (WriterT (QueryLog SigningSpec) (OracleComp HashWorld)) + Game.signingOracle sk)
            (adv.main pk)).run
        let verified ← liftM (Concrete.verify pk forgery.message forgery.signature :
          OracleComp HashSpec Bool)
        return ((forgery, log), verified))).run' ∅ =
      (fun z => (z, verifyAt eH eX H X s z.1)) <$> internalRun eH eX H X s adv := by
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, keygen_split, pure_bind]
  simp only [internalRun, verifyAt, keysAt]
  generalize (@Seeded.keygenFromSeed _ Id _ (idHash (keccakAt eH H)) (idShake (shakeAt eX X))
    (Spec.decSeed s)) = keys
  rcases keys with ⟨pk, sk⟩
  rw [internal_run_eq]
  simp only [StateT.run_bind, simulateQ_bind, verify_split, pure_bind, simulateQ_pure,
    StateT.run_pure, map_bind, map_pure, Functor.map_map]
  rw [map_eq_bind_pure_comp]
  rfl

/-- **The transcript law.** Every event of the forgery, the signing log and the verification bit of the
lazy two-oracle game has the probability of the average, over uniform tables on addresses and a uniform
seed, of the internalized run with the verification at the fixed functions. -/
theorem transcript_eq (hb : Security.Short.bound ≤ 842) (adv : Game.Adversary)
    (E : (SignedMessage × QueryLog SigningSpec) × Bool → Prop) :
    Pr{let z ← (simulateQ lazyImpl (transcriptGame adv)).run' ∅}[E z] =
      avg fun H => avg fun X => avg fun s : QuantumGame.Seed =>
        Pr{let z ← internalRun eH eX H X s adv}[E (z, verifyAt eH eX H X s z.1)] := by
  rw [prEvent_lazy eH eX hb]
  refine avg_congr fun H => avg_congr fun X => ?_
  rw [transcriptGame, simulateQ_bind, StateT.run'_eq, StateT.run_bind, splitImpl,
    roSim.run_liftM, bind_map_left, map_bind, sampleMasterSeed, prEvent_uniform_bind,
    ← avg_equiv (Equiv.ofBijective Spec.decSeed Spec.decSeed_bijective)]
  refine avg_congr fun s => ?_
  have h := split_transcript_seed eH eX H X adv s
  rw [splitImpl, StateT.run'_eq] at h
  simp only [Equiv.ofBijective_apply]
  rw [h, Functor.map_map]

/-- **The game of `Proof/Rom/Game.lean` as an average.** -/
theorem forgeAdvantage_eq (hb : Security.Short.bound ≤ 842) (adv : Game.Adversary) :
    Game.forgeAdvantage adv = avg fun H => avg fun X => avg fun s : QuantumGame.Seed =>
      Pr{let z ← internalRun eH eX H X s adv}[winOf (z, verifyAt eH eX H X s z.1) = true] := by
  have hfst : Prod.fst <$> (simulateQ Game.countedOracle (Game.gameCore adv)).run =
      simulateQ lazyImpl (Game.gameCore adv) :=
    QueryImpl.fst_map_run_simulateQ_withAddCost lazyImpl _ (Game.gameCore adv)
  have hexp : (fun r : Bool × ℕ => r.1 = true) <$> Game.experiment adv =
      (fun b => b = true) <$> (simulateQ lazyImpl (Game.gameCore adv)).run' ∅ := by
    rw [← hfst, Game.experiment]
    simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]
    exact Functor.map_map _ _ _
  have hwin : (fun b => b = true) <$> (simulateQ lazyImpl (Game.gameCore adv)).run' ∅ =
      (fun z => winOf z = true) <$> (simulateQ lazyImpl (transcriptGame adv)).run' ∅ := by
    rw [gameCore_eq, simulateQ_map]
    simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]
  rw [Game.forgeAdvantage, hexp, hwin]
  exact transcript_eq eH eX hb adv fun z => winOf z = true

end leanSphincs.Quantum.RomAverage
