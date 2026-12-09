module

public import Quantum.PublicEvaluation

@[expose] public section

/-!
# The two-oracle world against the one-oracle world

Slice S4 of `quantum-security/qrpm-design.md` (§3.5), part 1. The classical classification of
an accepted signature (`Proof/Classification/Accepted.lean`, `accepted_full_classification`)
is stated in the **one-oracle world** of the classical proofs: the scheme's algorithms over
the Keccak-256 oracle alone, evaluated against a total answer function
`f : QueryImpl HashSpec Id` (`evalWithAnswerFn`), with a fixed table of SHAKE256 answers
(`ShakeTable`, a SHAKE256 call being one Keccak-256 query on its input, whose answer is not
read, then the table's answer cut to the bytes read). The honest values of the quantum
development (`Quantum/HonestValues.lean`) are the evaluations of the same algorithms in the
**two-oracle world** (`OracleComp SchemeHashSpec`) against a seeded answering of the two hashes.
This file links the two: the two-oracle computations are translated into the one-oracle world
by the scheme homomorphism `oneOracleHom` (a `SchemeHom` of `Proof/Reduction/Natural.lean`,
whose naturality lemmas `map_keygenFromSeed`, `map_sign`, `map_verify`, … translate every
honest algorithm), the honest table's SHAKE256 table is its squeeze to the longest read
(`HonestTable.shakeTable`, cut by `shakePrefix` to a call's read, `shakePrefix_squeezeReading`),
and the one-oracle evaluation against an answer function agreeing with the table's Keccak-256
on the inputs a computation queries is the table's evaluation (`evalWithAnswerFn_oneOracle`).
So `evalWithAnswerFn f (treeRoot …)` in the classification is the honest root `L.root`
whenever `f` agrees with the table on the inputs key generation queries
(`evalWithAnswerFn_treeRoot`), which is what the union view of the measured database will
supply.

**Status.** This file states no security bound: it translates between the two worlds. No
theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst shakePadFirst)
open leanSphincs.Security.Natural

namespace leanSphincs.Quantum

variable [Params]

/-! ## The SHAKE256 table of a view -/

/-- **The SHAKE256 table of a sponge view**: every input squeezed to the longest read. -/
@[instance_reducible] def shakeTableOfView (view : Equiv.Perm SpongeState) : ShakeTable :=
  ⟨fun input ↦ squeezeReading view (blocks shakePadFirst input) shakeBytes⟩

/-- A squeeze to the longest read, cut to the bytes of a call, is the squeeze to those bytes. -/
theorem shakePrefix_squeezeReading (view : Equiv.Perm SpongeState) (blocks : List RateBits)
    (read : ShakeRead) :
    shakePrefix read (squeezeReading view blocks shakeBytes) =
      squeezeReading view blocks read.bytes := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [shakePrefix, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
  have h1 := getLsbD_squeezeReading view blocks shakeBytes t ht
  have h2 := getLsbD_squeezeReading view blocks read.bytes t ht
  rw [show (squeezeReading view blocks shakeBytes).toNat.testBit t =
    (squeezeReading view blocks shakeBytes).getLsbD t from rfl, h1, h2]
  have hle : 8 * read.bytes ≤ 8 * shakeBytes := Nat.mul_le_mul_left _ (ShakeRead.bytes_le read)
  by_cases hb : t < 8 * read.bytes
  · have hs : t < 8 * shakeBytes := lt_of_lt_of_le hb hle
    simp only [ht, hb, hs, true_and, decide_true, Bool.true_and]
  · simp only [hb, false_and, decide_false, Bool.and_false, Bool.false_and]

/-! ## The translation -/

/-- **The two hashes in the one-oracle world**: a Keccak-256 query is the query, a SHAKE256
call is the table's answer cut to the call's read, after a Keccak-256 query on the input. -/
noncomputable def oneOracleImpl [ShakeTable] : QueryImpl SchemeHashSpec (OracleComp HashSpec)
  | .inl input => liftM (HashSpec.query input)
  | .inr call => shakePrefix call.2 <$> tableQuery call.1

/-- **The translation of the two-oracle world into the one-oracle world**, a scheme
homomorphism: it maps every honest algorithm to itself (`SchemeHom.map_keygenFromSeed`,
`SchemeHom.map_sign`, `SchemeHom.map_verify`, …). -/
noncomputable def oneOracleHom [ShakeTable] :
    SchemeHom (OracleComp SchemeHashSpec) (OracleComp HashSpec) where
  map := fun x ↦ simulateQ oneOracleImpl x
  map_pure := fun a ↦ simulateQ_pure _ a
  map_bind := fun x f ↦ simulateQ_bind _ x f
  map_hash := fun input ↦ simulateQ_spec_query oneOracleImpl (.inl input)
  map_shake := fun call ↦ simulateQ_spec_query oneOracleImpl (.inr call)

/-- The honest algorithms, translated: key generation. -/
theorem simulateQ_oneOracleImpl_keygenFromSeed [ShakeTable] (seed : MasterSeed) :
    simulateQ oneOracleImpl (Seeded.keygenFromSeed seed : OracleComp SchemeHashSpec _) =
      (Seeded.keygenFromSeed seed : OracleComp HashSpec _) :=
  oneOracleHom.map_keygenFromSeed seed

theorem simulateQ_oneOracleImpl_sign [ShakeTable] (secretKey : Seeded.SecretKey)
    (message : Message) :
    simulateQ oneOracleImpl (Seeded.sign secretKey message : OracleComp SchemeHashSpec _) =
      (Seeded.sign secretKey message : OracleComp HashSpec _) :=
  oneOracleHom.map_sign secretKey message

theorem simulateQ_oneOracleImpl_verify [ShakeTable] (publicKey : PublicKey) (message : Message)
    (signature : Signature) :
    simulateQ oneOracleImpl (Concrete.verify publicKey message signature :
      OracleComp SchemeHashSpec _) =
      (Concrete.verify publicKey message signature : OracleComp HashSpec _) :=
  oneOracleHom.map_verify publicKey message signature

theorem simulateQ_oneOracleImpl_treeRoot [ShakeTable] (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (seed : MasterSeed) :
    simulateQ oneOracleImpl (Seeded.treeRoot parameter lay tree seed :
      OracleComp SchemeHashSpec _) =
      (Seeded.treeRoot parameter lay tree seed : OracleComp HashSpec _) :=
  oneOracleHom.map_treeRoot parameter lay tree seed

/-! ## The evaluation against an answer function -/

namespace HonestTable

variable (L : HonestTable)

/-- The honest table's SHAKE256 table: its view squeezed to the longest read. -/
@[instance_reducible] def shakeTable : ShakeTable := shakeTableOfView L.view

/-- A SHAKE256 call read off the table is the table's value. -/
theorem shakePrefix_shakeTable (input : HashInput) (read : ShakeRead) :
    shakePrefix read (L.shakeTable.fn input) = L.shakeValue input read := by
  rw [shakeValue_eq]
  exact shakePrefix_squeezeReading L.view _ read

/-- **The one-oracle evaluation is the table's evaluation**, against an answer function that
agrees with the table's Keccak-256 on the inputs the computation queries. -/
theorem evalWithAnswerFn_oneOracle {α : Type} (f : QueryImpl HashSpec Id)
    (computation : OracleComp SchemeHashSpec α)
    (hf : ∀ input, .inl input ∈ queries L.hashes computation →
      (f input).run = L.keccakValue input) :
    evalWithAnswerFn f (@simulateQ _ _ _ _ (@oneOracleImpl _ L.shakeTable) _ computation) =
      L.run computation := by
  let _inst : ShakeTable := L.shakeTable
  induction computation using OracleComp.inductionOn with
  | pure value => rw [simulateQ_pure, evalWithAnswerFn_pure, SeededHashes.run_pure]
  | query_bind t continuation ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    have hrun : L.run (liftM (OracleSpec.query t) >>= continuation) =
        L.run (continuation (L.hashes t).run) := by
      rw [SeededHashes.run_bind]
      rfl
    rw [hrun]
    have hmem : ∀ t', t' ∈ queries L.hashes (continuation (L.hashes t).run) →
        t' ∈ queries L.hashes (liftM (OracleSpec.query t) >>= continuation) := by
      intro t' ht'
      rw [queries_query_bind]
      exact List.mem_cons_of_mem _ ht'
    cases t with
    | inl input =>
      have hinput : (f input).run = L.keccakValue input :=
        hf input (by rw [queries_query_bind]; exact List.mem_cons_self)
      show evalWithAnswerFn f (liftM (HashSpec.query input) >>= fun a ↦ simulateQ oneOracleImpl
        (continuation a)) = _
      rw [evalWithAnswerFn, simulateQ_bind, simulateQ_spec_query]
      show evalWithAnswerFn f (simulateQ oneOracleImpl (continuation (f input).run)) = _
      rw [hinput]
      exact ih _ fun input' hmem' ↦ hf input' (hmem _ hmem')
    | inr call =>
      obtain ⟨input, read⟩ := call
      show evalWithAnswerFn f ((shakePrefix read <$> tableQuery input) >>= fun a ↦
        simulateQ oneOracleImpl (continuation a)) = _
      rw [evalWithAnswerFn, simulateQ_bind, simulateQ_map, tableQuery, simulateQ_bind,
        simulateQ_spec_query, simulateQ_pure]
      show evalWithAnswerFn f (simulateQ oneOracleImpl (continuation
        (shakePrefix read (L.shakeTable.fn input)))) = _
      rw [shakePrefix_shakeTable]
      exact ih _ fun input' hmem' ↦ hf input' (hmem _ hmem')

/-- **The root of the classification is the honest root**, for an answer function agreeing
with the table on the inputs the top tree's root queries: the hypothesis `hroot` of
`accepted_full_classification` at the honest key. -/
theorem evalWithAnswerFn_treeRoot (f : QueryImpl HashSpec Id)
    (hf : ∀ input, .inl input ∈ queries L.hashes (Seeded.treeRoot L.parameter topLayer
      Concrete.rootTree L.seed : OracleComp SchemeHashSpec Digest) →
      (f input).run = L.keccakValue input) :
    evalWithAnswerFn f (@Seeded.treeRoot _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ L.shakeTable) L.parameter topLayer Concrete.rootTree L.seed) = L.root := by
  have h := L.evalWithAnswerFn_oneOracle f
    (Seeded.treeRoot L.parameter topLayer Concrete.rootTree L.seed :
      OracleComp SchemeHashSpec Digest) hf
  rw [@simulateQ_oneOracleImpl_treeRoot _ L.shakeTable, SeededHashes.run_treeRoot] at h
  exact h

/-- **The verifier of the classification is the honest table's verifier**, for an answer
function agreeing with the table on the inputs the verification queries. -/
theorem evalWithAnswerFn_verify (f : QueryImpl HashSpec Id) (publicKey : PublicKey)
    (message : Message) (signature : Signature)
    (hf : ∀ input, .inl input ∈ queries L.hashes (Concrete.verify publicKey message signature :
      OracleComp SchemeHashSpec Bool) → (f input).run = L.keccakValue input) :
    evalWithAnswerFn f (@Concrete.verify _ (OracleComp HashSpec) _ _ publicKey message signature) =
      L.run (Concrete.verify publicKey message signature : OracleComp SchemeHashSpec Bool) := by
  have h := L.evalWithAnswerFn_oneOracle f
    (Concrete.verify publicKey message signature : OracleComp SchemeHashSpec Bool) hf
  rw [@simulateQ_oneOracleImpl_verify _ L.shakeTable] at h
  exact h

end HonestTable

end leanSphincs.Quantum
