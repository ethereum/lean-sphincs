module

public import Quantum.WinView

@[expose] public section

/-!
# The root at the coin view

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e)). The classification
(`accepted_full_classification`) asks that the public key's root be the root computed in the
one-oracle world against the answer function, with a table of SHAKE256 answers. At the coin
view the root is the coins' root, with the SHAKE256 table of the coin answers:

* **the one-oracle evaluation is the seeded evaluation** for any two hashes with a SHAKE256 table
  that cuts to their SHAKE256 answers, against an answer function agreeing with their Keccak-256
  on the queried inputs (`SeededHashes.evalWithAnswerFn_oneOracle_of_shake`,
  `SeededHashes.evalWithAnswerFn_treeRoot_of_shake`), as `Quantum/OneOracle.lean` does for an
  honest table;
* **the SHAKE256 table of the coins** (`coinShakeTable`): every input squeezed off its ideal
  states to the longest read; cut to a read it is the coins' SHAKE256 answer
  (`shakePrefix_coinShakeTable`), since a read of `b` bytes reads the rate of the first
  `(b - 1) / 136 + 1` states after the absorption only;
* **the root at the coin view is the coins' root** (`root_eq_evalWithAnswerFn_treeRoot`): the
  top tree's root queries honest inputs only, where the coin view is the coin hash.

**Status.** With the acceptance at the coin view (`Quantum/WinView.lean`) these are the two
hypotheses of the classification at a final state of a win outside `H`; the classification and
its events are later parts. No security theorem is proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The one-oracle evaluation of seeded hashes -/

namespace SeededHashes

variable (L : SeededHashes)

/-- **The one-oracle evaluation is the seeded evaluation**, with a SHAKE256 table that cuts to
the hashes' SHAKE256 answers, against an answer function that agrees with their Keccak-256 on
the inputs the computation queries. -/
theorem evalWithAnswerFn_oneOracle_of_shake [ShakeTable]
    (hshake : ∀ input read, shakePrefix read (ShakeTable.fn input) = L.shakeValue input read)
    {α : Type} (f : QueryImpl HashSpec Id) (computation : OracleComp SchemeHashSpec α)
    (hf : ∀ input, .inl input ∈ queries L.hashes computation →
      (f input).run = L.keccakValue input) :
    evalWithAnswerFn f (simulateQ oneOracleImpl computation) = L.run computation := by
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
        (shakePrefix read (ShakeTable.fn input)))) = _
      rw [hshake]
      exact ih _ fun input' hmem' ↦ hf input' (hmem _ hmem')

/-- **The root in the one-oracle world is the seeded root**, with a SHAKE256 table that cuts to
the hashes' SHAKE256 answers, for an answer function agreeing with their Keccak-256 on the
inputs the top tree's root queries. -/
theorem evalWithAnswerFn_treeRoot_of_shake [ShakeTable]
    (hshake : ∀ input read, shakePrefix read (ShakeTable.fn input) = L.shakeValue input read)
    (f : QueryImpl HashSpec Id)
    (hf : ∀ input, .inl input ∈ queries L.hashes (Seeded.treeRoot L.parameter topLayer
      Concrete.rootTree L.seed : OracleComp SchemeHashSpec Digest) →
      (f input).run = L.keccakValue input) :
    evalWithAnswerFn f (Seeded.treeRoot L.parameter topLayer Concrete.rootTree L.seed :
      OracleComp HashSpec Digest) = L.root := by
  have h := L.evalWithAnswerFn_oneOracle_of_shake hshake f
    (Seeded.treeRoot L.parameter topLayer Concrete.rootTree L.seed :
      OracleComp SchemeHashSpec Digest) hf
  rw [simulateQ_oneOracleImpl_treeRoot, SeededHashes.run_treeRoot] at h
  exact h

end SeededHashes

/-! ## The SHAKE256 table of the coins -/

/-- The blocks of the longest read. -/
def shakeBlocks : ℕ := (shakeBytes - 1) / 136 + 1

/-- **The SHAKE256 table of the coins**: every input squeezed off its ideal states to the longest
read. -/
@[instance_reducible] def coinShakeTable (coins : Coins) : ShakeTable :=
  ⟨fun input ↦ squeezeStates (idealStates coins input
    ((blocks shakePadFirst input).length + (shakeBlocks - 1)))
    (blocks shakePadFirst input).length shakeBytes⟩

/-- **The SHAKE256 table of the coins, cut to a read, is the coins' SHAKE256 answer.** -/
theorem shakePrefix_coinShakeTable (seed : MasterSeed) (coins : Coins) (input : HashInput)
    (read : ShakeRead) :
    shakePrefix read ((coinShakeTable coins).fn input) =
      (coinSeeded seed coins).shakeValue input read := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [shakePrefix, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
  show (decide (t < shakeOutputBits) && (decide (t < 8 * read.bytes) &&
    ((coinShakeTable coins).fn input).getLsbD t)) =
    (squeezeStates (idealStates coins input
      ((blocks shakePadFirst input).length + (read.blocks - 1)))
      (blocks shakePadFirst input).length read.bytes).getLsbD t
  rw [show (coinShakeTable coins).fn input = squeezeStates (idealStates coins input
    ((blocks shakePadFirst input).length + (shakeBlocks - 1)))
    (blocks shakePadFirst input).length shakeBytes from rfl,
    getLsbD_squeezeStates _ _ _ t ht, getLsbD_squeezeStates _ _ _ t ht, getD_idealStates,
    getD_idealStates]
  have hnb : 1 ≤ (blocks shakePadFirst input).length := by
    rw [length_blocks]
    omega
  have hle := read.bytes_le
  by_cases hb : t < 8 * read.bytes
  · have hrb : t / rateBits ≤ (read.bytes - 1) / 136 := by
      show t / 1088 ≤ _
      omega
    have hr : (blocks shakePadFirst input).length - 1 + t / rateBits <
        (blocks shakePadFirst input).length + (read.blocks - 1) := by
      unfold ShakeRead.blocks
      omega
    have hs : (blocks shakePadFirst input).length - 1 + t / rateBits <
        (blocks shakePadFirst input).length + (shakeBlocks - 1) := by
      have : (read.bytes - 1) / 136 ≤ (shakeBytes - 1) / 136 := Nat.div_le_div_right (by omega)
      unfold shakeBlocks
      omega
    have hsb : t < 8 * shakeBytes := by omega
    simp only [ht, hb, hsb, hr, hs, ↓reduceIte, decide_true, Bool.true_and, true_and]
  · simp [hb]

/-! ## The root at the coin view -/

section root

variable (seed : MasterSeed) (coins : Coins)

/-- **The coins' root is the root in the one-oracle world** with the SHAKE256 table of the
coins, at every answer function that is the coin hash on the pool. -/
theorem root_eq_evalWithAnswerFn_treeRoot (f : QueryImpl HashSpec Id)
    (hf : ∀ input ∈ honestPool (coinSeeded 0 coins),
      (f input).run = (coinHashes coins (.inl input) : Id HashOutput).run) :
    (coinSeeded seed coins).publicKey.root =
      @evalWithAnswerFn _ _ f _ (@Seeded.treeRoot _ (OracleComp HashSpec) _ _
        (@shakeTableCall _ (coinShakeTable coins)) (coinSeeded seed coins).publicKey.parameter
        topLayer Concrete.rootTree seed) := by
  let _ : ShakeTable := coinShakeTable coins
  refine ((coinSeeded seed coins).evalWithAnswerFn_treeRoot_of_shake
    (shakePrefix_coinShakeTable seed coins) f fun input hinput ↦ ?_).symm
  have hcall := (coinSeeded seed coins).mem_queries_honestCallsOf_of_treeRoot topLayer
    (rootTree_lt_treeBits topLayer) hinput
  have hpool : input ∈ honestPool (coinSeeded 0 coins) := by
    rw [← honestPool_coinSeeded_seed coins seed 0]
    exact List.mem_filterMap.2 ⟨_, hcall, rfl⟩
  exact hf input hpool

variable (π : Equiv.Perm SpongeState)

/-- **The root at the coin view is the coins' root**: the hypothesis `hroot` of the
classification at the coin view of any read log. -/
theorem root_eq_coinView_treeRoot (log : ReadLog) :
    (coinData π seed coins).publicKey.root =
      @evalWithAnswerFn _ _ (coinView π coins log) _ (@Seeded.treeRoot _ (OracleComp HashSpec) _ _
        (@shakeTableCall _ (coinShakeTable coins)) (coinData π seed coins).publicKey.parameter
        topLayer Concrete.rootTree seed) := by
  rw [coinData_publicKey]
  exact root_eq_evalWithAnswerFn_treeRoot seed coins _ fun input hin ↦ by
    simp only [coinView, hin, ↓reduceIte]

end root

end leanSphincs.Quantum

end
