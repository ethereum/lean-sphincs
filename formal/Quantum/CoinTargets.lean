module

public import Quantum.WinOutcome

@[expose] public section

/-!
# The honest values at the coin view are the coins' values

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e), decided in
`quantum-security/OPEN-DECISIONS.md` §2: the event bound is applied at the coin value of a
hidden target). The classified outcomes (`ClassifiedOutcome`, `Quantum/WinOutcome.lean`) name
honest values (tree nodes and paths, chain values, the FORS key, the canonical messages and
their counters) evaluated at the coin view `coinView π coins log`, which depends on the read
log. An honest computation that queries only inputs of the honest calls evaluates there to the
coins' value, which the read log does not change:

* `evalWithAnswerFn_coinView_simulateQ`: the one-oracle translation of a two-oracle computation
  whose Keccak-256 queries are honest calls evaluates at the coin view, with the SHAKE256 table
  of the coins, to the computation's value against the coins (`(coinSeeded seed coins).run`).
* The instances: the canonical message of a layer of a landed index
  (`canonicalMessage_coinView`), the canonical FORS key of a landed index
  (`canonicalFors_coinView`) and of its FORS trees (`forsRoot_coinView`), the root of a tree
  of the kept subtree (`treeRoot_coinView`), and the nodes of its kept part and the paths of its
  kept leaves (`treeNode_coinView`, `treePath_coinView`), whose calls the root makes
  (`mem_queries_treeRoot_of_kept_treeNode`, `mem_queries_treeRoot_of_treePath`).
* The counter search: the first encoding of a message is the one-oracle evaluation of a
  two-oracle search (`encodingSearch`, `firstEncoding_eq_evalWithAnswerFn`) whose calls the
  signer's counter search makes, so at the coin view the selection of the canonical message of a
  layer of a landed index, hence its counter and codeword, is the coins' (`selection_coinView`).
* The chains: the secrets are SHAKE256 answers of the coins (`otsSecret_coinView`), and every
  walk of a chain of a kept key from its secret is made by the root of its tree
  (`mem_queries_treeRoot_of_chainWalk`), so the honest chain values are the coins'
  (`honestChain_coinView`).

**Status.** The generic transfer and its instances for the honest values of the
classification; reading the classified outcomes with these targets is a later part. No security
theorem is proved here.
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum

open SufCma
open Concrete (treeIndexAt leafIndexAt)

variable [Params] (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- **An honest computation evaluates at the coin view to its value against the coins**: the
one-oracle translation of a two-oracle computation whose Keccak-256 queries against the coins are
queries of the honest calls, with the SHAKE256 table of the coins. -/
theorem evalWithAnswerFn_coinView_simulateQ (log : ReadLog) {α : Type}
    (c : OracleComp SchemeHashSpec α)
    (hc : ∀ input, .inl input ∈ queries (coinSeeded seed coins).hashes c →
      .inl input ∈ queries (coinSeeded seed coins).hashes (honestCallsOf seed)) :
    evalWithAnswerFn (coinView π coins log)
      (simulateQ (@oneOracleImpl _ (coinShakeTable coins)) c) = (coinSeeded seed coins).run c := by
  let _ : ShakeTable := coinShakeTable coins
  refine (coinSeeded seed coins).evalWithAnswerFn_oneOracle_of_shake
    (shakePrefix_coinShakeTable seed coins) _ c fun input hinput ↦ ?_
  have hpool : input ∈ honestPool (coinSeeded 0 coins) := by
    rw [← honestPool_coinSeeded_seed coins seed 0]
    exact List.mem_filterMap.2 ⟨_, hc input hinput, rfl⟩
  simp only [coinView, hpool, ↓reduceIte]
  rfl

/-! ## The instances -/

open Security.SignatureWitness Concrete in
/-- **The canonical message of a layer of a landed index at the coin view is the coins'**: the
message the honest signer signs at that layer. -/
theorem canonicalMessage_coinView (log : ReadLog) {index : Index} (hland : Landed index)
    (lay : Layer) :
    @canonicalMessage _ (coinShakeTable coins) (coinView π coins log)
      (coinData π seed coins).publicKey.parameter seed index lay =
      (coinSeeded seed coins).run (Seeded.keyMessage (coinSeeded seed coins).parameter seed lay
        (treeIndexAt index lay) (leafIndexAt index lay) : OracleComp SchemeHashSpec _) := by
  let _ : ShakeTable := coinShakeTable coins
  have h := evalWithAnswerFn_coinView_simulateQ π seed coins log
    (Seeded.keyMessage (coinSeeded seed coins).parameter seed lay (treeIndexAt index lay)
      (leafIndexAt index lay) : OracleComp SchemeHashSpec _)
    fun input hin ↦ (coinSeeded seed coins).mem_queries_honestCallsOf_of_signLayer hland lay
      ((coinSeeded seed coins).mem_queries_signLayer_of_keyMessage index lay hin)
  have hmap : simulateQ oneOracleImpl (Seeded.keyMessage (coinSeeded seed coins).parameter seed
      lay (treeIndexAt index lay) (leafIndexAt index lay) : OracleComp SchemeHashSpec _) =
      (Seeded.keyMessage (coinSeeded seed coins).parameter seed lay (treeIndexAt index lay)
        (leafIndexAt index lay) : OracleComp HashSpec _) :=
    oneOracleHom.map_keyMessage _ _ _ _ _
  rw [hmap] at h
  exact h

open Security.SignatureWitness Concrete in
/-- **The canonical FORS key of a landed index at the coin view is the coins'.** -/
theorem canonicalFors_coinView (log : ReadLog) {index : Index} (hland : Landed index) :
    @canonicalFors _ (coinShakeTable coins) (coinView π coins log)
      (coinData π seed coins).publicKey.parameter seed index =
      (coinSeeded seed coins).run (Seeded.forsKey (coinSeeded seed coins).parameter index seed :
        OracleComp SchemeHashSpec _) := by
  let _ : ShakeTable := coinShakeTable coins
  have h := evalWithAnswerFn_coinView_simulateQ π seed coins log
    (Seeded.forsKey (coinSeeded seed coins).parameter index seed : OracleComp SchemeHashSpec _)
    fun input hin ↦ (coinSeeded seed coins).mem_queries_honestCallsOf_of_forsKey hland hin
  have hmap : simulateQ oneOracleImpl (Seeded.forsKey (coinSeeded seed coins).parameter index
      seed : OracleComp SchemeHashSpec _) =
      (Seeded.forsKey (coinSeeded seed coins).parameter index seed : OracleComp HashSpec _) :=
    oneOracleHom.map_forsKey _ _ _
  rw [hmap] at h
  exact h

/-- **The root of a tree of the kept subtree at the coin view is the coins'.** -/
theorem treeRoot_coinView (log : ReadLog) (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) :
    evalWithAnswerFn (coinView π coins log) (@Seeded.treeRoot _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ (coinShakeTable coins)) (coinSeeded seed coins).parameter lay tree
      seed) =
      (coinSeeded seed coins).run (Seeded.treeRoot (coinSeeded seed coins).parameter lay tree
        seed : OracleComp SchemeHashSpec _) := by
  let _ : ShakeTable := coinShakeTable coins
  have h := evalWithAnswerFn_coinView_simulateQ π seed coins log
    (Seeded.treeRoot (coinSeeded seed coins).parameter lay tree seed :
      OracleComp SchemeHashSpec _)
    fun input hin ↦ (coinSeeded seed coins).mem_queries_honestCallsOf_of_treeRoot lay htree hin
  rw [simulateQ_oneOracleImpl_treeRoot] at h
  exact h

/-! ## Subcomputations of the trees -/

namespace SeededHashes

variable (L : SeededHashes)

/-- A node makes the calls of each of its children. -/
theorem mem_queries_treeNode_succ (lay : Layer) (tree : TreeIndex) {level j : ℕ}
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed level j :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed (level + 1) (j / 2) :
      OracleComp SchemeHashSpec _) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [show 2 * k / 2 = k by omega]
    simp only [Seeded.treeNode, queries_bind, List.mem_append]
    exact Or.inl ht
  · rw [show (2 * k + 1) / 2 = k by omega]
    simp only [Seeded.treeNode, queries_bind, List.mem_append]
    exact Or.inr (Or.inl ht)

/-- A node makes the calls of every node below it. -/
theorem mem_queries_treeNode_add (lay : Layer) (tree : TreeIndex) :
    ∀ (d : ℕ) {level j : ℕ} {t : SchemeHashSpec.Domain},
      t ∈ queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed level j :
        OracleComp SchemeHashSpec _) →
      t ∈ queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed (level + d) (j / 2 ^ d) :
        OracleComp SchemeHashSpec _)
  | 0, level, j, t, ht => by simpa using ht
  | d + 1, level, j, t, ht => by
    have h := L.mem_queries_treeNode_succ lay tree (mem_queries_treeNode_add lay tree d ht)
    rwa [Nat.div_div_eq_div_mul, ← pow_succ, Nat.add_assoc] at h

/-- The root of a tree makes the calls of every node of its kept part. -/
theorem mem_queries_treeRoot_of_kept_treeNode (lay : Layer) (tree : TreeIndex) {level j : ℕ}
    (hlevel : level ≤ keptHeight lay) (hj : j < 2 ^ (keptHeight lay - level))
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.treeNode L.parameter lay tree L.seed level j :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (Seeded.treeRoot L.parameter lay tree L.seed :
      OracleComp SchemeHashSpec _) := by
  refine L.mem_queries_treeRoot_of_treeNode lay tree ?_
  have h := L.mem_queries_treeNode_add lay tree (keptHeight lay - level) ht
  rwa [Nat.add_sub_cancel' hlevel, Nat.div_eq_of_lt hj] at h

/-- The root of a tree makes the calls of the path of every kept leaf. -/
theorem mem_queries_treeRoot_of_treePath (lay : Layer) (tree : TreeIndex) {leaf : LeafIndex}
    (hkept : Kept lay leaf) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Seeded.treePath L.parameter lay tree L.seed leaf :
      OracleComp SchemeHashSpec _)) :
    t ∈ queries L.hashes (Seeded.treeRoot L.parameter lay tree L.seed :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.treePath, queries_bind, List.mem_append] at ht
  rcases ht with ht | ht
  · simp only [Seeded.treeRoot, queries_bind, List.mem_append]
    exact Or.inl ht
  · rw [mem_queries_sequenceFin_iff] at ht
    obtain ⟨level, ht⟩ := ht
    split_ifs at ht with hlevel
    · have hleaf := lt_of_kept lay hkept
      have hbound : Nat.xor (leaf.val / 2 ^ level.val) 1 < 2 ^ (keptHeight lay - level.val) := by
        refine Nat.xor_lt_two_pow ?_ ?_
        · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
            Nat.sub_add_cancel hlevel.le]
          exact hleaf
        · calc 1 < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (keptHeight lay - level.val) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact L.mem_queries_treeRoot_of_kept_treeNode lay tree hlevel.le hbound ht
    · simp only [queries_pure, List.not_mem_nil] at ht

end SeededHashes

/-! ## The tree nodes and paths at the coin view -/

/-- **A node of the kept part of a tree of the kept subtree at the coin view is the coins'.** -/
theorem treeNode_coinView (log : ReadLog) (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {level j : ℕ} (hlevel : level ≤ keptHeight lay)
    (hj : j < 2 ^ (keptHeight lay - level)) :
    evalWithAnswerFn (coinView π coins log) (@Seeded.treeNode _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ (coinShakeTable coins)) (coinSeeded seed coins).parameter lay tree
      seed level j) =
      (coinSeeded seed coins).run (Seeded.treeNode (coinSeeded seed coins).parameter lay tree
        seed level j : OracleComp SchemeHashSpec _) := by
  let _ : ShakeTable := coinShakeTable coins
  have h := evalWithAnswerFn_coinView_simulateQ π seed coins log
    (Seeded.treeNode (coinSeeded seed coins).parameter lay tree seed level j :
      OracleComp SchemeHashSpec _)
    fun input hin ↦ (coinSeeded seed coins).mem_queries_honestCallsOf_of_treeRoot lay htree
      ((coinSeeded seed coins).mem_queries_treeRoot_of_kept_treeNode lay tree hlevel hj hin)
  have hmap : simulateQ oneOracleImpl (Seeded.treeNode (coinSeeded seed coins).parameter lay
      tree seed level j : OracleComp SchemeHashSpec _) =
      (Seeded.treeNode (coinSeeded seed coins).parameter lay tree seed level j :
        OracleComp HashSpec _) :=
    oneOracleHom.map_treeNode _ _ _ _ _ _
  rw [hmap] at h
  exact h

/-- **The path of a kept leaf of a tree of the kept subtree at the coin view is the coins'.** -/
theorem treePath_coinView (log : ReadLog) (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {leaf : LeafIndex} (hkept : Kept lay leaf) :
    evalWithAnswerFn (coinView π coins log) (@Seeded.treePath _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ (coinShakeTable coins)) (coinSeeded seed coins).parameter lay tree
      seed leaf) =
      (coinSeeded seed coins).run (Seeded.treePath (coinSeeded seed coins).parameter lay tree
        seed leaf : OracleComp SchemeHashSpec _) := by
  let _ : ShakeTable := coinShakeTable coins
  have h := evalWithAnswerFn_coinView_simulateQ π seed coins log
    (Seeded.treePath (coinSeeded seed coins).parameter lay tree seed leaf :
      OracleComp SchemeHashSpec _)
    fun input hin ↦ (coinSeeded seed coins).mem_queries_honestCallsOf_of_treeRoot lay htree
      ((coinSeeded seed coins).mem_queries_treeRoot_of_treePath lay tree hkept hin)
  have hmap : simulateQ oneOracleImpl (Seeded.treePath (coinSeeded seed coins).parameter lay
      tree seed leaf : OracleComp SchemeHashSpec _) =
      (Seeded.treePath (coinSeeded seed coins).parameter lay tree seed leaf :
        OracleComp HashSpec _) :=
    oneOracleHom.map_treePath _ _ _ _ _
  rw [hmap] at h
  exact h

/-! ## The counter search -/

/-- **The first counter of a search that encodes the message**, with its codeword, as a
two-oracle computation: the trials of `Seeded.otsSignFrom`, without the chain walks. -/
def encodingSearch (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) :
    ℕ → ℕ → OracleComp SchemeHashSpec (Option (Counter × Encoding))
  | 0, _ => pure none
  | attempts + 1, counter => do
    match ← (Concrete.encode parameter lay tree leaf message (BitVec.ofNat counterBits counter) :
        OracleComp SchemeHashSpec _) with
    | some word => pure (some (BitVec.ofNat counterBits counter, word))
    | none => encodingSearch parameter lay tree leaf message attempts (counter + 1)

/-- **The first encoding against an answer function is the one-oracle evaluation of the
search.** -/
theorem firstEncoding_eq_evalWithAnswerFn [ShakeTable] (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) :
    ∀ attempts counter, Security.Prefix.firstEncoding f parameter lay tree leaf message attempts
      counter = evalWithAnswerFn f (simulateQ oneOracleImpl
        (encodingSearch parameter lay tree leaf message attempts counter))
  | 0, counter => by
    simp only [Security.Prefix.firstEncoding, encodingSearch, simulateQ_pure,
      evalWithAnswerFn_pure]
  | attempts + 1, counter => by
    have hmap : simulateQ oneOracleImpl (Concrete.encode parameter lay tree leaf message
        (BitVec.ofNat counterBits counter) : OracleComp SchemeHashSpec _) =
        (Concrete.encode parameter lay tree leaf message (BitVec.ofNat counterBits counter) :
          OracleComp HashSpec _) :=
      oneOracleHom.map_encode _ _ _ _ _ _
    simp only [Security.Prefix.firstEncoding, encodingSearch, simulateQ_bind, hmap,
      evalWithAnswerFn_bind]
    cases evalWithAnswerFn f (Concrete.encode parameter lay tree leaf message
        (BitVec.ofNat counterBits counter) : OracleComp HashSpec (Option Encoding)) with
    | none => exact firstEncoding_eq_evalWithAnswerFn f parameter lay tree leaf message attempts _
    | some word => simp only [simulateQ_pure, evalWithAnswerFn_pure]

namespace SeededHashes

variable (L : SeededHashes)

/-- The counter search makes the calls of the search for the first encoding. -/
theorem mem_queries_otsSignFrom_of_encodingSearch (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) :
    ∀ (attempts counter : ℕ) {t : SchemeHashSpec.Domain},
      t ∈ queries L.hashes (encodingSearch L.parameter lay tree leaf message attempts counter) →
      t ∈ queries L.hashes (Seeded.otsSignFrom L.parameter lay tree leaf L.seed message attempts
        counter : OracleComp SchemeHashSpec _)
  | 0, counter, t, ht => by
    simp only [encodingSearch, queries_pure, List.not_mem_nil] at ht
  | attempts + 1, counter, t, ht => by
    simp only [encodingSearch, queries_bind, List.mem_append] at ht
    simp only [Seeded.otsSignFrom, queries_bind, List.mem_append]
    rcases ht with ht | ht
    · exact Or.inl ht
    · right
      revert ht
      cases (simulateQ L.hashes (Concrete.encode L.parameter lay tree leaf message
          (BitVec.ofNat counterBits counter) : OracleComp SchemeHashSpec _)).run with
      | none => exact mem_queries_otsSignFrom_of_encodingSearch lay tree leaf message attempts _
      | some word => intro ht; simp only [queries_pure, List.not_mem_nil] at ht

end SeededHashes

/-- **The first encoding of the honest message of a layer of a landed index at the coin view is
the coins'**: the search queries the trials of the honest signer's counter search only. -/
theorem firstEncoding_coinView (log : ReadLog) {index : Index} (hland : Landed index)
    (lay : Layer) :
    Security.Prefix.firstEncoding (coinView π coins log) (coinSeeded seed coins).parameter lay
      (treeIndexAt index lay) (leafIndexAt index lay)
      ((coinSeeded seed coins).layerMessage index lay) encodingAttemptLimit 0 =
      (coinSeeded seed coins).run (encodingSearch (coinSeeded seed coins).parameter lay
        (treeIndexAt index lay) (leafIndexAt index lay)
        ((coinSeeded seed coins).layerMessage index lay) encodingAttemptLimit 0) := by
  let _ : ShakeTable := coinShakeTable coins
  rw [firstEncoding_eq_evalWithAnswerFn]
  refine evalWithAnswerFn_coinView_simulateQ π seed coins log _ fun input hin ↦ ?_
  refine (coinSeeded seed coins).mem_queries_honestCallsOf_of_signLayer hland lay
    ((coinSeeded seed coins).mem_queries_signLayer_of_otsSign index lay ?_)
  exact (coinSeeded seed coins).mem_queries_otsSignFrom_of_encodingSearch lay _ _ _ _ _ hin

open Security.SignatureWitness in
/-- **The selection of the canonical message of a layer of a landed index at the coin view is
the coins'**: its counter (`chosenCounter`) and codeword (`chosenWord`) are read off it. -/
theorem selection_coinView (log : ReadLog) {index : Index} (hland : Landed index)
    (lay : Layer) :
    Security.ReferenceChoice.selection (coinView π coins log)
      (coinData π seed coins).publicKey.parameter lay (keyTree index lay) (keyLeaf index lay)
      (@canonicalMessage _ (coinShakeTable coins) (coinView π coins log)
        (coinData π seed coins).publicKey.parameter seed index lay) =
      (coinSeeded seed coins).run (encodingSearch (coinSeeded seed coins).parameter lay
        (treeIndexAt index lay) (leafIndexAt index lay)
        ((coinSeeded seed coins).layerMessage index lay) encodingAttemptLimit 0) := by
  rw [canonicalMessage_coinView π seed coins log hland lay,
    show (coinSeeded seed coins).run (Seeded.keyMessage (coinSeeded seed coins).parameter seed
      lay (treeIndexAt index lay) (leafIndexAt index lay) : OracleComp SchemeHashSpec _) =
      (coinSeeded seed coins).layerMessage index lay from
      (coinSeeded seed coins).run_keyMessage lay _ _]
  exact firstEncoding_coinView π seed coins log hland lay

/-! ## The chains -/

namespace SeededHashes

variable (L : SeededHashes)

/-- A chain walk makes the calls of every shorter walk from the same start. -/
theorem mem_queries_chainWalk_add (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) (value : Digest) :
    ∀ (d p : ℕ) {t : SchemeHashSpec.Domain},
      t ∈ queries L.hashes (Concrete.chainWalk L.parameter lay tree leaf chain 0 p value :
        OracleComp SchemeHashSpec Digest) →
      t ∈ queries L.hashes (Concrete.chainWalk L.parameter lay tree leaf chain 0 (p + d) value :
        OracleComp SchemeHashSpec Digest)
  | 0, p, t, ht => ht
  | d + 1, p, t, ht => by
    have h := mem_queries_chainWalk_add lay tree leaf chain value d p ht
    rw [show p + (d + 1) = p + d + 1 by omega]
    simp only [Concrete.chainWalk, queries_bind, List.mem_append]
    exact Or.inl h

/-- A one-time public key makes the calls of every walk of its chains from their secrets. -/
theorem mem_queries_oneTimePublicKey_of_chainWalk (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chain : ChainIndex) {p : ℕ} (hp : p ≤ chainLength - 1)
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Concrete.chainWalk L.parameter lay tree leaf chain 0 p
      (L.run (Seeded.otsStart L.parameter lay tree leaf chain L.seed :
        OracleComp SchemeHashSpec Digest)) : OracleComp SchemeHashSpec Digest)) :
    t ∈ queries L.hashes (Seeded.oneTimePublicKey L.parameter lay tree leaf L.seed :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.oneTimePublicKey, queries_bind, List.mem_append]
  right
  rw [mem_queries_sequenceFin_iff]
  refine ⟨chain, ?_⟩
  have h := L.mem_queries_chainWalk_add lay tree leaf chain _ (chainLength - 1 - p) p ht
  rw [Nat.add_sub_cancel' hp] at h
  exact h

/-- The root of a tree makes the calls of every walk of the chains of its kept keys from their
secrets. -/
theorem mem_queries_treeRoot_of_chainWalk (lay : Layer) (tree : TreeIndex) {leaf : LeafIndex}
    (hkept : Kept lay leaf) (chain : ChainIndex) {p : ℕ} (hp : p ≤ chainLength - 1)
    {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (Concrete.chainWalk L.parameter lay tree leaf chain 0 p
      (L.run (Seeded.otsStart L.parameter lay tree leaf chain L.seed :
        OracleComp SchemeHashSpec Digest)) : OracleComp SchemeHashSpec Digest)) :
    t ∈ queries L.hashes (Seeded.treeRoot L.parameter lay tree L.seed :
      OracleComp SchemeHashSpec _) := by
  refine L.mem_queries_treeRoot_of_kept_treeNode lay tree (Nat.zero_le _)
    (by rw [Nat.sub_zero]; exact lt_of_kept lay hkept) ?_
  simp only [Seeded.treeNode, queries_bind, List.mem_append, Completeness.leafOfNat_val]
  exact Or.inl (L.mem_queries_oneTimePublicKey_of_chainWalk lay tree leaf chain hp ht)

end SeededHashes

/-- **The secret of a chain at the coin view is the coins'**: one SHAKE256 call, whose answer the
SHAKE256 table of the coins gives. -/
theorem otsSecret_coinView (log : ReadLog) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) :
    letI : ShakeTable := coinShakeTable coins
    Completeness.otsSecret (coinView π coins log) (coinSeeded seed coins).parameter lay tree leaf
      seed chain =
      (coinSeeded seed coins).run (Seeded.otsStart (coinSeeded seed coins).parameter lay tree leaf
        chain seed : OracleComp SchemeHashSpec Digest) := by
  let _ : ShakeTable := coinShakeTable coins
  have h := evalWithAnswerFn_coinView_simulateQ π seed coins log
    (Seeded.otsStart (coinSeeded seed coins).parameter lay tree leaf chain seed :
      OracleComp SchemeHashSpec Digest) fun input hin ↦ by
    simp [Seeded.otsStart, map_eq_bind_pure_comp, queries_bind, queries_deriveSecrets,
      queries_pure] at hin
  have hmap : simulateQ oneOracleImpl (Seeded.otsStart (coinSeeded seed coins).parameter lay tree
      leaf chain seed : OracleComp SchemeHashSpec Digest) =
      (Seeded.otsStart (coinSeeded seed coins).parameter lay tree leaf chain seed :
        OracleComp HashSpec Digest) := by
    have hd : simulateQ oneOracleImpl (deriveSecrets .chains (coinSeeded seed coins).parameter
        (.ots lay tree leaf) seed : OracleComp SchemeHashSpec ShakeOutput) =
        (deriveSecrets .chains (coinSeeded seed coins).parameter (.ots lay tree leaf) seed :
          OracleComp HashSpec ShakeOutput) :=
      oneOracleHom.map_deriveSecrets _ _ _ _
    simp only [Seeded.otsStart, simulateQ_bind, simulateQ_pure, hd]
  rw [hmap] at h
  exact h

/-- **The honest chain values of a kept key of a tree of the kept subtree at the coin view are
the coins'**, at every position of the chain. -/
theorem honestChain_coinView (log : ReadLog) (lay : Layer) {tree : TreeIndex}
    (htree : tree.val < 2 ^ treeBits lay) {leaf : LeafIndex} (hkept : Kept lay leaf)
    (chain : ChainIndex) {p : ℕ} (hp : p ≤ chainLength - 1) :
    letI : ShakeTable := coinShakeTable coins
    Security.Chain.honestChain (coinView π coins log) (coinSeeded seed coins).parameter lay tree
      leaf chain (Completeness.otsSecret (coinView π coins log) (coinSeeded seed coins).parameter
        lay tree leaf seed chain) p =
      (coinSeeded seed coins).run (Concrete.chainWalk (coinSeeded seed coins).parameter lay tree
        leaf chain 0 p ((coinSeeded seed coins).run (Seeded.otsStart
          (coinSeeded seed coins).parameter lay tree leaf chain seed :
          OracleComp SchemeHashSpec Digest)) : OracleComp SchemeHashSpec Digest) := by
  let _ : ShakeTable := coinShakeTable coins
  rw [otsSecret_coinView π seed coins log lay tree leaf chain]
  unfold Security.Chain.honestChain
  have h := evalWithAnswerFn_coinView_simulateQ π seed coins log
    (Concrete.chainWalk (coinSeeded seed coins).parameter lay tree leaf chain 0 p
      ((coinSeeded seed coins).run (Seeded.otsStart (coinSeeded seed coins).parameter lay tree
        leaf chain seed : OracleComp SchemeHashSpec Digest)) : OracleComp SchemeHashSpec Digest)
    fun input hin ↦ (coinSeeded seed coins).mem_queries_honestCallsOf_of_treeRoot lay htree
      ((coinSeeded seed coins).mem_queries_treeRoot_of_chainWalk lay tree hkept chain hp hin)
  have hmap : simulateQ oneOracleImpl (Concrete.chainWalk (coinSeeded seed coins).parameter lay
      tree leaf chain 0 p ((coinSeeded seed coins).run (Seeded.otsStart
        (coinSeeded seed coins).parameter lay tree leaf chain seed :
        OracleComp SchemeHashSpec Digest)) : OracleComp SchemeHashSpec Digest) =
      (Concrete.chainWalk (coinSeeded seed coins).parameter lay tree leaf chain 0 p
        ((coinSeeded seed coins).run (Seeded.otsStart (coinSeeded seed coins).parameter lay tree
          leaf chain seed : OracleComp SchemeHashSpec Digest)) : OracleComp HashSpec Digest) :=
    oneOracleHom.map_chainWalk _ _ _ _ _ _ _ _
  rw [hmap] at h
  exact h

/-- **The root of a FORS tree of a landed index at the coin view is the coins'.** -/
theorem forsRoot_coinView (log : ReadLog) {index : Index} (hland : Landed index) (κ : FTree) :
    evalWithAnswerFn (coinView π coins log) (@Seeded.forsRoot _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ (coinShakeTable coins)) (coinSeeded seed coins).parameter index κ seed) =
      (coinSeeded seed coins).run (Seeded.forsRoot (coinSeeded seed coins).parameter index κ seed :
        OracleComp SchemeHashSpec _) := by
  let _ : ShakeTable := coinShakeTable coins
  have h := evalWithAnswerFn_coinView_simulateQ π seed coins log
    (Seeded.forsRoot (coinSeeded seed coins).parameter index κ seed : OracleComp SchemeHashSpec _)
    fun input hin ↦ (coinSeeded seed coins).mem_queries_honestCallsOf_of_forsRoot hland κ hin
  have hmap : simulateQ oneOracleImpl (Seeded.forsRoot (coinSeeded seed coins).parameter index κ
      seed : OracleComp SchemeHashSpec _) =
      (Seeded.forsRoot (coinSeeded seed coins).parameter index κ seed : OracleComp HashSpec _) :=
    oneOracleHom.map_forsRoot _ _ _ _
  rw [hmap] at h
  exact h

end leanSphincs.Quantum

end
