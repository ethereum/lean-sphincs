module

public import Quantum.SignerCalls
public import Quantum.RoundCounts

@[expose] public section

/-!
# The rounds of the signer's message-independent calls

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7.5), part 20. `Quantum/SignerCalls.lean`
bounds the bad tables of the honest calls (key generation followed by the FORS roots and the
layer signatures of every landed index) by `n'² / 2^511` with `n'` the chain steps added to
`honestRounds`, the maximum number of rounds of those calls over the tables. This file bounds
the rounds by an expression in the parameters (`honestRoundBound`), as
`Quantum/RoundCounts.lean` does for key generation: a FORS root makes its derivation and
`2^(a+1) - 1` node hashes, a counter search at most `encodingAttemptLimit` encoding calls and
then one derivation and `v (w - 1)` chain steps, a layer's message the root of a tree of height
at most `maxLayerHeight` or a FORS key, a path at most `maxLayerHeight` kept trees; every landed
index costs its `k` FORS roots and `d` layer signatures. Over every parameter set the class
`Params` admits, `honestRoundBound ≤ 2^88` (the uniform bound over the layers is loose: the
lower layers have height `lowerHeight`, not `maxLayerHeight`), so the bad fraction of the honest
calls is at most `2^178 / 2^511` (`fraction_badTable_honest_le`), with no hypothesis left.

**Status.** This file counts rounds: no security bound is stated. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Quantum

variable [Params]

/-! ## The round counts of the signer's pieces -/

section rounds

variable {φ : Equiv.Perm SpongeState} {impl : QueryImpl SchemeHashSpec Id}

/-- The continuation at the value the implementation returns. -/
theorem roundsLE_bind_of_run {α β : Type} {computation : OracleComp SchemeHashSpec α}
    {continuation : α → OracleComp SchemeHashSpec β} {n m : ℕ} (h : RoundsLE φ impl computation n)
    (h' : RoundsLE φ impl (continuation (simulateQ impl computation).run) m) :
    RoundsLE φ impl (computation >>= continuation) (n + m) := by
  rw [RoundsLE, roundsListWith_bind, List.length_append]
  exact Nat.add_le_add h h'

variable (φ impl)

/-- The rounds of the `T_k` hash of the FORS roots. -/
def rootsRounds : ℕ := (hashBytes + 22 + forsTrees * hashBytes) / 136 + 1

/-- The rounds of a FORS root: the derivation and the `2^(a+1) - 1` node hashes. -/
def forsRootCost : ℕ := derivationBlocks + (2 ^ (forsHeight + 1) - 1)

/-- The rounds of a FORS key: `k` roots and `T_k`. -/
def forsKeyCost : ℕ := forsTrees * forsRootCost + rootsRounds

/-- The rounds of a counter search and its one-time signature: at most `encodingAttemptLimit`
encoding calls, then the derivation and at most `v (w - 1)` chain steps. -/
def otsSignCost : ℕ := encodingAttemptLimit + (derivationBlocks + numChains * (chainLength - 1))

/-- The rounds of a tree root at any layer: the surrogates, a kept tree of height at most
`maxLayerHeight`, a spine of at most `maxLayerHeight` steps. -/
def treeRootBound : ℕ :=
  derivationBlocks + (2 ^ maxLayerHeight * (leafCost + 1) - 1) + maxLayerHeight

/-- The rounds of a path at any layer: the surrogates and at most `maxLayerHeight` kept trees. -/
def treePathBound : ℕ := derivationBlocks + maxLayerHeight * (2 ^ maxLayerHeight * (leafCost + 1))

/-- The rounds of a layer's signature: its message (a root or a FORS key), the counter search,
the path. -/
def signLayerCost : ℕ := treeRootBound + forsKeyCost + otsSignCost + treePathBound

/-- The rounds of the signer's calls at one landed index. -/
def indexCallsCost : ℕ := forsTrees * forsRootCost + numLayers * signLayerCost

/-- **The rounds of the honest calls**: key generation and the calls at every landed index. -/
def honestRoundBound : ℕ := keygenRoundBound + 2 ^ subtreeHeight * indexCallsCost

variable (parameter : PublicParameter) (seed : MasterSeed)

theorem roundsLE_forsSecrets (index : Index) (κ : FTree) :
    RoundsLE φ impl (Seeded.forsSecrets parameter index κ seed : OracleComp SchemeHashSpec _)
      derivationBlocks := by
  simp only [Seeded.forsSecrets]
  exact roundsLE_bind_pure (roundsLE_deriveSecrets _ _ _ _) _

/-- A FORS leaf hash is one round: its payload is one digest. -/
theorem roundsLE_forsLeafHash (index : Index) (κ : FTree) (leaf : FLeaf) (secret : Digest) :
    RoundsLE φ impl (Concrete.forsLeafHash parameter index κ leaf secret :
      OracleComp SchemeHashSpec _) 1 := by
  refine (roundsLE_tweakableHash _ _ _).mono ?_
  have hbytes := hashBytes_eq
  rw [length_bytesLE_digest]
  omega

/-- A FORS node at level `level` makes at most `2^(level+1) - 1` rounds. -/
theorem roundsLE_forsNode (index : Index) (κ : FTree) (secrets : FLeaf → Digest) :
    ∀ level node : ℕ,
      RoundsLE φ impl (Seeded.forsNode parameter index κ secrets level node :
        OracleComp SchemeHashSpec _) (2 ^ (level + 1) - 1)
  | 0, node => by
    simp only [Seeded.forsNode]
    exact (roundsLE_forsLeafHash φ impl parameter index κ _ _).mono (by norm_num)
  | level + 1, node => by
    simp only [Seeded.forsNode]
    refine (roundsLE_bind (roundsLE_forsNode index κ secrets level (2 * node)) fun _ ↦
      roundsLE_bind (roundsLE_forsNode index κ secrets level (2 * node + 1)) fun _ ↦
        roundsLE_dite _ (fun _ ↦ ?_) fun _ ↦ roundsLE_pure _ 1).mono ?_
    · refine (roundsLE_tweakableHash _ _ _).mono ?_
      have hbytes := hashBytes_eq
      rw [SeededHashes.length_nodePayload]
      omega
    · rw [pow_succ (2 : ℕ) (level + 1)]
      have := Nat.one_le_two_pow (n := level + 1)
      omega

theorem roundsLE_forsRoot (index : Index) (κ : FTree) :
    RoundsLE φ impl (Seeded.forsRoot parameter index κ seed : OracleComp SchemeHashSpec _)
      forsRootCost := by
  simp only [Seeded.forsRoot]
  exact roundsLE_bind (roundsLE_forsSecrets φ impl parameter seed index κ) fun _ ↦
    roundsLE_forsNode φ impl parameter index κ _ _ _

theorem roundsLE_forsKey (index : Index) :
    RoundsLE φ impl (Seeded.forsKey parameter index seed : OracleComp SchemeHashSpec _)
      forsKeyCost := by
  simp only [Seeded.forsKey, Concrete.forsRootsHash]
  refine roundsLE_bind
    (roundsLE_sequenceFin fun κ ↦ roundsLE_forsRoot φ impl parameter seed index κ)
    fun _ ↦ (roundsLE_tweakableHash _ _ _).mono ?_
  rw [SeededHashes.length_rootsPayload]
  exact le_rfl

/-- An encoding call of a digest is one round. -/
theorem roundsLE_encode (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) {message : HashInput}
    (hmessage : message.length = hashBytes) (counter : Counter) :
    RoundsLE φ impl (Concrete.encode parameter lay tree leaf message counter :
      OracleComp SchemeHashSpec _) 1 := by
  simp only [Concrete.encode]
  refine (roundsLE_bind_pure (roundsLE_oracleHash _) _).mono ?_
  have hbytes := hashBytes_eq
  rw [length_tweakableHashInput, List.length_append, hmessage, length_bytesBE_counter]
  omega

theorem roundsLE_otsSignFrom (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    {message : HashInput} (hmessage : message.length = hashBytes) :
    ∀ attempts counter : ℕ,
      RoundsLE φ impl
        (Seeded.otsSignFrom parameter lay tree leaf seed message attempts counter :
          OracleComp SchemeHashSpec _)
        (attempts + (derivationBlocks + numChains * (chainLength - 1)))
  | 0, _ => roundsLE_pure _ _
  | attempts + 1, counter => by
    simp only [Seeded.otsSignFrom]
    refine (roundsLE_bind (m := attempts + (derivationBlocks + numChains * (chainLength - 1)))
      (roundsLE_encode φ impl parameter lay tree leaf hmessage _) fun encoding ↦ ?_).mono
      (by omega)
    cases encoding with
    | none => exact roundsLE_otsSignFrom lay tree leaf hmessage attempts (counter + 1)
    | some encoding =>
      refine (roundsLE_bind (roundsLE_otsSecrets φ impl parameter seed lay tree leaf) fun _ ↦
        roundsLE_bind_pure (roundsLE_sequenceFin (m := chainLength - 1) fun chain ↦
          (roundsLE_chainWalk φ impl parameter lay tree leaf chain 0 _ _).mono ?_) _).mono
          (by omega)
      have := (encoding chain).isLt
      omega

theorem roundsLE_otsSign (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    {message : HashInput} (hmessage : message.length = hashBytes) :
    RoundsLE φ impl (Seeded.otsSign parameter lay tree leaf seed message :
      OracleComp SchemeHashSpec _) otsSignCost :=
  roundsLE_otsSignFrom φ impl parameter seed lay tree leaf hmessage _ _

theorem keptHeight_le_maxLayerHeight (lay : Layer) : keptHeight lay ≤ maxLayerHeight :=
  (Completeness.keptHeight_le lay).trans (layerHeight_le lay)

theorem roundsLE_treeRoot (lay : Layer) (tree : TreeIndex) :
    RoundsLE φ impl (Seeded.treeRoot parameter lay tree seed : OracleComp SchemeHashSpec _)
      treeRootBound := by
  simp only [Seeded.treeRoot]
  refine (roundsLE_bind (roundsLE_surrogates φ impl parameter seed lay) fun _ ↦
    roundsLE_bind (roundsLE_treeNode φ impl parameter seed lay tree _ _) fun _ ↦
      roundsLE_spineNode φ impl parameter lay tree _ _ _).mono ?_
  rw [treeRootBound]
  have h1 : 2 ^ keptHeight lay * (leafCost + 1) ≤ 2 ^ maxLayerHeight * (leafCost + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (keptHeight_le_maxLayerHeight lay))
  have h2 : layerHeight lay - keptHeight lay ≤ maxLayerHeight :=
    (Nat.sub_le _ _).trans (layerHeight_le lay)
  omega

theorem roundsLE_treePath (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    RoundsLE φ impl (Seeded.treePath parameter lay tree seed leaf : OracleComp SchemeHashSpec _)
      treePathBound := by
  simp only [Seeded.treePath]
  refine (roundsLE_bind (roundsLE_surrogates φ impl parameter seed lay) fun _ ↦
    roundsLE_sequenceFin (m := 2 ^ maxLayerHeight * (leafCost + 1)) fun level ↦
      roundsLE_ite _ (fun _ ↦ ?_) fun _ ↦ roundsLE_pure _ _).mono ?_
  · refine (roundsLE_treeNode φ impl parameter seed lay tree _ _).mono ?_
    have : 2 ^ level.val * (leafCost + 1) ≤ 2 ^ maxLayerHeight * (leafCost + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (level.isLt.le.trans (layerHeight_le lay)))
    omega
  · rw [treePathBound]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (layerHeight_le lay)) _

theorem roundsLE_layerPath (secretKey : Seeded.SecretKey) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) :
    RoundsLE φ impl (Seeded.layerPath secretKey lay tree leaf : OracleComp SchemeHashSpec _)
      treePathBound := by
  simp only [Seeded.layerPath]
  exact roundsLE_ite _ (fun _ ↦ roundsLE_pure _ _) fun _ ↦
    roundsLE_treePath φ impl _ _ lay tree leaf

theorem roundsLE_keyMessage (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    RoundsLE φ impl (Seeded.keyMessage parameter seed lay tree leaf : OracleComp SchemeHashSpec _)
      (treeRootBound + forsKeyCost) := by
  simp only [Seeded.keyMessage]
  refine roundsLE_dite _ (fun _ ↦ ?_) fun _ ↦ ?_
  · exact (roundsLE_bind_pure (roundsLE_treeRoot φ impl parameter seed _ _) _).mono
      (Nat.le_add_right _ _)
  · exact (roundsLE_bind_pure (roundsLE_forsKey φ impl parameter seed _) _).mono
      (Nat.le_add_left _ _)

/-- What a layer's key signs has the length of a digest, under any implementation. -/
theorem length_run_keyMessage (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    ((simulateQ impl (Seeded.keyMessage parameter seed lay tree leaf :
      OracleComp SchemeHashSpec _)).run).length = hashBytes := by
  simp only [Seeded.keyMessage]
  split_ifs
  · rw [simulateQ_bind]
    exact length_bytesLE_digest _
  · rw [simulateQ_bind]
    exact length_bytesLE_digest _

theorem roundsLE_signLayer (secretKey : Seeded.SecretKey) (index : Index) (lay : Layer) :
    RoundsLE φ impl (Seeded.signLayer secretKey index lay : OracleComp SchemeHashSpec _)
      signLayerCost := by
  simp only [Seeded.signLayer, Seeded.layerMessage]
  refine (roundsLE_bind_of_run (m := otsSignCost + treePathBound)
    (roundsLE_keyMessage φ impl _ _ lay _ _) ?_).mono ?_
  · refine roundsLE_bind (m := treePathBound) (roundsLE_otsSign φ impl _ _ lay _ _
      (length_run_keyMessage impl _ _ lay _ _)) fun opened ↦ ?_
    cases opened with
    | none => exact roundsLE_pure _ _
    | some opened => exact roundsLE_bind_pure (roundsLE_layerPath φ impl secretKey lay _ _) _
  · rw [signLayerCost]
    omega

theorem roundsLE_indexCalls (secretKey : Seeded.SecretKey) (index : Index) :
    RoundsLE φ impl (indexCalls secretKey index) indexCallsCost := by
  simp only [indexCalls]
  refine (roundsLE_bind (roundsLE_sequenceFin fun κ ↦
      roundsLE_forsRoot φ impl _ _ index κ) fun _ ↦
    roundsLE_bind (roundsLE_sequenceFin fun lay ↦
        roundsLE_map _ (roundsLE_signLayer φ impl secretKey index lay))
      fun _ ↦ roundsLE_pure _ 0).mono ?_
  rw [indexCallsCost]
  omega

theorem roundsLE_signerCalls (secretKey : Seeded.SecretKey) :
    RoundsLE φ impl (signerCalls secretKey) (2 ^ subtreeHeight * indexCallsCost) := by
  simp only [signerCalls]
  exact (roundsLE_bind (roundsLE_sequenceFin fun j ↦ roundsLE_indexCalls φ impl secretKey _)
    fun _ ↦ roundsLE_pure _ 0).mono (by omega)

/-- **The honest calls make at most `honestRoundBound` rounds**, under any permutation. -/
theorem roundsLE_honestCallsOf :
    RoundsLE φ impl (honestCallsOf seed) honestRoundBound := by
  rw [honestCallsOf]
  exact roundsLE_bind (roundsLE_keygenFromSeed φ impl seed) fun keys ↦
    roundsLE_signerCalls φ impl keys.2

end rounds

/-- **The rounds of the honest calls are at most `honestRoundBound`.** -/
theorem honestRounds_le : honestRounds ≤ honestRoundBound := by
  rw [honestRounds]
  exact sup_univ_le (fun θ : SlottedTable ↦
    (roundsList (spongePerm θ.1.1 θ.1.2.1) (honestCallsOf θ.1.2.2)).length) fun θ ↦
      roundsLE_honestCallsOf _ _ _

/-! ## The numbers -/

theorem two_pow_forsHeight_succ_le : 2 ^ (forsHeight + 1) ≤ 2 ^ 14 :=
  Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ Params.forsHeight_le)

theorem forsTrees_le_two_pow : forsTrees ≤ 2 ^ 6 :=
  (Params.forsTrees_le.trans numChains_eq.le).trans (by norm_num)

theorem rootsRounds_le : rootsRounds ≤ 2 ^ 4 := by
  rw [rootsRounds, hashBytes_eq]
  have := forsTrees_le_two_pow
  omega

theorem forsRootCost_le : forsRootCost ≤ 2 ^ 15 := by
  rw [forsRootCost]
  have := derivationBlocks_le
  have := two_pow_forsHeight_succ_le
  omega

theorem forsKeyCost_le : forsKeyCost ≤ 2 ^ 22 := by
  rw [forsKeyCost]
  have := Nat.mul_le_mul forsTrees_le_two_pow forsRootCost_le
  have := rootsRounds_le
  omega

theorem otsSignCost_le : otsSignCost ≤ 2 ^ 33 := by
  rw [otsSignCost, encodingAttemptLimit, chainLength_eq, numChains_eq]
  have := derivationBlocks_le
  omega

theorem treeRootBound_le : treeRootBound ≤ 2 ^ 44 := by
  rw [treeRootBound]
  have h1 := Nat.mul_le_mul two_pow_maxLayerHeight_le (Nat.add_le_add_right leafCost_le 1)
  have := derivationBlocks_le
  have := maxLayerHeight_le_32
  omega

theorem treePathBound_le : treePathBound ≤ 2 ^ 49 := by
  rw [treePathBound]
  have h1 := Nat.mul_le_mul maxLayerHeight_le_32
    (Nat.mul_le_mul two_pow_maxLayerHeight_le (Nat.add_le_add_right leafCost_le 1))
  have := derivationBlocks_le
  omega

theorem signLayerCost_le : signLayerCost ≤ 2 ^ 50 := by
  rw [signLayerCost]
  have := treeRootBound_le
  have := forsKeyCost_le
  have := otsSignCost_le
  have := treePathBound_le
  omega

theorem indexCallsCost_le : indexCallsCost ≤ 2 ^ 53 := by
  rw [indexCallsCost]
  have := Nat.mul_le_mul forsTrees_le_two_pow forsRootCost_le
  have := Nat.mul_le_mul numLayers_le_six signLayerCost_le
  omega

/-- **`honestRoundBound ≤ 2^88`.** -/
theorem honestRoundBound_le : honestRoundBound ≤ 2 ^ 88 := by
  rw [honestRoundBound]
  have := keygenRoundBound_le
  have := Nat.mul_le_mul two_pow_subtreeHeight_le indexCallsCost_le
  omega

theorem chainSteps_add_honestRounds_le : chainSteps + honestRounds ≤ 2 ^ 89 := by
  have := chainSteps_le
  have := honestRounds_le.trans honestRoundBound_le
  omega

/-- **The bad fraction of the honest calls**: at most `2^178 / 2^511`, with no hypothesis
left. -/
theorem fraction_badTable_honest_le :
    (#(univ.filter (BadTable honestCallsOf)) : ℝ≥0∞) / Fintype.card SlottedTable ≤
      ((2 ^ 178 : ℕ) : ℝ≥0∞) / 2 ^ 511 := by
  have h := fraction_badTable_honest (chainSteps_add_honestRounds_le.trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  refine h.trans (ENNReal.div_le_div_right ?_ _)
  refine Nat.cast_le.2 ?_
  rw [show (178 : ℕ) = 89 + 89 from rfl, pow_add]
  exact Nat.mul_le_mul chainSteps_add_honestRounds_le chainSteps_add_honestRounds_le

end leanSphincs.Quantum
