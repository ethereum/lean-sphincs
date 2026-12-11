module

public import Quantum.SignerRounds

@[expose] public section

/-!
# The rounds of the verifier

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §3.6), part 5. The classification is
applied at the union view of the databases after the verifier's calls are recorded, so the
verifier's Keccak-256 rounds are charged like queries. This file bounds them by an expression in
the parameters, as `Quantum/RoundCounts.lean` and `Quantum/SignerRounds.lean` do for key
generation and the signer: the digest call (`digestCalls` calls of one round each, the framed
message being fixed-length), the FORS recovery (`k` trees of a leaf hash and `a` node hashes,
then `T_k`), and per layer an encoding call, `v` chains of at most `w - 1` steps, the leaf hash
and a path of at most `maxLayerHeight` node hashes. Over every parameter set the class `Params`
admits, `verifyRoundBound ≤ 2^14` (`verifyRoundBound_le`). The bound holds for the verifier's
run against any answering of the two hashes (`roundsLE_verify`).

**Status.** This file counts rounds: no security bound is stated. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum

variable [Params]

/-! ## The round counts of the verifier's pieces -/

section rounds

variable (φ : Equiv.Perm SpongeState) (impl : QueryImpl SchemeHashSpec Id)

/-- The rounds of one digest call: the framed message is `3 n + 78` bytes. -/
def digestRounds : ℕ := (3 * hashBytes + 78) / 136 + 1

/-- The rounds of the FORS recovery: `k` trees of a leaf hash and `a` node hashes, then `T_k`. -/
def forsRecoverCost : ℕ := forsTrees * (1 + forsHeight) + rootsRounds

/-- The rounds of one layer of the verifier: the encoding call, `v` chains of at most `w - 1`
steps, the leaf hash, and a path of at most `maxLayerHeight` node hashes. -/
def verifyLayerCost : ℕ := 1 + numChains * (chainLength - 1) + leafRounds + maxLayerHeight

/-- **The rounds of the verifier**: the digest, the FORS recovery and `d` layers. -/
def verifyRoundBound : ℕ :=
  digestCalls * digestRounds + forsRecoverCost + numLayers * verifyLayerCost

variable (parameter : PublicParameter)

/-- A tweakable hash of two digests is one round. -/
theorem roundsLE_nodePayloadHash (domain : HashDomain) (left right : Digest) :
    RoundsLE φ impl (Concrete.tweakableHash parameter domain (Concrete.nodePayload left right) :
      OracleComp SchemeHashSpec _) 1 := by
  refine (roundsLE_tweakableHash _ _ _).mono ?_
  have hbytes := hashBytes_eq
  rw [SeededHashes.length_nodePayload]
  omega

theorem roundsLE_messageDigestCall (root : Digest) (message : Message)
    (randomness : Randomness) :
    RoundsLE φ impl (Concrete.messageDigestCall parameter root message randomness :
      OracleComp SchemeHashSpec _) digestRounds := by
  simp only [Concrete.messageDigestCall]
  refine (roundsLE_oracleHash _).mono ?_
  rw [length_messageDigestInput, digestRounds]

theorem roundsLE_messageDigest (root : Digest) (message : Message) (randomness : Randomness) :
    RoundsLE φ impl (Concrete.messageDigest parameter root message randomness :
      OracleComp SchemeHashSpec _) (digestCalls * digestRounds) := by
  simp only [Concrete.messageDigest]
  exact roundsLE_bind_pure (roundsLE_sequenceFin fun _ ↦
    roundsLE_messageDigestCall φ impl parameter root message randomness) _

/-- A FORS fold over `levels` levels makes at most `levels` rounds. -/
theorem roundsLE_forsFold (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) :
    ∀ (levels : ℕ) (value : Digest),
      RoundsLE φ impl (Concrete.forsFold parameter index κ leaf path levels value :
        OracleComp SchemeHashSpec Digest) levels
  | 0, _ => roundsLE_pure _ _
  | levels + 1, value => by
    simp only [Concrete.forsFold]
    refine roundsLE_bind (roundsLE_forsFold index κ leaf path levels value) fun current ↦
      roundsLE_dite _ (fun _ ↦ roundsLE_ite _ (fun _ ↦ ?_) fun _ ↦ ?_) fun _ ↦
        roundsLE_pure _ _
    · exact roundsLE_nodePayloadHash φ impl parameter _ _ _
    · exact roundsLE_nodePayloadHash φ impl parameter _ _ _

theorem roundsLE_treeRecover (index : Index) (κ : FTree) (leaf : FLeaf)
    (opening : TreeOpening) :
    RoundsLE φ impl (Concrete.treeRecover parameter index κ leaf opening :
      OracleComp SchemeHashSpec _) (1 + forsHeight) := by
  simp only [Concrete.treeRecover]
  exact roundsLE_bind (roundsLE_forsLeafHash φ impl parameter index κ leaf _) fun _ ↦
    roundsLE_forsFold φ impl parameter index κ leaf _ forsHeight _

theorem roundsLE_forsRecover (index : Index) (leaves : FTree → FLeaf)
    (opening : FTree → TreeOpening) :
    RoundsLE φ impl (Concrete.forsRecover parameter index leaves opening :
      OracleComp SchemeHashSpec _) forsRecoverCost := by
  simp only [Concrete.forsRecover, Concrete.forsRootsHash]
  refine roundsLE_bind
    (roundsLE_sequenceFin fun κ ↦ roundsLE_treeRecover φ impl parameter index κ _ _)
    fun _ ↦ (roundsLE_tweakableHash _ _ _).mono ?_
  rw [SeededHashes.length_rootsPayload]
  exact le_rfl

/-- A recovered chain makes at most `w - 1` rounds. -/
theorem roundsLE_recoverChain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) (digit : Digit) (value : Digest) :
    RoundsLE φ impl (Concrete.recoverChain parameter lay tree leaf chainIdx digit value :
      OracleComp SchemeHashSpec _) (chainLength - 1) :=
  (roundsLE_chainWalk φ impl parameter lay tree leaf chainIdx _ _ _).mono (Nat.sub_le _ _)

/-- The verifier's one-time leaf: the encoding call, the chains and the leaf hash. -/
theorem roundsLE_otsLeaf (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    {message : HashInput} (hmessage : message.length = hashBytes) (counter : Counter)
    (values : ChainIndex → Digest) :
    RoundsLE φ impl (Concrete.otsLeaf parameter lay tree leaf message counter values :
      OracleComp SchemeHashSpec _) (1 + numChains * (chainLength - 1) + leafRounds) := by
  simp only [Concrete.otsLeaf]
  refine (roundsLE_bind (m := numChains * (chainLength - 1) + leafRounds)
    (roundsLE_encode φ impl parameter lay tree leaf hmessage counter) fun encoding ↦ ?_).mono
    (by omega)
  cases encoding with
  | none => exact roundsLE_pure _ _
  | some encoding =>
    exact roundsLE_bind (roundsLE_sequenceFin fun chainIdx ↦
      roundsLE_recoverChain φ impl parameter lay tree leaf chainIdx _ _) fun _ ↦
      roundsLE_bind_pure (roundsLE_leafHash φ impl parameter lay tree leaf _) _

theorem length_rootPayload (root : Digest) : (Concrete.rootPayload root).length = hashBytes :=
  length_bytesLE_digest root

/-- A tree fold over `levels` levels makes at most `levels` rounds. -/
theorem roundsLE_treeFold (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (path : ℕ → Digest) :
    ∀ (levels : ℕ) (value : Digest),
      RoundsLE φ impl (Concrete.treeFold parameter lay tree leaf path levels value :
        OracleComp SchemeHashSpec Digest) levels
  | 0, _ => roundsLE_pure _ _
  | levels + 1, value => by
    simp only [Concrete.treeFold]
    refine roundsLE_bind (roundsLE_treeFold lay tree leaf path levels value) fun current ↦
      roundsLE_ite _ (fun _ ↦ ?_) fun _ ↦ ?_
    · exact roundsLE_nodeHash φ impl parameter lay tree _ _ _ _
    · exact roundsLE_nodeHash φ impl parameter lay tree _ _ _ _

/-- The walk up `remaining` layers makes at most `remaining · verifyLayerCost` rounds, for a
message of `n` bytes. -/
theorem roundsLE_verifyLayers (index : Index) (signature : Signature) :
    ∀ (remaining : ℕ) {message : HashInput}, message.length = hashBytes →
      RoundsLE φ impl (Concrete.verifyLayers parameter index signature remaining message :
        OracleComp SchemeHashSpec _) (remaining * verifyLayerCost)
  | 0, _, _ => roundsLE_pure _ _
  | remaining + 1, message, hmessage => by
    simp only [Concrete.verifyLayers]
    refine roundsLE_dite _ (fun hlayer ↦ ?_) fun _ ↦ roundsLE_pure _ _
    refine (roundsLE_bind (m := maxLayerHeight + remaining * verifyLayerCost)
      (roundsLE_otsLeaf φ impl parameter _ _ _ hmessage _ _) fun value ↦ ?_).mono ?_
    · cases value with
      | none => exact roundsLE_pure _ _
      | some value =>
        refine roundsLE_bind ((roundsLE_treeFold φ impl parameter _ _ _ _ _ _).mono
          (layerHeight_le _)) fun root ↦ roundsLE_ite _ (fun _ ↦ roundsLE_pure _ _) fun _ ↦
            roundsLE_verifyLayers index signature remaining (length_rootPayload root)
    · have hc : verifyLayerCost =
          1 + numChains * (chainLength - 1) + leafRounds + maxLayerHeight := rfl
      rw [Nat.succ_mul]
      omega

/-- **The verifier makes at most `verifyRoundBound` rounds**, against any answering of the two
hashes. -/
theorem roundsLE_verify (publicKey : PublicKey) (message : Message) (signature : Signature) :
    RoundsLE φ impl (Concrete.verify publicKey message signature : OracleComp SchemeHashSpec Bool)
      verifyRoundBound := by
  simp only [Concrete.verify]
  refine (roundsLE_bind (m := forsRecoverCost + numLayers * verifyLayerCost)
    (roundsLE_messageDigest φ impl _ _ _ _) fun digest ↦
      roundsLE_bind (roundsLE_forsRecover φ impl _ _ _ _) fun forsKey ↦ ?_).mono
    (by rw [verifyRoundBound]; omega)
  refine (roundsLE_bind (m := 0)
    (roundsLE_verifyLayers φ impl _ _ _ numLayers (length_rootPayload _)) fun root ↦ ?_).mono
    (by omega)
  cases root <;> exact roundsLE_pure _ _

end rounds

/-! ## The numbers -/

theorem digestRounds_eq : digestRounds = 1 := by
  rw [digestRounds, hashBytes_eq]

theorem forsRecoverCost_le : forsRecoverCost ≤ 2 ^ 11 := by
  rw [forsRecoverCost]
  have h1 := Nat.mul_le_mul forsTrees_le_two_pow (Nat.add_le_add_left Params.forsHeight_le 1)
  have := rootsRounds_le
  omega

theorem verifyLayerCost_le : verifyLayerCost ≤ 2 ^ 10 := by
  rw [verifyLayerCost, numChains_eq, chainLength_eq, leafRounds_eq]
  have := maxLayerHeight_le_32
  omega

/-- **`verifyRoundBound ≤ 2^14`.** -/
theorem verifyRoundBound_le : verifyRoundBound ≤ 2 ^ 14 := by
  rw [verifyRoundBound, digestRounds_eq, Security.digestCalls_eq_one]
  have := forsRecoverCost_le
  have := Nat.mul_le_mul numLayers_le_six verifyLayerCost_le
  omega

end leanSphincs.Quantum

end
