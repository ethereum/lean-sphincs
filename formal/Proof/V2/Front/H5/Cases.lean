module

public import Proof.V2.Front.H5.Suf

@[expose] public section

/-!
# H5, the case analysis of a won run (P1A Theorem 5.1 with Errata 2 and 5; REVIEW-H5 §1)

Fix a sample `ω` without counter failure and a won state `s` with its forgery `F` and log (`WinWitness`), and
assume that no ghost on the path to `s` is bad (`PathGood s`). Following the verifier down from the root:

- **§1.1, unlanded index** (`case_unlanded`, P1A Theorem 5.1, step 1): the forgery's index is landed: otherwise
  the top tree's fold crosses a boundary node whose surrogate is a target of every input.
- **§1.1, tree folds** (`case_tree`, step 1): at each layer, a fold reaching the canonical root starts from the
  canonical WOTS+C public key, since the highest non-canonical input reaching a label is a structural hit.
- **§1.1, WOTS+C public keys** (`case_wotsLeaf`, step 1): a canonical public key is reached from canonical
  chain ends.
- **§1.2, chains** (`case_chains`, step 2): canonical chain ends from the forged word `w` give
  `(x − w)^+ ≤ D_ℓ`, and a forged value at `w_i ≥ x_i` is canonical (contacts, hits, tickets, the held-cell hit).
- **§1.3, encoding** (`case_encoding`, step 3): `(x − w)^+ ≤ D_ℓ` forces the honest message and counter (`δ = 0`
  is bad, a unit deficit at `D_ℓ = e_i` is bad or `Compatible`).
- **§1.4, FORS** (`case_fors`, step 5): with a canonical FORS key, every leaf of the forged view is available at
  the end (flags, held labels, openings).
- **§1.5, the digest** (`case_digest`, step 6): the forgery's digest is a pending element without its shield,
  or the forgery reuses a signed message with its selected randomizer (the signer is the scan).
- **§1.5, SUF** (`case_suf`, step 6): in the latter case every verifier input is canonical, so the forgery is
  the logged signature.

The free classes (REVIEW-H5 §1.6) are used inside these cases. `layer_down` and `layers_canonical` (P1A
Theorem 5.1, step 4) assemble §1.1–§1.3 down the layers.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge Concrete

attribute [local instance] Classical.propDecidable

namespace H5

/-! ## The verifier's values -/

/-- The FORS key the verifier recovers. -/
noncomputable def vFors (ω : Sample) (F : SignedMessage) : ForsKey :=
  verificationFors (impl ω) ω.virt.pk F.message F.signature

/-- The root the verifier folds at the layer `k` above the bottom. -/
noncomputable def vFold (ω : Sample) (F : SignedMessage) (k : ℕ) : Digest :=
  walkFold (impl ω) ω.virt.parameter (vIndex ω F) F.signature (vFors ω F) k

/-- The WOTS+C public key the verifier recovers at the layer `k` above the bottom. -/
noncomputable def vLeaf (ω : Sample) (F : SignedMessage) (k : ℕ) : Option Digest :=
  layerLeaf (impl ω) ω.virt.parameter (vIndex ω F) F.signature (layerUp k) (vMessage ω F k)

/-- The key of the layer `k` above the bottom on the forgery's path. -/
noncomputable def vKey (ω : Sample) (F : SignedMessage) (k : ℕ) : Key := keyAt (vIndex ω F) (layerUp k)

/-- The forged layer signature at the layer `k` above the bottom. -/
def vPart (F : SignedMessage) (k : ℕ) : LayerSignature (layerUp k) := F.signature.layers (layerUp k)

/-- The canonical WOTS+C public key (leaf label) of a key. -/
noncomputable def leafLabel (ω : Sample) (ℓ : Key) : Digest := truncateHash (labels ω (.leaf ℓ.1 ℓ.2.1 ℓ.2.2))

/-- The word that a key's encoding trial on `msg` and `ctr` decodes to at the sample. -/
noncomputable def fword (ω : Sample) (ℓ : Key) (msg : HashInput) (ctr : Counter) : Option Encoding :=
  TargetSum.decodeOutput (ω.answerFn (Completeness.encodeInput ω.virt.parameter ℓ.1 ℓ.2.1 ℓ.2.2 msg ctr.toNat))

/-- The chain end the verifier recovers on chain `i` of a key from the digit `w` and the value `val`. -/
noncomputable def chainEnd (ω : Sample) (ℓ : Key) (i : ChainIndex) (w : Digit) (val : Digest) : Digest :=
  evalWithAnswerFn (impl ω) (recoverChain ω.virt.parameter ℓ.1 ℓ.2.1 ℓ.2.2 i w val : OracleComp HashSpec Digest)

/-- The canonical top of chain `i` of a key: the sample's coordinate at position `w − 1`. -/
def topValue (ω : Sample) (ℓ : Key) (i : ChainIndex) : Digest :=
  ω.table (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i ⟨chainLength - 1, Nat.sub_lt (Nat.two_pow_pos winternitzBits) Nat.one_pos⟩)

/-- The forgery reuses a signed message with the randomizer its signature selected (the SUF case, P1A
Theorem 5.1, step 6). -/
def SufCase (s : World) (F : SignedMessage) : Prop :=
  ∃ R0 σl, (⟨.sign F.message, (R0, some σl)⟩ : Entry) ∈ s.hist ∧ σl.randomness = F.signature.randomness

/-- The canonical chain top of a key is the truncated label of its last chain step. -/
theorem topValue_eq (ω : Sample) (ht : TableOk ω) (ℓ : Key) (i : ChainIndex) :
    topValue ω ℓ i = truncateHash (labels ω (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i Position.lastChainStep)) := by
  have h2 := two_le_chainLength
  have e : (⟨chainLength - 1, Nat.sub_lt (Nat.two_pow_pos winternitzBits) Nat.one_pos⟩ : Fin chainLength) =
      ⟨chainLength - 2 + 1, by omega⟩ := Fin.ext (by simp only; omega)
  rw [topValue, e, table_chain ω ht]
  rfl

/-! ## The cases -/

/-- **§1.1, unlanded index** (P1A Theorem 5.1, step 1; `exists_boundary_level`, `target_boundary`): a won run
on a good path has a landed index. -/
theorem case_unlanded (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) : Landed (vIndex ω F) := by
  by_contra hI
  have hpos := Params.numLayers_pos
  obtain ⟨hroot, hlayers⟩ := verified_layers (impl ω) ω.virt.pk F.message F.signature W.verified
  obtain ⟨⟨value, hvalue⟩, hrunLeaf, hrunFold⟩ := hlayers (numLayers - 1) (by omega)
  have hvl : vLeaf ω F (numLayers - 1) = some value := hvalue
  change layerFold (impl ω) ω.virt.parameter (vIndex ω F) F.signature (layerUp (numLayers - 1))
    ((vLeaf ω F (numLayers - 1)).getD 0) = ω.data.root at hroot
  change ContainsRun (impl ω) (queriedInputs (impl ω) (verifyRun ω F))
    (treeFold ω.virt.parameter (layerUp (numLayers - 1)) (treeIndexAt (vIndex ω F) (layerUp (numLayers - 1)))
      (leafIndexAt (vIndex ω F) (layerUp (numLayers - 1))) (signaturePath F.signature (layerUp (numLayers - 1)))
      (layerHeight (layerUp (numLayers - 1))) ((vLeaf ω F (numLayers - 1)).getD 0)) at hrunFold
  rw [hvl, Option.getD_some] at hroot hrunFold
  unfold vLeaf layerLeaf at hvl
  obtain ⟨w, -, hqm, hval⟩ := otsLeaf_value _ _ _ _ _ _ _ _ _ hvl
  have hleaf := hrunLeaf _ hqm
  rw [layerFold] at hroot
  generalize vMessage ω F (numLayers - 1) = msg at hleaf hval
  generalize hlay : layerUp (numLayers - 1) = lay at hroot hrunFold hleaf hval
  rw [layerUp_top] at hlay
  subst hlay
  rw [treeIndexAt_top] at hroot hrunFold hleaf hval
  rw [← merkleFold_treeFold] at hroot hrunFold
  have hL : ¬ Kept topLayer (leafIndexAt (vIndex ω F) topLayer) := by
    intro hk
    apply hI
    unfold Kept at hk
    rwa [Completeness.leafIndexAt_top, Completeness.keptHeight_top, Nat.div_div_eq_div_mul, ← pow_add,
      Nat.add_sub_cancel' Completeness.heightBelow_le_subtree] at hk
  have hLlt : (leafIndexAt (vIndex ω F) topLayer).val < 2 ^ layerHeight topLayer := by
    rw [Completeness.layerHeight_top]; exact (leafIndexAt (vIndex ω F) topLayer).isLt
  exact unlanded_false ht hω W hg _ hL hLlt _ value hroot
    (fun level hlt => hrunFold _ (merkleInput_queried _ _ _ _ _ _ _ _ hlt)) _ (leafPayload_length _) hleaf hval

/-- **§1.1, a tree fold** (P1A Theorem 5.1, step 1; `target_of_noncanonical`): a fold of layer `k` reaching the
canonical root of its tree starts from the canonical WOTS+C public key. -/
theorem case_tree (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F)) (k : ℕ)
    (hk : k < numLayers)
    (hroot : vFold ω F k = ω.data.treeRoot (layerUp k) (treeIndexAt (vIndex ω F) (layerUp k))) :
    vLeaf ω F k = some (leafLabel ω (vKey ω F k)) := by
  obtain ⟨-, hlayers⟩ := verified_layers (impl ω) ω.virt.pk F.message F.signature W.verified
  obtain ⟨⟨value, hvalue⟩, -, hrunFold⟩ := hlayers k hk
  have hvl : vLeaf ω F k = some value := hvalue
  set lay := layerUp k
  set tree := treeIndexAt (vIndex ω F) lay
  set L := leafIndexAt (vIndex ω F) lay
  have hka : PrunedGraph.KeyActive lay tree L := ⟨vIndex ω F, hl, rfl, rfl⟩
  have hfold : vFold ω F k = merkleValue (impl ω) ω.parameter (nodeDom lay tree) L.val
      (signaturePath F.signature lay) value (layerHeight lay) := by
    change layerFold (impl ω) ω.virt.parameter (vIndex ω F) F.signature lay ((vLeaf ω F k).getD 0) = _
    rw [hvl, Option.getD_some, layerFold, merkleValue, merkleFold_treeFold]
    rfl
  rcases merkleFold_same_index (impl ω) ω.parameter (nodeDom lay tree) L.val (signaturePath F.signature lay)
      (canonPath ω lay tree L) value (truncateHash (labels ω (.leaf lay tree L))) (layerHeight lay)
      (hfold.symm.trans (hroot.trans (canonFold_root ω ht hka).symm)) with ⟨hval, -⟩ | ⟨level, hlt, hm⟩
  · rw [hvl, hval]
    rfl
  refine (merkleMatch_false ht hω W hg hka _ _ _ level hlt ?_ hm).elim
  refine hrunFold _ ?_
  change _ ∈ queriedInputs (impl ω) (treeFold ω.virt.parameter lay tree L (signaturePath F.signature lay)
    (layerHeight lay) ((vLeaf ω F k).getD 0))
  rw [hvl, Option.getD_some, ← merkleFold_treeFold]
  exact merkleInput_queried _ _ _ _ _ _ _ _ hlt

/-- **§1.1, a WOTS+C public key** (P1A Theorem 5.1, step 1): a canonical public key is recovered from a decoded
word and canonical chain ends. -/
theorem case_wotsLeaf (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F)) (k : ℕ)
    (hk : k < numLayers) (hleaf : vLeaf ω F k = some (leafLabel ω (vKey ω F k))) :
    ∃ w, fword ω (vKey ω F k) (vMessage ω F k) (vPart F k).counter = some w ∧
      ∀ i, chainEnd ω (vKey ω F k) i (w i) ((vPart F k).chainValues i) = topValue ω (vKey ω F k) i := by
  obtain ⟨hc0, -, hc, -⟩ := Params.code
  obtain ⟨-, hlayers⟩ := verified_layers (impl ω) ω.virt.pk F.message F.signature W.verified
  obtain ⟨-, hrunLeaf, -⟩ := hlayers k hk
  have hl' := hleaf
  unfold vLeaf layerLeaf at hl'
  obtain ⟨w, henc, hqm, hval⟩ := otsLeaf_value _ _ _ _ _ _ _ _ _ hl'
  set ℓ := vKey ω F k with hℓ
  set E : ChainIndex → Digest := fun i => chainEnd ω ℓ i (w i) ((vPart F k).chainValues i) with hE
  have hmem : tweakableHashInput ω.parameter (.leaf ℓ.1 ℓ.2.1 ℓ.2.2) (leafPayload E) ∈
      queriedInputs (impl ω) (verifyRun ω F) := hrunLeaf _ hqm
  have hval' : truncateHash (ω.answerFn (tweakableHashInput ω.parameter (.leaf ℓ.1 ℓ.2.1 ℓ.2.2)
      (leafPayload E))) = truncateHash (labels ω (.leaf ℓ.1 ℓ.2.1 ℓ.2.2)) := hval.symm
  refine ⟨w, ?_, fun i => ?_⟩
  · have hd : TargetSum.decodeOutput (ω.answerFn (tweakableHashInput ω.virt.parameter (.encoding ℓ.1 ℓ.2.1 ℓ.2.2)
        (vMessage ω F k ++ bytesBE 4 (vPart F k).counter))) = some w :=
      Wots.decode_of_encode (impl ω) _ _ _ _ _ _ _ henc
    unfold fword
    simpa [Completeness.encodeInput] using hd
  have hka : PrunedGraph.KeyActive ℓ.1 ℓ.2.1 ℓ.2.2 := ⟨vIndex ω F, hl, rfl, rfl⟩
  change E i = _
  have hlen : (leafPayload E).length ≠ 2 * hashBytes + 56 := by
    rw [leafPayload_length, hc0, hc]; omega
  by_cases hy : tweakableHashInput ω.parameter (.leaf ℓ.1 ℓ.2.1 ℓ.2.2) (leafPayload E) =
      canonInput ω (.leaf ℓ.1 ℓ.2.1 ℓ.2.2)
  · rw [canonInput_leaf] at hy
    rw [topValue_eq ω ht]
    exact congrFun (Wots.leafPayload_injective (tweakableInput_injective hy).2.2) i
  · exfalso
    have htarget := target_of_noncanonical ω (.leaf ℓ.1 ℓ.2.1 ℓ.2.2) hka (leafPayload E) hlen hy
    have hcase := hashCase_layer ω.virt (.leaf ℓ.1 ℓ.2.1 ℓ.2.2) (Or.inl ⟨_, _, _, rfl⟩)
      (Position.domain_inRange (.leaf ℓ.1 ℓ.2.1 ℓ.2.2)) (leafPayload E) (by rw [leafPayload_length]) hlen
    refine structural_miss W hg hω (W.trace _ hmem) hcase ?_
    rw [hval']
    exact htarget

/-- **§1.2, chains** (P1A Theorem 5.1, step 2; L3.3, L3.4; the ticket rule and the held-cell hit): canonical
chain ends from the forged word `w` give `(x − w)^+ ≤ D_ℓ`, and the forged value of a chain with `w_i ≥ x_i` is
the canonical one. -/
theorem case_chains (ω : Sample) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F))
    (k : ℕ) (hk : k < numLayers) (w : Encoding)
    (hw : fword ω (vKey ω F k) (vMessage ω F k) (vPart F k).counter = some w)
    (hend : ∀ i, chainEnd ω (vKey ω F k) i (w i) ((vPart F k).chainValues i) = topValue ω (vKey ω F k) i)
    (x : Encoding) (hx : ω.virt.word (vKey ω F k) = some x) :
    ∀ i, (x i).val ≤ (w i).val + (if s.ghost.depth (vKey ω F k) = some i then 1 else 0) ∧
      ((x i).val ≤ (w i).val →
        (vPart F k).chainValues i = ω.table (.chain (vKey ω F k).1 (vKey ω F k).2.1 (vKey ω F k).2.2 i (w i))) := by
  intro i
  obtain ⟨-, hlayers⟩ := verified_layers (impl ω) ω.virt.pk F.message F.signature W.verified
  obtain ⟨-, hrunLeaf, -⟩ := hlayers k hk
  have hka : PrunedGraph.KeyActive (vKey ω F k).1 (vKey ω F k).2.1 (vKey ω F k).2.2 := ⟨vIndex ω F, hl, rfl, rfl⟩
  have henc : evalWithAnswerFn (impl ω) (encode ω.virt.parameter (vKey ω F k).1 (vKey ω F k).2.1
      (vKey ω F k).2.2 (vMessage ω F k) (vPart F k).counter : OracleComp HashSpec (Option Encoding)) = some w := by
    simp only [encode, evalWithAnswerFn_bind, Completeness.eval_oracleHash, evalWithAnswerFn_pure]
    unfold fword at hw
    simpa [Completeness.encodeInput, impl] using hw
  have hL := two_le_chainLength
  exact chain_canonical W hg hω (vKey ω F k) hka x hx i (w i) ((vPart F k).chainValues i)
    (fun y hy => W.trace y (hrunLeaf y (otsLeaf_chain_queried _ _ _ _ _ _ _ _ w henc i y hy)))
    (by rw [ctab_of_lt _ _ _ (by omega)]; exact hend i)

/-- **§1.3, encoding** (P1A Theorem 5.1, step 3; L3.5′; `encodingNext`): a forged word within the depth of the
key comes from the key's honest message and prepared counter. -/
theorem case_encoding (ω : Sample) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (k : ℕ) (hk : k < numLayers)
    (w : Encoding) (hw : fword ω (vKey ω F k) (vMessage ω F k) (vPart F k).counter = some w)
    (x : Encoding) (hx : ω.virt.word (vKey ω F k) = some x)
    (hdef : ∀ i, (x i).val ≤ (w i).val + (if s.ghost.depth (vKey ω F k) = some i then 1 else 0)) :
    w = x ∧ vMessage ω F k = keyMessages ω.data (vKey ω F k) ∧
      ω.virt.prepared (vKey ω F k) = some ((vPart F k).counter, x) := by
  obtain ⟨hc0, -, hc, -⟩ := Params.code
  obtain ⟨-, hlayers⟩ := verified_layers (impl ω) ω.virt.pk F.message F.signature W.verified
  obtain ⟨-, hrunLeaf, -⟩ := hlayers k hk
  set ℓ := vKey ω F k with hℓ
  set payload := vMessage ω F k ++ bytesBE 4 (vPart F k).counter with hpay
  set y := tweakableHashInput ω.virt.parameter (.encoding ℓ.1 ℓ.2.1 ℓ.2.2) payload with hy
  have hmem : y ∈ queriedInputs (impl ω) (verifyRun ω F) := by
    refine hrunLeaf y ?_
    rw [otsLeaf]
    apply queriedInputs_mono_bind_left
    rw [queriedInputs_encode]
    exact List.mem_singleton.2 rfl
  have hmsglen : (vMessage ω F k).length = hashBytes := by
    unfold vMessage verificationMessage walkMessage
    cases k <;> simp only [rootPayload] <;> exact bytesLE_length hashBytes _
  have hplen : payload.length = hashBytes + 4 := by
    rw [hpay, List.length_append, hmsglen, bytesBE_length 4 (vPart F k).counter]
  have hshort : Short.IsShort y := by
    simp only [hy, Short.IsShort, Short.bound, tweakableHashInput_length', hplen, hc0, hc]
    omega
  have hlen : payload.length ≠ 2 * hashBytes + 56 := by rw [hplen, hc0]; omega
  obtain ⟨c, hpc⟩ : ∃ c, ω.virt.prepared ℓ = some (c, x) := by
    cases hp : ω.virt.prepared ℓ with
    | none => simp [Virt.word, hp] at hx
    | some r =>
        simp only [Virt.word, hp, Option.map_some, Option.some.injEq] at hx
        subst hx
        exact ⟨r.1, rfl⟩
  have hcase := hashCase_encoding ω.virt ℓ.1 ℓ.2.1 ℓ.2.2 payload hshort hlen c x hpc
  have hans : TargetSum.decodeOutput (ω.answerFn y) = some w := by
    unfold fword at hw
    simpa [Completeness.encodeInput] using hw
  by_cases hH : HonestEnc ω.virt ℓ c payload
  · obtain ⟨n, hn, hpe⟩ := hH
    obtain ⟨hm, hb⟩ := List.append_inj' hpe ((bytesBE_length 4 _).trans (bytesBE_length 4 _).symm)
    have hctr : (vPart F k).counter = BitVec.ofNat counterBits n := bytesBE_injective hb
    have hyn : y = Completeness.encodeInput ω.parameter ℓ.1 ℓ.2.1 ℓ.2.2 (keyMessages ω.data ℓ) n := by
      rw [hy, hpe]; rfl
    have hpc' : ω.prepared ℓ = some (c, x) := hpc
    cases hfs : firstSome (fun c => TargetSum.decodeOutput (ω.answerFn (Completeness.encodeInput ω.parameter
        ℓ.1 ℓ.2.1 ℓ.2.2 (keyMessages ω.data ℓ) c))) encodingAttemptLimit 0 with
    | none => simp [Sample.prepared, hfs] at hpc'
    | some rb =>
        simp only [Sample.prepared, hfs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpc'
        obtain ⟨hcr, hxr⟩ := hpc'
        obtain ⟨hg, -, hlt, hbefore⟩ := firstSome_spec _ _ _ _ _ hfs
        have hlim : rb.1 < 2 ^ counterBits := by simpa [encodingAttemptLimit, counterBits] using hlt
        have hcn : c.toNat = rb.1 := by rw [← hcr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlim]
        have hgn : TargetSum.decodeOutput (ω.answerFn (Completeness.encodeInput ω.parameter ℓ.1 ℓ.2.1 ℓ.2.2
            (keyMessages ω.data ℓ) n)) = some w := hyn ▸ hans
        have hnr : n = rb.1 := by
          rcases Nat.lt_or_ge n rb.1 with h | h
          · rw [hbefore n (Nat.zero_le _) h] at hgn; cases hgn
          · omega
        subst hnr
        have hwx : w = x := by rw [← hxr]; exact Option.some.inj (hgn.symm.trans hg)
        refine ⟨hwx, hm, ?_⟩
        rw [hpc, hctr, ← hcr]
  · exfalso
    simp only [hH, ↓reduceIte] at hcase
    obtain ⟨t, ht, hv, -, hgood⟩ := ask_good W hg hω (W.trace y hmem)
    have hcl : classifyHash ω.virt t y = .encoding ℓ x := by
      unfold classifyHash; rw [hcase]
    have hg1 : ghostHash ω.virt t y ω (ω.answerFn y) = encodingNext t.ghost ℓ x w := by
      unfold ghostHash; rw [hcase]; dsimp only; rw [hans]
    simp only [hcl, reduceCtorEq, ↓reduceIte, hg1] at hgood
    have hafter := ht.after
    rw [ghostNext_hash hv hω y] at hafter
    simp only [ht.notAsked, hcl, false_or, reduceCtorEq, ↓reduceIte, hg1] at hafter
    have hmono : GMono (encodingNext t.ghost ℓ x w) s.ghost := by
      have h := gmono_replay ω s.hist
      rw [W.replay] at h
      exact h _ hafter
    have hframe := (encodingNext_frame t.ghost ℓ x w).2
    by_cases hall : ∀ j, (x j).val ≤ (w j).val
    · apply hgood
      left
      simp [encodingNext, hall, HState.setBad]
    cases hds : s.ghost.depth ℓ with
    | none =>
        apply hall
        intro j
        simpa [hds] using hdef j
    | some i =>
        have hle : ∀ j, j ≠ i → (x j).val ≤ (w j).val := fun j hj => by
          simpa [hds, Ne.symm hj] using hdef j
        have hi : (x i).val = (w i).val + 1 := by
          have h1 : (x i).val ≤ (w i).val + 1 := by simpa [hds] using hdef i
          by_contra hne
          exact hall fun j => if hj : j = i then by subst hj; omega else hle j hj
        have hud : unitDeficit x w i := fun j => by
          by_cases hj : j = i
          · subst hj; simp; omega
          · simp only [hj, ↓reduceIte]; have := hle j hj; omega
        have huniq : ∀ i', unitDeficit x w i' → i' = i := fun i' h' => by
          have h2 := h' i
          by_contra hne
          simp only [Ne.symm hne, ↓reduceIte] at h2
          omega
        have hex : ∃ i', unitDeficit x w i' := ⟨i, hud⟩
        have hchoose : hex.choose = i := huniq _ hex.choose_spec
        cases hdt : t.ghost.depth ℓ with
        | some i' =>
            have hii : i' = i := by
              have := hmono.1 ℓ i' (by rw [hframe]; exact hdt)
              rw [hds] at this
              exact (Option.some.inj this).symm
            subst hii
            apply hgood
            left
            simp only [encodingNext, hall, ↓reduceIte, hex, ↓reduceDIte, hdt, hchoose]
            rfl
        | none =>
            apply hg.2
            refine Or.inr (Or.inr (Or.inr ⟨ℓ, i, hds, hmono.2 ℓ ?_⟩))
            simp only [encodingNext, hall, ↓reduceIte, hex, ↓reduceDIte, hdt, hchoose, HState.addMark,
              Function.update_self]
            exact Finset.mem_insert_self _ _

/-- **§1.4, FORS** (P1A Theorem 5.1, step 5, Erratum 5; `ghostHash`'s leaf and pair branches): when the verifier
signs the canonical FORS key at the bottom, every leaf of the forged view is available in the final ghost. -/
theorem case_fors (ω : Sample) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage) (log : QueryLog SigningSpec)
    (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F))
    (h0 : vMessage ω F 0 = keyMessages ω.data (vKey ω F 0)) (κ : FTree) :
    digestLeaves (vDigest ω F) κ ∈ s.ghost.availIn s.ghost.views (instOf (vIndex ω F) hl) κ := by
  refine fors_available hω W hg (vIndex ω F) hl (digestLeaves (vDigest ω F)) F.signature.fors ?_ ?_ κ
  · intro y hy
    refine W.trace y ?_
    rw [verifyRun, verify_eq_layers]
    apply queriedInputs_mono_bind_right
    apply queriedInputs_mono_bind_left
    exact hy
  · have h := h0
    rw [vKey, keyMessages_zero] at h
    have h' : rootPayload (vFors ω F) = rootPayload (ω.data.forsKey (vIndex ω F)) := h
    have hk : vFors ω F = ω.data.forsKey (vIndex ω F) := bytesLE_injective h'
    rw [data_eq_publicData] at hk
    exact hk

/-- **§1.5, the digest** (P1A Theorem 5.1, step 6, Erratum 1; `signAt_eq_scan`, `assembled_isSome`): the
forgery's landed digest is a pending element whose shield is absent, unless the forgery reuses a signed message
with its selected randomizer. -/
theorem case_digest (ω : Sample) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F)) :
    SufCase s F ∨ ∃ e ∈ s.ghost.pending, e.view = (instOf (vIndex ω F) hl, digestLeaves (vDigest ω F)) ∧
      s.ghost.viewsFor e = s.ghost.views :=
  digest_pending ω hω s F log W hg hl

/-! ## The SUF case (P1A Theorem 5.1, step 6) -/

theorem treeOpening_eq_mk {o : TreeOpening} {sec : Digest} {path : Fin forsHeight → Digest} (h1 : o.secret = sec)
    (h2 : o.path = path) : o = ⟨sec, path⟩ := by
  subst h1 h2
  rfl

theorem layerSignature_eq_mk {lay : Layer} {o : LayerSignature lay} {c : Counter} {vals : ChainIndex → Digest}
    {path : Fin (layerHeight lay) → Digest} (h1 : o.counter = c) (h2 : o.chainValues = vals) (h3 : o.path = path) :
    o = ⟨c, vals, path⟩ := by
  subst h1 h2 h3
  rfl

theorem signature_eq_mk {σ : Signature} {fo : FTree → TreeOpening} {la : (lay : Layer) → LayerSignature lay}
    (h1 : σ.fors = fo) (h2 : σ.layers = la) : σ = ⟨σ.randomness, fo, la⟩ := by
  subst h1 h2
  rfl

/-- **The folds reach the canonical roots** (P1A Theorem 5.1, step 4; `keyMessages_succ`, `treeRoot_top`): when
every layer signs its key's honest message, the fold of every layer is its tree's canonical root. -/
theorem fold_root (ω : Sample) (s : World) (F : SignedMessage) (log : QueryLog SigningSpec)
    (W : WinWitness ω s F log) (hmsg : ∀ k < numLayers, vMessage ω F k = keyMessages ω.data (vKey ω F k)) (k : ℕ)
    (hk : k < numLayers) :
    vFold ω F k = ω.data.treeRoot (layerUp k) (treeIndexAt (vIndex ω F) (layerUp k)) := by
  have hv := verified_layers (impl ω) ω.virt.pk F.message F.signature W.verified
  by_cases htop : k = numLayers - 1
  · subst htop
    rw [layerUp_top, treeRoot_top]
    exact hv.1
  · have h1 := hmsg (k + 1) (by omega)
    have h2 : vMessage ω F (k + 1) = rootPayload (vFold ω F k) := rfl
    rw [h2, vKey, keyMessages_succ ω (vIndex ω F) k (by omega)] at h1
    exact bytesLE_injective h1

/-- **The path of a layer** (§1.1; as `case_tree`): a fold of layer `k` reaching the canonical root of its tree
reads the canonical path. -/
theorem tree_path (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F)) (k : ℕ)
    (hk : k < numLayers)
    (hroot : vFold ω F k = ω.data.treeRoot (layerUp k) (treeIndexAt (vIndex ω F) (layerUp k))) :
    ∀ level < layerHeight (layerUp k), signaturePath F.signature (layerUp k) level =
      canonPath ω (layerUp k) (treeIndexAt (vIndex ω F) (layerUp k)) (leafIndexAt (vIndex ω F) (layerUp k)) level := by
  obtain ⟨-, hlayers⟩ := verified_layers (impl ω) ω.virt.pk F.message F.signature W.verified
  obtain ⟨⟨value, hvalue⟩, -, hrunFold⟩ := hlayers k hk
  have hvl : vLeaf ω F k = some value := hvalue
  set lay := layerUp k
  set tree := treeIndexAt (vIndex ω F) lay
  set L := leafIndexAt (vIndex ω F) lay
  have hka : PrunedGraph.KeyActive lay tree L := ⟨vIndex ω F, hl, rfl, rfl⟩
  have hfold : vFold ω F k = merkleValue (impl ω) ω.parameter (nodeDom lay tree) L.val
      (signaturePath F.signature lay) value (layerHeight lay) := by
    change layerFold (impl ω) ω.virt.parameter (vIndex ω F) F.signature lay ((vLeaf ω F k).getD 0) = _
    rw [hvl, Option.getD_some, layerFold, merkleValue, merkleFold_treeFold]
    rfl
  rcases merkleFold_same_index (impl ω) ω.parameter (nodeDom lay tree) L.val (signaturePath F.signature lay)
      (canonPath ω lay tree L) value (truncateHash (labels ω (.leaf lay tree L))) (layerHeight lay)
      (hfold.symm.trans (hroot.trans (canonFold_root ω ht hka).symm)) with ⟨-, hpath⟩ | ⟨level, hlt, hm⟩
  · exact hpath
  refine (merkleMatch_false ht hω W hg hka _ _ _ level hlt ?_ hm).elim
  refine hrunFold _ ?_
  change _ ∈ queriedInputs (impl ω) (treeFold ω.virt.parameter lay tree L (signaturePath F.signature lay)
    (layerHeight lay) ((vLeaf ω F k).getD 0))
  rw [hvl, Option.getD_some, ← merkleFold_treeFold]
  exact merkleInput_queried _ _ _ _ _ _ _ _ hlt

/-- **An honest layer** (§1.1–§1.3; `case_tree`, `case_wotsLeaf`, `case_chains`, `case_encoding`): a layer whose
fold reaches the canonical root is the honest layer signature: the prepared counter, the chain values at the
codeword, and the canonical path. -/
theorem layer_honest (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F))
    (k : ℕ) (hk : k < numLayers)
    (hroot : vFold ω F k = ω.data.treeRoot (layerUp k) (treeIndexAt (vIndex ω F) (layerUp k)))
    {found : Layer → Counter × Encoding}
    (hfound : GraphView.assembledEncodings (impl ω) ω.parameter ω.data (vIndex ω F) = some found) :
    vPart F k = GraphView.layerSignatures ω.data (vIndex ω F) found
      (GraphView.assembledValues ω.table (vIndex ω F) found) (layerUp k) := by
  have hleaf := case_tree ω ht hω s F log W hg hl k hk hroot
  obtain ⟨w, hw, hend⟩ := case_wotsLeaf ω ht hω s F log W hg hl k hk hleaf
  obtain ⟨x, hx⟩ : ∃ x, ω.virt.word (vKey ω F k) = some x := by
    cases hp : ω.virt.prepared (vKey ω F k) with
    | none => exact absurd ⟨vIndex ω F, layerUp k, hp⟩ hω
    | some r => exact ⟨r.2, by simp [Virt.word, hp]⟩
  have hc := case_chains ω hω s F log W hg hl k hk w hw hend x hx
  obtain ⟨hwx, -, hprep⟩ := case_encoding ω hω s F log W hg k hk w hw x hx fun i => (hc i).1
  subst hwx
  have hf := allSome_some hfound (layerUp k)
  have hf' : ω.prepared (vKey ω F k) = some (found (layerUp k)) := by
    have h := firstEncoding_eq ω (vKey ω F k) encodingAttemptLimit 0
    exact h.symm.trans hf
  have hfk : found (layerUp k) = ((vPart F k).counter, w) := by
    have h : ω.prepared (vKey ω F k) = some ((vPart F k).counter, w) := hprep
    rw [hf'] at h
    exact Option.some.inj h
  have hpath := tree_path ω ht hω s F log W hg hl k hk hroot
  refine layerSignature_eq_mk ?_ ?_ ?_
  · simp only [hfk]
  · funext i
    simp only [GraphView.assembledValues, hfk]
    exact (hc i).2 le_rfl
  · funext level
    show _ = ω.data.treePath (layerUp k) (treeIndexAt (vIndex ω F) (layerUp k))
      (leafIndexAt (vIndex ω F) (layerUp k)) level
    have h := hpath level.val level.isLt
    simp only [signaturePath, level.isLt, ↓reduceDIte, canonPath] at h
    exact h

/-- **§1.5, SUF** (P1A Theorem 5.1, step 6; `signAt_eq_scan`): a forgery on a signed message with its selected
randomizer, all of whose verifier inputs are canonical on a good path, is the logged signature. -/
theorem case_suf (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F))
    (hmsg : ∀ k < numLayers, vMessage ω F k = keyMessages ω.data (vKey ω F k))
    {R0 : Randomness} {σl : Signature} (hmem : (⟨.sign F.message, (R0, some σl)⟩ : Entry) ∈ s.hist)
    (hR : σl.randomness = F.signature.randomness) : F.signature = σl := by
  have hIs : DigestInv ω s := by
    have := digestInv_replay ω s.hist W.lik
    rwa [W.replay] at this
  have hSs : SignInv ω s := by
    have := signInv_replay ω hω s.hist W.lik
    rwa [W.replay] at this
  have hsig := hIs.1 _ R0 _ hmem
  unfold scanSig at hsig
  cases hsc : scanFirst (fun R => LandsOut (digestOut ω F.message R)) digestAttemptLimit R0 with
  | none =>
      rw [hsc] at hsig
      cases hsig
  | some R =>
  rw [hsc, Option.bind_some] at hsig
  have hRR : R = F.signature.randomness := by
    rw [← hR]
    exact (assembled_randomness hsig.symm).symm
  subst hRR
  obtain ⟨d, hd, hdv⟩ := hSs.2.2.2.2 _ R0 _ _ _ hmem hsc (viewOf_digest ω F hl)
  obtain ⟨found, hfound, hσ⟩ := Option.map_eq_some_iff.1 hsig.symm
  have hfound' : GraphView.assembledEncodings (impl ω) ω.parameter ω.data (vIndex ω F) = some found := hfound
  subst hσ
  refine signature_eq_mk ?_ ?_
  · funext κ
    have hfo := fors_opening hω W hg (vIndex ω F) hl (digestLeaves (vDigest ω F)) F.signature.fors ?_ ?_ κ
    · refine treeOpening_eq_mk ?_ ?_
      · rcases hfo.2 with h | h
        · exact h
        · refine absurd (Or.inr (Or.inr (Or.inl ⟨_, h, d, hd, ?_, ?_⟩))) hg.2
          · rw [hdv]
          · rw [hdv]
      · funext ℓ
        exact hfo.1 ℓ.val ℓ.isLt
    · intro y hy
      refine W.trace y ?_
      rw [verifyRun, verify_eq_layers]
      apply queriedInputs_mono_bind_right
      apply queriedInputs_mono_bind_left
      exact hy
    · have h := hmsg 0 Params.numLayers_pos
      rw [vKey, keyMessages_zero] at h
      have h' : rootPayload (vFors ω F) = rootPayload (ω.data.forsKey (vIndex ω F)) := h
      have hk : vFors ω F = ω.data.forsKey (vIndex ω F) := bytesLE_injective h'
      rw [data_eq_publicData] at hk
      exact hk
  · funext lay
    obtain ⟨k, hk, rfl⟩ : ∃ k, k < numLayers ∧ layerUp k = lay := by
      refine ⟨numLayers - 1 - lay.val, by have := lay.isLt; omega, Fin.ext ?_⟩
      simp only [layerUp]
      have := lay.isLt
      omega
    exact layer_honest ω ht hω s F log W hg hl k hk (fold_root ω s F log W hmsg k hk) hfound'

/-! ## Down the layers (P1A Theorem 5.1, step 4) -/

/-- **One layer** (§1.1–§1.3): a fold of layer `k` reaching the canonical root of its tree signs the key's
honest message. -/
theorem layer_down (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F))
    (k : ℕ) (hk : k < numLayers)
    (hroot : vFold ω F k = ω.data.treeRoot (layerUp k) (treeIndexAt (vIndex ω F) (layerUp k))) :
    vMessage ω F k = keyMessages ω.data (vKey ω F k) := by
  have hleaf := case_tree ω ht hω s F log W hg hl k hk hroot
  obtain ⟨w, hw, hend⟩ := case_wotsLeaf ω ht hω s F log W hg hl k hk hleaf
  obtain ⟨x, hx⟩ : ∃ x, ω.virt.word (vKey ω F k) = some x := by
    cases hp : ω.virt.prepared (vKey ω F k) with
    | none => exact absurd ⟨vIndex ω F, layerUp k, hp⟩ hω
    | some r => exact ⟨r.2, by simp [Virt.word, hp]⟩
  have hc := case_chains ω hω s F log W hg hl k hk w hw hend x hx
  exact (case_encoding ω hω s F log W hg k hk w hw x hx fun i => (hc i).1).2.1

/-- **Down the layers** (P1A Theorem 5.1, step 4; `verified_layers`, `keyMessages_succ`, `treeRoot_top`): every
layer of the forgery signs its key's honest message. -/
theorem layers_canonical (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F)) :
    ∀ k < numLayers, vMessage ω F k = keyMessages ω.data (vKey ω F k) := by
  have hv := verified_layers (impl ω) ω.virt.pk F.message F.signature W.verified
  have hpos := Params.numLayers_pos
  suffices h : ∀ j k, k + j = numLayers - 1 → vMessage ω F k = keyMessages ω.data (vKey ω F k) by
    intro k hk
    exact h (numLayers - 1 - k) k (by omega)
  intro j
  induction j with
  | zero =>
      intro k hk
      refine layer_down ω ht hω s F log W hg hl k (by omega) ?_
      have hk' : k = numLayers - 1 := by omega
      subst hk'
      rw [layerUp_top, treeRoot_top]
      exact hv.1
  | succ j ih =>
      intro k hk
      refine layer_down ω ht hω s F log W hg hl k (by omega) ?_
      have h1 := ih (k + 1) (by omega)
      have h2 : vMessage ω F (k + 1) = rootPayload (vFold ω F k) := rfl
      rw [h2, vKey, keyMessages_succ ω (vIndex ω F) k (by omega)] at h1
      exact bytesLE_injective h1

end H5

end leanSphincs.V2
