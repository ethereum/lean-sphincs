module

public import Proof.V2.Front.H5.Witness

@[expose] public section

/-!
# H5, the facts imported from V1 (REVIEW-H5 §4; P1A Theorem 5.1)

The ghost analysis of a won run (`Cases.lean`) reads the sample through V1's definitions. These are the facts it
needs about them, one lemma each (REVIEW-H5 §4, items 1–5), and a fact about ticket values (REVIEW-H5 §1.2 (b)).

- **Signer = scan** (item 1, the load-bearing one; P1A Theorem 5.1, step 6): the signer's answer from a start
  `R0` is the honest signature (`GraphView.assembled`) at the scan's first landing, and `none` only when the scan
  finds no landing (`signAt_eq_scan`); at a sample without counter failure the honest signature always exists
  (`assembled_isSome`).
- **The logged signature is the honest one** (item 2): `signAt_eq_scan` again: the answer is
  `assembled … m R_sel`.
- **Structural targets are the canonical labels** (item 3; P1A Theorem 5.1, step 1): on a sample of `prior`
  (`Sample.table_eq_of_mem_support`, `TableOk`) the canonical labels `labels` of the sample are the oracle's
  (`answer_canonical`); the public data is read from them (`data_eq_publicData`), and a non-canonical input at an
  active position has the position's label among its targets (`target_of_noncanonical`). Off the support the
  oracle's chain tops (the coordinate table) and the labels' (the fixed table) can differ.
- **Boundary existence** (item 4; P1A Theorem 5.1, step 1, unlanded index): the top leaf of an unlanded index
  crosses the kept subtree's boundary at some level from `keptHeight topLayer` up (`exists_boundary_level`), where
  every input at the boundary node has the surrogate among its targets (`target_boundary`).
- **Key messages** (item 5; P1A Theorem 5.1, step 4): the message a key signs is the root payload of the tree
  below it, or of the FORS key at the bottom (`keyMessages_succ`, `keyMessages_zero`).
- **Tickets** (REVIEW-H5 §1.2 (b); P1A L3.4): every ticket value is the answer of a short, hence classified,
  query (`parse_isShort`); the invariant itself is `Tickets.lean`'s `ticket_available`.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge Concrete

attribute [local instance] Classical.propDecidable

/-! ## Samples of the prior -/

/-- A sample of `prior` has its coordinate table extending the known coordinates of its fixed table
(`HiddenGraph.knownOf`): the chain tops and the pruned-away keys' cells are the fixed table's (P1A §1.1). Off the
support this fails, and with it the agreement of the oracle's chain tops with the canonical labels. -/
theorem Sample.table_eq_of_mem_support {ω : Sample} (h : ω ∈ prior.support) :
    tableExtending (knownOf ω.fixed) ω.table = ω.table := by
  simp only [prior, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
  obtain ⟨_, -, fixed, -, _, -, _, -, _, -, fresh, -, rfl⟩ := h
  funext c
  cases hk : (knownOf fixed).toFn c <;> simp [tableExtending, hk]

namespace H5

/-! ## The sample's canonical labels -/

/-- The canonical labels of the sample's graph (V1's `labelsOf` on the sample's material, its coordinate table
mixed into the fixed one). -/
noncomputable def labels (ω : Sample) : Graph.CanonicalGraphLabels :=
  Assembly.labelsOf (materialT ω.keyOutput ω.fixed ω.highs ω.remaining ω.table)
    (answersT ω.fixed ω.highs ω.remaining ω.table)

/-- The canonical input at a position of the sample's graph. -/
noncomputable def canonInput (ω : Sample) (p : Position) : HashInput :=
  Graph.canonicalGraphInput ω.parameter
    (GraphCorrectness.materialOts (materialT ω.keyOutput ω.fixed ω.highs ω.remaining ω.table))
    (GraphCorrectness.materialFts (materialT ω.keyOutput ω.fixed ω.highs ω.remaining ω.table)) p (labels ω)

/-- The structural targets of an input at the sample (the targets of `ghostHash`'s structural branch). -/
noncomputable def targetsAt (ω : Sample) (y : HashInput) : Finset Digest :=
  TargetAssignment.targets ω.virt.parameter
    (compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared) y

/-! ## Item 3: canonical labels -/

/-- The public data is the one read from the canonical labels (`HiddenBridge.publicData_T`). -/
theorem data_eq_publicData (ω : Sample) : ω.data = GraphView.publicData (labels ω) :=
  (publicData_T ω.keyOutput ω.fixed ω.highs ω.remaining ω.table).symm

/-- The coordinate table of the sample extends the fixed table's known coordinates, as on the support of `prior`
(`Sample.table_eq_of_mem_support`). -/
def TableOk (ω : Sample) : Prop := tableExtending (knownOf ω.fixed) ω.table = ω.table

/-- On a table extending the known coordinates, the sample's oracle is V1's prepared-sample oracle on the mixed
material (`HiddenBridge.sampleFn_answer`). -/
theorem answerFn_eq_sampleFn (ω : Sample) (ht : TableOk ω) (y : HashInput) :
    ω.answerFn y = Assembly.sampleFn (materialT ω.keyOutput ω.fixed ω.highs ω.remaining ω.table)
      (answersT ω.fixed ω.highs ω.remaining ω.table) ω.outside y :=
  (sampleFn_answer ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ht ω.outside y).symm

/-- The oracle answers a canonical input of an active position with the position's label (V1
`HiddenBridge.sampleFn_answer`, `Assembly.preparedCache_label`; REVIEW-H5 §4 item 3). -/
theorem answer_canonical (ω : Sample) (ht : TableOk ω) (p : Position) (hp : PrunedGraph.active p) :
    truncateHash (ω.answerFn (canonInput ω p)) = truncateHash (labels ω p) := by
  rw [answerFn_eq_sampleFn ω ht]
  exact congrArg truncateHash (Assembly.extend_cached (Assembly.preparedCache_label _ _ p hp))

/-- The structural table's entry at an active position: the canonical input and the position's label. -/
theorem compTable_active (ω : Sample) (p : Position) (hp : PrunedGraph.active p) :
    compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared (hashDomainFields p.domain) =
      some ⟨some (canonInput ω p), truncateHash (labels ω p)⟩ := by
  simp only [compTable, (Graph.positionAt_some_iff _ p).2 rfl]
  exact Graph.referenceTable_active _ _ _ _ _ _ p hp

/-- A non-canonical input at an active position has the position's label among its targets
(`TargetAssignment.targets`, `referenceTable`; REVIEW-H5 §1.1 and §4 item 3). -/
theorem target_of_noncanonical (ω : Sample) (p : Position) (hp : PrunedGraph.active p)
    (payload : HashInput) (hlen : payload.length ≠ 2 * hashBytes + 56)
    (hne : tweakableHashInput ω.parameter p.domain payload ≠ canonInput ω p) :
    truncateHash (labels ω p) ∈ targetsAt ω (tweakableHashInput ω.parameter p.domain payload) := by
  change _ ∈ TargetAssignment.targets ω.parameter _ _
  rw [TargetAssignment.targets_at_entry _ _ _ _ hlen _ (compTable_active ω p hp)]
  simp only [Option.some.injEq, Ne.symm hne, ↓reduceIte]
  exact Finset.mem_singleton_self _

/-! ## Item 4: the boundary -/

/-- The top leaf of an unlanded index meets the boundary of the kept subtree at some level `h` from the kept
height up (`PrunedGraph.boundary`; REVIEW-H5 §1.1, §4 item 4). -/
theorem exists_boundary_level (I : Index) (hI : ¬ Landed I) :
    ∃ h, keptHeight topLayer ≤ h ∧ h < layerHeight topLayer ∧
      (leafIndexAt I topLayer).val / 2 ^ h = boundaryIndex h := by
  set L := (leafIndexAt I topLayer).val with hL
  have hb := Params.below_le
  have hkept : keptHeight topLayer = subtreeHeight - heightBelow topLayer := by
    simp [keptHeight, topLayer]
  have hLeq : L = I.val / 2 ^ heightBelow topLayer := by
    simp only [hL, leafIndexAt, Completeness.layerHeight_top]
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm, Completeness.maxLayerHeight_add]
    exact I.isLt
  have hI' : 2 ^ subtreeHeight ≤ I.val := by
    by_contra h; exact hI (Nat.div_eq_of_lt (by omega))
  have hLge : 2 ^ keptHeight topLayer ≤ L := by
    rw [hLeq, Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← pow_add, hkept, Completeness.heightBelow_top]
    rw [Completeness.heightBelow_top] at *
    rwa [Nat.sub_add_cancel hb]
  have hLlt : L < 2 ^ layerHeight topLayer := by
    rw [Completeness.layerHeight_top]; exact (leafIndexAt I topLayer).isLt
  have hL0 : L ≠ 0 := by have := Nat.two_pow_pos (keptHeight topLayer); omega
  refine ⟨Nat.log 2 L, Nat.le_log_of_pow_le (by norm_num) hLge, Nat.log_lt_of_lt_pow hL0 hLlt, ?_⟩
  have h1 : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 hL0
  have h2 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
  have : L / 2 ^ Nat.log 2 L = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using h1
    · rw [pow_succ] at h2; linarith
  rw [this]
  simp [boundaryIndex, spineIndex]

/-- Every input at a boundary node of the top tree has the node's surrogate label among its targets: the
boundary has no canonical input (`PrunedGraph.boundary`, `TargetAssignment.targets`; REVIEW-H5 §1.1). -/
theorem target_boundary (ω : Sample) (h : ℕ) (hh : keptHeight topLayer ≤ h) (hlt : h < layerHeight topLayer)
    (hb : boundaryIndex h < 2 ^ maxLayerHeight) (p : Position)
    (hp : p = GraphCorrectness.treePosition topLayer rootTree h (hlt.le.trans (layerHeight_le topLayer))
      ⟨boundaryIndex h, hb⟩)
    (payload : HashInput) (hlen : payload.length ≠ 2 * hashBytes + 56) :
    truncateHash (labels ω p) ∈ targetsAt ω (tweakableHashInput ω.parameter p.domain payload) := by
  set surr := GraphCorrectness.materialSurrogates (materialT ω.keyOutput ω.fixed ω.highs ω.remaining ω.table)
  have hmax : h < maxLayerHeight := hlt.trans_le (layerHeight_le topLayer)
  have hv : PrunedGraph.boundary surr p = some (surr ⟨h, hmax⟩) := by
    subst hp
    cases h with
    | zero =>
        have h0 : keptHeight topLayer = 0 := by omega
        simp [GraphCorrectness.treePosition, PrunedGraph.boundary, h0]
    | succ h =>
        simp [GraphCorrectness.treePosition, PrunedGraph.boundary, hmax, hh]
  have hinact := PrunedGraph.boundary_inactive _ p _ hv
  have hentry : compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared
      (hashDomainFields p.domain) = some ⟨none, surr ⟨h, hmax⟩⟩ := by
    simp only [compTable, (Graph.positionAt_some_iff _ p).2 rfl]
    exact Graph.referenceTable_boundary _ _ _ _ _ _ p hinact _ hv
  have hlab : truncateHash (labels ω p) = surr ⟨h, hmax⟩ := by
    have hnot : p ∉ Graph.graphOrder PrunedGraph.active := fun hm => hinact ((Graph.mem_graphOrder _ _).1 hm)
    simp only [labels, Assembly.labelsOf, Graph.completedLabels, hnot, ↓reduceIte]
    exact PrunedGraph.initialLabels_boundary _ p _ hv
  change _ ∈ TargetAssignment.targets ω.parameter _ _
  rw [TargetAssignment.targets_at_entry _ _ _ _ hlen _ hentry, hlab]
  simp

/-! ## Item 5: key messages -/

/-- The message of the key `k + 1` layers above the bottom on the path of `I` is the root payload of the tree
below it (`GraphView.PublicData.keyMessage`; REVIEW-H5 §4 item 5). -/
theorem keyMessages_succ (ω : Sample) (I : Index) (k : ℕ) (hk : k + 1 < numLayers) :
    keyMessages ω.data (Concrete.keyAt I (layerUp (k + 1))) =
      rootPayload (ω.data.treeRoot (layerUp k) (treeIndexAt I (layerUp k))) := by
  have hb : (layerUp (k + 1)).val + 1 < numLayers := by simp only [layerUp]; omega
  have hl : (⟨(layerUp (k + 1)).val + 1, hb⟩ : Layer) = layerUp k := by
    apply Fin.ext; simp only [layerUp]; omega
  simp only [keyMessages, keyAt, GraphView.PublicData.keyMessage]
  simp only [hb, ↓reduceDIte]
  rw [Completeness.childTree_path_above I _ hb, hl]

/-- The message of the bottom key on the path of `I` is the root payload of the FORS key of `I`. -/
theorem keyMessages_zero (ω : Sample) (I : Index) :
    keyMessages ω.data (Concrete.keyAt I (layerUp 0)) = rootPayload (ω.data.forsKey I) := by
  have hb : ¬ (layerUp 0).val + 1 < numLayers := by simp only [layerUp]; omega
  have hl : layerUp 0 = bottomLayer := Fin.ext (by simp [layerUp, bottomLayer])
  simp only [keyMessages, keyAt, GraphView.PublicData.keyMessage]
  simp only [hb, ↓reduceDIte]
  rw [hl, Completeness.childTree_path_bottom]

/-- The top layer has one tree. -/
theorem treeIndexAt_top (I : Index) : treeIndexAt I topLayer = rootTree := by
  apply Fin.ext
  simp only [treeIndexAt, Completeness.layerHeight_top, Completeness.maxLayerHeight_add, rootTree]
  exact Nat.div_eq_of_lt I.isLt

/-- The top tree's root is the public root. -/
theorem treeRoot_top (ω : Sample) (I : Index) :
    ω.data.treeRoot topLayer (treeIndexAt I topLayer) = ω.data.root := by
  rw [treeIndexAt_top, data_eq_publicData]
  rfl

/-! ## Items 1–2: the signer is the scan -/

/-- The digest output of `(m, R)` at the sample under the key's parameter and root. -/
noncomputable def digestOut (ω : Sample) (m : Message) (R : Randomness) : HashOutput :=
  ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)

/-- The signer's scan loop on the sample's oracle and table, its cost forgotten: the honest signature at the
first landing (`GraphView.fixed_finishCostSource`). -/
theorem signLoop_eq (ω : Sample) (m : Message) : ∀ (A : ℕ) (R0 : Randomness),
    Prod.fst <$> (simulateQ (GraphView.fixedCostSource (impl ω) ω.table)
      (GraphView.signCostSourceLoop ω.parameter ω.data m A R0)).run =
    PMF.pure ((scanFirst (fun R => LandsOut (digestOut ω m R)) A R0).bind
      fun R => GraphView.assembled (impl ω) ω.parameter ω.data ω.table m R)
  | 0, R0 => by
      simp only [GraphView.signCostSourceLoop, simulateQ_pure, scanFirst, Option.bind_none]
      rw [WriterT.run_pure, ← PMF.monad_pure_eq_pure, map_pure]
  | A + 1, R0 => by
      rw [GraphView.signCostSourceLoop, simulateQ_bind, GraphView.fixedCostSource_lift_hash,
        GraphView.fixedWorldCost_lift_hash, WriterT.run_bind, WriterT.run_mk]
      have hev : evalWithAnswerFn (impl ω) (messageDigestCall ω.parameter ω.data.root m R0 :
          OracleComp HashSpec HashOutput) = digestOut ω m R0 := rfl
      simp only [← PMF.monad_pure_eq_pure, pure_bind, hev]
      rw [scanFirst]
      by_cases hl : LandsOut (digestOut ω m R0)
      · have hl' : Landed (blockIndex (digestOut ω m R0)) := hl
        simp only [hl', hl, ↓reduceIte]
        rw [GraphView.fixed_finishCostSource, WriterT.run_mk]
        simp only [← PMF.monad_pure_eq_pure, map_pure, Option.bind_some]
      · have hl' : ¬ Landed (blockIndex (digestOut ω m R0)) := hl
        simp only [hl', hl, ↓reduceIte]
        have ih := signLoop_eq ω m A (R0 + 1)
        have hs : succRand R0 = R0 + 1 := rfl
        rw [hs, Functor.map_map, PMF.monad_pure_eq_pure]
        exact ih

/-- **The signer is the scan** (REVIEW-H5 §4 items 1 and 2; `GraphView.fixed_finishCostSource`,
`GraphView.signCostSourceLoop`): the signer's answer from `R0` is the honest signature at the scan's first
landing, and `none` if the scan finds none. -/
theorem signAt_eq_scan (ω : Sample) (m : Message) (R0 : Randomness) :
    ω.signAt m R0 = PMF.pure ((scanFirst (fun R => LandsOut (digestOut ω m R)) digestAttemptLimit R0).bind
      fun R => GraphView.assembled (impl ω) ω.parameter ω.data ω.table m R) := by
  rw [← signLoop_eq, Sample.signAt]
  exact (QueryImpl.fst_map_run_simulateQ_withAddCost _ _ _).symm

/-- The honest counter search on the sample's oracle is the prepared one (`Sample.prepared`). -/
theorem firstEncoding_eq (ω : Sample) (key : Key) : ∀ (n c : ℕ),
    Prefix.firstEncoding (impl ω) ω.parameter key.1 key.2.1 key.2.2 (keyMessages ω.data key) n c =
      (firstSome (fun c => TargetSum.decodeOutput (ω.answerFn (Completeness.encodeInput ω.parameter key.1
        key.2.1 key.2.2 (keyMessages ω.data key) c))) n c).map fun r => (BitVec.ofNat counterBits r.1, r.2)
  | 0, c => rfl
  | n + 1, c => by
      rw [Prefix.firstEncoding, firstSome]
      have he : evalWithAnswerFn (impl ω) (encode ω.parameter key.1 key.2.1 key.2.2 (keyMessages ω.data key)
          (BitVec.ofNat counterBits c) : OracleComp HashSpec (Option Encoding)) =
          TargetSum.decodeOutput (ω.answerFn (Completeness.encodeInput ω.parameter key.1
            key.2.1 key.2.2 (keyMessages ω.data key) c)) := rfl
      rw [he]
      cases TargetSum.decodeOutput (ω.answerFn (Completeness.encodeInput ω.parameter key.1
            key.2.1 key.2.2 (keyMessages ω.data key) c)) with
      | none => exact firstEncoding_eq ω key n (c + 1)
      | some w => rfl

/-- **No counter failure, no signing failure** (REVIEW-H5 §4 item 1; PHASE1A-errata Erratum 2): at a sample
without `Bad₀`, every key's counter search succeeds, so the honest signature exists. -/
theorem assembled_isSome (ω : Sample) (hω : ¬ ω.virt.Bad₀) (m : Message) (R : Randomness) :
    (GraphView.assembled (impl ω) ω.parameter ω.data ω.table m R).isSome := by
  simp only [GraphView.assembled, GraphView.assembledEncodings, Option.isSome_map]
  unfold Completeness.allSome
  split
  · rfl
  rename_i hne
  refine absurd (fun lay => ?_) hne
  set I := digestIndex (evalWithAnswerFn (impl ω) (messageDigest ω.parameter ω.data.root m R :
    OracleComp HashSpec MessageDigest))
  have h := firstEncoding_eq ω (keyAt I lay) encodingAttemptLimit 0
  have hp : ω.prepared (keyAt I lay) ≠ none := fun hp => hω ⟨I, lay, hp⟩
  simp only [Sample.prepared] at hp
  change (Prefix.firstEncoding (impl ω) ω.parameter (keyAt I lay).1 (keyAt I lay).2.1 (keyAt I lay).2.2
    (keyMessages ω.data (keyAt I lay)) encodingAttemptLimit 0).isSome
  rw [h]
  cases hf : firstSome _ encodingAttemptLimit 0 with
  | none => rw [hf] at hp; exact absurd rfl hp
  | some r => rfl

/-! ## Ticket values -/

/-- An input that parses as a hidden row is short: a ticket value is always the answer of a classified query
(`World.IsTicket` reads `parse`, `hashCase` also asks `Short.IsShort`). -/
theorem parse_isShort {P : PublicParameter} {a : Address → Prop} {y : HashInput} {q : Address × Digest}
    (h : HiddenGraph.parse P a y = some q) : Short.IsShort y := by
  obtain ⟨rfl, -⟩ := (parse_some_iff P a y q).1 h
  obtain ⟨-, -, hc, -⟩ := Params.code
  have hl : (bytesLE hashBytes q.2).length = hashBytes := bytesLE_length hashBytes q.2
  simp only [Short.IsShort, Short.bound, HiddenGraph.input, tweakableHashInput_length', hl, hc]
  omega

end H5

end leanSphincs.V2
