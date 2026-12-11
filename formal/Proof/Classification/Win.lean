module

public import Proof.Classification.Accepted
public import Proof.LazyRun.PreparedEncodings

@[expose] public section

/-! One sample of the comparison world with a fixed hidden table: its material and answers for a table of
the hidden coordinates (`materialT`, `answersT`), its fixed targets (`encTable`, `compTable`), and facts
on such a sample. The canonical input of an active position has no target (`targets_canonical`), and a
tweakable input whose domain is the domain of no address does not parse (`parse_tweakable_none`). -/

open OracleComp OracleSpec

namespace leanSphincs.Security.HiddenBridge

variable [Params] [ShakeTable]

open Concrete Completeness _root_.leanSphincs.Security.Graph GraphCorrectness TargetAssignment HiddenGraph Assembly SeedModel Reduce Eager

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

/-! ### The sample and its targets -/

section Events

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs)

/-- Material of the sample whose hidden coordinates are the table's. -/
noncomputable def materialT (table : HiddenGraph.Table) : SeedModel.Material :=
  splitMaterial keyOutput highs remaining (mix fixed table)

noncomputable def answersT (table : HiddenGraph.Table) : CanonicalGraphLabels :=
  splitAnswers highs remaining (mix fixed table)

/-- Encoding targets fixed by the preparation's search results. -/
noncomputable def encTable (parameter : PublicParameter) (message : OtsKey → HashInput)
    (results : OtsKey → Option (Counter × Encoding)) : TargetAssignment.Table := fun fields =>
  (encodingAt fields).map fun key =>
    ⟨(results key).map (fun pair => Wots.encodingInput parameter key.1 key.2.1 key.2.2 (message key) pair.1),
      Completeness.pack (((results key).map Prod.snd).getD ReferenceChoice.dummyWord)⟩

/-- All fixed targets of one sample, hidden table and preparation. -/
noncomputable def compTable (table : HiddenGraph.Table) (results : OtsKey → Option (Counter × Encoding)) :
    TargetAssignment.Table := fun fields =>
  match positionAt fields with
  | some _ => referenceTable (truncateHash keyOutput)
      (materialOts (materialT keyOutput fixed highs remaining table))
      (materialFts (materialT keyOutput fixed highs remaining table))
      (PrunedGraph.active)
      (PrunedGraph.boundary
        (materialSurrogates (materialT keyOutput fixed highs remaining table)))
      (labelsOf (materialT keyOutput fixed highs remaining table)
        (answersT fixed highs remaining table)) fields
  | none => encTable (truncateHash keyOutput)
      (keyMessages (sampleData keyOutput fixed highs remaining)) results fields

end Events

/-! ### Auxiliary facts for one sample -/

section Aux

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs)

omit [ShakeTable] in
theorem mix_agree_fixed (table : HiddenGraph.Table) :
    ∀ coordinate, KnownCoordinate coordinate →
      mix fixed table coordinate = fixed coordinate :=
  fun coordinate h => mix_known fixed table coordinate h

omit [ShakeTable] in
theorem graphCoordinates_T (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf fixed) table = table) :
    graphCoordinates (materialT keyOutput fixed highs remaining table)
      (answersT fixed highs remaining table) = table := by
  unfold materialT answersT
  rw [graphCoordinates_split, masked_mix, htable]

omit [ShakeTable] in
theorem publicData_T (table : HiddenGraph.Table) :
    GraphView.publicData (labelsOf (materialT keyOutput fixed highs remaining table)
      (answersT fixed highs remaining table)) =
      sampleData keyOutput fixed highs remaining :=
  publicData_agree keyOutput highs remaining _ fixed (mix_agree_fixed fixed table)

omit [ShakeTable] in
theorem sampleFn_answer (table : HiddenGraph.Table)
    (htable : tableExtending (knownOf fixed) table = table)
    (outside : Eager.Table) (input : HashInput) :
    sampleFn (materialT keyOutput fixed highs remaining table)
        (answersT fixed highs remaining table) outside input =
      HiddenRows.answer (sampleModel keyOutput highs remaining) table
        (outsideFn (splitMaterial keyOutput highs remaining fixed)
          (splitAnswers highs remaining fixed) outside) input := by
  rw [Reduce.sampleFn_agree, graphFn_eq_answer,
    graphCoordinates_T keyOutput fixed highs remaining table htable]
  unfold sampleModel
  rw [rowModel_answer]
  have hparameter : parameter (materialT keyOutput fixed highs remaining table) =
      truncateHash keyOutput := rfl
  rw [hparameter]
  unfold materialT answersT
  rw [answer_congr_high _ _ _ _ (fun address => highs address.outputCoordinate) _ _
    (fun address hactive => highHalves_split keyOutput highs remaining _ address hactive)]
  simp only [labelsOf_pair]
  unfold outsideFn
  rw [structCache_agree keyOutput highs remaining _ fixed (mix_agree_fixed fixed table)]

end Aux

/-! ### The cost of a run bounds its ordinary queries -/

omit [ShakeTable] in
theorem ordinary_length_le_cost (entries : List (HiddenCost.Entry HashInput)) :
    (entries.filterMap fun entry => match entry with
      | .inl input => some input
      | .inr _ => none).length ≤ HiddenCost.traceCost entries := by
  induction entries with
  | nil => simp
  | cons entry entries ih =>
      cases entry with
      | inl input =>
          simp only [List.filterMap_cons, List.length_cons, HiddenCost.traceCost, List.map_cons,
            List.sum_cons, HiddenCost.entryCost] at ih ⊢
          omega
      | inr amount =>
          simp only [List.filterMap_cons, HiddenCost.traceCost, List.map_cons, List.sum_cons] at ih ⊢
          omega

omit [ShakeTable] in
theorem digestInputs_mem (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (call : DigestCall) :
    messageDigestInput pk.parameter pk.root message signature.randomness ∈
      SignatureWitness.trace f pk message signature := by
  unfold SignatureWitness.trace
  rw [Concrete.verify]
  apply queriedInputs_mono_bind_left
  unfold messageDigest
  apply queriedInputs_mono_bind_left
  apply queriedInputs_sequenceFin_component f _ call
  unfold messageDigestCall
  simp only [oracleHash, HasQuery.query]
  rw [← bind_pure (liftM _), queriedInputs_query_bind]
  exact List.mem_cons_self

section Sample

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (table : HiddenGraph.Table)
  (htable : tableExtending (knownOf fixed) table = table)

omit [ShakeTable] in
/-- The canonical input of an active position has no target. -/
theorem targets_canonical (results : OtsKey → Option (Counter × Encoding)) (position : Position)
    (hactive : PrunedGraph.active position) :
    targets (truncateHash keyOutput) (compTable keyOutput fixed highs remaining table results)
      (canonicalGraphInput (truncateHash keyOutput)
        (materialOts (materialT keyOutput fixed highs remaining table))
        (materialFts (materialT keyOutput fixed highs remaining table)) position
        (labelsOf (materialT keyOutput fixed highs remaining table)
          (answersT fixed highs remaining table))) = ∅ := by
  refine canonical_input_excluded _ _ _ (hashDomainFields position.domain)
    ⟨some _, truncateHash (labelsOf (materialT keyOutput fixed highs remaining table)
      (answersT fixed highs remaining table) position)⟩
    ⟨_, Graph.canonicalPayload_ne _ _ _ _, rfl⟩ ?_ rfl
  simp only [compTable, (positionAt_some_iff _ position).2 rfl]
  exact referenceTable_active _ _ _ _ _ _ position hactive

end Sample

/-! ### Inputs off the graph do not parse -/

omit [ShakeTable] in
theorem parse_tweakable_none (parameter parameter' : PublicParameter) (active : Address → Prop) (domain : HashDomain)
    (payload : HashInput) (hdomain : ∀ address : Address, address.position.domain ≠ domain)
    (hrange : domain.InRange) :
    HiddenGraph.parse parameter active (tweakableHashInput parameter' domain payload) = none := by
  cases hparse : HiddenGraph.parse parameter active (tweakableHashInput parameter' domain payload) with
  | none => rfl
  | some query =>
      obtain ⟨heq, -⟩ := (parse_some_iff parameter active _ query).mp hparse
      have h := tweakableInput_injective heq
      exact (hdomain query.1 (hashFields_injective hrange (Position.domain_inRange _) h.1).symm).elim

omit [ShakeTable] in
theorem allSome_some {n : Nat} {α : Fin n → Type} {values : (i : Fin n) → Option (α i)}
    {found : (i : Fin n) → α i} (h : allSome values = some found) (i : Fin n) :
    values i = some (found i) := by
  unfold allSome at h
  split at h
  · rename_i hall
    cases h
    exact (Option.some_get (hall i)).symm
  · cases h

end leanSphincs.Security.HiddenBridge
