module

public import Proof.GraphView.Graph
public import Proof.Classification.Tree
public import Proof.GraphView.Targets
public import Proof.Scheme.RandomOracle
public import Proof.Seed.Model

@[expose] public section

/-! The structural reference table of a canonical graph: active positions exempt their canonical input,
omitted positions carry their surrogate targets. The empty cache has every structural address free. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Graph

variable [Params]

open Concrete Completeness TargetAssignment
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 512
set_option maxHeartbeats 400000
attribute [local irreducible] canonicalGraphInput canonicalGraphSlots

noncomputable def positionAt (fields : TweakFields) : Option Position :=
  @dite (Option Position) (∃ position : Position, hashDomainFields position.domain = fields)
    (Classical.propDecidable _) (fun h => some h.choose) (fun _ => none)

theorem positionAt_some_iff (fields : TweakFields) (position : Position) :
    positionAt fields = some position ↔ hashDomainFields position.domain = fields := by
  rw [positionAt]
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hp; exact Position.fields_injective (h.choose_spec.trans hp.symm)
  · rename_i h
    constructor
    · intro heq; cases heq
    · intro hp; exact False.elim (h ⟨position, hp⟩)

attribute [local irreducible] positionAt

variable (parameter : PublicParameter)
  (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (ftsSecret : ForsSecrets)

/-- An active position exempts its canonical input; a boundary position carries its surrogate target. -/
noncomputable def referenceTable (active : Position → Prop) (boundary : Position → Option Digest)
    (labels : CanonicalGraphLabels) : Table := fun fields =>
  match positionAt fields with
  | none => none
  | some position =>
      if active position then
        some ⟨some (canonicalGraphInput parameter otsSecret ftsSecret position labels),
          truncateHash (labels position)⟩
      else (boundary position).map fun value => ⟨none, value⟩

theorem referenceTable_active (active : Position → Prop) (boundary : Position → Option Digest)
    (labels : CanonicalGraphLabels) (position : Position) (hactive : active position) :
    referenceTable parameter otsSecret ftsSecret active boundary labels
      (hashDomainFields position.domain) =
        some ⟨some (canonicalGraphInput parameter otsSecret ftsSecret position labels),
          truncateHash (labels position)⟩ := by
  unfold referenceTable
  rw [(positionAt_some_iff _ position).2 rfl]
  exact ite_eq_left hactive

theorem referenceTable_boundary (active : Position → Prop) (boundary : Position → Option Digest)
    (labels : CanonicalGraphLabels) (position : Position) (hactive : ¬active position)
    (value : Digest) (hboundary : boundary position = some value) :
    referenceTable parameter otsSecret ftsSecret active boundary labels
      (hashDomainFields position.domain) = some ⟨none, value⟩ := by
  unfold referenceTable
  rw [(positionAt_some_iff _ position).2 rfl]
  simp only [ite_eq_right hactive, hboundary, Option.map_some]

def FreshStructural (cache : QueryCache HashSpec) : Prop :=
  ∀ (position : Position) (payload : HashInput),
    cache (tweakableHashInput parameter position.domain payload) = none

theorem empty_freshStructural : FreshStructural parameter (∅ : QueryCache HashSpec) :=
  fun _ _ => rfl

end leanSphincs.Security.Graph
