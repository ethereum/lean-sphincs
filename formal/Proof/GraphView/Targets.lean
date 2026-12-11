module

public import Proof.Scheme.Domains

@[expose] public section

/-! One structural target per exact serialized tweak. A canonical input is excluded from its own target
set; a surrogate target has no canonical input at the off-path node address. An input is read at an
address when it is `P ‖ ADRS ‖ payload` with a payload of other than `2 n + 56` bytes. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.TargetAssignment

variable [Params]

open Concrete Completeness

attribute [local instance] Classical.propDecidable

def atFields (parameter : PublicParameter) (input : HashInput) (fields : TweakFields) : Prop :=
  ∃ payload, payload.length ≠ 2 * hashBytes + 56 ∧ input = bytesLE hashBytes parameter ++ fieldBytes fields ++ payload

theorem atFields_unique (parameter : PublicParameter) (input : HashInput)
    {left right : TweakFields} (hl : atFields parameter input left)
    (hr : atFields parameter input right) : left = right := by
  obtain ⟨l, -, hl⟩ := hl
  obtain ⟨r, -, hr⟩ := hr
  exact (fieldInput_injective (hl.symm.trans hr)).1

noncomputable def parseFields (parameter : PublicParameter) (input : HashInput) : Option TweakFields :=
  if h : ∃ fields, atFields parameter input fields then some h.choose else none

theorem parseFields_some_iff (parameter : PublicParameter) (input : HashInput) (fields : TweakFields) :
    parseFields parameter input = some fields ↔ atFields parameter input fields := by
  rw [parseFields]
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hf; exact atFields_unique parameter input h.choose_spec hf
  · rename_i h
    constructor
    · intro heq; cases heq
    · intro hf; exact False.elim (h ⟨fields, hf⟩)

theorem parseFields_tweakable (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (hlen : payload.length ≠ 2 * hashBytes + 56) :
    parseFields parameter (tweakableHashInput parameter domain payload) =
      some (hashDomainFields domain) :=
  (parseFields_some_iff _ _ _).2 ⟨payload, hlen, rfl⟩

structure Entry where
  canonicalInput : Option HashInput
  value : Digest

abbrev Table := TweakFields → Option Entry

noncomputable def targets (parameter : PublicParameter) (table : Table) (input : HashInput) : Finset Digest :=
  match parseFields parameter input with
  | none => ∅
  | some fields => match table fields with
    | none => ∅
    | some entry => if entry.canonicalInput = some input then ∅ else {entry.value}

theorem targets_at_entry (parameter : PublicParameter) (table : Table) (domain : HashDomain)
    (payload : HashInput) (hlen : payload.length ≠ 2 * hashBytes + 56) (entry : Entry)
    (hentry : table (hashDomainFields domain) = some entry) :
    targets parameter table (tweakableHashInput parameter domain payload) =
      if entry.canonicalInput = some (tweakableHashInput parameter domain payload) then ∅ else {entry.value} := by
  simp only [targets, parseFields_tweakable _ _ _ hlen, hentry]

theorem canonical_input_excluded (parameter : PublicParameter) (table : Table) (input : HashInput)
    (fields : TweakFields) (entry : Entry) (hfields : atFields parameter input fields)
    (hentry : table fields = some entry) (hcanonical : entry.canonicalInput = some input) :
    targets parameter table input = ∅ := by
  simp only [targets, (parseFields_some_iff parameter input fields).2 hfields, hentry,
    hcanonical, ↓reduceIte]

end leanSphincs.Security.TargetAssignment
