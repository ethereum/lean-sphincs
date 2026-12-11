module

public import Proof.LazyRun.Reveal

@[expose] public section

/-! The row model of an oracle programmed from hidden digest coordinates. A canonical row reads one
hidden coordinate and exposes one successor. A pair row reads two hidden coordinates and exposes none: its
canonical input, which holds the table values of both, is answered by a fixed value (`pairAnswer`). Under a
table of the coordinates, `answer` is the oracle's answer to every input. -/
open OracleComp OracleSpec ENNReal
namespace leanSphincs.Security.HiddenRows

variable [Params]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
attribute [local instance] Classical.propDecidable

/-- A pair row: the two coordinates read, the two values of the input, and the canonical answer. -/
structure PairRow (R ι : Type) where
  left : ι
  right : ι
  leftValue : Digest
  rightValue : Digest
  answer : R

structure Model (D R A ι : Type) where
  parse : D → Option (A × Digest)
  incoming : A → ι
  outgoing : A → ι
  combine : A → Digest → R
  pair : D → Option (PairRow R ι)

/-- The input of a pair row holds the table values of its two coordinates. -/
def PairCanon {R ι : Type} (table : ι → Digest) (p : PairRow R ι) : Prop :=
  table p.left = p.leftValue ∧ table p.right = p.rightValue

variable {D R A ι : Type} [Fintype ι]

/-- The answer of a canonical pair input. -/
noncomputable def pairAnswer (model : Model D R A ι) (table : (ι → Digest)) (bytes : D) : Option R :=
  (model.pair bytes).bind fun p => if PairCanon table p then some p.answer else none

omit [Fintype ι] in
/-- An input of no pair row has no pair answer. -/
theorem pairAnswer_of_pair_none (model : Model D R A ι) (table : (ι → Digest)) (bytes : D)
    (h : model.pair bytes = none) : pairAnswer model table bytes = none := by
  simp only [pairAnswer, h, Option.bind_none]

/-- A row input holding the table value of its incoming coordinate is answered from its outgoing coordinate,
a canonical pair input by its fixed answer. -/
noncomputable def answer (model : Model D R A ι) (table : (ι → Digest)) (outside : D → R) : D → R :=
  fun bytes => (model.parse bytes).elim ((pairAnswer model table bytes).getD (outside bytes)) fun query =>
    if query.2 = table (model.incoming query.1) then
      model.combine query.1 (table (model.outgoing query.1))
    else outside bytes

/-- The source interface: private draws, ordinary queries, and privileged reveals of coordinates. -/
abbrev SourceSpec (D R ι : Type) := unifSpec + ((D →ₒ R) + (ι →ₒ Digest))

end leanSphincs.Security.HiddenRows
