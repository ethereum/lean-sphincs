module

public import Proof.Classification.Accepted

@[expose] public section

/-!
# Canonical graph labels consistent with an answer function

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e); the route of
`quantum-security/OPEN-DECISIONS.md` §2). The classical refinement of the classification into
target hits (`treeHit_hit`, `forsException_hit`, `leafOutput_hit`, … in
`Proof/Classification/Accepted.lean` and `WinRefined.lean`) holds at every answer function `f`
for labels of the canonical graph that are consistent with `f` at the active positions
(`GraphCorrectness.Consistent`) and carry the surrogates at the boundary
(`GraphCorrectness.BoundaryCorrect`). The classical proof samples such labels; here they are read
off `f`:

* `labelIterate`: the labels after `n` rounds, each answering every active position with `f` at
  its canonical input over the labels of the round before, and keeping the initial labels
  elsewhere; `answerLabels` takes each position after one more round than its depth. A canonical
  input depends on its children's labels only (`canonicalGraphInput_congr`), which are below it,
  so the rounds agree from the depth on (`labelIterate_eq_answerLabels`).
* `answerLabels_of_active`, `answerLabels_of_not_active`: the labels are `f` at the canonical
  input at an active position, the initial label elsewhere.
* `graphLabels f parameter seed`: the labels over the secrets of `f` and the initial labels of the
  surrogates; consistent with `f` (`consistent_graphLabels`) and correct at the boundary
  (`boundaryCorrect_graphLabels`), since the boundary is inactive.

**Status.** Deterministic bookkeeping of the canonical graph; no security bound.
-/

namespace leanSphincs.Quantum

open Security Security.Graph Security.PrunedGraph

variable [Params]

section labels

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
  (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (ftsSecret : ForsSecrets)
  (initial : CanonicalGraphLabels)

open scoped Classical in
/-- **The labels after `n` rounds**: every active position answered with `f` at its canonical
input over the labels of the round before, the initial labels elsewhere. -/
noncomputable def labelIterate : ℕ → CanonicalGraphLabels
  | 0 => initial
  | n + 1 => fun position ↦
    if active position then
      f (canonicalGraphInput parameter otsSecret ftsSecret position (labelIterate n))
    else initial position

/-- **The labels read off an answer function**: each position after one more round than its
depth. -/
noncomputable def answerLabels : CanonicalGraphLabels := fun position ↦
  labelIterate f parameter otsSecret ftsSecret initial (position.depth + 1) position

/-- The rounds agree with the labels from the depth on. -/
theorem labelIterate_eq_answerLabels :
    ∀ (k : ℕ) (position : Position), position.depth = k → ∀ n, position.depth < n →
      labelIterate f parameter otsSecret ftsSecret initial n position =
        answerLabels f parameter otsSecret ftsSecret initial position := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro position hk n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold answerLabels
    simp only [labelIterate]
    split_ifs with hactive
    · congr 1
      refine canonicalGraphInput_congr parameter otsSecret ftsSecret position _ _
        fun child hchild ↦ ?_
      have hlt := Position.depth_lt_of_mem_children hchild
      rw [ih child.depth (by omega) child rfl m (by omega),
        ih child.depth (by omega) child rfl position.depth (by omega)]
    · rfl

/-- At an active position the labels are `f` at its canonical input. -/
theorem answerLabels_of_active {position : Position} (hactive : active position) :
    answerLabels f parameter otsSecret ftsSecret initial position =
      f (canonicalGraphInput parameter otsSecret ftsSecret position
        (answerLabels f parameter otsSecret ftsSecret initial)) := by
  show labelIterate f parameter otsSecret ftsSecret initial (position.depth + 1) position = _
  simp only [labelIterate, hactive, ite_true]
  congr 1
  refine canonicalGraphInput_congr parameter otsSecret ftsSecret position _ _
    fun child hchild ↦ ?_
  have hlt := Position.depth_lt_of_mem_children hchild
  rw [labelIterate_eq_answerLabels f parameter otsSecret ftsSecret initial _ child rfl _ hlt]

/-- Off the active positions the labels are the initial ones. -/
theorem answerLabels_of_not_active {position : Position} (hactive : ¬active position) :
    answerLabels f parameter otsSecret ftsSecret initial position = initial position := by
  show labelIterate f parameter otsSecret ftsSecret initial (position.depth + 1) position = _
  simp only [labelIterate, hactive, ite_false]

end labels

section graph

variable [ShakeTable] (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed)

/-- **The canonical graph labels of an answer function**: over its secrets, with the surrogates
at the boundary. -/
noncomputable def graphLabels : CanonicalGraphLabels :=
  answerLabels f parameter (GraphCorrectness.otsSecrets f parameter seed)
    (GraphCorrectness.ftsSecrets f parameter seed)
    (initialLabels (GraphCorrectness.surrogates parameter seed))

/-- **The labels of an answer function are consistent with it.** -/
theorem consistent_graphLabels :
    GraphCorrectness.Consistent f parameter seed (graphLabels f parameter seed) :=
  fun _ hactive ↦ answerLabels_of_active _ _ _ _ _ hactive

/-- **The labels of an answer function carry the surrogates at the boundary.** -/
theorem boundaryCorrect_graphLabels :
    GraphCorrectness.BoundaryCorrect parameter seed (graphLabels f parameter seed) := by
  intro position value hboundary
  unfold graphLabels
  rw [answerLabels_of_not_active _ _ _ _ _ (boundary_inactive _ position value hboundary)]
  exact initialLabels_boundary _ position value hboundary

end graph

end leanSphincs.Quantum

end
