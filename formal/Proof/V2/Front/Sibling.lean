module

public import Proof.V2.Front.State

@[expose] public section

/-!
# The sibling condition (P1A Theorem 3.7; PHASE1B-v2 §5.2 (P4), Lemma S)

A near cover arms only when its missing leaf is one-probe completable: its sibling is opened or a label is held.
Lemma S is the form the core uses: at a pending element that is neither Covered nor near-armed, no single
outcome of a step (one flag: `skH t`, `pre t` or `labH t`) makes it Covered. It holds for shielded elements
(tagged real elements and phantom copies), since it is stated for `avail_e`.
-/

namespace leanSphincs.V2

variable [Params]

/-- **Lemma S** (PHASE1B-v2 §5.2 (P4); P1A Theorem 3.7(ii)). -/
theorem sibling_single_flag (σ : HState) (e : PendingElt) (hC : ¬ σ.Covered e) (hN : ¬ σ.Near e)
    (t : LeafAt) :
    ¬ (σ.addSkH t).Covered e ∧ ¬ (σ.addPre t).Covered e ∧ ¬ (σ.addLabH t).Covered e := by
  sorry

/-- **P1A Theorem 3.7(i)**: a near-armed element is completed only through its missing leaf; any other single
flag leaves it uncovered. Flags at other leaves do not cover a near element. -/
theorem near_single_flag (σ : HState) (e : PendingElt) (c : FTree) (hC : ¬ σ.Covered e)
    (hmiss : e.view.2 c ∉ σ.availIn (σ.viewsFor e) e.view.1 c) (t : LeafAt)
    (ht : t.1 ≠ e.view.1 ∨ t.2.1 ≠ c ∨ (t.2.2 ≠ e.view.2 c ∧ t.2.2 ≠ sib (e.view.2 c))) :
    ¬ (σ.addSkH t).Covered e ∧ ¬ (σ.addPre t).Covered e ∧ ¬ (σ.addLabH t).Covered e := by
  sorry

end leanSphincs.V2
