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

/-! ## One flag at one leaf -/

namespace HState

/-- A leaf differs from its sibling. -/
theorem sib_ne (u : FLeaf) : sib u ≠ u := by
  intro h
  have h1 : u.val ^^^ 1 = u.val := congrArg Fin.val h
  have h2 : (u.val ^^^ 1) ^^^ u.val = 0 := by rw [h1, Nat.xor_self]
  rw [Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h2
  exact one_ne_zero h2

/-- `σ'` differs from `σ` by at most the flags of the single leaf `t` (one outcome of a step). -/
structure OneFlag (σ σ' : HState) (t : LeafAt) : Prop where
  views : σ'.views = σ.views
  skH : σ'.skH ⊆ insert t σ.skH
  pre : σ'.pre ⊆ insert t σ.pre
  labH : σ'.labH ⊆ insert t σ.labH

theorem oneFlag_addSkH (σ : HState) (t : LeafAt) : OneFlag σ (σ.addSkH t) t :=
  ⟨rfl, subset_rfl, Finset.subset_insert _ _, subset_rfl⟩

theorem oneFlag_addPre (σ : HState) (t : LeafAt) : OneFlag σ (σ.addPre t) t :=
  ⟨rfl, Finset.subset_insert _ _, subset_rfl, subset_rfl⟩

theorem oneFlag_addLabH (σ : HState) (t : LeafAt) : OneFlag σ (σ.addLabH t) t :=
  ⟨rfl, Finset.subset_insert _ _, Finset.subset_insert _ _, subset_rfl⟩

variable {σ σ' : HState} {t : LeafAt}

theorem OneFlag.viewsFor_eq (h : OneFlag σ σ' t) (e : PendingElt) : σ'.viewsFor e = σ.viewsFor e := by
  simp only [viewsFor, h.views]

/-- A flag at `t` changes availability only at `t` and at its sibling. -/
theorem OneFlag.mem_availIn (h : OneFlag σ σ' t) {vs : Multiset Disclosure} {I : Inst} {c : FTree} {u : FLeaf}
    (hu : u ∈ σ'.availIn vs I c) (h1 : (I, c, u) ≠ t) (h2 : (I, c, sib u) ≠ t) : u ∈ σ.availIn vs I c := by
  rcases hu with hu | ⟨hsp, hlab⟩
  · exact Or.inl hu
  · refine Or.inr ⟨?_, ?_⟩
    · rcases hsp with hs | hp
      · exact Or.inl ((Finset.mem_insert.1 (h.skH hs)).resolve_left h1)
      · exact Or.inr ((Finset.mem_insert.1 (h.pre hp)).resolve_left h1)
    · rcases hlab with hl | hl | hl
      · exact Or.inl hl
      · exact Or.inr (Or.inl hl)
      · exact Or.inr (Or.inr ((Finset.mem_insert.1 (h.labH hl)).resolve_left h2))

/-- A flag away from a missing leaf and its sibling leaves the element uncovered. -/
theorem OneFlag.not_covered_of_miss (h : OneFlag σ σ' t) {e : PendingElt} {c : FTree}
    (hmiss : e.view.2 c ∉ σ.availIn (σ.viewsFor e) e.view.1 c) (h1 : (e.view.1, c, e.view.2 c) ≠ t)
    (h2 : (e.view.1, c, sib (e.view.2 c)) ≠ t) : ¬ σ'.Covered e := fun hC' =>
  hmiss (h.mem_availIn (h.viewsFor_eq e ▸ hC' c) h1 h2)

/-- **Lemma S, one flag**: a single flag does not cover an element that is neither Covered nor near-armed. If it
did, the flag would sit at the only missing leaf `u` or at its sibling (`mem_availIn`); `u` is not one-probe
completable, so making `u` available needs both a secret or preimage at `u` and a label at `sib u`, two
different leaves. -/
theorem OneFlag.not_covered (h : OneFlag σ σ' t) {e : PendingElt} (hC : ¬ σ.Covered e) (hN : ¬ σ.Near e) :
    ¬ σ'.Covered e := by
  intro hC'
  rw [Covered, h.viewsFor_eq e] at hC'
  simp only [Covered, not_forall] at hC
  obtain ⟨c0, hc0⟩ := hC
  have ht : t.2.1 = c0 := by
    by_contra hne
    exact hc0 (h.mem_availIn (hC' c0) (fun heq => hne (by rw [← heq]))
      (fun heq => hne (by rw [← heq])))
  have hother : ∀ c', c' ≠ c0 → e.view.2 c' ∈ σ.availIn (σ.viewsFor e) e.view.1 c' := fun c' hc' =>
    h.mem_availIn (hC' c') (fun heq => hc' (by rw [← ht, ← heq])) (fun heq => hc' (by rw [← ht, ← heq]))
  have hopc : ¬ (σ.labIn (σ.viewsFor e) e.view.1 c0 (sib (e.view.2 c0)) ∨
      (e.view.1, c0, e.view.2 c0) ∈ σ.skH ∨ (e.view.1, c0, e.view.2 c0) ∈ σ.pre) := fun hq =>
    hN ⟨c0, ⟨hc0, hq⟩, hother⟩
  rcases hC' c0 with ho | ⟨hsp, hlab⟩
  · exact hc0 (Or.inl ho)
  have hu : t = (e.view.1, c0, e.view.2 c0) := by
    rcases hsp with hs | hp
    · exact ((Finset.mem_insert.1 (h.skH hs)).resolve_right fun hm => hopc (Or.inr (Or.inl hm))).symm
    · exact ((Finset.mem_insert.1 (h.pre hp)).resolve_right fun hm => hopc (Or.inr (Or.inr hm))).symm
  have hs : t = (e.view.1, c0, sib (e.view.2 c0)) := by
    rcases hlab with hl | hl | hl
    · exact absurd (Or.inl (Or.inl hl)) hopc
    · exact absurd (Or.inl (Or.inr (Or.inl hl))) hopc
    · exact ((Finset.mem_insert.1 (h.labH hl)).resolve_right fun hm =>
        hopc (Or.inl (Or.inr (Or.inr hm)))).symm
  rw [hu] at hs
  exact sib_ne _ (congrArg (fun p : LeafAt => p.2.2) hs).symm

end HState

/-! ## Lemma S -/

/-- **Lemma S** (PHASE1B-v2 §5.2 (P4); P1A Theorem 3.7(ii)). -/
theorem sibling_single_flag (σ : HState) (e : PendingElt) (hC : ¬ σ.Covered e) (hN : ¬ σ.Near e)
    (t : LeafAt) :
    ¬ (σ.addSkH t).Covered e ∧ ¬ (σ.addPre t).Covered e ∧ ¬ (σ.addLabH t).Covered e :=
  ⟨(HState.oneFlag_addSkH σ t).not_covered hC hN, (HState.oneFlag_addPre σ t).not_covered hC hN,
    (HState.oneFlag_addLabH σ t).not_covered hC hN⟩

/-- **P1A Theorem 3.7(i)**: a near-armed element is completed only through its missing leaf; any other single
flag leaves it uncovered. Flags at other leaves do not cover a near element. -/
theorem near_single_flag (σ : HState) (e : PendingElt) (c : FTree) (_hC : ¬ σ.Covered e)
    (hmiss : e.view.2 c ∉ σ.availIn (σ.viewsFor e) e.view.1 c) (t : LeafAt)
    (ht : t.1 ≠ e.view.1 ∨ t.2.1 ≠ c ∨ (t.2.2 ≠ e.view.2 c ∧ t.2.2 ≠ sib (e.view.2 c))) :
    ¬ (σ.addSkH t).Covered e ∧ ¬ (σ.addPre t).Covered e ∧ ¬ (σ.addLabH t).Covered e := by
  have h1 : (e.view.1, c, e.view.2 c) ≠ t := by rintro rfl; simp at ht
  have h2 : (e.view.1, c, sib (e.view.2 c)) ≠ t := by rintro rfl; simp at ht
  exact ⟨(HState.oneFlag_addSkH σ t).not_covered_of_miss hmiss h1 h2,
    (HState.oneFlag_addPre σ t).not_covered_of_miss hmiss h1 h2,
    (HState.oneFlag_addLabH σ t).not_covered_of_miss hmiss h1 h2⟩

end leanSphincs.V2
