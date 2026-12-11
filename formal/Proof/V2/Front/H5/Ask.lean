module

public import Proof.V2.Front.H5.Tickets

@[expose] public section

/-!
# H5, first queries and structural hits (P1A Theorem 5.1, steps 1–2; REVIEW-H5 §1.1)

Every hash input of a reached history was asked a first time at some state `t` on the path, and on a good path
the ghost after that step is not bad (`FirstAsk`, `firstAsk_of_mem`, `ask_good`). The cases read the verifier's
inputs through this lemma:

- `hashCase_tweakable`: a tweakable input at a domain of no hidden row, no pair row and no encoding trial is
  structural (`hashCase`'s last branch).
- `structural_miss`: on a good path, the answer to a structural input of the history is none of its targets
  (`ghostHash`'s structural branch sets the flag on a target).
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge Concrete

attribute [local instance] Classical.propDecidable

namespace H5

/-! ## First queries -/

/-- The state `t` before the first query of `y` on the path to `s` (P1A Theorem 5.1, step 0: a repeated query
changes nothing, so a verifier input is classified at its first query). -/
structure FirstAsk (ω : Sample) (s : World) (y : HashInput) (t : World) : Prop where
  /-- The path to `s` passes `t`, then queries `y`. -/
  pre : ∃ l, s.hist = t.hist ++ ⟨.hash y, ω.answerFn y⟩ :: l
  /-- `t` is the replay of its history. -/
  replay : replay ω t.hist = t
  /-- The history to `t` has nonzero likelihood. -/
  lik : lik ω t.hist ≠ 0
  /-- `y` was not asked before. -/
  notAsked : ¬ t.Asked y
  /-- The query took effect. -/
  live : (virtOf t.hist).isSome
  /-- The ghost at `t` is on the path. -/
  before : t.ghost ∈ s.trail
  /-- The ghost after the query is on the path. -/
  after : ghostNext t (.hash y) ω (ω.answerFn y) ∈ s.trail ++ [s.ghost]

theorem FirstAsk.extend {ω : Sample} {s : World} {y : HashInput} {t : World} (h : FirstAsk ω s y t) (a : Act)
    (ans : a.Ans) : FirstAsk ω (s.extend a ω ans) y t := by
  obtain ⟨⟨l, hl⟩, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨⟨l ++ [⟨a, ans⟩], ?_⟩, h1, h2, h3, h4, List.mem_append_left _ h5, ?_⟩
  · change s.hist ++ _ = _
    rw [hl]; simp
  · change _ ∈ (s.trail ++ [s.ghost]) ++ _
    exact List.mem_append_left _ h6

/-- Every hash input of a history of nonzero likelihood has a first query on its path. -/
theorem firstAsk_of_mem (ω : Sample) (l : List Entry) (hl : lik ω l ≠ 0) (y : HashInput) :
    ∀ a, (⟨.hash y, a⟩ : Entry) ∈ l → ∃ t, FirstAsk ω (replay ω l) y t := by
  induction l using List.reverseRecOn with
  | nil => intro a hm; simp at hm
  | append_singleton l e ih =>
      intro a hm
      have h := runFrom_append_single ω World.init l e
      have hrep : replay ω (l ++ [e]) = (replay ω l).extend e.1 ω e.2 := by
        simp only [replay]; rw [h]
      have hl' : lik ω l ≠ 0 := by
        simp only [lik] at hl ⊢; rw [h] at hl; exact left_ne_zero_of_mul hl
      have h2 : (if (replay ω l).Live e.1 then (replay ω l).ansAt ω e.1 e.2 else 0) ≠ 0 := by
        simp only [lik] at hl; rw [h] at hl; exact right_ne_zero_of_mul hl
      have hhist : (replay ω l).hist = l := by simp [replay, runFrom_hist, World.init]
      rw [hrep]
      by_cases hA : (replay ω l).Asked y
      · obtain ⟨⟨a0, b0⟩, he, he1⟩ := hA
        simp only at he1
        subst he1
        rw [hhist] at he
        obtain ⟨t, ht⟩ := ih hl' b0 he
        exact ⟨t, ht.extend _ _⟩
      · rw [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact absurd ⟨_, hhist ▸ hm, rfl⟩ hA
        · split_ifs at h2 with hL
          swap
          · exact absurd rfl h2
          have hans : a = ω.answerFn y := H5.hash_ans ((PMF.mem_support_iff _ _).2 h2)
          subst hans
          refine ⟨replay ω l, ⟨[], ?_⟩, by rw [hhist], by rw [hhist]; exact hl', hA, ?_, ?_, ?_⟩
          · change (replay ω l).hist ++ _ = _
            rfl
          · rcases hL with h | h
            · cases h
            · exact h
          · exact List.mem_append_right _ (List.mem_singleton_self _)
          · exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **A first query on a good path** (P1A Theorem 5.1, step 0): an input of the history was first asked at a
state `t` after key generation, and the ghost after the query is not bad. -/
theorem ask_good {ω : Sample} {s : World} {F : SignedMessage} {log : QueryLog SigningSpec}
    (W : WinWitness ω s F log) (hg : PathGood s) (hω : ¬ ω.virt.Bad₀) {y : HashInput} {a : HashOutput}
    (hy : (⟨.hash y, a⟩ : Entry) ∈ s.hist) :
    ∃ t, FirstAsk ω s y t ∧ virtOf t.hist = some ω.virt ∧ ¬ t.ghost.IsBad ∧
      ¬ (if classifyHash ω.virt t y = .free then t.ghost else ghostHash ω.virt t y ω (ω.answerFn y)).IsBad := by
  obtain ⟨t, ht⟩ := firstAsk_of_mem ω s.hist W.lik y a hy
  rw [W.replay] at ht
  have hv : virtOf t.hist = some ω.virt := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ht.live
    obtain ⟨l, hl⟩ := ht.pre
    have h := W.virt
    rw [hl, virtOf_append _ _ hv] at h
    rw [hv, h]
  have hgood : ∀ g ∈ s.trail ++ [s.ghost], ¬ g.IsBad := by
    intro g hm
    rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact hg.1 g hm
    · exact hg.2
  refine ⟨t, ht, hv, hg.1 _ ht.before, ?_⟩
  have h := hgood _ ht.after
  rw [ghostNext_hash hv hω y ω] at h
  simpa only [ht.notAsked, false_or] using h

/-! ## Structural inputs -/

/-- A tweakable input at a domain of no hidden row, no pair row and no encoding trial, with a payload of no digest
length, is structural (`hashCase`'s last branch). -/
theorem hashCase_tweakable (v : Virt) (dom : HashDomain) (payload : HashInput)
    (hshort : Short.IsShort (tweakableHashInput v.parameter dom payload)) (hrange : dom.InRange)
    (haddr : ∀ address : Address, address.position.domain ≠ dom)
    (hpair : ∀ I κ nd, (pairPosition I κ nd).domain ≠ dom)
    (henc : ∀ lay tree leaf, HashDomain.encoding lay tree leaf ≠ dom)
    (hlen : payload.length ≠ 2 * hashBytes + 56) :
    hashCase v (tweakableHashInput v.parameter dom payload) = .structural := by
  have hp : HiddenGraph.parse v.parameter candidateActive (tweakableHashInput v.parameter dom payload) = none :=
    parse_tweakable_none _ _ _ _ _ haddr hrange
  have hq : V2.pairOf v (tweakableHashInput v.parameter dom payload) = none := by
    unfold V2.pairOf
    refine dite_eq_right_of_eq_false (eq_false fun ⟨x, hx⟩ => hpair x.1 x.2.1 x.2.2.1 ?_)
    exact hashFields_injective (Position.domain_inRange _) hrange (tweakableInput_injective hx).1
  have hd : digestQ v (tweakableHashInput v.parameter dom payload) = none := by
    unfold digestQ
    exact dite_eq_right_of_eq_false (eq_false fun ⟨x, hx⟩ => messageDigestInput_ne_tweakable _ _ _ _ _ _ _ hlen hx)
  have he : encQ v (tweakableHashInput v.parameter dom payload) = none := by
    unfold encQ
    refine dite_eq_right_of_eq_false (eq_false fun ⟨x, hx⟩ => henc x.1.1 x.1.2.1 x.1.2.2 ?_)
    exact hashFields_injective (by trivial) hrange (tweakableInput_injective hx).1
  have hf : TargetAssignment.parseFields v.parameter (tweakableHashInput v.parameter dom payload) ≠ none := by
    rw [TargetAssignment.parseFields_tweakable _ _ _ hlen]
    simp
  generalize tweakableHashInput v.parameter dom payload = y at *
  unfold hashCase
  simp only [hshort, not_true_eq_false, ↓reduceIte]
  generalize HiddenGraph.parse v.parameter candidateActive y = pp at hp ⊢
  subst hp
  generalize V2.pairOf v y = po at hq ⊢
  subst hq
  generalize digestQ v y = dq at hd ⊢
  subst hd
  generalize encQ v y = eq at he ⊢
  subst he
  generalize TargetAssignment.parseFields v.parameter y = pf at hf ⊢
  generalize v.prepared = pr
  generalize HonestEnc v = P
  generalize instOpt = io
  dsimp only
  exact ite_eq_right_iff.2 fun h => absurd h hf

/-- The answer to a structural input of the history misses its targets on a good path (`ghostHash`'s structural
branch; P1A Theorem 5.1, steps 1 and 6). -/
theorem structural_miss {ω : Sample} {s : World} {F : SignedMessage} {log : QueryLog SigningSpec}
    (W : WinWitness ω s F log) (hg : PathGood s) (hω : ¬ ω.virt.Bad₀) {y : HashInput} {a : HashOutput}
    (hy : (⟨.hash y, a⟩ : Entry) ∈ s.hist) (hc : hashCase ω.virt y = .structural) :
    truncateHash (ω.answerFn y) ∉ targetsAt ω y := by
  intro hmem
  obtain ⟨t, -, -, -, hgood⟩ := ask_good W hg hω hy
  have hcl : classifyHash ω.virt t y = .hitOnly := by
    unfold classifyHash; rw [hc]
  simp only [hcl, reduceCtorEq, ↓reduceIte] at hgood
  apply hgood
  left
  unfold ghostHash
  simp only [hc]
  simp only [targetsAt] at hmem
  simp only [hmem, ↓reduceIte]
  rfl

/-- A verifier input is a hash step of the history. -/
theorem trace_mem {ω : Sample} {s : World} {F : SignedMessage} {log : QueryLog SigningSpec}
    (W : WinWitness ω s F log) {y : HashInput} (hy : y ∈ queriedInputs (impl ω) (verifyRun ω F)) :
    (⟨.hash y, ω.answerFn y⟩ : Entry) ∈ s.hist :=
  W.trace y hy

end H5

end leanSphincs.V2
