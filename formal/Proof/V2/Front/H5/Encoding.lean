module

public import Proof.V2.Front.H5.Tree

@[expose] public section

/-!
# H5, the encoding step (P1A Theorem 5.1, step 3; L3.5′)

Tools for `case_encoding`:

- `GMono`: depths, once set, stay, and stored markers only grow; every ghost on a path is `GMono`-below the
  current one (`gmono_replay`). A frontier contact sets a depth only at a key without one (`classifyHash`'s
  `chainContact`), so no hash step changes a set depth (`ghostHash_gmono`).
- `hashCase_encoding`: the site of an input at a key's encoding address is an honest trial (`free`) or an
  `encoding` site.
- `firstSome_spec`: the prepared counter is the first accepted trial.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge Concrete

attribute [local instance] Classical.propDecidable

namespace H5

/-! ## Depths and markers along a path -/

/-- `g'` keeps the depths and the markers of `g`. -/
def GMono (g g' : HState) : Prop :=
  (∀ ℓ i, g.depth ℓ = some i → g'.depth ℓ = some i) ∧ ∀ ℓ, g.mark ℓ ⊆ g'.mark ℓ

theorem GMono.refl (g : HState) : GMono g g := ⟨fun _ _ h => h, fun _ => subset_rfl⟩

theorem GMono.trans {g g' g'' : HState} (h : GMono g g') (h' : GMono g' g'') : GMono g g'' :=
  ⟨fun ℓ i hd => h'.1 ℓ i (h.1 ℓ i hd), fun ℓ => (h.2 ℓ).trans (h'.2 ℓ)⟩

theorem encodingNext_gmono (σ : HState) (key : Key) (x w : Encoding) : GMono σ (encodingNext σ key x w) := by
  refine ⟨fun ℓ i h => by rw [(encodingNext_frame σ key x w).2]; exact h, fun ℓ => ?_⟩
  unfold encodingNext
  split_ifs
  · exact subset_rfl
  · split
    · simp only [HState.addMark, Function.update_apply]
      split_ifs with he
      · subst he; exact Finset.subset_insert _ _
      · exact subset_rfl
    · split_ifs <;> exact subset_rfl
  · exact subset_rfl

theorem ghostHash_gmono (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput) :
    GMono s.ghost (ghostHash v s y ω ans) := by
  by_cases hch : ∃ key i j d x, hashCase v y = .chain key i j d x
  · obtain ⟨key, i, j, d, x, hc⟩ := hch
    have hm := ghostHash_chain_mem v s y ω ans hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    refine ⟨fun ℓ i0 h0 => ?_, fun ℓ => ?_⟩
    · by_cases hk : key = ℓ
      · subst hk
        have hcl : classifyHash v s y = .hitOnly ∨ classifyHash v s y = .chainContact key := by
          unfold classifyHash
          rw [hc]
          simp only [h0, Option.isSome_some, ↓reduceIte]
          split_ifs <;> simp
        unfold ghostHash
        rw [hc]
        dsimp only
        rcases hcl with hcl | hcl <;> rw [hcl] <;> dsimp only <;> split_ifs <;>
          simpa [HState.setBad, HState.withProbe] using h0
      · rcases hm with hm | hm | hm | hm | hm <;> rw [hm] <;>
          simp [HState.setBad, HState.withProbe, HState.setDepth, HState.useTicket, HState.addTicket,
            Ne.symm hk, h0]
    · rcases hm with hm | hm | hm | hm | hm <;> rw [hm] <;> exact subset_rfl
  · have hf := ghostHash_frame v s y ω ans fun key i j d x h => hch ⟨key, i, j, d, x, h⟩
    refine ⟨fun ℓ i h => by rw [hf.2]; exact h, fun ℓ => ?_⟩
    unfold ghostHash
    dsimp only
    split
    · exact subset_rfl
    · rename_i h; exact absurd ⟨_, _, _, _, _, h⟩ hch
    all_goals repeat' (first | exact subset_rfl | exact (encodingNext_gmono _ _ _ _).2 ℓ | split)

theorem ghostSign_gmono (s : World) (m : Message) (ω : Sample) (R0 : Randomness) :
    GMono s.ghost (ghostSign s m ω R0) := by
  refine ⟨fun ℓ i h => by rw [(ghostSign_frame s m ω R0).2]; exact h, fun ℓ => ?_⟩
  unfold ghostSign
  dsimp only
  repeat' (first | exact subset_rfl | split)

theorem ghostNext_gmono (t : World) (a : Act) (ω : Sample) (ans : a.Ans) : GMono t.ghost (ghostNext t a ω ans) := by
  unfold ghostNext
  split_ifs
  · exact GMono.refl _
  · cases a with
    | hash y =>
        dsimp only
        split
        · exact ghostHash_gmono _ _ _ _ _
        · exact GMono.refl _
    | sign m => exact ghostSign_gmono _ _ _ _
    | _ => exact GMono.refl _

/-- Every ghost of a path is `GMono`-below the current one. -/
theorem gmono_replay (ω : Sample) (l : List Entry) :
    ∀ g ∈ (replay ω l).trail ++ [(replay ω l).ghost], GMono g (replay ω l).ghost := by
  induction l using List.reverseRecOn with
  | nil =>
      intro g hg
      simp only [replay, runFrom, World.init, List.nil_append, List.mem_singleton] at hg
      subst hg
      exact GMono.refl _
  | append_singleton l e ih =>
      have hrep : replay ω (l ++ [e]) = (replay ω l).extend e.1 ω e.2 := by
        simp only [replay]; rw [runFrom_append_single]
      rw [hrep]
      intro g hg
      have hstep := ghostNext_gmono (replay ω l) e.1 ω e.2
      change g ∈ ((replay ω l).trail ++ [(replay ω l).ghost]) ++ [ghostNext (replay ω l) e.1 ω e.2] at hg
      change GMono g (ghostNext (replay ω l) e.1 ω e.2)
      rw [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact (ih g hg).trans hstep
      · exact GMono.refl _

/-! ## Encoding sites -/

/-- The site of an input at a key's encoding address: an honest trial of the prepared search is free, any other
trial is an `encoding` site. -/
theorem hashCase_encoding (v : Virt) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (payload : HashInput)
    (hshort : Short.IsShort (tweakableHashInput v.parameter (.encoding lay tree leaf) payload))
    (hlen : payload.length ≠ 2 * hashBytes + 56) (c : Counter) (x : Encoding)
    (hp : v.prepared (lay, tree, leaf) = some (c, x)) :
    hashCase v (tweakableHashInput v.parameter (.encoding lay tree leaf) payload) =
      if HonestEnc v (lay, tree, leaf) c payload then .free else .encoding (lay, tree, leaf) x := by
  have hrange : (HashDomain.encoding lay tree leaf).InRange := by trivial
  have hp0 : HiddenGraph.parse v.parameter candidateActive
      (tweakableHashInput v.parameter (.encoding lay tree leaf) payload) = none :=
    parse_tweakable_none _ _ _ _ _ (fun a => by cases a <;> simp [Address.position, Position.domain]) hrange
  have hq : V2.pairOf v (tweakableHashInput v.parameter (.encoding lay tree leaf) payload) = none := by
    unfold V2.pairOf
    refine dite_eq_right_of_eq_false (eq_false fun ⟨z, hz⟩ => ?_)
    have h := hashFields_injective (Position.domain_inRange _) hrange (tweakableInput_injective hz).1
    simp [pairPosition, Position.domain] at h
  have hd : digestQ v (tweakableHashInput v.parameter (.encoding lay tree leaf) payload) = none := by
    unfold digestQ
    exact dite_eq_right_of_eq_false (eq_false fun ⟨z, hz⟩ => messageDigestInput_ne_tweakable _ _ _ _ _ _ _ hlen hz)
  have he : encQ v (tweakableHashInput v.parameter (.encoding lay tree leaf) payload) =
      some ((lay, tree, leaf), payload) := by
    unfold encQ
    have hex : ∃ z : Concrete.OtsKey × HashInput,
        tweakableHashInput v.parameter (.encoding z.1.1 z.1.2.1 z.1.2.2) z.2 =
          tweakableHashInput v.parameter (.encoding lay tree leaf) payload := ⟨((lay, tree, leaf), payload), rfl⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    have hs := hex.choose_spec
    generalize hex.choose = z at hs ⊢
    obtain ⟨⟨a, b, c'⟩, pl⟩ := z
    obtain ⟨h1, -, h3⟩ := tweakableInput_injective hs
    have hdom := hashFields_injective (by trivial) hrange h1
    simp only [HashDomain.encoding.injEq] at hdom
    obtain ⟨rfl, rfl, rfl⟩ := hdom
    subst h3
    rfl
  generalize tweakableHashInput v.parameter (.encoding lay tree leaf) payload = y at *
  unfold hashCase
  simp only [hshort, not_true_eq_false, ↓reduceIte]
  generalize HiddenGraph.parse v.parameter candidateActive y = pp at hp0 ⊢
  subst hp0
  generalize V2.pairOf v y = po at hq ⊢
  subst hq
  generalize digestQ v y = dq at hd ⊢
  subst hd
  generalize encQ v y = eq at he ⊢
  subst he
  generalize v.prepared = pr at hp ⊢
  dsimp only
  rw [hp]

/-! ## The prepared counter -/

/-- The first accepted trial: it is accepted, in range, and every trial before it is rejected. -/
theorem firstSome_spec {β : Type} (g : ℕ → Option β) :
    ∀ (n t r : ℕ) (b : β), firstSome g n t = some (r, b) →
      g r = some b ∧ t ≤ r ∧ r < t + n ∧ ∀ j, t ≤ j → j < r → g j = none
  | 0, t, r, b, h => by simp [firstSome] at h
  | n + 1, t, r, b, h => by
      simp only [firstSome] at h
      cases hg : g t with
      | some b' =>
          rw [hg] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hg, le_rfl, by omega, fun j h1 h2 => by omega⟩
      | none =>
          rw [hg] at h
          obtain ⟨h1, h2, h3, h4⟩ := firstSome_spec g n (t + 1) r b h
          refine ⟨h1, by omega, by omega, fun j hj1 hj2 => ?_⟩
          rcases Nat.eq_or_lt_of_le hj1 with rfl | hj
          · exact hg
          · exact h4 j hj hj2

end H5

end leanSphincs.V2
