module

public import Quantum.ComputationFraction

@[expose] public section

/-!
# Two hits of an exploration

Slice S6 of `quantum-security/qrpm-design.md` (§3.4, §7.5), part 6. The exploration of
`Quantum/SeedStageFraction.lean` counts the permutations at which the image of *one* fresh input
lands in the target of its history. The count of the digest entries
(`Quantum/DigestEntryCount.lean`) needs *two* fresh images in two constant targets: the first
block of a long honest call is digest-shaped only when two of its payload digests are two fixed byte strings, and each digest is
the image of an earlier round. This file adds the tools to the generic exploration.

* **Fresh steps.** `exists_fresh_step_of_mem_inputs`: every input of an exploration was the
  fresh input of exactly one earlier step; `hitsBefore_of_mem_inputs`: it hits when its image lies
  in the target of that step's history. `take_explore`, `getElem?_explore`: a history determines
  its prefixes and the pairs recorded at every step, so `HitsAtIn`, a hit at step `s` read off a
  longer history (`hitsAt_iff_hitsAtIn`).
* **The restricted count.** `card_hitsAt_filter_mul_le`: the permutations hitting at step `t`
  *whose history satisfies a predicate* number at most `bound / (N - t)` times the permutations
  whose history satisfies it: the fiber bound of `card_hitsAt_mul_le`, summed over those histories
  alone.
* **Two hits.** `HitsTwiceBefore next target₁ target₂ n π`: hits at two distinct steps before
  `n`, in the two targets; **`card_hitsTwiceBefore_mul_le`**: at most
  `n² · |Perm| · bound₁ · bound₂ / (N - n)²` permutations, by the restricted count at the later
  step conditioned on the earlier hit.
* **Capacity collisions.** `hitsBefore_of_capacity_zero`, `hitsBefore_of_capacity_eq`: for a
  target containing the chain target of every history, an explored input whose image has
  capacity `0`, or two explored inputs whose images share a capacity, give a hit: the later of the
  two was fresh when explored and the other's image was in its history.

**Status.** This file states no security bound: it counts permutations. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset

namespace leanSphincs.Quantum

section explore

variable {Point : Type} [Fintype Point] [DecidableEq Point]
  (next : List (Point × Point) → Point) (π : Equiv.Perm Point)

/-! ## Fresh steps -/

/-- **Every input of an exploration was fresh at the step that explored it.** -/
theorem exists_fresh_step_of_mem_inputs {x : Point} :
    ∀ {n : ℕ}, x ∈ inputs (explore next π n) →
      ∃ t < n, x ∉ inputs (explore next π t) ∧ next (explore next π t) = x
  | 0, h => absurd h (by simp [inputs, explore])
  | n + 1, h => by
    rw [mem_inputs_explore_succ] at h
    by_cases hmem : x ∈ inputs (explore next π n)
    · obtain ⟨t, ht, hfresh, hnext⟩ := exists_fresh_step_of_mem_inputs hmem
      exact ⟨t, Nat.lt_succ_of_lt ht, hfresh, hnext⟩
    · rcases h with h | rfl
      · exact absurd h hmem
      · exact ⟨n, Nat.lt_succ_self n, hmem, rfl⟩

/-- **An explored input whose image lies in the target of the step that explored it hits.** -/
theorem hitsBefore_of_mem_inputs (target : List (Point × Point) → Finset Point) {x : Point}
    {n : ℕ} (hx : x ∈ inputs (explore next π n))
    (htarget : ∀ t < n, x ∉ inputs (explore next π t) → next (explore next π t) = x →
      π x ∈ target (explore next π t)) :
    HitsBefore next target n π := by
  obtain ⟨t, ht, hfresh, hnext⟩ := exists_fresh_step_of_mem_inputs next π hx
  refine ⟨t, ht, ?_⟩
  rw [HitsAt, hnext]
  exact ⟨hfresh, htarget t ht hfresh hnext⟩

/-- An explored input whose image lies in the target of every history hits. -/
theorem hitsBefore_of_mem_inputs_of_forall (target : List (Point × Point) → Finset Point)
    {x : Point} {n : ℕ} (hx : x ∈ inputs (explore next π n))
    (htarget : ∀ history, π x ∈ target history) : HitsBefore next target n π :=
  hitsBefore_of_mem_inputs next π target hx fun _ _ _ _ ↦ htarget _

/-! ## The prefixes of a history -/

/-- The prefix of an exploration is the shorter exploration. -/
theorem take_explore : ∀ {s t : ℕ}, s ≤ t → (explore next π t).take s = explore next π s
  | s, 0, h => by
    rw [Nat.le_zero.1 h]
    rfl
  | s, t + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [explore, List.take_append_of_le_length (by rw [length_explore]; omega),
        take_explore (Nat.le_of_lt_succ h)]
    · exact List.take_of_length_le (by rw [length_explore])

/-- The pair recorded at step `s` of a longer exploration. -/
theorem getElem?_explore : ∀ {s t : ℕ}, s < t →
    (explore next π t)[s]? = some (next (explore next π s), π (next (explore next π s)))
  | s, t + 1, h => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | rfl
    · rw [explore, List.getElem?_append_left (by rw [length_explore]; exact h')]
      exact getElem?_explore h'
    · rw [explore, List.getElem?_append_right (by rw [length_explore]), length_explore,
        Nat.sub_self]
      rfl

/-- A pair of a shorter exploration is a pair of a longer one. -/
theorem mem_explore_mono {pair : Point × Point} :
    ∀ {s t : ℕ}, s ≤ t → pair ∈ explore next π s → pair ∈ explore next π t
  | _, 0, h, hmem => by
    rw [Nat.le_zero.1 h] at hmem
    exact hmem
  | s, t + 1, h, hmem => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [explore]
      exact List.mem_append_left _ (mem_explore_mono (Nat.le_of_lt_succ h) hmem)
    · exact hmem

/-- **A hit at step `s`, read off a history** longer than `s`: the input of step `s` was fresh
and its image, the second component of the pair recorded at `s`, lies in the target of the
prefix. -/
def HitsAtIn (target : List (Point × Point) → Finset Point) (s : ℕ)
    (history : List (Point × Point)) : Prop :=
  next (history.take s) ∉ inputs (history.take s) ∧
    ∃ pair, history[s]? = some pair ∧ pair.2 ∈ target (history.take s)

theorem hitsAt_iff_hitsAtIn (target : List (Point × Point) → Finset Point) {s t : ℕ}
    (h : s < t) : HitsAt next target s π ↔ HitsAtIn next target s (explore next π t) := by
  rw [HitsAtIn, HitsAt, take_explore next π h.le, getElem?_explore next π h]
  constructor
  · rintro ⟨hfresh, hmem⟩
    exact ⟨hfresh, _, rfl, hmem⟩
  · rintro ⟨hfresh, pair, hpair, hmem⟩
    rw [Option.some_inj] at hpair
    rw [← hpair] at hmem
    exact ⟨hfresh, hmem⟩

/-! ## The restricted count -/

open scoped Classical in
/-- **The permutations hitting at step `t` whose history satisfies a predicate** number at most
`bound / (N - t)` times the permutations whose history satisfies it. -/
theorem card_hitsAt_filter_mul_le (target : List (Point × Point) → Finset Point)
    (P : List (Point × Point) → Prop) (t bound : ℕ)
    (hbound : ∀ history : List (Point × Point), history.length = t → #(target history) ≤ bound) :
    #(univ.filter fun π ↦ HitsAt next target t π ∧ P (explore next π t)) *
        (Fintype.card Point - t) ≤
      #(univ.filter fun π : Equiv.Perm Point ↦ P (explore next π t)) * bound := by
  have hfiber : ∀ history : List (Point × Point),
      #((univ.filter fun π ↦ HitsAt next target t π).filter fun π ↦ explore next π t = history) *
          (Fintype.card Point - t) ≤
        #(univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history) * bound := by
    intro history
    by_cases hlength : history.length = t
    · by_cases hfresh : next history ∈ inputs history
      · have hempty : ((univ.filter fun π ↦ HitsAt next target t π).filter
            fun π ↦ explore next π t = history) = ∅ := by
          rw [filter_eq_empty_iff]
          intro π hπ hhistory
          rw [mem_filter] at hπ
          exact hπ.2.1 (hhistory ▸ hfresh)
        rw [hempty, card_empty, zero_mul]
        exact Nat.zero_le _
      · have key := card_filter_image_mem_mul_le
          (univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history) (inputs history)
          hfresh (fun _ ↦ target history) bound
          (fun π hπ σ hσ ↦ by
            rw [mem_filter] at hπ ⊢
            refine ⟨mem_univ _, ?_⟩
            rw [← hπ.2]
            exact explore_eq_of_agree next t fun x hx ↦ hσ x (hπ.2 ▸ hx))
          (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ hbound history hlength)
        have heq : ((univ.filter fun π ↦ HitsAt next target t π).filter
            fun π ↦ explore next π t = history) =
            (univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history).filter
              fun π ↦ π (next history) ∈ target history := by
          ext π
          rw [mem_filter, mem_filter, mem_filter, mem_filter]
          constructor
          · intro h
            obtain ⟨⟨_, hhit⟩, hhistory⟩ := h
            obtain ⟨_, hmem⟩ := hhit
            rw [hhistory] at hmem
            exact ⟨⟨mem_univ _, hhistory⟩, hmem⟩
          · intro h
            obtain ⟨⟨_, hhistory⟩, hmem⟩ := h
            refine ⟨⟨mem_univ _, ?_, ?_⟩, hhistory⟩
            · rw [hhistory]
              exact hfresh
            · rw [hhistory]
              exact hmem
        rw [heq]
        refine le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left ?_ _)) key
        exact (card_inputs_le history).trans hlength.le
    · have hempty : (univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history) = ∅ := by
        rw [filter_eq_empty_iff]
        intro π _ hhistory
        exact hlength (hhistory ▸ length_explore next π t)
      have hsub : ((univ.filter fun π ↦ HitsAt next target t π).filter
          fun π ↦ explore next π t = history) ⊆
          univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history := by
        intro π hπ
        rw [mem_filter] at hπ ⊢
        exact ⟨mem_univ _, hπ.2⟩
      have hzero := card_le_card hsub
      rw [hempty, card_empty] at hzero
      rw [Nat.le_zero.1 hzero, hempty, card_empty, zero_mul, zero_mul]
  -- The histories satisfying the predicate.
  set S := (univ.filter fun π : Equiv.Perm Point ↦ P (explore next π t)).image
    fun π ↦ explore next π t with hS
  have hmemS : ∀ π : Equiv.Perm Point, P (explore next π t) → explore next π t ∈ S :=
    fun π hπ ↦ mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hπ⟩)
  have hPS : ∀ history ∈ S, P history := by
    intro history hh
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hh
    exact (mem_filter.1 hσ).2
  have hsum : #(univ.filter fun π : Equiv.Perm Point ↦ P (explore next π t)) =
      ∑ history ∈ S, #(univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history) := by
    rw [card_eq_sum_card_fiberwise (f := fun π ↦ explore next π t) (t := S)
      fun π hπ ↦ hmemS π (mem_filter.1 hπ).2]
    refine sum_congr rfl fun history hh ↦ ?_
    congr 1
    ext π
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hPS history hh, h⟩⟩
  calc #(univ.filter fun π ↦ HitsAt next target t π ∧ P (explore next π t)) *
        (Fintype.card Point - t)
      = (∑ history ∈ S,
          #((univ.filter fun π ↦ HitsAt next target t π ∧ P (explore next π t)).filter
            fun π ↦ explore next π t = history)) * (Fintype.card Point - t) := by
        rw [← card_eq_sum_card_fiberwise fun π hπ ↦ hmemS π (mem_filter.1 hπ).2.2]
    _ ≤ (∑ history ∈ S,
          #((univ.filter fun π ↦ HitsAt next target t π).filter
            fun π ↦ explore next π t = history)) * (Fintype.card Point - t) := by
        refine Nat.mul_le_mul_right _ (sum_le_sum fun history _ ↦ card_le_card ?_)
        intro π hπ
        rw [mem_filter, mem_filter] at hπ ⊢
        exact ⟨⟨hπ.1.1, hπ.1.2.1⟩, hπ.2⟩
    _ = ∑ history ∈ S,
          #((univ.filter fun π ↦ HitsAt next target t π).filter
            fun π ↦ explore next π t = history) * (Fintype.card Point - t) := sum_mul _ _ _
    _ ≤ ∑ history ∈ S,
          #(univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history) * bound :=
        sum_le_sum fun history _ ↦ hfiber history
    _ = (∑ history ∈ S,
          #(univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history)) * bound :=
        (sum_mul _ _ _).symm
    _ = #(univ.filter fun π : Equiv.Perm Point ↦ P (explore next π t)) * bound := by
        rw [hsum]

/-! ## Two hits -/

/-- **Two hits before `n`**: at two distinct steps, in the two targets. -/
def HitsTwiceBefore (target₁ target₂ : List (Point × Point) → Finset Point) (n : ℕ)
    (π : Equiv.Perm Point) : Prop :=
  ∃ s₁ < n, ∃ s₂ < n, s₁ ≠ s₂ ∧ HitsAt next target₁ s₁ π ∧ HitsAt next target₂ s₂ π

open scoped Classical in
/-- The permutations hitting at an earlier step in one target and at a later step in another
number at most `|Perm| · bound₁ · bound₂ / ((N - s₁) (N - s₂))`. -/
theorem card_hitsAt_hitsAt_mul_le (target₁ target₂ : List (Point × Point) → Finset Point)
    {s₁ s₂ : ℕ} (hlt : s₁ < s₂) (bound₁ bound₂ : ℕ)
    (hbound₁ : ∀ history : List (Point × Point), history.length = s₁ →
      #(target₁ history) ≤ bound₁)
    (hbound₂ : ∀ history : List (Point × Point), history.length = s₂ →
      #(target₂ history) ≤ bound₂) :
    #(univ.filter fun π ↦ HitsAt next target₁ s₁ π ∧ HitsAt next target₂ s₂ π) *
        ((Fintype.card Point - s₂) * (Fintype.card Point - s₁)) ≤
      Fintype.card (Equiv.Perm Point) * (bound₁ * bound₂) := by
  have h₂ := card_hitsAt_filter_mul_le next target₂ (HitsAtIn next target₁ s₁) s₂ bound₂ hbound₂
  have hfilter : (univ.filter fun π ↦ HitsAt next target₂ s₂ π ∧
      HitsAtIn next target₁ s₁ (explore next π s₂)) =
      univ.filter fun π ↦ HitsAt next target₁ s₁ π ∧ HitsAt next target₂ s₂ π := by
    refine filter_congr fun π _ ↦ ?_
    rw [← hitsAt_iff_hitsAtIn next π target₁ hlt, and_comm]
  have hfilter' : (univ.filter fun π : Equiv.Perm Point ↦
      HitsAtIn next target₁ s₁ (explore next π s₂)) =
      univ.filter fun π ↦ HitsAt next target₁ s₁ π :=
    filter_congr fun π _ ↦ (hitsAt_iff_hitsAtIn next π target₁ hlt).symm
  rw [hfilter, hfilter'] at h₂
  have h₁ := card_hitsAt_mul_le next target₁ s₁ bound₁ hbound₁
  calc #(univ.filter fun π ↦ HitsAt next target₁ s₁ π ∧ HitsAt next target₂ s₂ π) *
        ((Fintype.card Point - s₂) * (Fintype.card Point - s₁))
      = #(univ.filter fun π ↦ HitsAt next target₁ s₁ π ∧ HitsAt next target₂ s₂ π) *
          (Fintype.card Point - s₂) * (Fintype.card Point - s₁) := by ring
    _ ≤ #(univ.filter fun π ↦ HitsAt next target₁ s₁ π) * bound₂ * (Fintype.card Point - s₁) :=
        Nat.mul_le_mul_right _ h₂
    _ = #(univ.filter fun π ↦ HitsAt next target₁ s₁ π) * (Fintype.card Point - s₁) * bound₂ := by
        ring
    _ ≤ Fintype.card (Equiv.Perm Point) * bound₁ * bound₂ := Nat.mul_le_mul_right _ h₁
    _ = Fintype.card (Equiv.Perm Point) * (bound₁ * bound₂) := by ring

open scoped Classical in
/-- **The permutations hitting twice before `n`** number at most
`n² · |Perm| · bound₁ · bound₂ / (N - n)²`. -/
theorem card_hitsTwiceBefore_mul_le (target₁ target₂ : List (Point × Point) → Finset Point)
    (n bound₁ bound₂ : ℕ)
    (hbound₁ : ∀ t < n, ∀ history : List (Point × Point), history.length = t →
      #(target₁ history) ≤ bound₁)
    (hbound₂ : ∀ t < n, ∀ history : List (Point × Point), history.length = t →
      #(target₂ history) ≤ bound₂) :
    #(univ.filter fun π : Equiv.Perm Point ↦ HitsTwiceBefore next target₁ target₂ n π) *
        ((Fintype.card Point - n) * (Fintype.card Point - n)) ≤
      n * n * (Fintype.card (Equiv.Perm Point) * (bound₁ * bound₂)) := by
  have hgap : ∀ s < n, Fintype.card Point - n ≤ Fintype.card Point - s :=
    fun s hs ↦ Nat.sub_le_sub_left hs.le _
  -- Each ordered pair of distinct steps.
  have hpair : ∀ pair ∈ range n ×ˢ range n,
      #(univ.filter fun π ↦ pair.1 ≠ pair.2 ∧
          HitsAt next target₁ pair.1 π ∧ HitsAt next target₂ pair.2 π) *
        ((Fintype.card Point - n) * (Fintype.card Point - n)) ≤
      Fintype.card (Equiv.Perm Point) * (bound₁ * bound₂) := by
    rintro ⟨s₁, s₂⟩ hpair
    rw [mem_product, mem_range, mem_range] at hpair
    obtain ⟨hs₁, hs₂⟩ := hpair
    by_cases hne : s₁ ≠ s₂
    · have hfilter : (univ.filter fun π ↦ s₁ ≠ s₂ ∧
          HitsAt next target₁ s₁ π ∧ HitsAt next target₂ s₂ π) =
          univ.filter fun π ↦ HitsAt next target₁ s₁ π ∧ HitsAt next target₂ s₂ π :=
        filter_congr fun π _ ↦ by simp only [hne, ne_eq, not_false_eq_true, true_and]
      rw [hfilter]
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hgap s₂ hs₂) (hgap s₁ hs₁))) ?_
        exact card_hitsAt_hitsAt_mul_le next target₁ target₂ hlt bound₁ bound₂
          (hbound₁ s₁ hs₁) (hbound₂ s₂ hs₂)
      · have h := card_hitsAt_hitsAt_mul_le next target₂ target₁ hgt bound₂ bound₁
          (hbound₂ s₂ hs₂) (hbound₁ s₁ hs₁)
        have hfilter' : (univ.filter fun π ↦ HitsAt next target₂ s₂ π ∧
            HitsAt next target₁ s₁ π) =
            univ.filter fun π ↦ HitsAt next target₁ s₁ π ∧ HitsAt next target₂ s₂ π :=
          filter_congr fun π _ ↦ and_comm
        rw [hfilter', Nat.mul_comm bound₂ bound₁] at h
        refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hgap s₁ hs₁) (hgap s₂ hs₂))) h
    · have hempty : (univ.filter fun π ↦ s₁ ≠ s₂ ∧
          HitsAt next target₁ s₁ π ∧ HitsAt next target₂ s₂ π) = ∅ := by
        rw [filter_eq_empty_iff]
        intro π _ h
        exact hne h.1
      rw [hempty, card_empty, zero_mul]
      exact Nat.zero_le _
  have hunion : (univ.filter fun π : Equiv.Perm Point ↦ HitsTwiceBefore next target₁ target₂ n π) =
      (range n ×ˢ range n).biUnion fun pair ↦ univ.filter fun π ↦ pair.1 ≠ pair.2 ∧
        HitsAt next target₁ pair.1 π ∧ HitsAt next target₂ pair.2 π := by
    ext π
    rw [mem_filter, mem_biUnion]
    simp only [mem_univ, true_and, mem_product, mem_range, Prod.exists, mem_filter]
    constructor
    · rintro ⟨s₁, hs₁, s₂, hs₂, hne, h₁, h₂⟩
      exact ⟨s₁, s₂, ⟨hs₁, hs₂⟩, hne, h₁, h₂⟩
    · rintro ⟨s₁, s₂, ⟨hs₁, hs₂⟩, hne, h₁, h₂⟩
      exact ⟨s₁, hs₁, s₂, hs₂, hne, h₁, h₂⟩
  calc #(univ.filter fun π : Equiv.Perm Point ↦ HitsTwiceBefore next target₁ target₂ n π) *
        ((Fintype.card Point - n) * (Fintype.card Point - n))
      ≤ (∑ pair ∈ range n ×ˢ range n, #(univ.filter fun π ↦ pair.1 ≠ pair.2 ∧
          HitsAt next target₁ pair.1 π ∧ HitsAt next target₂ pair.2 π)) *
          ((Fintype.card Point - n) * (Fintype.card Point - n)) := by
        rw [hunion]
        exact Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ pair ∈ range n ×ˢ range n, #(univ.filter fun π ↦ pair.1 ≠ pair.2 ∧
          HitsAt next target₁ pair.1 π ∧ HitsAt next target₂ pair.2 π) *
          ((Fintype.card Point - n) * (Fintype.card Point - n)) := sum_mul _ _ _
    _ ≤ ∑ _pair ∈ range n ×ˢ range n, Fintype.card (Equiv.Perm Point) * (bound₁ * bound₂) :=
        sum_le_sum hpair
    _ = n * n * (Fintype.card (Equiv.Perm Point) * (bound₁ * bound₂)) := by
        rw [sum_const, card_product, card_range, smul_eq_mul]

end explore

/-! ## Capacity collisions -/

section capacity

variable {Rate Capacity : Type} [Fintype Rate] [Fintype Capacity] [DecidableEq Rate]
  [DecidableEq Capacity] [Zero Capacity]
  (next : List ((Rate × Capacity) × (Rate × Capacity)) → Rate × Capacity)
  (π : Equiv.Perm (Rate × Capacity))
  (target : List ((Rate × Capacity) × (Rate × Capacity)) → Finset (Rate × Capacity))
  (htarget : ∀ history, chainTarget history ⊆ target history)
include htarget

/-- **An explored input whose image has capacity `0` hits.** -/
theorem hitsBefore_of_capacity_zero {x : Rate × Capacity} {n : ℕ}
    (hx : x ∈ inputs (explore next π n)) (h : (π x).2 = 0) : HitsBefore next target n π := by
  classical
  refine hitsBefore_of_mem_inputs_of_forall next π target hx fun history ↦ htarget _ ?_
  rw [chainTarget, mem_filter, InTarget]
  exact ⟨mem_univ _, Or.inl h⟩

/-- **Two distinct explored inputs whose images share a capacity give a hit**: the later one
was fresh when explored and the other's image was in its history. -/
theorem hitsBefore_of_capacity_eq {x y : Rate × Capacity} (hxy : x ≠ y) {n : ℕ}
    (hx : x ∈ inputs (explore next π n)) (hy : y ∈ inputs (explore next π n))
    (h : (π x).2 = (π y).2) : HitsBefore next target n π := by
  classical
  have key : ∀ {x y : Rate × Capacity} {s t : ℕ}, s < t → t < n →
      next (explore next π s) = x → y ∉ inputs (explore next π t) →
      next (explore next π t) = y → (π x).2 = (π y).2 → HitsBefore next target n π := by
    intro x y s t hst ht hxnext hyfresh hynext h
    refine ⟨t, ht, ?_⟩
    rw [HitsAt, hynext]
    refine ⟨hyfresh, htarget _ ?_⟩
    rw [chainTarget, mem_filter, InTarget]
    refine ⟨mem_univ _, Or.inr ⟨(x, π x), ?_, h⟩⟩
    refine mem_explore_mono next π (show s + 1 ≤ t from hst) ?_
    rw [explore, hxnext]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨s, hs, hxfresh, hxnext⟩ := exists_fresh_step_of_mem_inputs next π hx
  obtain ⟨t, ht, hyfresh, hynext⟩ := exists_fresh_step_of_mem_inputs next π hy
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact key hst ht hxnext hyfresh hynext h
  · exact absurd (hxnext.symm.trans hynext) hxy
  · exact key hts hs hynext hxfresh hxnext h.symm

end capacity

end leanSphincs.Quantum
