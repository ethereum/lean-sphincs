module

public import Quantum.SeedStageFraction

@[expose] public section

/-!
# The number of hits of an exploration

Slice S3 of `quantum-security/qrpm-design.md` (§7.5), part 14: the tail of the **number of
hits** of an adaptive exploration of a uniform permutation. `Quantum/SeedStageFraction.lean`
bounds the permutations with *at least one* hit before step `n` (`card_hitsBefore_mul_le`:
`n · bound / (N - n)` of them, `bound` a bound on the target sizes). The seed-fiber condition
of `Quantum/SeedFibers.lean` needs more: the chains of all seeds are explored at once, and a
fiber grows only when a fresh chain lands on a position already taken, so the fibers are bounded
by the number of such hits, which the single-hit count cannot bound. This file proves the
binomial tail: the permutations with at least `M` hits among the steps `n₀ ≤ t < n` number at
most `C(n - n₀, M) · bound^M / (N - n)^M` of all (`card_filter_le_hitCount_mul_le`).

The proof is the swap argument of `card_hitsAt_mul_le`, generalized to an **event closed under
the history** (`card_filter_hitsAt_mul_le`: for a set of permutations determined by their
exploration up to step `t`, the ones hitting at step `t` are at most a `bound / (N - t)`
fraction of the set), applied step by step: the permutations with at least `M + 1` hits before
step `n + 1` either have them before step `n`, or have `M` hits before step `n` and hit at step
`n`, and the set with at least `M` hits before step `n` is closed under the history.

**Status.** This file counts permutations: no security bound is stated. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset

namespace leanSphincs.Quantum

section explore

variable {Point : Type} [Fintype Point] [DecidableEq Point]

/-- An exploration determines its earlier steps. -/
theorem explore_eq_of_explore_eq (next : List (Point × Point) → Point)
    {π σ : Equiv.Perm Point} :
    ∀ {n t : ℕ}, t ≤ n → explore next σ n = explore next π n →
      explore next σ t = explore next π t
  | 0, t, ht, h => by
    rw [Nat.le_zero.1 ht]
    exact h
  | n + 1, t, ht, h => by
    rcases Nat.lt_or_ge t (n + 1) with hlt | hge
    · refine explore_eq_of_explore_eq next (Nat.lt_succ_iff.1 hlt) ?_
      rw [explore, explore] at h
      exact List.append_inj_left' h rfl
    · rw [Nat.le_antisymm ht hge]
      exact h

/-- Whether step `t` hits is determined by the exploration up to step `t + 1`. -/
theorem hitsAt_iff_of_explore_eq (next : List (Point × Point) → Point)
    (target : List (Point × Point) → Finset Point) {π σ : Equiv.Perm Point} (t : ℕ)
    (h : explore next σ (t + 1) = explore next π (t + 1)) :
    HitsAt next target t σ ↔ HitsAt next target t π := by
  have hprefix : explore next σ t = explore next π t :=
    explore_eq_of_explore_eq next (Nat.le_succ t) h
  rw [explore, explore, hprefix] at h
  have hlast := List.singleton_inj.1 (List.append_inj_right h rfl)
  rw [HitsAt, HitsAt, hprefix, (Prod.mk.inj hlast).2]

open scoped Classical in
/-- **The swap argument on an event closed under the history**: for a set of permutations
determined by their exploration up to step `t`, on which the target of the history has at most
`bound` points, the ones hitting at step `t` are at most a `bound / (N - t)` fraction of the
set. -/
theorem card_filter_hitsAt_mul_le (next : List (Point × Point) → Point)
    (target : List (Point × Point) → Finset Point) (t bound : ℕ)
    (event : Finset (Equiv.Perm Point))
    (hevent : ∀ π ∈ event, ∀ σ : Equiv.Perm Point,
      explore next σ t = explore next π t → σ ∈ event)
    (hbound : ∀ π ∈ event, #(target (explore next π t)) ≤ bound) :
    #(event.filter fun π ↦ HitsAt next target t π) * (Fintype.card Point - t) ≤
      #event * bound := by
  have hfiber : ∀ history : List (Point × Point),
      #((event.filter fun π ↦ HitsAt next target t π).filter fun π ↦ explore next π t = history) *
          (Fintype.card Point - t) ≤
        #(event.filter fun π ↦ explore next π t = history) * bound := by
    intro history
    by_cases hlength : history.length = t
    · by_cases hfresh : next history ∈ inputs history
      · have hempty : ((event.filter fun π ↦ HitsAt next target t π).filter
            fun π ↦ explore next π t = history) = ∅ := by
          rw [filter_eq_empty_iff]
          intro π hπ hhistory
          rw [mem_filter] at hπ
          exact hπ.2.1 (hhistory ▸ hfresh)
        rw [hempty, card_empty, zero_mul]
        exact Nat.zero_le _
      · have key := card_filter_image_mem_mul_le
          (event.filter fun π ↦ explore next π t = history) (inputs history)
          hfresh (fun _ ↦ target history) bound
          (fun π hπ σ hσ ↦ by
            rw [mem_filter] at hπ ⊢
            have hexplore : explore next σ t = history := by
              rw [← hπ.2]
              exact explore_eq_of_agree next t fun x hx ↦ hσ x (hπ.2 ▸ hx)
            exact ⟨hevent π hπ.1 σ (hexplore.trans hπ.2.symm), hexplore⟩)
          (fun _ _ _ _ ↦ rfl) (fun π hπ ↦ by
            rw [mem_filter] at hπ
            have h := hbound π hπ.1
            rw [hπ.2] at h
            exact h)
        have heq : ((event.filter fun π ↦ HitsAt next target t π).filter
            fun π ↦ explore next π t = history) =
            (event.filter fun π ↦ explore next π t = history).filter
              fun π ↦ π (next history) ∈ target history := by
          ext π
          rw [mem_filter, mem_filter, mem_filter, mem_filter]
          constructor
          · intro h
            obtain ⟨⟨hπ, hhit⟩, hhistory⟩ := h
            obtain ⟨_, hmem⟩ := hhit
            rw [hhistory] at hmem
            exact ⟨⟨hπ, hhistory⟩, hmem⟩
          · intro h
            obtain ⟨⟨hπ, hhistory⟩, hmem⟩ := h
            refine ⟨⟨hπ, ?_, ?_⟩, hhistory⟩
            · rw [hhistory]
              exact hfresh
            · rw [hhistory]
              exact hmem
        rw [heq]
        refine le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left ?_ _)) key
        exact (card_inputs_le history).trans hlength.le
    · have hempty : (event.filter fun π ↦ explore next π t = history) = ∅ := by
        rw [filter_eq_empty_iff]
        intro π _ hhistory
        exact hlength (hhistory ▸ length_explore next π t)
      have hsub : ((event.filter fun π ↦ HitsAt next target t π).filter
          fun π ↦ explore next π t = history) ⊆
          event.filter fun π ↦ explore next π t = history := by
        intro π hπ
        rw [mem_filter, mem_filter] at hπ
        rw [mem_filter]
        exact ⟨hπ.1.1, hπ.2⟩
      have hzero := card_le_card hsub
      rw [hempty, card_empty] at hzero
      rw [Nat.le_zero.1 hzero, hempty, card_empty, zero_mul, zero_mul]
  have hmaps : ∀ s : Finset (Equiv.Perm Point),
      (s : Set (Equiv.Perm Point)).MapsTo (fun π ↦ explore next π t)
        (univ.image fun π : Equiv.Perm Point ↦ explore next π t) :=
    fun _ π _ ↦ mem_image_of_mem _ (mem_univ π)
  calc #(event.filter fun π ↦ HitsAt next target t π) * (Fintype.card Point - t)
      = (∑ history ∈ univ.image (fun π : Equiv.Perm Point ↦ explore next π t),
          #((event.filter fun π ↦ HitsAt next target t π).filter
            fun π ↦ explore next π t = history)) * (Fintype.card Point - t) := by
        rw [← card_eq_sum_card_fiberwise (hmaps _)]
    _ = ∑ history ∈ univ.image (fun π : Equiv.Perm Point ↦ explore next π t),
          #((event.filter fun π ↦ HitsAt next target t π).filter
            fun π ↦ explore next π t = history) * (Fintype.card Point - t) := sum_mul _ _ _
    _ ≤ ∑ history ∈ univ.image (fun π : Equiv.Perm Point ↦ explore next π t),
          #(event.filter fun π ↦ explore next π t = history) * bound :=
        sum_le_sum fun history _ ↦ hfiber history
    _ = (∑ history ∈ univ.image (fun π : Equiv.Perm Point ↦ explore next π t),
          #(event.filter fun π ↦ explore next π t = history)) * bound :=
        (sum_mul _ _ _).symm
    _ = #event * bound := by
        rw [← card_eq_sum_card_fiberwise (hmaps event)]

/-! ## The number of hits -/

open scoped Classical in
/-- **The number of hits** at the steps `n₀ ≤ t < n`. -/
noncomputable def hitCount (next : List (Point × Point) → Point)
    (target : List (Point × Point) → Finset Point) (n₀ n : ℕ) (π : Equiv.Perm Point) : ℕ :=
  #((Ico n₀ n).filter fun t ↦ HitsAt next target t π)

open scoped Classical in
theorem hitCount_self (next : List (Point × Point) → Point)
    (target : List (Point × Point) → Finset Point) (n₀ : ℕ) (π : Equiv.Perm Point) :
    hitCount next target n₀ n₀ π = 0 := by
  rw [hitCount, Ico_self, filter_empty, card_empty]

open scoped Classical in
/-- One more step adds its hit, if any. -/
theorem hitCount_succ (next : List (Point × Point) → Point)
    (target : List (Point × Point) → Finset Point) {n₀ n : ℕ} (hn : n₀ ≤ n)
    (π : Equiv.Perm Point) :
    hitCount next target n₀ (n + 1) π =
      hitCount next target n₀ n π + if HitsAt next target n π then 1 else 0 := by
  rw [hitCount, hitCount, Nat.Ico_succ_right_eq_insert_Ico hn, filter_insert]
  split_ifs with hhit
  · rw [card_insert_of_notMem fun h ↦ right_notMem_Ico (mem_filter.1 h).1]
  · rw [Nat.add_zero]

open scoped Classical in
/-- The number of hits is determined by the exploration up to step `n`. -/
theorem hitCount_eq_of_explore_eq (next : List (Point × Point) → Point)
    (target : List (Point × Point) → Finset Point) (n₀ n : ℕ) {π σ : Equiv.Perm Point}
    (h : explore next σ n = explore next π n) :
    hitCount next target n₀ n σ = hitCount next target n₀ n π := by
  rw [hitCount, hitCount]
  congr 1
  refine filter_congr fun t ht ↦ ?_
  exact hitsAt_iff_of_explore_eq next target t
    (explore_eq_of_explore_eq next (mem_Ico.1 ht).2 h)

open scoped Classical in
/-- **The binomial tail of the number of hits**: the permutations with at least `M` hits among
the steps `n₀ ≤ t < n` number at most `C(n - n₀, M) · bound^M / (N - n)^M` of all, `bound` a
bound on the target sizes. -/
theorem card_filter_le_hitCount_mul_le (next : List (Point × Point) → Point)
    (target : List (Point × Point) → Finset Point) (n₀ bound : ℕ)
    (hbound : ∀ history : List (Point × Point), #(target history) ≤ bound) :
    ∀ n : ℕ, n₀ ≤ n → ∀ M : ℕ,
      #(univ.filter fun π : Equiv.Perm Point ↦ M ≤ hitCount next target n₀ n π) *
          (Fintype.card Point - n) ^ M ≤
        (n - n₀).choose M * (bound ^ M * Fintype.card (Equiv.Perm Point)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro M
    cases M with
    | zero =>
      simp only [Nat.zero_le, pow_zero, Nat.mul_one, Nat.sub_self, Nat.choose_zero_right,
        Nat.one_mul, filter_true, card_univ, le_refl]
    | succ M =>
      have hempty : (univ.filter fun π : Equiv.Perm Point ↦
          M + 1 ≤ hitCount next target n₀ n₀ π) = ∅ := by
        rw [filter_eq_empty_iff]
        intro π _ h
        rw [hitCount_self] at h
        exact absurd h (Nat.not_succ_le_zero M)
      rw [hempty, card_empty, Nat.zero_mul]
      exact Nat.zero_le _
  | succ n hn ih =>
    intro M
    cases M with
    | zero =>
      simp only [Nat.zero_le, pow_zero, Nat.mul_one, Nat.choose_zero_right, Nat.one_mul,
        filter_true, card_univ, le_refl]
    | succ M =>
      -- at least `M + 1` hits before step `n + 1`: either before step `n`, or `M` before and a
      -- hit at step `n`
      have hsub : (univ.filter fun π : Equiv.Perm Point ↦
          M + 1 ≤ hitCount next target n₀ (n + 1) π) ⊆
          (univ.filter fun π : Equiv.Perm Point ↦ M + 1 ≤ hitCount next target n₀ n π) ∪
            ((univ.filter fun π : Equiv.Perm Point ↦ M ≤ hitCount next target n₀ n π).filter
              fun π ↦ HitsAt next target n π) := by
        intro π hπ
        rw [mem_filter, hitCount_succ next target hn] at hπ
        rw [mem_union, mem_filter, mem_filter, mem_filter]
        by_cases hhit : HitsAt next target n π
        · rw [ite_eq_left hhit] at hπ
          exact Or.inr ⟨⟨mem_univ _, by omega⟩, hhit⟩
        · rw [ite_eq_right hhit, Nat.add_zero] at hπ
          exact Or.inl ⟨mem_univ _, hπ.2⟩
      have hclosed : ∀ π ∈ (univ.filter fun π : Equiv.Perm Point ↦
          M ≤ hitCount next target n₀ n π), ∀ σ : Equiv.Perm Point,
          explore next σ n = explore next π n →
            σ ∈ (univ.filter fun π : Equiv.Perm Point ↦ M ≤ hitCount next target n₀ n π) := by
        intro π hπ σ hσ
        rw [mem_filter] at hπ ⊢
        rw [hitCount_eq_of_explore_eq next target n₀ n hσ]
        exact ⟨mem_univ _, hπ.2⟩
      have hstep := card_filter_hitsAt_mul_le next target n bound
        (univ.filter fun π : Equiv.Perm Point ↦ M ≤ hitCount next target n₀ n π) hclosed
        fun π _ ↦ hbound _
      have hgap : Fintype.card Point - (n + 1) ≤ Fintype.card Point - n :=
        Nat.sub_le_sub_left (Nat.le_succ n) _
      have hpow : (Fintype.card Point - (n + 1)) ^ (M + 1) ≤ (Fintype.card Point - n) ^ (M + 1) :=
        Nat.pow_le_pow_left hgap _
      have hpowM : (Fintype.card Point - (n + 1)) ^ M ≤ (Fintype.card Point - n) ^ M :=
        Nat.pow_le_pow_left hgap _
      have h1 : #(univ.filter fun π : Equiv.Perm Point ↦ M + 1 ≤ hitCount next target n₀ n π) *
          (Fintype.card Point - (n + 1)) ^ (M + 1) ≤
          (n - n₀).choose (M + 1) * (bound ^ (M + 1) * Fintype.card (Equiv.Perm Point)) :=
        (Nat.mul_le_mul_left _ hpow).trans (ih (M + 1))
      have h2 : #((univ.filter fun π : Equiv.Perm Point ↦ M ≤ hitCount next target n₀ n π).filter
          fun π ↦ HitsAt next target n π) * (Fintype.card Point - (n + 1)) ^ (M + 1) ≤
          (n - n₀).choose M * (bound ^ (M + 1) * Fintype.card (Equiv.Perm Point)) := by
        calc #((univ.filter fun π : Equiv.Perm Point ↦ M ≤ hitCount next target n₀ n π).filter
              fun π ↦ HitsAt next target n π) * (Fintype.card Point - (n + 1)) ^ (M + 1)
            = #((univ.filter fun π : Equiv.Perm Point ↦ M ≤ hitCount next target n₀ n π).filter
                fun π ↦ HitsAt next target n π) * (Fintype.card Point - (n + 1)) *
                (Fintype.card Point - (n + 1)) ^ M := by
              rw [pow_succ, Nat.mul_assoc, Nat.mul_comm ((Fintype.card Point - (n + 1)) ^ M),
                ← Nat.mul_assoc]
          _ ≤ #((univ.filter fun π : Equiv.Perm Point ↦ M ≤ hitCount next target n₀ n π).filter
                fun π ↦ HitsAt next target n π) * (Fintype.card Point - n) *
                (Fintype.card Point - n) ^ M :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hgap) hpowM
          _ ≤ #(univ.filter fun π : Equiv.Perm Point ↦ M ≤ hitCount next target n₀ n π) * bound *
                (Fintype.card Point - n) ^ M := Nat.mul_le_mul_right _ hstep
          _ = bound * (#(univ.filter fun π : Equiv.Perm Point ↦ M ≤ hitCount next target n₀ n π) *
                (Fintype.card Point - n) ^ M) := by ring
          _ ≤ bound * ((n - n₀).choose M * (bound ^ M * Fintype.card (Equiv.Perm Point))) :=
              Nat.mul_le_mul_left _ (ih M)
          _ = (n - n₀).choose M * (bound ^ (M + 1) * Fintype.card (Equiv.Perm Point)) := by ring
      calc #(univ.filter fun π : Equiv.Perm Point ↦ M + 1 ≤ hitCount next target n₀ (n + 1) π) *
            (Fintype.card Point - (n + 1)) ^ (M + 1)
          ≤ (#(univ.filter fun π : Equiv.Perm Point ↦ M + 1 ≤ hitCount next target n₀ n π) +
              #((univ.filter fun π : Equiv.Perm Point ↦ M ≤ hitCount next target n₀ n π).filter
                fun π ↦ HitsAt next target n π)) * (Fintype.card Point - (n + 1)) ^ (M + 1) :=
            Nat.mul_le_mul_right _ ((card_le_card hsub).trans (card_union_le _ _))
        _ = #(univ.filter fun π : Equiv.Perm Point ↦ M + 1 ≤ hitCount next target n₀ n π) *
              (Fintype.card Point - (n + 1)) ^ (M + 1) +
              #((univ.filter fun π : Equiv.Perm Point ↦ M ≤ hitCount next target n₀ n π).filter
                fun π ↦ HitsAt next target n π) * (Fintype.card Point - (n + 1)) ^ (M + 1) :=
            Nat.add_mul _ _ _
        _ ≤ (n - n₀).choose (M + 1) * (bound ^ (M + 1) * Fintype.card (Equiv.Perm Point)) +
              (n - n₀).choose M * (bound ^ (M + 1) * Fintype.card (Equiv.Perm Point)) :=
            Nat.add_le_add h1 h2
        _ = (n + 1 - n₀).choose (M + 1) * (bound ^ (M + 1) * Fintype.card (Equiv.Perm Point)) := by
            rw [show n + 1 - n₀ = (n - n₀) + 1 by omega, Nat.choose_succ_succ', ← Nat.add_mul,
              Nat.add_comm]

end explore

end leanSphincs.Quantum
