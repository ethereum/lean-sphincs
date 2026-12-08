module

public import leanSphincs.Quantum.SpongeDatabase
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniformly random permutation is good except with small probability

Slice T2 of `quantum-security/qrpm-design.md` (§3.2, §3.3). Section 5.3 of Alagic, Carolan,
Majenz and Tokat, *The Sponge is Quantum Indifferentiable* (ePrint 2025/731) conditions on the
permutation `π` of the sponge being good (`GoodPermutation`, Definition 5.8). This file bounds
the fraction of the permutations of `Rate × Capacity` that are not `GoodPermutation π (3 * s)`
by elementary union bounds, so that the later slices may condition on a good `π` at this cost.

**The method.** The images of `s` distinct points under a uniform permutation of `N` points are
`s` distinct uniform points; the probability that all land in a set of `m` points is
`m.descFactorial s / N.descFactorial s ≤ (m / N) ^ s`. The swap argument
`card_filter_image_mem_mul_le` makes this exact for finite sets: given the images of a set of
`pinned` points, the image of one more point is spread evenly over the `N - |pinned|` unused
points.

* `card_filter_image_mem_mul_le`: the swap argument.
* `card_filter_le_card_le`, `card_filter_le_card_div_le`: at least `s` points of `source` sent
  into `target`.
* `rateCount_tail`, `pairCount_tail`: the two conditions of `GoodPermutation`, for fixed rates.
* `prob_not_goodPermutation_le`: **the union bound over all rates.** With `N = |Rate| |Capacity|`,
  a uniform permutation is `GoodPermutation π (3 * s)` except with probability at most

  ```
  |Rate|² C(|Capacity|, s) (|Capacity| / N) ^ s
    + |Rate|² |Capacity| C(|Capacity|, s) (|Capacity| / (N - 2 s)) ^ s.
  ```

For Keccak, `N = 2 ^ 1600` and `|Capacity| = 2 ^ 1088`, so with `s` in the hundreds the
probability is far below any term of the eventual bound. Nothing in this file depends on the
scheme.
-/

namespace leanSphincs.Quantum

open Finset

/-! ## Permutations of a finite type -/

section Perm

variable {Point : Type} [Fintype Point] [DecidableEq Point]

/-- **The swap argument.** If an event `event` and a target set `target π` only depend on the
images of the points of `pinned`, then the image of a point `point ∉ pinned` lies in the target
for at most a fraction `targetBound / (N - |pinned|)` of `event`, where `targetBound` bounds the
target sizes. The injection `(π, y) ↦ (swap (π point) y * π, π point)`, from the pairs of a
permutation in the event and an unused point `y` to the pairs of a permutation in the event and
a point of its target, proves it. -/
theorem card_filter_image_mem_mul_le (event : Finset (Equiv.Perm Point)) (pinned : Finset Point)
    {point : Point} (hpoint : point ∉ pinned) (target : Equiv.Perm Point → Finset Point)
    (targetBound : ℕ)
    (hevent : ∀ π ∈ event, ∀ σ : Equiv.Perm Point, (∀ t ∈ pinned, σ t = π t) → σ ∈ event)
    (htarget : ∀ π ∈ event, ∀ σ : Equiv.Perm Point, (∀ t ∈ pinned, σ t = π t) → target σ = target π)
    (hbound : ∀ π ∈ event, #(target π) ≤ targetBound) :
    #(event.filter fun π ↦ π point ∈ target π) * (Fintype.card Point - #pinned) ≤
      #event * targetBound := by
  have hsource : #((event.filter fun π ↦ π point ∈ target π).sigma fun π ↦ univ \ pinned.image π) =
      #(event.filter fun π ↦ π point ∈ target π) * (Fintype.card Point - #pinned) := by
    rw [card_sigma, sum_const_nat]
    intro π _
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_image_of_injective _ π.injective]
  have htargets : #(event.sigma target) ≤ #event * targetBound := by
    rw [card_sigma]
    simpa using sum_le_card_nsmul _ _ _ hbound
  rw [← hsource]
  refine le_trans (card_le_card_of_injOn
    (fun pair ↦ (⟨Equiv.swap (pair.1 point) pair.2 * pair.1, pair.1 point⟩ :
      (_ : Equiv.Perm Point) × Point)) ?_ ?_) htargets
  · rintro ⟨π, y⟩ hpair
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, Set.mem_ofPred_eq, coe_sdiff, coe_univ,
      coe_image, Set.mem_sdiff, Set.mem_univ, Set.mem_image, mem_coe, true_and] at hpair ⊢
    obtain ⟨⟨hπ, hpoint'⟩, hy⟩ := hpair
    have hfix : ∀ t ∈ pinned, (Equiv.swap (π point) y * π) t = π t := by
      intro t ht
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      · intro h
        rw [← π.injective h] at hpoint
        exact hpoint ht
      · exact fun h ↦ hy ⟨t, ht, h⟩
    exact ⟨hevent π hπ _ hfix, (htarget π hπ _ hfix) ▸ hpoint'⟩
  · rintro ⟨π, y⟩ _ ⟨π', y'⟩ _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, h2⟩ := h
    have hy : y = y' := by
      have := congrArg (· point) h1
      simpa [Equiv.Perm.mul_apply, h2] using this
    subst hy
    rw [h2] at h1
    rw [mul_left_cancel h1]

/-- The permutations sending every point of `pinned` into `target`, counted against `N!`: their
number times `N.descFactorial |pinned|` is at most `N! * |target|.descFactorial |pinned|`. -/
theorem card_forall_mem_mul_descFactorial_le (target pinned : Finset Point) :
    #(univ.filter fun π : Equiv.Perm Point ↦ ∀ t ∈ pinned, π t ∈ target) *
        (Fintype.card Point).descFactorial #pinned ≤
      (Fintype.card Point).factorial * (#target).descFactorial #pinned := by
  induction pinned using Finset.induction_on with
  | empty => simp [Fintype.card_perm]
  | insert point pinned hpoint ih =>
    rw [card_insert_of_notMem hpoint, Nat.descFactorial_succ, Nat.descFactorial_succ]
    have key := card_filter_image_mem_mul_le
      (univ.filter fun π : Equiv.Perm Point ↦ ∀ t ∈ pinned, π t ∈ target) pinned hpoint
      (fun π ↦ target \ pinned.image π) (#target - #pinned) ?_ ?_ ?_
    · have hsub : (univ.filter fun π : Equiv.Perm Point ↦ ∀ t ∈ insert point pinned, π t ∈ target) ⊆
          (univ.filter fun π : Equiv.Perm Point ↦ ∀ t ∈ pinned, π t ∈ target).filter
            fun π ↦ π point ∈ target \ pinned.image π := by
        intro π hπ
        simp only [mem_filter, mem_univ, true_and, forall_mem_insert, mem_sdiff, mem_image]
          at hπ ⊢
        refine ⟨hπ.2, hπ.1, fun ⟨t, ht, h⟩ ↦ hpoint ?_⟩
        rw [← π.injective h]
        exact ht
      calc _ = #(univ.filter fun π : Equiv.Perm Point ↦ ∀ t ∈ insert point pinned, π t ∈ target) *
              (Fintype.card Point - #pinned) * (Fintype.card Point).descFactorial #pinned := by
            ring
        _ ≤ #((univ.filter fun π : Equiv.Perm Point ↦ ∀ t ∈ pinned, π t ∈ target).filter
              fun π : Equiv.Perm Point ↦ π point ∈ target \ pinned.image π) *
              (Fintype.card Point - #pinned) * (Fintype.card Point).descFactorial #pinned := by
          gcongr
        _ ≤ #(univ.filter fun π : Equiv.Perm Point ↦ ∀ t ∈ pinned, π t ∈ target) *
              (#target - #pinned) * (Fintype.card Point).descFactorial #pinned :=
          Nat.mul_le_mul_right _ key
        _ = #(univ.filter fun π : Equiv.Perm Point ↦ ∀ t ∈ pinned, π t ∈ target) *
              (Fintype.card Point).descFactorial #pinned * (#target - #pinned) := by ring
        _ ≤ (Fintype.card Point).factorial * (#target).descFactorial #pinned *
              (#target - #pinned) := by gcongr
        _ = _ := by ring
    · intro π hπ σ hσ
      simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      intro t ht
      rw [hσ t ht]
      exact hπ t ht
    · intro π _ σ hσ
      exact congrArg (target \ ·) (image_congr fun t ht ↦ hσ t ht)
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ
      have hsub : pinned.image π ⊆ target := by
        intro b hb
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hb
        exact hπ t ht
      rw [card_sdiff_of_subset hsub, card_image_of_injective _ π.injective]

/-- The permutations sending at least `s` points of `source` into `target` number at most
`|source|.choose s * |target|.descFactorial s * (N - s)!`. -/
theorem card_filter_le_card_le (source target : Finset Point) (s : ℕ) :
    #(univ.filter fun π : Equiv.Perm Point ↦ s ≤ #(source.filter (π · ∈ target))) ≤
      (#source).choose s * (#target).descFactorial s * (Fintype.card Point - s).factorial := by
  have hsub : (univ.filter fun π : Equiv.Perm Point ↦ s ≤ #(source.filter (π · ∈ target))) ⊆
      (source.powersetCard s).biUnion fun pinned ↦
        univ.filter fun π ↦ ∀ t ∈ pinned, π t ∈ target := by
    intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ
    obtain ⟨pinned, hpinned, hcard⟩ := exists_subset_card_eq hπ
    simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
    exact ⟨pinned, ⟨hpinned.trans (filter_subset _ _), hcard⟩,
      fun t ht ↦ (mem_filter.1 (hpinned ht)).2⟩
  refine (card_le_card hsub).trans ?_
  rw [← card_powersetCard s source, mul_assoc]
  refine card_biUnion_le_card_mul _ _ _ fun pinned hpinned ↦ ?_
  obtain ⟨-, rfl⟩ := mem_powersetCard.1 hpinned
  have hN : #pinned ≤ Fintype.card Point := card_le_univ pinned
  have key := card_forall_mem_mul_descFactorial_le target pinned
  rw [← Nat.factorial_mul_descFactorial hN] at key
  refine le_of_mul_le_mul_right ?_ (Nat.descFactorial_pos.2 hN)
  calc _ ≤ (Fintype.card Point - #pinned).factorial * (Fintype.card Point).descFactorial #pinned *
          (#target).descFactorial #pinned := key
    _ = _ := by ring

/-- `b.descFactorial k / n.descFactorial k ≤ (b / n) ^ k` for `b ≤ n`, cleared of
denominators. -/
theorem descFactorial_mul_pow_le {b n : ℕ} (h : b ≤ n) :
    ∀ k : ℕ, b.descFactorial k * n ^ k ≤ b ^ k * n.descFactorial k
  | 0 => by simp
  | k + 1 => by
    have hk : (b - k) * n ≤ b * (n - k) := by
      rcases le_total k b with hkb | hbk
      · rw [Nat.sub_mul, Nat.mul_sub]
        exact Nat.sub_le_sub_left (by rw [mul_comm]; exact Nat.mul_le_mul_left _ h) _
      · simp [Nat.sub_eq_zero_of_le hbk]
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    calc (b - k) * b.descFactorial k * n ^ (k + 1)
        = (b.descFactorial k * n ^ k) * ((b - k) * n) := by ring
      _ ≤ (b ^ k * n.descFactorial k) * (b * (n - k)) :=
          Nat.mul_le_mul (descFactorial_mul_pow_le h k) hk
      _ = _ := by ring

/-- The fraction of permutations sending at least `s` points of `source` into `target` is at
most `|source|.choose s * (|target| / N) ^ s`. -/
theorem card_filter_le_card_div_le (source target : Finset Point) (s : ℕ) :
    (#(univ.filter fun π : Equiv.Perm Point ↦ s ≤ #(source.filter (π · ∈ target))) : ℝ) /
        Fintype.card (Equiv.Perm Point) ≤
      (#source).choose s * ((#target : ℝ) / Fintype.card Point) ^ s := by
  by_cases hs : s ≤ Fintype.card Point
  · have hNs : (0 : ℝ) < (Fintype.card Point : ℝ) ^ s := by
      rcases Nat.eq_zero_or_pos (Fintype.card Point) with h | h
      · rw [show s = 0 by omega, pow_zero]
        exact one_pos
      · positivity
    rw [Fintype.card_perm, div_pow, ← mul_div_assoc,
      div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos _) hNs]
    have h1 := card_filter_le_card_le source target s
    have h2 := descFactorial_mul_pow_le (card_le_univ target) s
    have hN := Nat.factorial_mul_descFactorial hs
    have key : #(univ.filter fun π : Equiv.Perm Point ↦ s ≤ #(source.filter (π · ∈ target))) *
        Fintype.card Point ^ s ≤
          (#source).choose s * #target ^ s * (Fintype.card Point).factorial :=
      calc _ ≤ (#source).choose s * (#target).descFactorial s *
            (Fintype.card Point - s).factorial * Fintype.card Point ^ s := by gcongr
        _ = (#source).choose s * (Fintype.card Point - s).factorial *
            ((#target).descFactorial s * Fintype.card Point ^ s) := by ring
        _ ≤ (#source).choose s * (Fintype.card Point - s).factorial *
            (#target ^ s * (Fintype.card Point).descFactorial s) := by gcongr
        _ = (#source).choose s * #target ^ s *
            ((Fintype.card Point - s).factorial * (Fintype.card Point).descFactorial s) := by
          ring
        _ = _ := by rw [hN]
    exact_mod_cast key
  · have hempty :
        (univ.filter fun π : Equiv.Perm Point ↦ s ≤ #(source.filter (π · ∈ target))) = ∅ := by
      refine filter_false_of_mem fun π _ h ↦ hs ?_
      exact h.trans ((card_le_univ _))
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    positivity

end Perm

/-! ## Permutations of the sponge state -/

section Sponge

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Capacity]

omit [DecidableEq Capacity] [AddCommGroup Capacity] in
/-- A rate's row `{rate} × Capacity` has `|Capacity|` points. -/
theorem card_filter_fst_eq (rate : Rate) :
    #(univ.filter fun state : Rate × Capacity ↦ state.1 = rate) = Fintype.card Capacity := by
  rw [show (univ.filter fun state : Rate × Capacity ↦ state.1 = rate) =
      univ.map (Function.Embedding.sectR rate Capacity) by
    ext ⟨a, b⟩
    simp [eq_comm], card_map, card_univ]

omit [AddCommGroup Capacity] in
/-- The fraction of permutations sending at least `s` points of the row of `rate` into the row
of `rate'`. -/
theorem rateCount_tail (rate rate' : Rate) (s : ℕ) :
    (#(univ.filter fun π : Equiv.Perm (Rate × Capacity) ↦ s ≤ rateCount π rate rate') : ℝ) /
        Fintype.card (Equiv.Perm (Rate × Capacity)) ≤
      (Fintype.card Capacity).choose s *
        ((Fintype.card Capacity : ℝ) / (Fintype.card Rate * Fintype.card Capacity)) ^ s := by
  have hrate : ∀ π : Equiv.Perm (Rate × Capacity), rateCount π rate rate' =
      #((univ.map (Function.Embedding.sectR rate Capacity)).filter
        (π · ∈ univ.filter fun state : Rate × Capacity ↦ state.1 = rate')) := by
    intro π
    rw [filter_map, card_map]
    simp [rateCount]
  have := card_filter_le_card_div_le (univ.map (Function.Embedding.sectR rate Capacity))
    (univ.filter fun state : Rate × Capacity ↦ state.1 = rate') s
  simp only [card_map, card_univ, card_filter_fst_eq, Fintype.card_prod, ← hrate] at this
  exact_mod_cast this

omit [Fintype Capacity] in
/-- Greedy extraction: any finite set `whole` of capacities has a subset `separated` with
`|whole| ≤ 3 |separated|` none of whose distinct members differ by `shift`. -/
theorem exists_subset_sep (shift : Capacity) : ∀ (n : ℕ) (whole : Finset Capacity), #whole ≤ n →
    ∃ separated ⊆ whole, #whole ≤ 3 * #separated ∧
      ∀ v ∈ separated, ∀ v' ∈ separated, v' ≠ v → v' ≠ v + shift
  | 0, whole, h => ⟨∅, empty_subset _, by simpa using h, by simp⟩
  | n + 1, whole, h => by
    rcases whole.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · exact ⟨∅, empty_subset _, by simp, by simp⟩
    have hsub : whole \ {w, w + shift, w - shift} ⊆ whole.erase w := by
      intro x hx
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hx
      exact mem_erase.2 ⟨hx.2.1, hx.1⟩
    have h1 := card_le_card hsub
    have h2 := card_erase_of_mem hw
    have h3 := card_le_card_sdiff_add_card (s := whole) (t := {w, w + shift, w - shift})
    have h4 := card_le_three (a := w) (b := w + shift) (c := w - shift)
    obtain ⟨separated, hsep_sub, hcard, hsep⟩ :=
      exists_subset_sep shift n (whole \ {w, w + shift, w - shift}) (by omega)
    have hw' : w ∉ separated := fun hw' ↦ by simpa using hsep_sub hw'
    refine ⟨insert w separated, insert_subset hw (hsep_sub.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_notMem hw']
      omega
    · intro v hv v' hv' hne
      rw [mem_insert] at hv hv'
      rcases hv with rfl | hv <;> rcases hv' with rfl | hv'
      · exact absurd rfl hne
      · intro h
        have := hsep_sub hv'
        simp [h] at this
      · intro h
        have := hsep_sub hv
        simp [h] at this
      · exact hsep v hv v' hv' hne

/-- For a family `separated` of capacities whose points `(rate, w)` and `(rate', w + shift)` are
pairwise distinct, the permutations giving each pair the same image rate, counted against
`N!`. -/
theorem card_forall_pair_mul_le (rate rate' : Rate) (shift : Capacity)
    (separated : Finset Capacity)
    (hsep : ∀ v ∈ separated, ∀ v' ∈ separated, (rate, v') ≠ (rate', v + shift)) :
    #(univ.filter fun π : Equiv.Perm (Rate × Capacity) ↦
        ∀ w ∈ separated, (π (rate, w)).1 = (π (rate', w + shift)).1) *
        (Fintype.card Rate * Fintype.card Capacity - 2 * #separated) ^ #separated ≤
      (Fintype.card Rate * Fintype.card Capacity).factorial *
        Fintype.card Capacity ^ #separated := by
  induction separated using Finset.induction_on with
  | empty => simp [Fintype.card_perm, Fintype.card_prod]
  | insert v separated hv ih =>
    specialize ih fun a ha b hb ↦ hsep a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    set event := univ.filter fun π : Equiv.Perm (Rate × Capacity) ↦
      ∀ w ∈ separated, (π (rate, w)).1 = (π (rate', w + shift)).1 with hevent
    set pinned : Finset (Rate × Capacity) := insert (rate', v + shift)
      (separated.image (fun w ↦ (rate, w)) ∪ separated.image fun w ↦ (rate', w + shift))
      with hpinned
    have hpoint : (rate, v) ∉ pinned := by
      simp only [hpinned, mem_insert, mem_union, mem_image, not_or, not_exists, not_and]
      refine ⟨hsep v (mem_insert_self _ _) v (mem_insert_self _ _), fun w hw h ↦ hv ?_,
        fun w hw h ↦ hsep w (mem_insert_of_mem hw) v (mem_insert_self _ _) h.symm⟩
      rw [← (Prod.mk.inj h).2]
      exact hw
    have hcard : #pinned ≤ 2 * #separated + 1 := by
      rw [hpinned]
      have := card_union_le (separated.image fun w ↦ (rate, w))
        (separated.image fun w ↦ (rate', w + shift))
      have := card_image_le (s := separated) (f := fun w ↦ (rate, w))
      have := card_image_le (s := separated) (f := fun w ↦ (rate', w + shift))
      have := card_insert_le (rate', v + shift)
        (separated.image (fun w ↦ (rate, w)) ∪ separated.image fun w ↦ (rate', w + shift))
      omega
    have key := card_filter_image_mem_mul_le event pinned hpoint
      (fun π ↦ univ.filter fun state : Rate × Capacity ↦ state.1 = (π (rate', v + shift)).1)
      (Fintype.card Capacity) ?_ ?_ ?_
    · have heq : (univ.filter fun π : Equiv.Perm (Rate × Capacity) ↦
            ∀ w ∈ insert v separated, (π (rate, w)).1 = (π (rate', w + shift)).1) =
          event.filter fun π ↦ π (rate, v) ∈
            univ.filter fun state : Rate × Capacity ↦ state.1 = (π (rate', v + shift)).1 := by
        ext π
        simp only [hevent, mem_filter, mem_univ, true_and, forall_mem_insert]
        exact and_comm
      rw [Fintype.card_prod] at key
      rw [card_insert_of_notMem hv, heq]
      calc _ = #(event.filter fun π ↦ π (rate, v) ∈ univ.filter fun state : Rate × Capacity ↦
              state.1 = (π (rate', v + shift)).1) *
              (Fintype.card Rate * Fintype.card Capacity - 2 * (#separated + 1)) *
              (Fintype.card Rate * Fintype.card Capacity - 2 * (#separated + 1)) ^ #separated := by
            ring
        _ ≤ #(event.filter fun π ↦ π (rate, v) ∈ univ.filter fun state : Rate × Capacity ↦
              state.1 = (π (rate', v + shift)).1) *
              (Fintype.card Rate * Fintype.card Capacity - #pinned) *
              (Fintype.card Rate * Fintype.card Capacity - 2 * #separated) ^ #separated :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
            (Nat.pow_le_pow_left (by omega) _)
        _ ≤ #event * Fintype.card Capacity *
              (Fintype.card Rate * Fintype.card Capacity - 2 * #separated) ^ #separated := by
          gcongr
        _ = (#event * (Fintype.card Rate * Fintype.card Capacity - 2 * #separated) ^ #separated) *
              Fintype.card Capacity := by ring
        _ ≤ (Fintype.card Rate * Fintype.card Capacity).factorial *
              Fintype.card Capacity ^ #separated * Fintype.card Capacity := by gcongr
        _ = _ := by ring
    · intro π hπ σ hσ
      simp only [hevent, mem_filter, mem_univ, true_and] at hπ ⊢
      intro w hw
      rw [hσ (rate, w) (by simp [hpinned, hw]), hσ (rate', w + shift) (by simp [hpinned, hw])]
      exact hπ w hw
    · intro π _ σ hσ
      rw [hσ (rate', v + shift) (mem_insert_self _ _)]
    · intro π _
      rw [card_filter_fst_eq]

/-- The fraction of permutations for which at least `3 s` capacities `w` give `(rate, w)` and
`(rate', w + shift)` the same image rate, for two distinct point families. -/
theorem pairCount_tail (rate rate' : Rate) (shift : Capacity) (hshift : (rate, shift) ≠ (rate', 0))
    {s : ℕ} (hs : 2 * s < Fintype.card Rate * Fintype.card Capacity) :
    (#(univ.filter fun π : Equiv.Perm (Rate × Capacity) ↦
        3 * s ≤ pairCount π rate rate' shift) : ℝ) /
        Fintype.card (Equiv.Perm (Rate × Capacity)) ≤
      (Fintype.card Capacity).choose s *
        ((Fintype.card Capacity : ℝ) /
          (Fintype.card Rate * Fintype.card Capacity - 2 * s)) ^ s := by
  set families := (univ.powersetCard s).filter fun separated : Finset Capacity ↦
    ∀ v ∈ separated, ∀ v' ∈ separated, (rate, v') ≠ (rate', v + shift) with hfamilies
  set event : Finset Capacity → Finset (Equiv.Perm (Rate × Capacity)) := fun separated ↦
    univ.filter fun π ↦ ∀ w ∈ separated, (π (rate, w)).1 = (π (rate', w + shift)).1 with hevent
  have hsub : (univ.filter fun π : Equiv.Perm (Rate × Capacity) ↦
      3 * s ≤ pairCount π rate rate' shift) ⊆ families.biUnion event := by
    intro π hπ
    have h3 : 3 * s ≤ pairCount π rate rate' shift := (mem_filter.1 hπ).2
    unfold pairCount at h3
    obtain ⟨separated, hsep_sub, hcard, hsep⟩ := exists_subset_sep shift _
      (univ.filter fun w ↦ (π (rate, w)).1 = (π (rate', w + shift)).1) le_rfl
    obtain ⟨chosen, hchosen, hchosen_card⟩ :=
      exists_subset_card_eq (s := separated) (n := s) (by omega)
    simp only [hfamilies, hevent, mem_biUnion, mem_filter, mem_powersetCard, mem_univ, true_and,
      subset_univ]
    refine ⟨chosen, ⟨hchosen_card, fun v hv v' hv' h ↦ ?_⟩,
      fun w hw ↦ (mem_filter.1 (hsep_sub (hchosen hw))).2⟩
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    by_cases hvv : v' = v
    · subst hvv
      have hshift0 : shift = 0 := by simpa using h2
      exact hshift (by rw [hshift0])
    · exact hsep v (hchosen hv) v' (hchosen hv') hvv h2
  have hpos : (0 : ℝ) < Fintype.card Rate * Fintype.card Capacity - 2 * s := by
    have : ((2 * s : ℕ) : ℝ) < ((Fintype.card Rate * Fintype.card Capacity : ℕ) : ℝ) := by
      exact_mod_cast hs
    push_cast at this
    linarith
  have hbound : ∀ separated ∈ families, (#(event separated) : ℝ) ≤
      (Fintype.card Rate * Fintype.card Capacity).factorial *
        ((Fintype.card Capacity : ℝ) /
          (Fintype.card Rate * Fintype.card Capacity - 2 * s)) ^ s := by
    intro separated hsep
    simp only [hfamilies, mem_filter, mem_powersetCard] at hsep
    obtain ⟨⟨-, rfl⟩, hsep⟩ := hsep
    have h := card_forall_pair_mul_le rate rate' shift separated hsep
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast [Nat.cast_sub hs.le] at h'
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact h'
  have hfamilies_card : (#families : ℝ) ≤ (Fintype.card Capacity).choose s := by
    have : #families ≤ (Fintype.card Capacity).choose s := by
      refine (card_filter_le _ _).trans ?_
      rw [card_powersetCard, card_univ]
    exact_mod_cast this
  rw [Fintype.card_perm, Fintype.card_prod,
    div_le_iff₀ (by exact_mod_cast Nat.factorial_pos _)]
  calc (#(univ.filter fun π : Equiv.Perm (Rate × Capacity) ↦
          3 * s ≤ pairCount π rate rate' shift) : ℝ)
      ≤ #(families.biUnion event) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ separated ∈ families, (#(event separated) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _separated ∈ families, ((Fintype.card Rate * Fintype.card Capacity).factorial *
          ((Fintype.card Capacity : ℝ) /
            (Fintype.card Rate * Fintype.card Capacity - 2 * s)) ^ s) :=
        sum_le_sum hbound
    _ = #families * ((Fintype.card Rate * Fintype.card Capacity).factorial *
          ((Fintype.card Capacity : ℝ) /
            (Fintype.card Rate * Fintype.card Capacity - 2 * s)) ^ s) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card Capacity).choose s *
          ((Fintype.card Rate * Fintype.card Capacity).factorial *
          ((Fintype.card Capacity : ℝ) /
            (Fintype.card Rate * Fintype.card Capacity - 2 * s)) ^ s) := by
        gcongr
    _ = _ := by ring

/-- `GoodPermutation` is decidable: both of its conditions range over finite types. -/
instance (π : Equiv.Perm (Rate × Capacity)) (bound : ℕ) : Decidable (GoodPermutation π bound) :=
  decidable_of_iff ((∀ rate rate', rateCount π rate rate' ≤ bound) ∧
      ∀ rate rate' shift, (rate, shift) ≠ (rate', 0) → pairCount π rate rate' shift ≤ bound)
    ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.rate, h.pair⟩⟩

/-- **A uniformly random permutation is good except with small probability.** A uniform
permutation of `Rate × Capacity` is `GoodPermutation π (3 * s)` except with probability at most
`|Rate|² C(|Capacity|, s) (|Capacity| / N) ^ s + |Rate|² |Capacity| C(|Capacity|, s)
(|Capacity| / (N - 2 s)) ^ s`, with `N = |Rate| |Capacity|`. -/
theorem prob_not_goodPermutation_le {s : ℕ}
    (hs : 2 * s < Fintype.card Rate * Fintype.card Capacity) :
    (#(univ.filter fun π : Equiv.Perm (Rate × Capacity) ↦ ¬ GoodPermutation π (3 * s)) : ℝ) /
        Fintype.card (Equiv.Perm (Rate × Capacity)) ≤
      (Fintype.card Rate : ℝ) ^ 2 * (Fintype.card Capacity).choose s *
          ((Fintype.card Capacity : ℝ) / (Fintype.card Rate * Fintype.card Capacity)) ^ s +
        (Fintype.card Rate : ℝ) ^ 2 * Fintype.card Capacity * (Fintype.card Capacity).choose s *
          ((Fintype.card Capacity : ℝ) /
            (Fintype.card Rate * Fintype.card Capacity - 2 * s)) ^ s := by
  set rateEvent : Rate × Rate → Finset (Equiv.Perm (Rate × Capacity)) := fun pair ↦
    univ.filter fun π ↦ s ≤ rateCount π pair.1 pair.2 with hrateEvent
  set families := (univ : Finset (Rate × Rate × Capacity)).filter
    fun triple ↦ (triple.1, triple.2.2) ≠ (triple.2.1, 0) with hfamilies
  set pairEvent : Rate × Rate × Capacity → Finset (Equiv.Perm (Rate × Capacity)) := fun triple ↦
    univ.filter fun π ↦ 3 * s ≤ pairCount π triple.1 triple.2.1 triple.2.2 with hpairEvent
  set total := Fintype.card (Equiv.Perm (Rate × Capacity))
  have hsub : (univ.filter fun π : Equiv.Perm (Rate × Capacity) ↦ ¬ GoodPermutation π (3 * s)) ⊆
      (univ : Finset (Rate × Rate)).biUnion rateEvent ∪ families.biUnion pairEvent := by
    intro π hπ
    rw [mem_filter] at hπ
    by_contra hn
    simp only [hrateEvent, hfamilies, hpairEvent, mem_union, mem_biUnion, mem_filter, mem_univ,
      true_and, not_or, not_exists, not_and, not_le] at hn
    exact hπ.2 ⟨fun rate rate' ↦ (hn.1 (rate, rate')).le.trans (by omega),
      fun rate rate' shift hshift ↦ (hn.2 (rate, rate', shift) hshift).le⟩
  have htotal : (0 : ℝ) < total := by exact_mod_cast Fintype.card_pos
  have hpos : (0 : ℝ) < Fintype.card Rate * Fintype.card Capacity - 2 * s := by
    have : ((2 * s : ℕ) : ℝ) < ((Fintype.card Rate * Fintype.card Capacity : ℕ) : ℝ) := by
      exact_mod_cast hs
    push_cast at this
    linarith
  have hfamilies_card : (#families : ℝ) ≤ (Fintype.card Rate : ℝ) ^ 2 * Fintype.card Capacity := by
    have : #families ≤ Fintype.card Rate ^ 2 * Fintype.card Capacity := by
      refine (card_filter_le _ _).trans ?_
      rw [card_univ, Fintype.card_prod, Fintype.card_prod, sq, mul_assoc]
    exact_mod_cast this
  calc (#(univ.filter fun π : Equiv.Perm (Rate × Capacity) ↦ ¬ GoodPermutation π (3 * s)) : ℝ) /
        total
      ≤ (∑ pair, (#(rateEvent pair) : ℝ) + ∑ triple ∈ families, (#(pairEvent triple) : ℝ)) /
          total := by
        gcongr
        have := (card_le_card hsub).trans
          ((card_union_le _ _).trans (add_le_add card_biUnion_le card_biUnion_le))
        exact_mod_cast this
    _ = ∑ pair, (#(rateEvent pair) : ℝ) / total +
          ∑ triple ∈ families, (#(pairEvent triple) : ℝ) / total := by
        rw [add_div, sum_div, sum_div]
    _ ≤ ∑ _pair : Rate × Rate, ((Fintype.card Capacity).choose s *
            ((Fintype.card Capacity : ℝ) / (Fintype.card Rate * Fintype.card Capacity)) ^ s) +
          ∑ _triple ∈ families, ((Fintype.card Capacity).choose s *
            ((Fintype.card Capacity : ℝ) /
              (Fintype.card Rate * Fintype.card Capacity - 2 * s)) ^ s) :=
        add_le_add (sum_le_sum fun pair _ ↦ rateCount_tail pair.1 pair.2 s)
          (sum_le_sum fun triple htriple ↦
            pairCount_tail triple.1 triple.2.1 triple.2.2 (mem_filter.1 htriple).2 hs)
    _ = (Fintype.card Rate : ℝ) ^ 2 * ((Fintype.card Capacity).choose s *
            ((Fintype.card Capacity : ℝ) / (Fintype.card Rate * Fintype.card Capacity)) ^ s) +
          #families * ((Fintype.card Capacity).choose s *
            ((Fintype.card Capacity : ℝ) /
              (Fintype.card Rate * Fintype.card Capacity - 2 * s)) ^ s) := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, Fintype.card_prod]
        push_cast
        ring
    _ ≤ (Fintype.card Rate : ℝ) ^ 2 * ((Fintype.card Capacity).choose s *
            ((Fintype.card Capacity : ℝ) / (Fintype.card Rate * Fintype.card Capacity)) ^ s) +
          (Fintype.card Rate : ℝ) ^ 2 * Fintype.card Capacity * ((Fintype.card Capacity).choose s *
            ((Fintype.card Capacity : ℝ) /
              (Fintype.card Rate * Fintype.card Capacity - 2 * s)) ^ s) := by
        gcongr
    _ = _ := by ring

end Sponge

end leanSphincs.Quantum

end
