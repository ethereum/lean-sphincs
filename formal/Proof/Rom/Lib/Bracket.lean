module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The cover-or-near bracket

For `a, g : ι → ℝ` and a finite set `s`, the bracket
`B_s(a, g) = ∏_{c ∈ s} a_c + Σ_{c ∈ s} (∏_{c' ∈ s, c' ≠ c} a_{c'}) (g_c − a_c)`
counts the tuples of `∏_c G_c` with at most one coordinate outside `A_c`, for sets `A_c ⊆ G_c` of sizes `a_c ≤ g_c`
(the padded cover-or-near count `HState.coverNearCount` of `Proof/Rom/Potential/Functionals.lean`). Its properties used
there are:
- `∏ a ≤ B ≤ ∏ g` when `0 ≤ a ≤ g`;
- `B` is monotone along every increase of `a` and `g` that keeps `a ≤ g`;
- the exact count of tuples with at most one coordinate in a disjoint set `O_c` is at most the padded bracket
  (`nearCount_le_nearBracket`).

All follow from the recursion `B_{insert j s} = a_j (B_s − ∏_s a) + g_j ∏_s a` (`nearBracket_insert`).
-/

namespace leanSphincs.Rom

variable {ι : Type*} [DecidableEq ι]

/-- The bracket `∏_s a + Σ_{c ∈ s} (∏_{s ∖ {c}} a) (g_c − a_c)`. -/
noncomputable def nearBracket (s : Finset ι) (a g : ι → ℝ) : ℝ :=
  ∏ c ∈ s, a c + ∑ c ∈ s, (∏ c' ∈ s.erase c, a c') * (g c - a c)

theorem nearBracket_empty (a g : ι → ℝ) : nearBracket ∅ a g = 1 := by
  simp [nearBracket]

/-- The recursion of the bracket: a new coordinate `j` is either inside `A_j` (the bracket over `s`) or the one
coordinate outside it (all others inside). -/
theorem nearBracket_insert {s : Finset ι} {j : ι} (hj : j ∉ s) (a g : ι → ℝ) :
    nearBracket (insert j s) a g = a j * (nearBracket s a g - ∏ c ∈ s, a c) + g j * ∏ c ∈ s, a c := by
  have hsum : ∑ c ∈ s, (∏ c' ∈ (insert j s).erase c, a c') * (g c - a c) =
      a j * ∑ c ∈ s, (∏ c' ∈ s.erase c, a c') * (g c - a c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.erase_insert_of_ne (by rintro rfl; exact hj hc),
      Finset.prod_insert (fun h => hj (Finset.mem_of_mem_erase h))]
    ring
  rw [nearBracket, nearBracket, Finset.prod_insert hj, Finset.sum_insert hj, Finset.erase_insert hj, hsum]
  ring

variable {a g : ι → ℝ}

/-- `∏ a ≤ B` when `0 ≤ a ≤ g`. -/
theorem prod_le_nearBracket (s : Finset ι) (h0 : ∀ c, 0 ≤ a c) (hag : ∀ c, a c ≤ g c) :
    ∏ c ∈ s, a c ≤ nearBracket s a g :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun c _ =>
    mul_nonneg (Finset.prod_nonneg fun c' _ => h0 c') (sub_nonneg.2 (hag c))

/-- `B ≤ ∏ g` when `0 ≤ a ≤ g`. -/
theorem nearBracket_le_prod (s : Finset ι) (h0 : ∀ c, 0 ≤ a c) (hag : ∀ c, a c ≤ g c) :
    nearBracket s a g ≤ ∏ c ∈ s, g c := by
  induction s using Finset.induction_on with
  | empty => simp [nearBracket_empty]
  | insert j s hj ih =>
    have hP := prod_le_nearBracket s h0 hag (g := g)
    have hg0 : 0 ≤ g j := (h0 j).trans (hag j)
    rw [nearBracket_insert hj, Finset.prod_insert hj]
    calc a j * (nearBracket s a g - ∏ c ∈ s, a c) + g j * ∏ c ∈ s, a c
        ≤ g j * (nearBracket s a g - ∏ c ∈ s, a c) + g j * ∏ c ∈ s, a c :=
          add_le_add_left (mul_le_mul_of_nonneg_right (hag j) (sub_nonneg.2 hP)) _
      _ = g j * nearBracket s a g := by ring
      _ ≤ g j * ∏ c ∈ s, g c := mul_le_mul_of_nonneg_left ih hg0

/-- **Monotonicity**: `B` grows when `a` and `g` grow and `a ≤ g` holds before and after. -/
theorem nearBracket_mono (s : Finset ι) {a' g' : ι → ℝ} (h0 : ∀ c, 0 ≤ a c) (ha : ∀ c, a c ≤ a' c)
    (hag : ∀ c, a c ≤ g c) (hg : ∀ c, g c ≤ g' c) (hag' : ∀ c, a' c ≤ g' c) :
    nearBracket s a g ≤ nearBracket s a' g' := by
  induction s using Finset.induction_on with
  | empty => simp [nearBracket_empty]
  | insert j s hj ih =>
    have hP := prod_le_nearBracket s h0 hag (g := g)
    have hP0 : 0 ≤ ∏ c ∈ s, a c := Finset.prod_nonneg fun c _ => h0 c
    have hPP : ∏ c ∈ s, a c ≤ ∏ c ∈ s, a' c := Finset.prod_le_prod₀ (fun c _ => h0 c) fun c _ => ha c
    have ha'0 : 0 ≤ a' j := (h0 j).trans (ha j)
    rw [nearBracket_insert hj, nearBracket_insert hj]
    calc a j * (nearBracket s a g - ∏ c ∈ s, a c) + g j * ∏ c ∈ s, a c
        ≤ a' j * (nearBracket s a g - ∏ c ∈ s, a c) + g' j * ∏ c ∈ s, a c :=
          add_le_add (mul_le_mul_of_nonneg_right (ha j) (sub_nonneg.2 hP)) (mul_le_mul_of_nonneg_right (hg j) hP0)
      _ = a' j * nearBracket s a g + (g' j - a' j) * ∏ c ∈ s, a c := by ring
      _ ≤ a' j * nearBracket s a' g' + (g' j - a' j) * ∏ c ∈ s, a' c :=
          add_le_add (mul_le_mul_of_nonneg_left ih ha'0) (mul_le_mul_of_nonneg_left hPP (sub_nonneg.2 (hag' j)))
      _ = a' j * (nearBracket s a' g' - ∏ c ∈ s, a' c) + g' j * ∏ c ∈ s, a' c := by ring

/-- **The near count**. For sizes `x_c = |A_c|` and `y_c = |O_c|` of disjoint sets (each
`0` or at least `1`), the tuples with at most one coordinate in `O` and the others in `A` number
`∏ x + Σ_c y_c ∏_{c' ≠ c} x_{c'}`, at most the padded bracket with `a = max(1, x)`, `g = max(a, x + y)`. A padded
coordinate (`x_c = 0`, `a_c = 1`) loses at most the one unit it adds to `a_c`. -/
theorem nearCount_le_nearBracket (s : Finset ι) {x y : ι → ℝ} (hx : ∀ c, x c = 0 ∨ 1 ≤ x c)
    (hy : ∀ c, y c = 0 ∨ 1 ≤ y c) :
    ∏ c ∈ s, x c + ∑ c ∈ s, y c * ∏ c' ∈ s.erase c, x c' ≤
      nearBracket s (fun c => max 1 (x c)) (fun c => max (max 1 (x c)) (x c + y c)) := by
  have hx0 : ∀ c, 0 ≤ x c := fun c => (hx c).elim (fun h => h.ge) fun h => zero_le_one.trans h
  have hy0 : ∀ c, 0 ≤ y c := fun c => (hy c).elim (fun h => h.ge) fun h => zero_le_one.trans h
  have ha0 : ∀ c, (0 : ℝ) ≤ max 1 (x c) := fun c => zero_le_one.trans (le_max_left _ _)
  have hag : ∀ c, max 1 (x c) ≤ max (max 1 (x c)) (x c + y c) := fun c => le_max_left _ _
  induction s using Finset.induction_on with
  | empty => simp [nearBracket_empty]
  | insert j s hj ih =>
    have hPs : ∏ c ∈ s, x c ≤ ∏ c ∈ s, max 1 (x c) :=
      Finset.prod_le_prod₀ (fun c _ => hx0 c) fun c _ => le_max_right _ _
    have hP0 : 0 ≤ ∏ c ∈ s, x c := Finset.prod_nonneg fun c _ => hx0 c
    have hB := prod_le_nearBracket s ha0 hag
    have hsum : ∑ c ∈ s, y c * ∏ c' ∈ (insert j s).erase c, x c' =
        x j * ∑ c ∈ s, y c * ∏ c' ∈ s.erase c, x c' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact hj hc),
        Finset.prod_insert (fun h => hj (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.erase_insert hj, hsum, nearBracket_insert hj]
    set L := ∏ c ∈ s, x c + ∑ c ∈ s, y c * ∏ c' ∈ s.erase c, x c'
    set B := nearBracket s (fun c => max 1 (x c)) fun c => max (max 1 (x c)) (x c + y c)
    set Pa := ∏ c ∈ s, max 1 (x c)
    have hL : x j * ∏ c ∈ s, x c + (y j * ∏ c ∈ s, x c + x j * ∑ c ∈ s, y c * ∏ c' ∈ s.erase c, x c') =
        x j * L + y j * ∏ c ∈ s, x c := by ring
    rw [hL]
    have hPa0 : 0 ≤ Pa := hP0.trans hPs
    rcases hx j with h0 | h1
    · have ha : max 1 (x j) = 1 := by rw [h0]; norm_num
      have hg : max (max 1 (x j)) (x j + y j) = max 1 (y j) := by rw [ha, h0, zero_add]
      rw [hg, ha, h0, zero_mul, zero_add, one_mul]
      rcases hy j with hy0' | hy1
      · rw [hy0', zero_mul]
        have : (0 : ℝ) ≤ max 1 0 * Pa := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hPa0
        linarith
      · rw [max_eq_right hy1]
        have := mul_le_mul_of_nonneg_left hPs (hy0 j)
        nlinarith
    · rw [max_eq_right h1, max_eq_right (by linarith [hy0 j] : x j ≤ x j + y j)]
      have := mul_le_mul_of_nonneg_left ih (hx0 j)
      have := mul_le_mul_of_nonneg_left hPs (hy0 j)
      nlinarith

end leanSphincs.Rom
