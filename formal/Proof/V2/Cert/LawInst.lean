module

public import Proof.V2.Cert.Law
public import Proof.V2.Lib.StochOrder
public import Proof.Generic.Definitions
import Mathlib.Algebra.MvPolynomial.Coeff

@[expose] public section

/-!
# One kept instance: its value law and collision classes (PHASE2-v2 §2.3, §2.4; SOUNDNESS-exactlow §1)

One kept instance opened by `r` signatures holds `r` independent uniform leaf tuples (one leaf per FORS tree).
Its contribution to the padded cover `c` (PHASE1B-v2 §1.4, at `H = 28`, `a = 10`, `k = 16`, `ν = 2^-144`) is
`V = 2^-44 Π_κ d_κ`, `d_κ` the number of distinct leaves opened in tree `κ` (`instValue`). This file has
- the laws: `tuplesLaw r` (the `r` tuples, as a multiset), `valLaw r` (the law of `V` at load `r`) and
  `instData λ` (an instance under Poissonization: `Pois(λ)` tuples);
- the facts the load law uses: the range `0 ≤ V ≤ r^16 2^-44` (`valLaw_support`), the moments
  `E[V] = (E d)^16 2^-44` and `E[V²] = (E d²)^16 2^-88` with `E[d^e] = treeMom r e / 1024^r`
  (`expect_valLaw_id`, `expect_valLaw_sq`; the trees are independent and `P(d = k) = S(r, k)(1024)_k/1024^r`),
  and the class bound `expect_valLaw_le_classes`: for nondecreasing `h`,
  `E[h(V)] ≤ Σ_c P(c) h(v_c)` over `instanceClasses r J` (the patterns `(j₁, j₂)` with multinomial weights,
  folded at `J`), whose weights sum to `2^(160 r)` (`instanceClasses_sum`).
-/

open ENNReal NNReal

namespace leanSphincs.V2

variable [Params]

open Cert

/-! ## The laws of one instance -/

/-- The value `2^-44 Π_κ |{t κ : t ∈ w}|` of one instance whose opened leaf tuples are `w`. -/
noncomputable def instValue (w : Multiset (FTree → FLeaf)) : ℝ :=
  (∏ c : FTree, ((w.map fun t => t c).toFinset.card : ℝ)) / 2 ^ 44

/-- `r` independent uniform leaf tuples, as a multiset. -/
noncomputable def tuplesLaw (r : ℕ) : PMF (Multiset (FTree → FLeaf)) :=
  iidSum r ((unif (FTree → FLeaf)).map fun t => {t})

/-- The law of the value of an instance with load `r`. -/
noncomputable def valLaw (r : ℕ) : PMF ℝ := (tuplesLaw r).map instValue

/-- One instance under Poissonization: `Pois(λ)` independent uniform leaf tuples (PHASE2-v2 §2.2). -/
noncomputable def instData (lam : ℝ≥0) : PMF (Multiset (FTree → FLeaf)) := (poisPMF lam).bind tuplesLaw

theorem tuplesLaw_card (r : ℕ) : ∀ w ∈ (tuplesLaw r).support, Multiset.card w = r := by
  induction r with
  | zero =>
    intro w hw
    rw [tuplesLaw, iidSum_zero, PMF.support_pure, Set.mem_singleton_iff] at hw
    simp [hw]
  | succ r ih =>
    intro w hw
    simp only [tuplesLaw, iidSum_succ, conv, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨a, ⟨t, -, rfl⟩, b, hb, rfl⟩ := hw
    rw [Multiset.card_add, Multiset.card_singleton, ih b hb, add_comm]

namespace InstLaw

/-! ## Sequence averages

`r` independent uniform tuples, as a multiset, are the entries of a uniform sequence `Fin r → α`. -/

/-- The multiset of the entries of a sequence. -/
def seqMS {α : Type} {r : ℕ} (x : Fin r → α) : Multiset α := (List.ofFn x : Multiset α)

theorem seqMS_cons {α : Type} {r : ℕ} (t : α) (x : Fin r → α) :
    seqMS (Fin.cons t x : Fin (r + 1) → α) = t ::ₘ seqMS x := by
  simp [seqMS, List.ofFn_succ]

theorem map_seqMS {α β : Type} {r : ℕ} (f : α → β) (x : Fin r → α) : (seqMS x).map f = seqMS (f ∘ x) := by
  simp [seqMS, List.map_ofFn]

theorem toFinset_seqMS {α : Type} [DecidableEq α] {r : ℕ} (x : Fin r → α) :
    (seqMS x).toFinset = Finset.univ.image x := by
  ext a
  simp [seqMS, List.mem_ofFn]

/-- A sum over sequences of length `r + 1` splits off the first entry. -/
theorem sum_fin_cons {α M : Type} [Fintype α] [AddCommMonoid M] (r : ℕ) (f : (Fin (r + 1) → α) → M) :
    ∑ x, f x = ∑ t : α, ∑ y : Fin r → α, f (Fin.cons t y) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

theorem expect_unif {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞) :
    expect (unif α) f = ∑ a, (Fintype.card α : ℝ≥0∞)⁻¹ * f a := by
  simp only [expect, unif, tsum_fintype, PMF.ofFintype_apply]

/-- The expectation over `r` independent uniform singletons is the average over sequences. -/
theorem expect_iidSum_unif {α : Type} [Fintype α] [Nonempty α] (r : ℕ) (F : Multiset α → ℝ≥0∞) :
    expect (iidSum r ((unif α).map fun t => ({t} : Multiset α))) F =
      (Fintype.card α : ℝ≥0∞)⁻¹ ^ r * ∑ x : Fin r → α, F (seqMS x) := by
  induction r generalizing F with
  | zero => simp [iidSum_zero, expect_pure, seqMS]
  | succ r ih =>
    rw [iidSum_succ, expect_conv, expect_map, expect_unif]
    simp_rw [ih, sum_fin_cons r (fun x => F (seqMS x)), seqMS_cons, Multiset.singleton_add]
    rw [pow_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring

theorem expect_tuplesLaw (r : ℕ) (F : Multiset (FTree → FLeaf) → ℝ≥0∞) :
    expect (tuplesLaw r) F =
      (Fintype.card (FTree → FLeaf) : ℝ≥0∞)⁻¹ ^ r * ∑ x : Fin r → FTree → FLeaf, F (seqMS x) :=
  expect_iidSum_unif r F

/-! ## Distinct counts

`nDist y` is the number of distinct entries of `y : Fin r → Fin n`; exactly `S(r, k) (n)_k` sequences have `k`
distinct entries. -/

/-- The number of distinct entries of a sequence. -/
def nDist {n r : ℕ} (y : Fin r → Fin n) : ℕ := (Finset.univ.image y).card

theorem nDist_le {n r : ℕ} (y : Fin r → Fin n) : nDist y ≤ r :=
  Finset.card_image_le.trans (by simp)

theorem image_fin_cons {n r : ℕ} (t : Fin n) (y : Fin r → Fin n) :
    Finset.univ.image (Fin.cons t y : Fin (r + 1) → Fin n) = insert t (Finset.univ.image y) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Fin.exists_fin_succ, Fin.cons_zero,
    Fin.cons_succ]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h

theorem nDist_cons {n r : ℕ} (t : Fin n) (y : Fin r → Fin n) :
    nDist (Fin.cons t y : Fin (r + 1) → Fin n) = if t ∈ Finset.univ.image y then nDist y else nDist y + 1 := by
  rw [nDist, image_fin_cons, Finset.card_insert_eq_ite]
  rfl

theorem card_filter_mem_univ {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) :
    (Finset.univ.filter fun t => t ∈ s).card = s.card := by
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem card_filter_not_mem_univ {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) :
    (Finset.univ.filter fun t => t ∉ s).card = Fintype.card α - s.card := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun t => t ∈ s)
  rw [card_filter_mem_univ, Finset.card_univ] at this
  omega

/-- The number of sequences `Fin r → Fin n` with exactly `k` distinct entries. -/
theorem card_nDist (n : ℕ) :
    ∀ r k : ℕ, (Finset.univ.filter fun y : Fin r → Fin n => nDist y = k).card = stirling2 r k * falling n k
  | 0, 0 => by simp [nDist, stirling2, falling]
  | 0, k + 1 => by simp [nDist, stirling2]
  | r + 1, k => by
    rw [Finset.card_filter]
    refine (sum_fin_cons r _).trans ?_
    rw [Finset.sum_comm]
    have hy : ∀ y : Fin r → Fin n,
        (∑ t : Fin n, if nDist (Fin.cons t y : Fin (r + 1) → Fin n) = k then 1 else 0) =
          (if nDist y = k then nDist y else 0) + (if nDist y + 1 = k then n - nDist y else 0) := by
      intro y
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t => t ∈ Finset.univ.image y)]
      congr 1
      · rw [Finset.sum_congr rfl fun t ht => by rw [nDist_cons, ite_eq_left (Finset.mem_filter.1 ht).2],
          Finset.sum_const, card_filter_mem_univ, smul_eq_mul]
        split_ifs <;> simp [nDist]
      · rw [Finset.sum_congr rfl fun t ht => by rw [nDist_cons, ite_eq_right (Finset.mem_filter.1 ht).2],
          Finset.sum_const, card_filter_not_mem_univ, smul_eq_mul, Fintype.card_fin]
        split_ifs <;> simp [nDist]
    rw [Finset.sum_congr rfl fun y _ => hy y]
    rcases k with _ | k
    · simp [stirling2]
    · have h1 : ∀ y : Fin r → Fin n, (if nDist y = k + 1 then nDist y else 0) =
          if nDist y = k + 1 then k + 1 else 0 := fun y => by split_ifs with h <;> simp [h]
      have h2 : ∀ y : Fin r → Fin n, (if nDist y + 1 = k + 1 then n - nDist y else 0) =
          if nDist y = k then n - k else 0 := fun y => by
        by_cases h : nDist y = k
        · simp [h]
        · rw [ite_eq_right (by omega), ite_eq_right h]
      simp_rw [h1, h2]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, card_nDist n r (k + 1), card_nDist n r k]
      simp only [stirling2, falling]
      ring

/-- A sum of a function of the distinct count, grouped by its value. -/
theorem sum_nDist (n r : ℕ) (f : ℕ → ℕ) :
    ∑ y : Fin r → Fin n, f (nDist y) = ∑ k ∈ Finset.range (r + 1), stirling2 r k * falling n k * f k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (r + 1)) (g := nDist)
    (fun y _ => Finset.mem_range.2 (Nat.lt_succ_of_le (nDist_le y)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2], Finset.sum_const, card_nDist,
    smul_eq_mul]

theorem list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- `Σ_y (nDist y)^e = treeMom r e` over `y : Fin r → Fin 1024`, for `e ≥ 1`. -/
theorem sum_nDist_pow (n r e : ℕ) (hn : n = 1024) (he : 0 < e) :
    ∑ y : Fin r → Fin n, nDist y ^ e = treeMom r e := by
  subst hn
  rw [sum_nDist 1024 r (· ^ e), treeMom, list_sum_range, Finset.sum_range_succ']
  simp only [zero_pow he.ne', mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ## Tree independence

The `r` tuples of an instance, read tree by tree, are `|FTree|` independent columns. -/

theorem sum_prod_cols {ι β R : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [CommSemiring R] (r : ℕ)
    (g : ι → (Fin r → β) → R) :
    ∑ x : Fin r → ι → β, ∏ c, g c (fun i => x i c) = ∏ c, ∑ y : Fin r → β, g c y := by
  rw [Fintype.prod_sum]
  exact (Equiv.piComm fun (_ : Fin r) (_ : ι) => β).sum_comp (fun z => ∏ c, g c (z c))

theorem instValue_seqMS {r : ℕ} (x : Fin r → FTree → FLeaf) :
    instValue (seqMS x) = (∏ c : FTree, (nDist (fun i => x i c) : ℝ)) / 2 ^ 44 := by
  simp only [instValue, map_seqMS, toFinset_seqMS]
  rfl

/-- The joint moment: `Σ_x Π_κ d_κ^e = (treeMom r e)^16`. -/
theorem sum_prod_nDist_pow (hk : forsTrees = 16) (ha : forsHeight = 10) (r e : ℕ) (he : 0 < e) :
    ∑ x : Fin r → FTree → FLeaf, ∏ c, nDist (fun i => x i c) ^ e = treeMom r e ^ 16 := by
  rw [sum_prod_cols r (fun _ y => nDist y ^ e), Finset.prod_const, Finset.card_univ, Fintype.card_fin, hk,
    sum_nDist_pow _ r e (by rw [ha]; norm_num) he]

theorem card_tuple (hk : forsTrees = 16) (ha : forsHeight = 10) :
    (Fintype.card (FTree → FLeaf) : ℝ≥0∞) = 2 ^ 160 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hk, ha]
  norm_num

/-- `E[V^e] = (treeMom r e)^16 / 2^(160 r + 44 e)`. -/
theorem expect_valLaw_pow (hk : forsTrees = 16) (ha : forsHeight = 10) (r e : ℕ) (he : 0 < e) :
    expect (valLaw r) (fun x => ENNReal.ofReal (x ^ e)) =
      ENNReal.ofReal ((treeMom r e : ℝ) ^ 16 / 2 ^ (160 * r + 44 * e)) := by
  have hv : ∀ x : Fin r → FTree → FLeaf, ENNReal.ofReal (instValue (seqMS x) ^ e) =
      ((∏ c, nDist (fun i => x i c) ^ e : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (44 * e))⁻¹ := by
    intro x
    rw [instValue_seqMS, div_pow, ← Finset.prod_pow, ← pow_mul,
      ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv]
    congr 1
    · rw [show (∏ c : FTree, (nDist (fun i => x i c) : ℝ) ^ e) = ((∏ c, nDist (fun i => x i c) ^ e : ℕ) : ℝ) by
        push_cast; rfl, ENNReal.ofReal_natCast]
    · rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [valLaw, expect_map, expect_tuplesLaw, card_tuple hk ha, Finset.sum_congr rfl fun x _ => hv x,
    ← Finset.sum_mul, ← Nat.cast_sum, sum_prod_nDist_pow hk ha r e he,
    ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv,
    show ((treeMom r e : ℝ) ^ 16) = ((treeMom r e ^ 16 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, pow_add,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ENNReal.inv_pow, ← pow_mul]
  simp only [← ENNReal.inv_pow]
  ring

end InstLaw

open InstLaw

/-! ## Range and moments (PHASE2-v2 §2.4) -/

/-- `0 ≤ V ≤ r^16 2^-44`: at most `r` distinct leaves per tree. -/
theorem valLaw_support (hk : forsTrees = 16) (r : ℕ) :
    ∀ x ∈ (valLaw r).support, 0 ≤ x ∧ x ≤ (r : ℝ) ^ 16 / 2 ^ 44 := by
  intro x hx
  rw [valLaw, PMF.mem_support_map_iff] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  have hc := tuplesLaw_card r w hw
  refine ⟨by unfold instValue; positivity, ?_⟩
  unfold instValue
  refine (div_le_div_iff_of_pos_right (by positivity)).2 ?_
  calc (∏ c : FTree, ((w.map fun t => t c).toFinset.card : ℝ)) ≤ ∏ _c : FTree, (r : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun c _ => by
          exact_mod_cast (Multiset.toFinset_card_le _).trans (by rw [Multiset.card_map, hc])
    _ = (r : ℝ) ^ 16 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hk]

/-- `E[V] = (E d)^16 2^-44` with `E d = treeMom r 1 / 1024^r`. -/
theorem expect_valLaw_id (hk : forsTrees = 16) (ha : forsHeight = 10) (r : ℕ) :
    expect (valLaw r) (fun x => ENNReal.ofReal x) =
      ENNReal.ofReal ((treeMom r 1 : ℝ) ^ 16 / 2 ^ (160 * r + 44)) := by
  simpa only [pow_one, mul_one] using expect_valLaw_pow hk ha r 1 one_pos

/-- `E[V²] = (E d²)^16 2^-88` with `E d² = treeMom r 2 / 1024^r`. -/
theorem expect_valLaw_sq (hk : forsTrees = 16) (ha : forsHeight = 10) (r : ℕ) :
    expect (valLaw r) (fun x => ENNReal.ofReal (x ^ 2)) =
      ENNReal.ofReal ((treeMom r 2 : ℝ) ^ 16 / 2 ^ (160 * r + 88)) := by
  simpa only [show 44 * 2 = 88 by norm_num] using expect_valLaw_pow hk ha r 2 two_pos

namespace InstLaw

/-! ## Categories of one tree

Per tree, the distinct count `d` is in category `0` (`d = r`), `1` (`d = r − 1`) or `2` (`d ≤ r − 2`), valued
`r`, `r − 1`, `r − 2`. -/

theorem stirling2_eq_zero_of_lt : ∀ n k : ℕ, n < k → stirling2 n k = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    simp [stirling2, stirling2_eq_zero_of_lt n (k + 1) (by omega), stirling2_eq_zero_of_lt n k (by omega)]

theorem stirling2_self : ∀ n : ℕ, stirling2 n n = 1
  | 0 => rfl
  | n + 1 => by rw [stirling2, stirling2_eq_zero_of_lt n (n + 1) (by omega), stirling2_self n]; ring

theorem two_mul_stirling2_succ_self : ∀ n : ℕ, 2 * stirling2 (n + 1) n = (n + 1) * n
  | 0 => rfl
  | n + 1 => by
    rw [stirling2, mul_add, two_mul_stirling2_succ_self n, stirling2_self]
    ring

/-- The category of a distinct count `k` at load `r`. -/
def cat (r k : ℕ) : Fin 3 := if k = r then 0 else if k = r - 1 then 1 else 2

/-- The value of a category at load `r`. -/
def vcat (r : ℕ) : Fin 3 → ℕ := ![r, r - 1, r - 2]

theorem le_vcat_cat {r k : ℕ} (hk : k ≤ r) : k ≤ vcat r (cat r k) := by
  unfold cat
  split_ifs with h1 h2
  · simp [vcat, h1]
  · simp [vcat, h2]
  · simp only [vcat, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    omega

/-- The number of sequences `Fin r → Fin n` whose distinct count is in category `a`. -/
def wcat (n r : ℕ) (a : Fin 3) : ℕ := (Finset.univ.filter fun y : Fin r → Fin n => cat r (nDist y) = a).card

theorem wcat_zero (n r : ℕ) : wcat n r 0 = falling n r := by
  have : (Finset.univ.filter fun y : Fin r → Fin n => cat r (nDist y) = 0) =
      Finset.univ.filter fun y : Fin r → Fin n => nDist y = r := by
    refine Finset.filter_congr fun y _ => ?_
    unfold cat
    split_ifs <;> simp_all
  rw [wcat, this, card_nDist, stirling2_self, one_mul]

theorem wcat_one (n r : ℕ) : wcat n r 1 = r * (r - 1) / 2 * falling n (r - 1) := by
  rcases r with _ | r
  · rw [wcat, show 0 * (0 - 1) / 2 * falling n (0 - 1) = 0 by simp, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro y _
    unfold cat
    split_ifs <;> simp_all
  · have : (Finset.univ.filter fun y : Fin (r + 1) → Fin n => cat (r + 1) (nDist y) = 1) =
        Finset.univ.filter fun y : Fin (r + 1) → Fin n => nDist y = r := by
      refine Finset.filter_congr fun y _ => ?_
      unfold cat
      split_ifs with h1 h2 <;> simp_all
    rw [wcat, this, card_nDist, Nat.add_sub_cancel]
    congr 1
    have := two_mul_stirling2_succ_self r
    exact (Nat.div_eq_of_eq_mul_left (by norm_num) (by rw [← this]; ring)).symm

theorem wcat_sum (n r : ℕ) : wcat n r 0 + wcat n r 1 + wcat n r 2 = n ^ r := by
  have := (Finset.card_eq_sum_card_fiberwise (f := fun y : Fin r → Fin n => cat r (nDist y))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))).symm
  rw [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
  exact this

/-- Category counts per tree multiply over independent trees. -/
theorem sum_cat_cols {ι : Type} [Fintype ι] [DecidableEq ι] (n r : ℕ) (g : (ι → Fin 3) → ℝ≥0∞) :
    ∑ x : Fin r → ι → Fin n, g (fun κ => cat r (nDist fun i => x i κ)) =
      ∑ c : ι → Fin 3, (∏ κ, (wcat n r (c κ) : ℝ≥0∞)) * g c := by
  have h1 : ∀ x : Fin r → ι → Fin n, g (fun κ => cat r (nDist fun i => x i κ)) =
      ∑ c : ι → Fin 3, (∏ κ, if cat r (nDist fun i => x i κ) = c κ then (1 : ℝ≥0∞) else 0) * g c := by
    intro x
    rw [Finset.sum_eq_single (fun κ => cat r (nDist fun i => x i κ))]
    · simp
    · intro c _ hc
      have : ∃ κ, ¬ cat r (nDist fun i => x i κ) = c κ := by
        by_contra hne
        push Not at hne
        exact hc (funext hne).symm
      obtain ⟨κ, hκ⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ κ) (ite_eq_right hκ), zero_mul]
    · simp
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h2 := sum_prod_cols r (fun κ (y : Fin r → Fin n) => if cat r (nDist y) = c κ then (1 : ℝ≥0∞) else 0)
  rw [← Finset.sum_mul, h2]
  congr 1
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [Finset.sum_boole]
  rfl

/-! ## Multinomial counts

The number of category vectors `ι → Fin 3` with counts `(m − j₁ − j₂, j₁, j₂)` is `m!/((m − j₁ − j₂)! j₁! j₂!)`
(`m = |ι|`), read off the coefficients of `(Σ_a w_a X_a)^m`. -/

theorem fact_eq : ∀ n : ℕ, fact n = n.factorial
  | 0 => rfl
  | n + 1 => by rw [fact, fact_eq n, Nat.factorial_succ]

/-- The number of entries of `c` equal to `a`. -/
def cnt {ι : Type} [Fintype ι] (c : ι → Fin 3) (a : Fin 3) : ℕ := (Finset.univ.filter fun κ => c κ = a).card

theorem cnt_sum {ι : Type} [Fintype ι] (c : ι → Fin 3) : cnt c 0 + cnt c 1 + cnt c 2 = Fintype.card ι := by
  have := (Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))).symm
  rw [Fin.sum_univ_three, Finset.card_univ] at this
  exact this

/-- The patterns `(j₁, j₂)` with `j₁ + j₂ ≤ m`. -/
def pairs (m : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Finset.range (m + 1)).sigma fun j1 => Finset.range (m + 1 - j1)

theorem mem_pairs {m : ℕ} {p : Σ _ : ℕ, ℕ} : p ∈ pairs m ↔ p.1 + p.2 ≤ m := by
  rcases p with ⟨a, b⟩
  simp only [pairs, Finset.mem_sigma, Finset.mem_range]
  omega

/-- The multinomial weight of the pattern `(j₁, j₂)` over `m` trees with per-tree weights `w₀, w₁, w₂`. -/
def W (m w0 w1 w2 j1 j2 : ℕ) : ℕ :=
  fact m / (fact (m - j1 - j2) * fact j1 * fact j2) * w0 ^ (m - j1 - j2) * w1 ^ j1 * w2 ^ j2

/-- The exponent vector `(a, b, c)`. -/
noncomputable def mk3 (a b c : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b, c]

theorem mk3_apply (a b c : ℕ) (i : Fin 3) : mk3 a b c i = ![a, b, c] i := rfl

private theorem coeff_mk3 (w : Fin 3 → ℝ≥0∞) (m j1 j2 : ℕ) (h : j1 + j2 ≤ m) :
    ((∑ a, w a • MvPolynomial.X a : MvPolynomial (Fin 3) ℝ≥0∞) ^ m).coeff (mk3 (m - j1 - j2) j1 j2) =
      ((m.factorial / ((m - j1 - j2).factorial * j1.factorial * j2.factorial) : ℕ) : ℝ≥0∞) *
        w 0 ^ (m - j1 - j2) * w 1 ^ j1 * w 2 ^ j2 := by
  rw [MvPolynomial.coeff_linearCombination_X_pow_of_fintype]
  have hs : ((mk3 (m - j1 - j2) j1 j2).sum fun _ k => k) = m := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
    simp only [mk3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    omega
  rw [ite_eq_left hs, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
    Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _), Nat.multinomial, Fin.sum_univ_three,
    Fin.prod_univ_three]
  simp only [mk3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [show m - j1 - j2 + j1 + j2 = m by omega]
  ring

/-- **Multinomial counting**: a sum over category vectors of a function of the counts. -/
theorem sum_fin3_eq_pairs {ι : Type} [Fintype ι] [DecidableEq ι] (w : Fin 3 → ℕ) (G : ℕ → ℕ → ℝ≥0∞) :
    ∑ c : ι → Fin 3, (∏ κ, (w (c κ) : ℝ≥0∞)) * G (cnt c 1) (cnt c 2) =
      ∑ p ∈ pairs (Fintype.card ι), (W (Fintype.card ι) (w 0) (w 1) (w 2) p.1 p.2 : ℝ≥0∞) * G p.1 p.2 := by
  classical
  set m := Fintype.card ι with hm
  set P : MvPolynomial (Fin 3) ℝ≥0∞ := (∑ a, (w a : ℝ≥0∞) • MvPolynomial.X a) ^ m with hPdef
  let cF : (ι → Fin 3) → (Fin 3 →₀ ℕ) := fun c => ∑ κ, Finsupp.single (c κ) 1
  have hP : P = ∑ c : ι → Fin 3,
      MvPolynomial.C (∏ κ, (w (c κ) : ℝ≥0∞)) * MvPolynomial.monomial (cF c) 1 := by
    rw [hPdef, hm, ← Finset.card_univ, ← Finset.prod_const, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [MvPolynomial.smul_eq_C_mul, Finset.prod_mul_distrib, ← map_prod, cF,
      MvPolynomial.monomial_sum_one]
    rfl
  have hcoeff : ∀ d, P.coeff d = ∑ c : ι → Fin 3, (∏ κ, (w (c κ) : ℝ≥0∞)) * if cF c = d then 1 else 0 := by
    intro d
    rw [hP, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  have hcF : ∀ c a, cF c a = cnt c a := by
    intro c a
    rw [cnt, Finset.card_filter]
    simp only [cF]
    rw [Finset.sum_apply']
    simp only [Finsupp.single_apply]
  have hW : ∀ p ∈ pairs m, (W m (w 0) (w 1) (w 2) p.1 p.2 : ℝ≥0∞) = P.coeff (mk3 (m - p.1 - p.2) p.1 p.2) := by
    intro p hp
    rw [hPdef, coeff_mk3 _ m p.1 p.2 (mem_pairs.1 hp), W, fact_eq, fact_eq, fact_eq, fact_eq]
    push_cast
    ring
  rw [show ∑ p ∈ pairs m, (W m (w 0) (w 1) (w 2) p.1 p.2 : ℝ≥0∞) * G p.1 p.2 =
      ∑ p ∈ pairs m, P.coeff (mk3 (m - p.1 - p.2) p.1 p.2) * G p.1 p.2 from
    Finset.sum_congr rfl fun p hp => by rw [hW p hp]]
  simp_rw [hcoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc := cnt_sum c
  rw [Finset.sum_eq_single_of_mem ⟨cnt c 1, cnt c 2⟩ (mem_pairs.2 (by simp only; omega))]
  · rw [ite_eq_left, mul_one]
    refine Finsupp.ext fun a => ?_
    rw [hcF, mk3_apply]
    fin_cases a <;> simp
    omega
  · intro p _ hne
    rw [ite_eq_right, mul_zero, zero_mul]
    intro h
    apply hne
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp only [hcF, mk3_apply, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.cons_val_zero] at h1 h2
    rcases p with ⟨a, b⟩
    simp only at h1 h2
    rw [← h1, ← h2]

/-! ## Patterns and the class list

The per-tree weights at width `1024`, the pattern values, and the reading of `instanceClasses` as a sum over
patterns. -/

/-- Per-tree weight of category `0`: `(1024)_r`. -/
def w0 (r : ℕ) : ℕ := falling 1024 r

/-- Per-tree weight of category `1`: `C(r, 2) (1024)_{r−1}`. -/
def w1 (r : ℕ) : ℕ := r * (r - 1) / 2 * falling 1024 (r - 1)

/-- Per-tree weight of category `2`: the rest of `1024^r`. -/
def w2 (r : ℕ) : ℕ := 1024 ^ r - w0 r - w1 r

/-- The value numerator `r^(16 − j₁ − j₂) (r − 1)^j₁ (r − 2)^j₂` of the pattern `(j₁, j₂)`. -/
def vv (r j1 j2 : ℕ) : ℕ := r ^ (16 - j1 - j2) * (r - 1) ^ j1 * (r - 2) ^ j2

theorem w_sum (r : ℕ) : w0 r + w1 r + w2 r = 1024 ^ r := by
  have := wcat_sum 1024 r
  rw [wcat_zero, wcat_one] at this
  simp only [w0, w1, w2]
  omega

theorem prod_vcat {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = 16) (r : ℕ) (c : ι → Fin 3) :
    ∏ κ, vcat r (c κ) = vv r (cnt c 1) (cnt c 2) := by
  rw [← Finset.prod_fiberwise Finset.univ c (fun κ => vcat r (c κ)), Fin.prod_univ_three]
  have h : ∀ a, ∏ κ ∈ Finset.univ with c κ = a, vcat r (c κ) = vcat r a ^ cnt c a := fun a => by
    rw [Finset.prod_congr rfl fun κ hκ => by rw [(Finset.mem_filter.1 hκ).2], Finset.prod_const]
    rfl
  rw [h, h, h]
  have := cnt_sum c
  rw [hι] at this
  simp only [vv, vcat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [show 16 - cnt c 1 - cnt c 2 = cnt c 0 by omega]

theorem vv_le (r J j1 j2 : ℕ) (h1 : J ≤ j1 + j2) (h2 : j1 + j2 ≤ 16) : vv r j1 j2 ≤ vv r J 0 := by
  unfold vv
  have e1 : (r - 2) ^ j2 ≤ (r - 1) ^ j2 := Nat.pow_le_pow_left (by omega) _
  have e2 : (r - 1) ^ (j1 + j2 - J) ≤ r ^ (j1 + j2 - J) := Nat.pow_le_pow_left (by omega) _
  have e3 : (r - 1) ^ j1 * (r - 1) ^ j2 = (r - 1) ^ (j1 + j2 - J) * (r - 1) ^ J := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel h1]
  calc r ^ (16 - j1 - j2) * (r - 1) ^ j1 * (r - 2) ^ j2
      ≤ r ^ (16 - j1 - j2) * (r - 1) ^ j1 * (r - 1) ^ j2 := Nat.mul_le_mul_left _ e1
    _ = r ^ (16 - j1 - j2) * (r - 1) ^ (j1 + j2 - J) * (r - 1) ^ J := by rw [mul_assoc, e3, ← mul_assoc]
    _ ≤ r ^ (16 - j1 - j2) * r ^ (j1 + j2 - J) * (r - 1) ^ J :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e2)
    _ = r ^ (16 - J - 0) * (r - 1) ^ J * (r - 2) ^ 0 := by
        rw [← pow_add, show 16 - j1 - j2 + (j1 + j2 - J) = 16 - J - 0 by omega, pow_zero, mul_one]

/-- The weights of all patterns sum to `2^(160 r)` (the multinomial theorem). -/
theorem sum_pairs_W (r : ℕ) : ∑ p ∈ pairs 16, W 16 (w0 r) (w1 r) (w2 r) p.1 p.2 = 2 ^ (160 * r) := by
  have h := sum_fin3_eq_pairs (ι := Fin 16) ![w0 r, w1 r, w2 r] (fun _ _ => 1)
  simp only [mul_one, Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h
  have hL : ∑ c : Fin 16 → Fin 3, ∏ κ, ((![w0 r, w1 r, w2 r] (c κ) : ℕ) : ℝ≥0∞) = ((2 ^ (160 * r) : ℕ) : ℝ≥0∞) := by
    rw [← Fintype.prod_sum (fun (_ : Fin 16) a => ((![w0 r, w1 r, w2 r] a : ℕ) : ℝ≥0∞)), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [← Nat.cast_add, ← Nat.cast_add, w_sum, ← Nat.cast_pow, ← pow_mul, show (1024 : ℕ) = 2 ^ 10 by norm_num,
      ← pow_mul]
    ring_nf
  rw [h] at hL
  exact_mod_cast hL

theorem pairs_mono {J K : ℕ} (h : J ≤ K) : pairs J ⊆ pairs K := fun _ hp =>
  mem_pairs.2 ((mem_pairs.1 hp).trans h)

theorem sum_pairs_ite {M : Type} [AddCommMonoid M] (J : ℕ) (f : (Σ _ : ℕ, ℕ) → M) :
    ∑ p ∈ pairs J, (if p.1 = J ∧ p.2 = 0 then f p else 0) = f ⟨J, 0⟩ := by
  rw [Finset.sum_eq_single_of_mem ⟨J, 0⟩ (mem_pairs.2 (by simp)), ite_eq_left ⟨rfl, rfl⟩]
  rintro ⟨a, b⟩ _ hne
  rw [ite_eq_right]
  rintro ⟨rfl, rfl⟩
  exact hne rfl

theorem sum_map_filter_pos {M : Type} [AddCommMonoid M] (φ : ℕ × ℕ → M) (hφ : ∀ v, φ (0, v) = 0)
    (l : List (ℕ × ℕ)) : ((l.filter fun c => 0 < c.1).map φ).sum = (l.map φ).sum := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rcases c with ⟨a, b⟩
    by_cases ha : 0 < a
    · simp [ha, ih]
    · obtain rfl : a = 0 := by omega
      simp [ih, hφ]

theorem sum_map_flatMap {α β M : Type} [AddCommMonoid M] (l : List α) (F : α → List β) (ψ : β → M) :
    ((l.flatMap F).map ψ).sum = (l.map fun a => ((F a).map ψ).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- The raw pattern list of `instanceClasses`, as a sum over `pairs J`. -/
theorem sum_raw (r J : ℕ) {M : Type} [AddCommMonoid M] (ψ : ℕ × ℕ × ℕ × ℕ → M) :
    (((List.range (J + 1)).flatMap fun j1 => (List.range (J + 1 - j1)).map fun j2 =>
        (W 16 (w0 r) (w1 r) (w2 r) j1 j2, vv r j1 j2, j1, j2)).map ψ).sum =
      ∑ p ∈ pairs J, ψ (W 16 (w0 r) (w1 r) (w2 r) p.1 p.2, vv r p.1 p.2, p.1, p.2) := by
  rw [sum_map_flatMap, list_sum_range, pairs, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j1 _ => ?_
  rw [List.map_map, list_sum_range]
  rfl

/-- `instanceClasses r J` as a sum over the patterns `j₁ + j₂ ≤ J`, the rest folded into `(J, 0)`. -/
theorem sum_map_instanceClasses {M : Type} [AddCommMonoid M] (r J : ℕ) (φ : ℕ × ℕ → M)
    (hφ : ∀ v, φ (0, v) = 0) :
    ((instanceClasses r J).map φ).sum =
      ∑ p ∈ pairs J, φ ((if p.1 = J ∧ p.2 = 0 then W 16 (w0 r) (w1 r) (w2 r) p.1 p.2 +
        (2 ^ (160 * r) - ∑ q ∈ pairs J, W 16 (w0 r) (w1 r) (w2 r) q.1 q.2) else W 16 (w0 r) (w1 r) (w2 r) p.1 p.2),
        vv r p.1 p.2) := by
  have hraw := sum_raw r J (fun e => e.1)
  have hdef : instanceClasses r J =
      ((((List.range (J + 1)).flatMap fun j1 => (List.range (J + 1 - j1)).map fun j2 =>
        (W 16 (w0 r) (w1 r) (w2 r) j1 j2, vv r j1 j2, j1, j2)).map
          fun (w, v, j1, j2) => (if j1 = J ∧ j2 = 0 then w + (2 ^ (160 * r) -
            ((((List.range (J + 1)).flatMap fun j1 => (List.range (J + 1 - j1)).map fun j2 =>
              (W 16 (w0 r) (w1 r) (w2 r) j1 j2, vv r j1 j2, j1, j2)).map (·.1)).sum)) else w, v)).filter
        (0 < ·.1)) := rfl
  rw [hdef, sum_map_filter_pos φ hφ, List.map_map, sum_raw, hraw]
  rfl

/-- The pattern sum is at most the class sum (the fold of the patterns `j₁ + j₂ > J` is upward). -/
theorem sum_pairs_le_classes (r J : ℕ) (hJ : J ≤ 16) (h : ℝ → ℝ≥0∞) (hh : Monotone h) :
    ∑ p ∈ pairs 16, (W 16 (w0 r) (w1 r) (w2 r) p.1 p.2 : ℝ≥0∞) * h ((vv r p.1 p.2 : ℝ) / 2 ^ 44) ≤
      ((instanceClasses r J).map fun c => (c.1 : ℝ≥0∞) * h ((c.2 : ℝ) / 2 ^ 44)).sum := by
  rw [sum_map_instanceClasses r J (fun c => (c.1 : ℝ≥0∞) * h ((c.2 : ℝ) / 2 ^ 44)) (fun _ => by simp)]
  set Wf : (Σ _ : ℕ, ℕ) → ℕ := fun p => W 16 (w0 r) (w1 r) (w2 r) p.1 p.2 with hWf
  set S := ∑ q ∈ pairs J, Wf q with hS
  have hpJ : pairs J = (pairs 16).filter fun p => p.1 + p.2 ≤ J := by
    ext p
    simp only [mem_pairs, Finset.mem_filter]
    omega
  have hsplit : S + ∑ p ∈ (pairs 16).filter (fun p => ¬ p.1 + p.2 ≤ J), Wf p = 2 ^ (160 * r) := by
    rw [hS, hpJ, Finset.sum_filter_add_sum_filter_not, hWf, sum_pairs_W]
  have hterm : ∀ p : Σ _ : ℕ, ℕ,
      ((if p.1 = J ∧ p.2 = 0 then Wf p + (2 ^ (160 * r) - S) else Wf p : ℕ) : ℝ≥0∞) *
          h ((vv r p.1 p.2 : ℝ) / 2 ^ 44) =
        (Wf p : ℝ≥0∞) * h ((vv r p.1 p.2 : ℝ) / 2 ^ 44) +
          if p.1 = J ∧ p.2 = 0 then ((2 ^ (160 * r) - S : ℕ) : ℝ≥0∞) * h ((vv r p.1 p.2 : ℝ) / 2 ^ 44) else 0 := by
    intro p
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_add_distrib,
    sum_pairs_ite J (fun p => ((2 ^ (160 * r) - S : ℕ) : ℝ≥0∞) * h ((vv r p.1 p.2 : ℝ) / 2 ^ 44)),
    ← Finset.sum_filter_add_sum_filter_not (pairs 16) (fun p => p.1 + p.2 ≤ J), ← hpJ]
  gcongr
  calc ∑ p ∈ (pairs 16).filter (fun p => ¬ p.1 + p.2 ≤ J), (Wf p : ℝ≥0∞) * h ((vv r p.1 p.2 : ℝ) / 2 ^ 44)
      ≤ ∑ p ∈ (pairs 16).filter (fun p => ¬ p.1 + p.2 ≤ J), (Wf p : ℝ≥0∞) * h ((vv r J 0 : ℝ) / 2 ^ 44) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        rw [mem_pairs] at hp1
        gcongr
        exact hh (div_le_div_of_nonneg_right (by exact_mod_cast vv_le r J p.1 p.2 (by omega) hp1)
          (by positivity))
    _ = ((2 ^ (160 * r) - S : ℕ) : ℝ≥0∞) * h ((vv r J 0 : ℝ) / 2 ^ 44) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, show ∑ p ∈ (pairs 16).filter (fun p => ¬ p.1 + p.2 ≤ J), Wf p =
          2 ^ (160 * r) - S by omega]
end InstLaw

/-! ## Collision classes (PHASE2-v2 §2.3) -/

/-- The class weights of `instanceClasses r J` sum to `2^(160 r)` (multinomial theorem: the raw patterns are part
of the `3^16` per-tree outcomes, the rest is folded into `(J, 0)`). -/
theorem instanceClasses_sum (r J : ℕ) (hJ : J ≤ 16) :
    ((instanceClasses r J).map (·.1)).sum = 2 ^ (160 * r) := by
  rw [sum_map_instanceClasses r J (·.1) (fun _ => rfl)]
  have hle : ∑ q ∈ pairs J, W 16 (w0 r) (w1 r) (w2 r) q.1 q.2 ≤ 2 ^ (160 * r) := by
    rw [← sum_pairs_W r]
    exact Finset.sum_le_sum_of_subset (pairs_mono hJ)
  rw [Finset.sum_congr rfl fun p _ => (by split_ifs <;> simp :
    (if p.1 = J ∧ p.2 = 0 then W 16 (w0 r) (w1 r) (w2 r) p.1 p.2 +
        (2 ^ (160 * r) - ∑ q ∈ pairs J, W 16 (w0 r) (w1 r) (w2 r) q.1 q.2) else W 16 (w0 r) (w1 r) (w2 r) p.1 p.2,
        vv r p.1 p.2).1 = W 16 (w0 r) (w1 r) (w2 r) p.1 p.2 + if p.1 = J ∧ p.2 = 0 then
        (2 ^ (160 * r) - ∑ q ∈ pairs J, W 16 (w0 r) (w1 r) (w2 r) q.1 q.2) else 0),
    Finset.sum_add_distrib, sum_pairs_ite J (fun _ => 2 ^ (160 * r) - ∑ q ∈ pairs J, W 16 (w0 r) (w1 r) (w2 r) q.1 q.2)]
  omega

/-- **The class bound** (PHASE2-v2 §2.3): for nondecreasing `h`, `E[h(V) | r] ≤ Σ_c (w_c / 2^(160 r)) h(v_c / 2^44)`
over `instanceClasses r J`. Per tree, `d = r` with probability `(1024)_r/1024^r`, `d = r − 1` with
`C(r, 2)(1024)_{r−1}/1024^r` and `d ≤ r − 2` (valued `r − 2`) otherwise; the trees are independent, so the pattern
`(j₁, j₂)` has the multinomial weight; the patterns with `j₁ + j₂ > J` are valued at most `r^(16−J)(r−1)^J`. -/
theorem expect_valLaw_le_classes (hk : forsTrees = 16) (ha : forsHeight = 10) (r J : ℕ) (hJ : J ≤ 16)
    (h : ℝ → ℝ≥0∞) (hh : Monotone h) :
    expect (valLaw r) h ≤
      ((instanceClasses r J).map fun c => ((c.1 : ℝ≥0∞) / 2 ^ (160 * r)) * h ((c.2 : ℝ) / 2 ^ 44)).sum := by
  classical
  have hn : 2 ^ forsHeight = 1024 := by rw [ha]; norm_num
  have hm : Fintype.card FTree = 16 := by rw [Fintype.card_fin, hk]
  have hR : ((instanceClasses r J).map fun c => ((c.1 : ℝ≥0∞) / 2 ^ (160 * r)) * h ((c.2 : ℝ) / 2 ^ 44)).sum =
      ((2 : ℝ≥0∞) ^ (160 * r))⁻¹ *
        ((instanceClasses r J).map fun c => (c.1 : ℝ≥0∞) * h ((c.2 : ℝ) / 2 ^ 44)).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    rw [div_eq_mul_inv]
    ring
  rw [hR, valLaw, expect_map, expect_tuplesLaw, card_tuple hk ha,
    show ((2 : ℝ≥0∞) ^ 160)⁻¹ ^ r = ((2 : ℝ≥0∞) ^ (160 * r))⁻¹ by rw [pow_mul, ← ENNReal.inv_pow]]
  gcongr
  refine le_trans ?_ (sum_pairs_le_classes r J hJ h hh)
  have hw : ∀ a, wcat (2 ^ forsHeight) r a = ![w0 r, w1 r, w2 r] a := by
    have h0 := wcat_zero 1024 r
    have h1 := wcat_one 1024 r
    have h2 := wcat_sum 1024 r
    intro a
    rw [hn]
    fin_cases a
    · simpa [w0] using h0
    · simpa [w1] using h1
    · simp only [w2, w0, w1, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      omega
  calc ∑ x : Fin r → FTree → FLeaf, h (instValue (seqMS x))
      ≤ ∑ x : Fin r → FTree → FLeaf,
          h (((∏ κ, vcat r (cat r (nDist fun i => x i κ)) : ℕ) : ℝ) / 2 ^ 44) := by
        refine Finset.sum_le_sum fun x _ => hh ?_
        rw [instValue_seqMS]
        refine (div_le_div_iff_of_pos_right (by positivity)).2 ?_
        push_cast
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun κ _ => by exact_mod_cast le_vcat_cat (nDist_le _)
    _ = ∑ c : FTree → Fin 3, (∏ κ, (wcat (2 ^ forsHeight) r (c κ) : ℝ≥0∞)) *
          h (((∏ κ, vcat r (c κ) : ℕ) : ℝ) / 2 ^ 44) :=
        sum_cat_cols (2 ^ forsHeight) r (fun c => h (((∏ κ, vcat r (c κ) : ℕ) : ℝ) / 2 ^ 44))
    _ = ∑ c : FTree → Fin 3, (∏ κ, ((![w0 r, w1 r, w2 r] (c κ) : ℕ) : ℝ≥0∞)) *
          (fun j1 j2 => h ((vv r j1 j2 : ℝ) / 2 ^ 44)) (cnt c 1) (cnt c 2) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [hw, prod_vcat hm r c]
    _ = _ := by
        refine (sum_fin3_eq_pairs (ι := FTree) ![w0 r, w1 r, w2 r]
          (fun j1 j2 => h ((vv r j1 j2 : ℝ) / 2 ^ 44))).trans ?_
        simp only [hm]
        rfl

end leanSphincs.V2
