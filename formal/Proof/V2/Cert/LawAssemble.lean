module

public import Proof.V2.Cert.LawChernoff
public import Proof.V2.Cert.LawClasses
public import Proof.V2.Cert.LawPois
public import Proof.V2.Cert.LawSplit
public import Proof.V2.Cert.LawFacts

@[expose] public section

/-!
# The load law from a passing `lawOk` (SOUNDNESS-exactlow; PHASE2-v2 §2.2–§2.7)

`lawHolds_of_lawOk` assembles (Law) at `Λ = N_sig + dP` from the parts:
1. the coverage bridge and Poisson splitting (`cR_complete_eq`, `poisViews_split`): `c = Σ_I (T_I + H_I)` over
   `L = 2^b` independent instances, `T = V·1[r ≤ RH]`, `H = V·1[r > RH]`;
2. the heavy part by the Lipschitz bound (`expect_add_le`, `expect_heavy_le`);
3. the per-instance domination (`instT_stLe`), preserved by the independent sum (`StLe.iidSum`), and the Poisson
   classes regrouped as the exact block then the high block (`poisSum_lawClasses`);
4. the truncations `S ↦ min(S, t_J)`, `Z ↦ clamp(Z, klo, khi)` (exact) and `Z ↦ min(Z, kmax)` (high), whose
   excess expectations go to `u T₁` (`expect_trunc_le`);
5. the tables (`lawDom_qLow`, `lawDom_exactTable`, `lawDom_highTable`) and the pipeline (`runOps_tables`,
   `regrid_dom`), whose output is the certificate's atoms.
-/

open ENNReal NNReal

namespace leanSphincs.V2

open Cert

variable [Params]

/-! ## Independent sums, Poisson classes and truncation -/

/-- The mean of an independent sum of nonnegative reals. -/
theorem expect_iidSum_coe (n : ℕ) (ν : PMF ℝ≥0) :
    expect (iidSum n ν) (fun x => (x : ℝ≥0∞)) = n * expect ν fun x => (x : ℝ≥0∞) := by
  induction n with
  | zero => simp [iidSum_zero, expect_pure]
  | succ n ih =>
    rw [iidSum_succ, expect_conv]
    simp only [ENNReal.coe_add]
    simp_rw [expect_add, expect_const]
    rw [show expect (iidSum n ν) ofNNReal = _ from ih]
    push_cast
    ring

theorem poisPMF_zero : poisPMF 0 = PMF.pure 0 := by
  ext n
  rw [poisPMF_apply, PMF.pure_apply]
  rcases n with _ | n
  · simp
  · simp

theorem poisVal_zero (v : ℝ) : poisVal v 0 = PMF.pure 0 := by
  rw [poisVal, poisPMF_zero, PMF.pure_map]
  simp

/-- Classes of intensity `0` do not change a sum of Poisson classes. -/
theorem poisSum_filter {γ : Type} (base : PMF ℝ) (g : γ → ℝ × ℝ≥0) (p : γ → Bool) (l : List γ)
    (h : ∀ c ∈ l, p c = false → (g c).2 = 0) :
    poisSum base ((l.filter p).map g) = poisSum base (l.map g) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    by_cases hc : p c = true
    · rw [List.filter_cons_of_pos hc, List.map_cons, List.map_cons, poisSum_cons, poisSum_cons, ih']
    · rw [List.filter_cons_of_neg hc, ih', List.map_cons, poisSum_cons]
      have h0 := h c List.mem_cons_self (by simpa using hc)
      rw [show g c = ((g c).1, 0) from Prod.ext rfl h0, poisVal_zero, pure_zero_conv]

/-- `foldl` of independent sums. -/
theorem foldl_conv {γ : Type} (Ts : List (γ × PMF ℝ)) (μ : PMF ℝ) :
    Ts.foldl (fun acc p => conv acc p.2) μ = conv μ (Ts.foldr (fun p acc => conv p.2 acc) (PMF.pure 0)) := by
  induction Ts generalizing μ with
  | nil => simp [conv_pure_zero]
  | cons p Ts ih => rw [List.foldl_cons, ih, List.foldr_cons, conv_assoc]

theorem foldr_conv_append {γ : Type} (A B : List γ) (f : γ → PMF ℝ) :
    (A ++ B).foldr (fun p acc => conv (f p) acc) (PMF.pure 0) =
      conv (A.foldr (fun p acc => conv (f p) acc) (PMF.pure 0))
        (B.foldr (fun p acc => conv (f p) acc) (PMF.pure 0)) := by
  induction A with
  | nil => simp [pure_zero_conv]
  | cons a A ih => rw [List.cons_append, List.foldr_cons, ih, List.foldr_cons, conv_assoc]

/-- A component of the truncation: a law `κ`, the exact value `f`, the truncated value `f'` and the excess `e`. -/
abbrev TruncComp := PMF ℕ × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)

/-- **Truncation of independent components** (SOUNDNESS-exactlow §0): replacing each component `f(Z)` by `f'(Z)`
with `f ≤ f' + e`, `e ≥ 0` costs at most `u Σ E e(Z)` on a `u`-Lipschitz `ψ`. -/
theorem expect_trunc_le {u : ℝ} (hu : 0 ≤ u) {ψ : ℝ → ℝ≥0∞} (hψ : LipUp u ψ) (cs : List TruncComp)
    (hc : ∀ c ∈ cs, ∀ k, c.2.1 k ≤ c.2.2.1 k + c.2.2.2 k ∧ 0 ≤ c.2.2.2 k) (ν : PMF ℝ) :
    expect (conv ν (cs.foldr (fun c acc => conv (c.1.map c.2.1) acc) (PMF.pure 0))) ψ ≤
      expect (conv ν (cs.foldr (fun c acc => conv (c.1.map c.2.2.1) acc) (PMF.pure 0))) ψ +
        ENNReal.ofReal u * (cs.map fun c => expect c.1 fun k => ENNReal.ofReal (c.2.2.2 k)).sum := by
  induction cs generalizing ν with
  | nil => simp
  | cons c cs ih =>
    set R := cs.foldr (fun c acc => conv (c.1.map c.2.1) acc) (PMF.pure 0) with hR
    set R' := cs.foldr (fun c acc => conv (c.1.map c.2.2.1) acc) (PMF.pure 0) with hR'
    set A' := c.1.map c.2.2.1 with hA'
    have ih' := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) (conv ν A')
    have h1 := expect_conv_map_le c.1 (conv ν R) c.2.1 c.2.2.1 c.2.2.2
      (fun k => (hc c List.mem_cons_self k).1) (fun k => (hc c List.mem_cons_self k).2) hu hψ
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    calc expect (conv ν (conv (c.1.map c.2.1) R)) ψ
        = expect (conv (c.1.map c.2.1) (conv ν R)) ψ := by rw [conv_left_comm]
      _ ≤ expect (conv A' (conv ν R)) ψ + ENNReal.ofReal u * expect c.1 fun k => ENNReal.ofReal (c.2.2.2 k) := h1
      _ = expect (conv (conv ν A') R) ψ + ENNReal.ofReal u * expect c.1 fun k => ENNReal.ofReal (c.2.2.2 k) := by
          rw [conv_left_comm, conv_assoc]
      _ ≤ (expect (conv (conv ν A') R') ψ + ENNReal.ofReal u *
            (cs.map fun c => expect c.1 fun k => ENNReal.ofReal (c.2.2.2 k)).sum) +
            ENNReal.ofReal u * expect c.1 fun k => ENNReal.ofReal (c.2.2.2 k) := add_le_add ih' le_rfl
      _ = _ := by rw [conv_assoc, mul_add]; ring

/-! ## The classes of the law -/

/-- A class of the law as a Poisson class: value `prod/2^44`, intensity `μ/2^128` over all instances. -/
noncomputable def clsVal (cl : LoadClass) : ℝ × ℝ≥0 := ((cl.prod : ℝ) / 2 ^ 44, fxN cl.mu)

/-- **The exact block then the high block**: the classes of `loadClasses` regrouped as `exactClasses ++ highClasses`
(each a stable sort of a filter; classes of intensity `0` contribute nothing). -/
theorem poisSum_lawClasses (s : Statement) (c : LawCoeffs) (base : PMF ℝ) :
    poisSum base ((loadClasses s c).map clsVal) = poisSum base ((exactClasses s c ++ highClasses s c).map clsVal) := by
  have h0 : ∀ l : List LoadClass, ∀ x ∈ l, decide (0 < x.mu) = false → (clsVal x).2 = 0 := by
    intro l x _ hx
    have : x.mu = 0 := by simpa using hx
    simp only [clsVal, this]
    exact Subtype.ext (by simp [fxR_zero])
  rw [List.map_append, poisSum_append, exactClasses, highClasses, poisSum_filter _ _ _ _ (h0 _),
    poisSum_filter _ _ _ _ (h0 _), ← poisSum_append, ← List.map_append]
  refine poisSum_perm _ (List.Perm.map _ ?_).symm
  refine ((sortBy_perm _ _).append (sortBy_perm _ _)).trans ?_
  have hf : (loadClasses s c).filter (fun x => decide (s.RX < x.r)) =
      (loadClasses s c).filter (fun x => !decide (x.r ≤ s.RX)) :=
    List.filter_congr fun x _ => by
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_le]
  rw [hf]
  exact List.filter_append_perm _ _

/-! ## The class tables -/

theorem map_apply_eq_expect {α β : Type} [DecidableEq β] (p : PMF α) (f : α → β) (b : β) :
    (p.map f) b = expect p fun a => if f a = b then 1 else 0 := by
  rw [PMF.map_apply, expect]
  refine tsum_congr fun a => ?_
  by_cases h : f a = b
  · simp [h]
  · simp [h, Ne.symm h]

/-- The law `v Z` of a scaled count (as `lawDom_ofPmf` states it). -/
theorem expect_map_natCast_mul (κ : PMF ℕ) (v : ℝ) (g : ℝ → ℝ≥0∞) :
    expect (κ.map fun k => v * (k : ℝ)) g = expect κ fun k => g (v * k) := by
  rw [expect_map]
  show expect (κ.bind fun a => PMF.pure (a : ℝ)) _ = _
  rw [expect_bind]
  simp only [expect_pure]

/-- `(p/2^44) k ≤ ⌈p k/2^(44−G)⌉ 2^-G`: the shifts of the tables round the values up. -/
theorem val_le_cdiv (G p k : ℕ) (hG : G ≤ 44) :
    (p : ℝ) / 2 ^ 44 * k ≤ (cdiv (p * k) (2 ^ (44 - G)) : ℕ) * ((2 : ℝ) ^ G)⁻¹ := by
  have e : (2 : ℝ) ^ 44 = 2 ^ (44 - G) * 2 ^ G := by rw [← pow_add, Nat.sub_add_cancel hG]
  have h := le_natCast_ceilDiv (p * k) (show 0 < 2 ^ (44 - G) by positivity)
  calc (p : ℝ) / 2 ^ 44 * k = ((p * k : ℕ) : ℝ) / ((2 ^ (44 - G) : ℕ) : ℝ) * ((2 : ℝ) ^ G)⁻¹ := by
        rw [e]; push_cast; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

/-- **The window table of an exact class** dominates `v clamp(Z, klo, khi)`, `Z ∼ Pois(μ)`, on the fine grid. -/
theorem lawDom_exactTable (GF : ℕ) (hGF : GF ≤ 44) {stop : ℕ} (cl : LoadClass) (klo khi : ℕ)
    (h : windowOk stop cl.mu klo khi = true) :
    LawDom ((2 : ℝ) ^ GF)⁻¹ (exactTable GF cl klo (windowPm cl.mu klo khi).1)
      ((poisPMF (fxN cl.mu)).map fun k => (cl.prod : ℝ) / 2 ^ 44 * (clampN klo khi k : ℕ)) := by
  obtain ⟨hlen, hpm, -⟩ := windowPm_sound h
  have hle : klo ≤ khi := by
    simp only [windowOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hB⟩, hC⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
    omega
  have hdom := lawDom_ofPmf ((poisPMF (fxN cl.mu)).map (clampN klo khi)) klo (khi + 1 - klo)
    (windowPm cl.mu klo khi).1 hlen
    (fun k hk => by
      obtain ⟨j, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hk
      unfold clampN
      omega)
    (fun j hj => by rw [map_apply_eq_expect]; exact hpm j hj)
    (v := (cl.prod : ℝ) / 2 ^ 44) (δ := ((2 : ℝ) ^ GF)⁻¹) (by positivity)
    (fun j => cdiv (cl.prod * (klo + j)) (2 ^ (44 - GF))) (fun j _ => val_le_cdiv GF cl.prod (klo + j) hGF)
  intro g hg
  rw [exactTable, lawExp_groupKeys, expect_map]
  have := hdom g hg
  rw [expect_map_natCast_mul, expect_map] at this
  exact this

/-- **The truncated table of a high class** dominates `v min(Z, kmax)`, `Z ∼ Pois(μ)`, on the grid `2^-G`. -/
theorem lawDom_highTable (G : ℕ) (hG : G ≤ 44) {stop : ℕ} (cl : LoadClass) (kmax : ℕ)
    (h : poisOk stop cl.mu kmax = true) :
    LawDom ((2 : ℝ) ^ G)⁻¹ (highTable G cl (poisTable cl.mu kmax).1)
      ((poisPMF (fxN cl.mu)).map fun k => (cl.prod : ℝ) / 2 ^ 44 * (min k kmax : ℕ)) := by
  obtain ⟨hlen, hpm, -⟩ := poisTable_sound h
  have hdom := lawDom_ofPmf ((poisPMF (fxN cl.mu)).map fun k => min k kmax) 0 (kmax + 1)
    (poisTable cl.mu kmax).1 hlen
    (fun k hk => by
      obtain ⟨j, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hk
      omega)
    (fun j hj => by rw [zero_add, map_apply_eq_expect]; exact hpm j (by omega))
    (v := (cl.prod : ℝ) / 2 ^ 44) (δ := ((2 : ℝ) ^ G)⁻¹) (by positivity)
    (fun j => cdiv (cl.prod * j) (2 ^ (44 - G))) (fun j _ => by
      rw [zero_add]; exact val_le_cdiv G cl.prod j hG)
  intro g hg
  have hT : highTable G cl (poisTable cl.mu kmax).1 =
      ((poisTable cl.mu kmax).1.zipIdx.map fun x => (cdiv (cl.prod * x.2) (2 ^ (44 - G)), x.1)).filterMap
        fun x => if x.2 = 0 then none else some x := by
    rw [highTable, List.filterMap_map]
    rfl
  rw [hT, lawExp_filterMap_ne_zero, expect_map]
  have := hdom g hg
  rw [expect_map_natCast_mul, expect_map] at this
  exact this

/-! ## The truncated components -/

/-- The truncation of an exact class with window `(klo, khi)`: `v Z ↦ v clamp(Z, klo, khi)`, excess `v (Z − khi)⁺`. -/
noncomputable def exactComp (x : LoadClass × ℕ × ℕ) : TruncComp :=
  (poisPMF (fxN x.1.mu), fun k => (x.1.prod : ℝ) / 2 ^ 44 * (k : ℕ),
    fun k => (x.1.prod : ℝ) / 2 ^ 44 * (clampN x.2.1 x.2.2 k : ℕ), fun k => (x.1.prod : ℝ) / 2 ^ 44 * (k - x.2.2 : ℕ))

/-- The truncation of a high class at `kmax`: `v Z ↦ v min(Z, kmax)`, excess `v (Z − kmax)⁺`. -/
noncomputable def highComp (x : LoadClass × ℕ) : TruncComp :=
  (poisPMF (fxN x.1.mu), fun k => (x.1.prod : ℝ) / 2 ^ 44 * (k : ℕ),
    fun k => (x.1.prod : ℝ) / 2 ^ 44 * (min k x.2 : ℕ), fun k => (x.1.prod : ℝ) / 2 ^ 44 * (k - x.2 : ℕ))

theorem val_le_trunc (v : ℝ) (hv : 0 ≤ v) (k k' m : ℕ) (h : k ≤ k' + (k - m)) :
    v * (k : ℕ) ≤ v * (k' : ℕ) + v * (k - m : ℕ) ∧ 0 ≤ v * ((k - m : ℕ) : ℝ) := by
  refine ⟨?_, by positivity⟩
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hv

theorem exactComp_le (x : LoadClass × ℕ × ℕ) (k : ℕ) :
    (exactComp x).2.1 k ≤ (exactComp x).2.2.1 k + (exactComp x).2.2.2 k ∧ 0 ≤ (exactComp x).2.2.2 k :=
  val_le_trunc _ (by positivity) _ _ _ (by unfold clampN; omega)

theorem highComp_le (x : LoadClass × ℕ) (k : ℕ) :
    (highComp x).2.1 k ≤ (highComp x).2.2.1 k + (highComp x).2.2.2 k ∧ 0 ≤ (highComp x).2.2.2 k :=
  val_le_trunc _ (by positivity) _ _ _ (by omega)

theorem ofReal_natSub (k m : ℕ) : ENNReal.ofReal ((k - m : ℕ) : ℝ) = ENNReal.ofReal ((k : ℝ) - m) := by
  rcases le_total m k with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, ENNReal.ofReal_zero,
      ENNReal.ofReal_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 h))]

/-- The excess of a truncated class: `E v (Z − k)⁺ ≤ v ex`. -/
theorem expect_excess_le (v : ℝ) (hv : 0 ≤ v) (κ : PMF ℕ) (m ex : ℕ)
    (h : expect κ (fun k => ENNReal.ofReal ((k : ℝ) - m)) ≤ ENNReal.ofReal (fxR ex)) :
    expect κ (fun k => ENNReal.ofReal (v * ((k - m : ℕ) : ℝ))) ≤ ENNReal.ofReal (v * fxR ex) := by
  simp_rw [ENNReal.ofReal_mul hv, ofReal_natSub]
  rw [expect_const_mul]
  exact mul_le_mul_right h _

theorem foldr_comps {α : Type} (A : List α) (comp : α → TruncComp) (cl : α → LoadClass)
    (h : ∀ x, (comp x).1.map (comp x).2.1 = poisVal (clsVal (cl x)).1 (clsVal (cl x)).2) :
    (A.map comp).foldr (fun c acc => conv (c.1.map c.2.1) acc) (PMF.pure 0) =
      poisSum (PMF.pure 0) (A.map fun x => clsVal (cl x)) := by
  induction A with
  | nil => rfl
  | cons a A ih => rw [List.map_cons, List.foldr_cons, ih, h, List.map_cons, poisSum_cons]

/-! ## The atoms -/

/-- `ψ = φ ∘ max 0` in `ℝ≥0∞`, the test function on the whole line. -/
noncomputable def psiOf (φ : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (φ (max x 0))

theorem lipUp_psiOf {u : ℝ} (hu : 0 ≤ u) {φ : ℝ → ℝ}
    (hφ : ∀ c c', 0 ≤ c → c ≤ c' → φ c ≤ φ c' ∧ φ c' - φ c ≤ u * (c' - c)) : LipUp u (psiOf φ) := by
  refine ⟨fun x y hxy => ENNReal.ofReal_le_ofReal
    (hφ _ _ (le_max_right _ _) (max_le_max hxy le_rfl)).1, fun x r hr => ?_⟩
  unfold psiOf
  have h := (hφ (max x 0) (max (x + r) 0) (le_max_right _ _) (max_le_max (by linarith) le_rfl)).2
  have h' : max (x + r) 0 - max x 0 ≤ r := by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_left (by linarith)]; linarith
    · rw [max_eq_right hx, sub_zero]; exact max_le (by linarith) hr
  calc ENNReal.ofReal (φ (max (x + r) 0)) ≤ ENNReal.ofReal (φ (max x 0) + u * r) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
    _ ≤ _ := ENNReal.ofReal_add_le

/-- The pipeline's law at the atoms: `E_X ψ = Σ_a m_a φ(t_a)`. -/
theorem lawExp_psiOf (G : ℕ) (hG : G ≤ 128) {φ : ℝ → ℝ} (h01 : ∀ c, 0 ≤ c → 0 ≤ φ c ∧ φ c ≤ 1)
    (X : List (ℕ × ℕ)) :
    lawExp ((2 : ℝ) ^ G)⁻¹ X (psiOf φ) = ENNReal.ofReal (((atomsOf G X).map fun a => fxR a.2 * φ (fxR a.1)).sum) := by
  induction X with
  | nil => simp [lawExp, atomsOf]
  | cons a X ih =>
    have e : (a.1 : ℝ) * ((2 : ℝ) ^ G)⁻¹ = fxR (a.1 * 2 ^ (128 - G)) := by
      have e2 : (2 : ℝ) ^ 128 = 2 ^ (128 - G) * 2 ^ G := by rw [← pow_add, Nat.sub_add_cancel hG]
      unfold fxR
      rw [e2]
      push_cast
      field_simp
    have hnn : 0 ≤ fxR (a.1 * 2 ^ (128 - G)) := fxR_nonneg _
    have hrest : 0 ≤ ((atomsOf G X).map fun a => fxR a.2 * φ (fxR a.1)).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
        exact mul_nonneg (fxR_nonneg _) (h01 _ (fxR_nonneg _)).1
    rw [lawExp_cons, ih]
    simp only [atomsOf, List.map_cons, List.sum_cons] at hrest ⊢
    rw [psiOf, e, max_eq_left hnn, ← ENNReal.ofReal_mul (fxR_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (fxR_nonneg _) (h01 _ hnn).1) hrest]

/-! ## The dominated part through the pipeline -/

theorem instValue_nonneg (w : Multiset (FTree → FLeaf)) : 0 ≤ instValue w := by
  unfold instValue
  positivity

/-- The value `T = V·1[r ≤ RH]` of one instance in the dominated part. -/
noncomputable def instT (s : Statement) (w : Multiset (FTree → FLeaf)) : ℝ :=
  if Multiset.card w ≤ s.RH then instValue w else 0

theorem list_sum_le_ofReal {α : Type} (l : List α) (F : α → ℝ≥0∞) (G : α → ℝ) (hF : ∀ x ∈ l, F x ≤ ENNReal.ofReal (G x))
    (hG : ∀ x ∈ l, 0 ≤ G x) : (l.map F).sum ≤ ENNReal.ofReal (l.map G).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ENNReal.ofReal_add (hG a List.mem_cons_self)
      (List.sum_nonneg fun y hy => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact hG b (List.mem_cons_of_mem _ hb))]
    exact add_le_add (hF a List.mem_cons_self)
      (ih (fun x hx => hF x (List.mem_cons_of_mem _ hx)) fun x hx => hG x (List.mem_cons_of_mem _ hx))

theorem natCast_mul_muInst (s : Statement) (m : ℕ) : ((2 ^ s.b : ℕ) : ℝ≥0) * muInst s m = fxN m := by
  have h : (2 : ℝ≥0) ^ s.b ≠ 0 := by positivity
  have e : muInst s m = fxN m / 2 ^ s.b := rfl
  rw [e, Nat.cast_pow, Nat.cast_ofNat, mul_comm, div_mul_cancel₀ _ h]

/-- **The dominated part** (SOUNDNESS-exactlow §1–§6; PHASE2-v2 §2.3–§2.6): for a `u`-Lipschitz nondecreasing `ψ`,
`E ψ(Σ_I T_I) ≤ E_{X_out} ψ + u (E(S − t_J)⁺ + Σ_c v_c E(Z_c − k_c)⁺)` with the pipeline's output `X_out` and the
certified excess bounds. -/
theorem expect_instT_le (s : Statement) (d : LawData) (atoms : List (ℕ × ℕ)) (T1 : ℕ) (hs : statementOk s = true)
    (hlaw : lawOk s d atoms T1 = true) (hk : forsTrees = 16) (ha : forsHeight = 10) (tab : List ChernoffPt)
    (htab : chernoffTable s (lawCoeffs s) d.thetas = some tab) {u : ℝ} (hu : 0 ≤ u) {ψ : ℝ → ℝ≥0∞}
    (hψ : LipUp u ψ) :
    expect (iidSum (2 ^ s.b) ((instData (lamS s)).map (instT s))) ψ ≤
      lawExp ((2 : ℝ) ^ s.G)⁻¹ (runOps (lawEnv s) (lawOps s d.windows d.kmax) ⟨qLow tab, []⟩).X ψ +
        ENNReal.ofReal u * (ENNReal.ofReal (fxR (divUp (tab.getLastD ⟨0, 0, 0, 0⟩).Braw
            (tab.getLastD ⟨0, 0, 0, 0⟩).TH)) +
          ENNReal.ofReal ((((exactClasses s (lawCoeffs s)).zip d.windows).map fun x =>
              (x.1.prod : ℝ) / 2 ^ 44 * fxR (windowPm x.1.mu x.2.1 x.2.2).2).sum +
            (((highClasses s (lawCoeffs s)).zip d.kmax).map fun x =>
              (x.1.prod : ℝ) / 2 ^ 44 * fxR (poisTable x.1.mu x.2).2).sum)) := by
  obtain ⟨hc, tab', htab', -, hlenE, hwin, hlenH, hpo, -⟩ := lawOk_spec hlaw
  rw [htab] at htab'
  cases htab'
  have hsOk := hs
  simp only [statementOk, Bool.and_eq_true, decide_eq_true_eq] at hsOk
  have hGF : s.GF ≤ 44 := by omega
  have hG : s.G ≤ s.GF := by omega
  set c := lawCoeffs s with hcdef
  set e := lawEnv s with hedef
  set νS := iidSum (2 ^ s.b) (lowLaw (lamS s) s.RL) with hνS
  set ex := (exactClasses s c).zip d.windows with hex
  set hi := (highClasses s c).zip d.kmax with hhi
  set δF : ℝ := ((2 : ℝ) ^ s.GF)⁻¹ with hδF
  set δG : ℝ := ((2 : ℝ) ^ s.G)⁻¹ with hδG
  have hδF0 : 0 ≤ δF := by positivity
  have hδG0 : 0 ≤ δG := by positivity
  -- the Chernoff table
  obtain ⟨hne, -, hok⟩ := chernoffGo_spec s.GF _ (lowRows s c) νS (by omega)
    (expect_exp_lowSum_le s hs hc hk ha) d.thetas (lowStart s c) Fx tab
    (by
      rw [fxR_Fx, ENNReal.ofReal_one]
      exact expect_le_const _ fun x => by split_ifs <;> simp)
    htab
  set tJ : ℝ := (tab.getLast hne).idx * δF with htJ
  have hlast := (hok.2 (tab.getLast hne) (List.getLast_mem hne)).2.2.2
  have hgetLast : tab.getLastD ⟨0, 0, 0, 0⟩ = tab.getLast hne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
    rfl
  -- the components
  set cE := ex.map exactComp with hcE
  set cH := hi.map highComp with hcH
  have hfE : ex.map (·.1) = exactClasses s c := List.map_fst_zip (by omega)
  have hfH : hi.map (·.1) = highClasses s c := List.map_fst_zip (by omega)
  have hR : poisSum (PMF.pure 0) ((exactClasses s c ++ highClasses s c).map clsVal) =
      (cE ++ cH).foldr (fun c acc => conv (c.1.map c.2.1) acc) (PMF.pure 0) := by
    rw [foldr_conv_append, foldr_comps ex exactComp (·.1) (fun _ => rfl),
      foldr_comps hi highComp (·.1) (fun _ => rfl), List.map_append, poisSum_append, poisSum_eq_conv,
      conv_comm, ← hfE, ← hfH, List.map_map, List.map_map]
    rfl
  -- step 1: the per-instance domination, summed
  have h1 : expect (iidSum (2 ^ s.b) ((instData (lamS s)).map (instT s))) ψ ≤
      expect (conv νS ((cE ++ cH).foldr (fun c acc => conv (c.1.map c.2.1) acc) (PMF.pure 0))) ψ := by
    refine (StLe.iidSum (instT_stLe s hs hc hk ha) (2 ^ s.b) ψ hψ.1).trans (le_of_eq ?_)
    rw [iidSum_poisSum, List.map_map]
    have hmap : (loadClasses s c).map ((fun c => (c.1, ((2 ^ s.b : ℕ) : ℝ≥0) * c.2)) ∘
        fun cl : LoadClass => ((cl.prod : ℝ) / 2 ^ 44, muInst s cl.mu)) = (loadClasses s c).map clsVal :=
      List.map_congr_left fun cl _ => by
        simp only [Function.comp, clsVal, natCast_mul_muInst]
    rw [hmap, poisSum_lawClasses, poisSum_eq_conv, hR]
  -- step 2: the truncation of the low sum
  have h2 := expect_conv_map_le νS ((cE ++ cH).foldr (fun c acc => conv (c.1.map c.2.1) acc) (PMF.pure 0))
    id (fun x => min x tJ) (fun x => max (x - tJ) 0)
    (fun x => by
      rcases le_total x tJ with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; simp
      · rw [min_eq_right h, max_eq_left (by linarith)]; simp)
    (fun x => le_max_right _ _) hu hψ
  rw [PMF.map_id] at h2
  -- step 3: the truncation of the classes
  have h3 := expect_trunc_le hu hψ (cE ++ cH)
    (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        exact exactComp_le y
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        exact highComp_le y)
    (νS.map fun x => min x tJ)
  -- step 4: the pipeline
  set TsE := ex.map fun x => (exactTable s.GF x.1 x.2.1 (windowPm x.1.mu x.2.1 x.2.2).1,
    (exactComp x).1.map (exactComp x).2.2.1) with hTsE
  set TsH := hi.map fun x => (highTable s.G x.1 (poisTable x.1.mu x.2).1,
    (highComp x).1.map (highComp x).2.2.1) with hTsH
  have hX0 : LawDom δF (qLow tab) (νS.map fun x => min x tJ) := lawDom_qLow νS hδF0 tab hne hok
  obtain ⟨hY1, hXs1, hX1⟩ := runOps_tables e hδF0 (Or.inl rfl) TsE hX0 (keysSorted_qLow hok)
    (fun p hp => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact lawDom_exactTable s.GF hGF x.1 x.2.1 x.2.2 (hwin x hx))
  set S1 := runOps e (TsE.flatMap fun p => tableOps p.1 .carry) ⟨qLow tab, []⟩ with hS1
  have hX1' : LawDom ((2 : ℝ) ^ (s.G + e.dG))⁻¹ S1.X
      (TsE.foldl (fun acc p => conv acc p.2) (νS.map fun x => min x tJ)) := by
    rw [show s.G + e.dG = s.GF by simp only [hedef, lawEnv]; omega]
    exact hX1
  obtain ⟨hY2, hXs2, hX2⟩ := regrid_dom e s.G hX1' hXs1
  set S2 := applyOp e ⟨S1.X, []⟩ .regrid with hS2
  obtain ⟨-, -, hX3⟩ := runOps_tables e hδG0 (Or.inr rfl) TsH hX2 hXs2
    (fun p hp => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact lawDom_highTable s.G (by omega) x.1 x.2 (hpo x hx))
  have hrun : runOps e (lawOps s d.windows d.kmax) ⟨qLow tab, []⟩ =
      runOps e (TsH.flatMap fun p => tableOps p.1 .compact) ⟨S2.X, []⟩ := by
    have e1 : S1 = ⟨S1.X, []⟩ := by rw [← hY1]
    have e2 : S2 = ⟨S2.X, []⟩ := by rw [← hY2]
    rw [lawOps_eq, runOps_append, runOps_append]
    have f1 : (ex.flatMap fun x => tableOps (exactTable s.GF x.1 x.2.1 (windowPm x.1.mu x.2.1 x.2.2).1) .carry) =
        TsE.flatMap fun p => tableOps p.1 .carry := by rw [hTsE, List.flatMap_map]
    have f2 : (hi.flatMap fun x => tableOps (highTable s.G x.1 (poisTable x.1.mu x.2).1) .compact) =
        TsH.flatMap fun p => tableOps p.1 .compact := by rw [hTsH, List.flatMap_map]
    rw [f1, f2, ← hS1, e1]
    simp only [runOps, List.foldl_cons, List.foldl_nil]
    rw [← hS2, e2]
  have hlaw' : TsH.foldl (fun acc p => conv acc p.2)
        (TsE.foldl (fun acc p => conv acc p.2) (νS.map fun x => min x tJ)) =
      conv (νS.map fun x => min x tJ) ((cE ++ cH).foldr (fun c acc => conv (c.1.map c.2.2.1) acc) (PMF.pure 0)) := by
    rw [foldl_conv, foldl_conv, foldr_conv_append, conv_assoc, hTsE, hTsH, hcE, hcH]
    simp only [List.foldr_map]
  -- step 5: the excess
  have hexE : ((cE ++ cH).map fun c => expect c.1 fun k => ENNReal.ofReal (c.2.2.2 k)).sum ≤
      ENNReal.ofReal ((ex.map fun x => (x.1.prod : ℝ) / 2 ^ 44 * fxR (windowPm x.1.mu x.2.1 x.2.2).2).sum +
        (hi.map fun x => (x.1.prod : ℝ) / 2 ^ 44 * fxR (poisTable x.1.mu x.2).2).sum) := by
    have hnE : 0 ≤ (ex.map fun x => (x.1.prod : ℝ) / 2 ^ 44 * fxR (windowPm x.1.mu x.2.1 x.2.2).2).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
        exact mul_nonneg (by positivity) (fxR_nonneg _)
    have hnH : 0 ≤ (hi.map fun x => (x.1.prod : ℝ) / 2 ^ 44 * fxR (poisTable x.1.mu x.2).2).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
        exact mul_nonneg (by positivity) (fxR_nonneg _)
    rw [List.map_append, List.sum_append, ENNReal.ofReal_add hnE hnH, hcE, hcH, List.map_map, List.map_map]
    refine add_le_add (list_sum_le_ofReal _ _ _ (fun x hx => ?_) fun x _ => mul_nonneg (by positivity)
      (fxR_nonneg _)) (list_sum_le_ofReal _ _ _ (fun x hx => ?_) fun x _ => mul_nonneg (by positivity)
      (fxR_nonneg _))
    · exact expect_excess_le _ (by positivity) _ _ _ (windowPm_sound (hwin x hx)).2.2
    · exact expect_excess_le _ (by positivity) _ _ _ (poisTable_sound (hpo x hx)).2.2
  have hexL : expect νS (fun x => ENNReal.ofReal (max (x - tJ) 0)) ≤
      ENNReal.ofReal (fxR (divUp (tab.getLastD ⟨0, 0, 0, 0⟩).Braw (tab.getLastD ⟨0, 0, 0, 0⟩).TH)) := by
    rw [hgetLast]
    refine le_trans (le_of_eq (expect_congr_support _ fun x _ => ?_)) hlast
    rcases le_total 0 (x - tJ) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  -- assembly
  rw [hrun]
  calc expect (iidSum (2 ^ s.b) ((instData (lamS s)).map (instT s))) ψ
      ≤ expect (conv (νS.map fun x => min x tJ) ((cE ++ cH).foldr (fun c acc => conv (c.1.map c.2.1) acc)
          (PMF.pure 0))) ψ + ENNReal.ofReal u * expect νS (fun x => ENNReal.ofReal (max (x - tJ) 0)) :=
        h1.trans h2
    _ ≤ (expect (conv (νS.map fun x => min x tJ) ((cE ++ cH).foldr (fun c acc => conv (c.1.map c.2.2.1) acc)
          (PMF.pure 0))) ψ + ENNReal.ofReal u *
            ((cE ++ cH).map fun c => expect c.1 fun k => ENNReal.ofReal (c.2.2.2 k)).sum) +
          ENNReal.ofReal u * expect νS (fun x => ENNReal.ofReal (max (x - tJ) 0)) := add_le_add h3 le_rfl
    _ ≤ (lawExp δG (runOps e (TsH.flatMap fun p => tableOps p.1 .compact) ⟨S2.X, []⟩).X ψ + ENNReal.ofReal u *
            ENNReal.ofReal ((ex.map fun x => (x.1.prod : ℝ) / 2 ^ 44 * fxR (windowPm x.1.mu x.2.1 x.2.2).2).sum +
              (hi.map fun x => (x.1.prod : ℝ) / 2 ^ 44 * fxR (poisTable x.1.mu x.2).2).sum)) +
          ENNReal.ofReal u * ENNReal.ofReal (fxR (divUp (tab.getLastD ⟨0, 0, 0, 0⟩).Braw
            (tab.getLastD ⟨0, 0, 0, 0⟩).TH)) := by
        refine add_le_add (add_le_add ?_ (mul_le_mul_right hexE _)) (mul_le_mul_right hexL _)
        rw [← hlaw']
        exact hX3 ψ hψ.1
    _ = _ := by ring

/-! ## The load law -/

/-- The value `H = V·1[r > RH]` of one instance in the heavy part. -/
noncomputable def instH (s : Statement) (w : Multiset (FTree → FLeaf)) : ℝ≥0 :=
  ⟨if Multiset.card w ≤ s.RH then 0 else instValue w, by
    split_ifs
    · exact le_rfl
    · exact instValue_nonneg w⟩

/-- One instance's contribution `(T, H)`. -/
noncomputable def instPair (s : Statement) (w : Multiset (FTree → FLeaf)) : ℝ × ℝ≥0 := (instT s w, instH s w)

theorem instT_add_instH (s : Statement) (w : Multiset (FTree → FLeaf)) :
    instT s w + (instH s w : ℝ) = instValue w := by
  unfold instT instH
  split_ifs <;> simp <;> rfl

theorem natCast_sum_mul_div {α : Type} (l : List α) (P Q : α → ℕ) :
    (((l.map fun x => P x * Q x).sum : ℕ) : ℝ) / 2 ^ 172 = (l.map fun x => (P x : ℝ) / 2 ^ 44 * fxR (Q x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, add_div, ih]
    unfold fxR
    ring

/-- **The load law** (PHASE2-v2 §2.2–§2.7, SOUNDNESS-exactlow): a law that passes `lawOk` satisfies (Law) at
`Λ = N_sig + dP`: for every `[0, 1]`-valued, nondecreasing, `u`-Lipschitz `φ` on `[0, ∞)`, the Poissonized
expectation of `φ(c(init ⊕ W))` is at most `Σ_a m_a φ(t_a) + u T₁`. -/
theorem lawHolds_of_lawOk (s : Statement) (d : LawData) (atoms : List (ℕ × ℕ)) (T1 : ℕ)
    (hs : statementOk s = true) (hlaw : lawOk s d atoms T1 = true) (hb : subtreeHeight = s.b)
    (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) :
    ∀ (u : ℝ) (φ : ℝ → ℝ), 0 ≤ u → (∀ c, 0 ≤ c → 0 ≤ φ c ∧ φ c ≤ 1) →
      (∀ c c', 0 ≤ c → c ≤ c' → φ c ≤ φ c' ∧ φ c' - φ c ≤ u * (c' - c)) →
      ∑' n, ENNReal.ofReal (Real.exp (-(((s.Nsig + s.dP : ℕ) : ℝ≥0) : ℝ)) *
          (((s.Nsig + s.dP : ℕ) : ℝ≥0) : ℝ) ^ n / n.factorial) *
        viewsAvg n (fun W => ENNReal.ofReal (φ (HState.init.complete W).cR)) 0 ≤
      ENNReal.ofReal ((atoms.map fun a => fxR a.2 * φ (fxR a.1)).sum + u * fxR T1) := by
  intro u φ hu h01 hφ
  obtain ⟨hc, tab, htab, -, -, -, -, -, ht1pos, ht1, hatoms, -⟩ := lawOk_spec hlaw
  have hG128 : s.G ≤ 128 := by
    have hsOk := hs
    simp only [statementOk, Bool.and_eq_true, decide_eq_true_eq] at hsOk
    omega
  set Λ : ℝ≥0 := ((s.Nsig + s.dP : ℕ) : ℝ≥0) with hΛ
  set ψ := psiOf φ with hψdef
  have hψ := lipUp_psiOf hu hφ
  set μ := instData (lamS s) with hμ
  set c := lawCoeffs s with hcdef
  -- the splitting
  have hA : ∑' n, ENNReal.ofReal (Real.exp (-(Λ : ℝ)) * (Λ : ℝ) ^ n / n.factorial) *
        viewsAvg n (fun W => ENNReal.ofReal (φ (HState.init.complete W).cR)) 0 =
      expect (iidSum (2 ^ s.b) (μ.map (instPair s))) fun p => ψ (p.1 + p.2) := by
    have hsplit := poisViews_split Λ (instPair s) fun p => ψ (p.1 + p.2)
    have e1 : (2 : ℕ) ^ subtreeHeight = 2 ^ s.b := by rw [hb]
    have e2 : Λ / 2 ^ subtreeHeight = lamS s := by rw [hb]; rfl
    calc _ = ∑' n, ENNReal.ofReal (Real.exp (-(Λ : ℝ)) * (Λ : ℝ) ^ n / n.factorial) *
          viewsAvg n (fun W => ψ ((∑ I, instPair s (fiber I W)).1 + (∑ I, instPair s (fiber I W)).2)) 0 := by
          refine tsum_congr fun n => ?_
          refine congrArg (ENNReal.ofReal _ * ·) (viewsAvg_congr_allUniform n fun W hW => ?_)
          have hnn : 0 ≤ ∑ I, instValue (fiber I W) := Finset.sum_nonneg fun I _ => instValue_nonneg _
          rw [Prod.fst_sum, Prod.snd_sum, NNReal.coe_sum, ← Finset.sum_add_distrib]
          simp only [instPair, instT_add_instH]
          rw [hψdef, psiOf, max_eq_left hnn, cR_complete_eq hH hk ha W hW]
      _ = _ := hsplit
      _ = _ := by rw [e1, e2]
  -- the heavy part
  have hB : (expect (iidSum (2 ^ s.b) (μ.map (instPair s))) fun p => ψ (p.1 + p.2)) ≤
      expect (iidSum (2 ^ s.b) (μ.map (instT s))) ψ + ENNReal.ofReal u *
        ENNReal.ofReal (fxR (mulUp c.Fhi (c.pi.getD (s.RH + 1) 0)) * ((s.RH + 1 : ℕ) : ℝ) ^ 16 / 2 ^ 44 /
          (1 - heavyRatio s)) := by
    refine (expect_add_le _ (fun p : ℝ × ℝ≥0 => p.1) (fun p : ℝ × ℝ≥0 => (p.2 : ℝ)) (fun p => p.2.2) hu hψ).trans
      (add_le_add (le_of_eq ?_) (mul_le_mul_right ?_ _))
    · rw [← expect_map _ Prod.fst ψ]
      have := map_iidSum (AddMonoidHom.fst ℝ ℝ≥0) (2 ^ s.b) (μ.map (instPair s))
      rw [AddMonoidHom.coe_fst] at this
      rw [this, PMF.map_comp]
      rfl
    · simp_rw [ENNReal.ofReal_coe_nnreal]
      rw [← expect_map _ Prod.snd fun x : ℝ≥0 => (x : ℝ≥0∞)]
      have := map_iidSum (AddMonoidHom.snd ℝ ℝ≥0) (2 ^ s.b) (μ.map (instPair s))
      rw [AddMonoidHom.coe_snd] at this
      rw [this, expect_iidSum_coe, PMF.map_comp, expect_map]
      refine le_trans (le_of_eq ?_) (expect_heavy_le s hs hc hk)
      push_cast
      congr 1
      refine expect_congr_support _ fun w _ => ?_
      exact (ENNReal.ofReal_coe_nnreal (p := instH s w)).symm
  -- the dominated part
  have hC := expect_instT_le s d atoms T1 hs hlaw hk ha tab htab hu hψ
  rw [lawExp_psiOf s.G hG128 h01, ← hatoms] at hC
  -- the numbers
  obtain ⟨-, ht1eq⟩ := t1Frac_eq s hs c tab d
  obtain ⟨hρ0, hρ1⟩ := heavyRatio_lt_one s hs
  set A := (atoms.map fun a => fxR a.2 * φ (fxR a.1)).sum with hAdef
  set B1 := fxR (divUp (tab.getLastD ⟨0, 0, 0, 0⟩).Braw (tab.getLastD ⟨0, 0, 0, 0⟩).TH) with hB1
  set B2 := (((exactClasses s c).zip d.windows).map fun x =>
    (x.1.prod : ℝ) / 2 ^ 44 * fxR (windowPm x.1.mu x.2.1 x.2.2).2).sum with hB2
  set B3 := (((highClasses s c).zip d.kmax).map fun x =>
    (x.1.prod : ℝ) / 2 ^ 44 * fxR (poisTable x.1.mu x.2).2).sum with hB3
  set B4 := fxR (mulUp c.Fhi (c.pi.getD (s.RH + 1) 0)) * ((s.RH + 1 : ℕ) : ℝ) ^ 16 / 2 ^ 44 /
    (1 - heavyRatio s) with hB4
  have hA0 : 0 ≤ A := List.sum_nonneg fun y hy => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (fxR_nonneg _) (h01 _ (fxR_nonneg _)).1
  have hB10 : 0 ≤ B1 := fxR_nonneg _
  have hB20 : 0 ≤ B2 := List.sum_nonneg fun y hy => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (by positivity) (fxR_nonneg _)
  have hB30 : 0 ≤ B3 := List.sum_nonneg fun y hy => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg (by positivity) (fxR_nonneg _)
  have hB40 : 0 ≤ B4 :=
    div_nonneg (div_nonneg (mul_nonneg (fxR_nonneg _) (by positivity)) (by positivity)) (by linarith)
  have hsum : B1 + (B2 + B3) + B4 ≤ fxR T1 := by
    have htr : (((((exactClasses s c).zip d.windows).map fun x => x.1.prod * (windowPm x.1.mu x.2.1 x.2.2).2).sum +
        (((highClasses s c).zip d.kmax).map fun x => x.1.prod * (poisTable x.1.mu x.2).2).sum : ℕ) : ℝ) / 2 ^ 172 =
        B2 + B3 := by
      rw [Nat.cast_add, add_div, natCast_sum_mul_div, natCast_sum_mul_div]
    rw [← htr, ← ht1eq]
    have hpos : (0 : ℝ) < (t1Frac s c tab d).2 := by exact_mod_cast ht1pos
    rw [div_le_iff₀ hpos]
    unfold fxR
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have := (Nat.cast_le (α := ℝ)).2 ht1
    push_cast at this
    rw [cast_Fx] at this
    linarith
  rw [hΛ] at hA
  rw [hA]
  calc _ ≤ _ := hB
    _ ≤ (ENNReal.ofReal A + ENNReal.ofReal u * (ENNReal.ofReal B1 + ENNReal.ofReal (B2 + B3))) +
          ENNReal.ofReal u * ENNReal.ofReal B4 := add_le_add hC le_rfl
    _ = ENNReal.ofReal (A + u * (B1 + (B2 + B3) + B4)) := by
        rw [← ENNReal.ofReal_add hB10 (add_nonneg hB20 hB30), ← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_mul hu,
          ← ENNReal.ofReal_add hA0 (mul_nonneg hu (add_nonneg hB10 (add_nonneg hB20 hB30))),
          ← ENNReal.ofReal_add (add_nonneg hA0 (mul_nonneg hu (add_nonneg hB10 (add_nonneg hB20 hB30))))
            (mul_nonneg hu hB40)]
        congr 1
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by have := mul_le_mul_of_nonneg_left hsum hu; linarith)

end leanSphincs.V2
