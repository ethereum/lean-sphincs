module

public import Proof.V2.Cert.LawLow
public import Proof.V2.Cert.LawSubset

@[expose] public section

/-!
# The per-instance domination of the load law (SOUNDNESS-exactlow §1, §3, §4; PHASE2-v2 §2.3, §2.7)

One instance (load `r ∼ Pois(λ)`, then `r` uniform leaf tuples) contributes `T = V·1[r ≤ RH]` to the dominated
sum and `H = V·1[r > RH]` to the heavy part. This file proves
- **the class bound with the checker's folds** (`expect_valLaw_le_loadCls`): the classes of load `r` sorted by
  value (descending, `sortBy`) and with the small intensities folded into the previous kept class (`foldKept`)
  still dominate `E[h(V) | r]`, with total weight `2^(160 r)`;
- **the per-instance domination** (`instT_stLe`): `law(T) ≤st 𝓛_low + Σ_c v_c Pois(μ_c/L)` over the classes of
  `loadClasses` (intensity `μ_c` at scale `2^128` over the `L = 2^b` instances), from the class bound, `𝓛_low ≥ 0`
  on top, and the one-hot bound `oneHot_le_poisSum` under the subset condition `subset_cond`;
- **the heavy part** (`expect_heavy_le`): `L E[H] ≤ F_hi π_{RH+1} (RH+1)^16 2^-44/(1 − ρ)`.
-/

open ENNReal NNReal

namespace leanSphincs.V2

open Cert

variable [Params]

/-! ## Sorting and folding the classes -/

/-- Insertion is a permutation of the consed list. -/
theorem perm_insertBy {α : Type} (le : α → α → Bool) (x : α) :
    ∀ l : List α, (insertBy le x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertBy
    split
    · exact ((perm_insertBy le x ys).cons y).trans (List.Perm.swap x y ys)
    · exact List.Perm.refl _

/-- Repeated insertion from an accumulator is a permutation of the accumulator followed by the inputs. -/
theorem foldl_insertBy_perm {α : Type} (le : α → α → Bool) :
    ∀ xs acc : List α, (xs.foldl (fun acc x => insertBy le x acc) acc).Perm (acc ++ xs)
  | [], acc => by simp
  | x :: xs, acc => by
    rw [List.foldl_cons]
    exact (foldl_insertBy_perm le xs _).trans (((perm_insertBy le x acc).append_right xs).trans
      List.perm_middle.symm)

/-- Insertion sort is a permutation. -/
theorem sortBy_perm {α : Type} (le : α → α → Bool) (xs : List α) : (sortBy le xs).Perm xs := by
  unfold sortBy
  simpa using foldl_insertBy_perm le xs []

/-- Insertion into a sorted list keeps it sorted, for a total and transitive `le`. -/
theorem pairwise_insertBy {α : Type} (le : α → α → Bool) (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) (x : α) :
    ∀ l : List α, l.Pairwise (fun a b => le a b = true) →
      (insertBy le x l).Pairwise (fun a b => le a b = true)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    rw [List.pairwise_cons] at h
    unfold insertBy
    split
    · next hyx =>
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, pairwise_insertBy le htot htrans x ys h.2⟩
      rcases List.mem_cons.1 ((perm_insertBy le x ys).subset hz) with rfl | hz'
      · exact hyx
      · exact h.1 z hz'
    · next hyx =>
      have hxy : le x y = true := (htot x y).resolve_right hyx
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, List.pairwise_cons.2 h⟩
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact hxy
      · exact htrans _ _ _ hxy (h.1 z hz')

/-- Repeated insertion into a sorted accumulator gives a sorted list. -/
theorem foldl_insertBy_pairwise {α : Type} (le : α → α → Bool) (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ xs acc : List α, acc.Pairwise (fun a b => le a b = true) →
      (xs.foldl (fun acc x => insertBy le x acc) acc).Pairwise (fun a b => le a b = true)
  | [], _, h => h
  | x :: xs, acc, h => by
    rw [List.foldl_cons]
    exact foldl_insertBy_pairwise le htot htrans xs _ (pairwise_insertBy le htot htrans x acc h)

/-- Insertion sort sorts, for a total and transitive `le`. -/
theorem sortBy_pairwise {α : Type} (le : α → α → Bool) (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) (xs : List α) :
    (sortBy le xs).Pairwise fun a b => le a b = true :=
  foldl_insertBy_pairwise le htot htrans xs [] List.Pairwise.nil

/-- Folding from an accumulator keeps the total weight of the accumulator and the inputs. -/
theorem foldKept_sum_aux (r wr muN muD : ℕ) : ∀ acc cl : List (ℕ × ℕ),
    ((foldKept r wr muN muD acc cl).map (·.1)).sum = (acc.map (·.1)).sum + (cl.map (·.1)).sum
  | acc, [] => by simp [foldKept]
  | [], (p, v) :: cs => by
    rw [foldKept, foldKept_sum_aux]
    simp
  | (p0, v0) :: acc, (p, v) :: cs => by
    rw [foldKept]
    split <;> rw [foldKept_sum_aux] <;> simp <;> omega

/-- Folding keeps the total weight. -/
theorem foldKept_sum (r wr muN muD : ℕ) (cl : List (ℕ × ℕ)) :
    ((foldKept r wr muN muD [] cl).map (·.1)).sum = (cl.map (·.1)).sum := by
  rw [foldKept_sum_aux]; simp

/-- Folding from an accumulator whose head value dominates the remaining (descending) inputs only raises
`Σ p H(v)`, for a nondecreasing `H`. -/
theorem foldKept_le_aux (r wr muN muD : ℕ) (H : ℕ → ℝ≥0∞) (hH : Monotone H) :
    ∀ acc cl : List (ℕ × ℕ),
    cl.Pairwise (fun a b => b.2 ≤ a.2) → (∀ a ∈ acc.head?, ∀ c ∈ cl, c.2 ≤ a.2) →
    (acc.map fun x => (x.1 : ℝ≥0∞) * H x.2).sum + (cl.map fun x => (x.1 : ℝ≥0∞) * H x.2).sum ≤
      ((foldKept r wr muN muD acc cl).map fun x => (x.1 : ℝ≥0∞) * H x.2).sum
  | acc, [], _, _ => by simp [foldKept]
  | [], (p, v) :: cs, hcl, _ => by
    rw [foldKept]
    rw [List.pairwise_cons] at hcl
    refine le_trans (le_of_eq ?_) (foldKept_le_aux r wr muN muD H hH [(p, v)] cs hcl.2 ?_)
    · simp
    · intro a ha c hc
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
      subst ha
      exact hcl.1 c hc
  | (p0, v0) :: acc, (p, v) :: cs, hcl, hacc => by
    rw [List.pairwise_cons] at hcl
    have hv : v ≤ v0 := hacc (p0, v0) (by simp) (p, v) (by simp)
    rw [foldKept]
    split
    · refine le_trans ?_ (foldKept_le_aux r wr muN muD H hH _ cs hcl.2 ?_)
      · simp only [List.map_cons, List.sum_cons]
        push_cast
        calc (p0 : ℝ≥0∞) * H v0 + (acc.map fun x => (x.1 : ℝ≥0∞) * H x.2).sum +
              ((p : ℝ≥0∞) * H v + (cs.map fun x => (x.1 : ℝ≥0∞) * H x.2).sum)
            ≤ (p0 : ℝ≥0∞) * H v0 + (acc.map fun x => (x.1 : ℝ≥0∞) * H x.2).sum +
              ((p : ℝ≥0∞) * H v0 + (cs.map fun x => (x.1 : ℝ≥0∞) * H x.2).sum) := by
              gcongr
              exact hH hv
          _ = _ := by ring
      · intro a ha c hc
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
        subst ha
        exact hacc (p0, v0) (by simp) c (List.mem_cons_of_mem _ hc)
    · refine le_trans (le_of_eq ?_) (foldKept_le_aux r wr muN muD H hH _ cs hcl.2 ?_)
      · simp only [List.map_cons, List.sum_cons]
        ring
      · intro a ha c hc
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
        subst ha
        exact hcl.1 c hc

/-- **Folding moves weight up**: on classes sorted by value descending, `Σ p H(v)` can only grow for a
nondecreasing `H`. -/
theorem foldKept_le (r wr muN muD : ℕ) (cl : List (ℕ × ℕ)) (hcl : cl.Pairwise fun a b => b.2 ≤ a.2)
    (H : ℕ → ℝ≥0∞) (hH : Monotone H) :
    (cl.map fun x => (x.1 : ℝ≥0∞) * H x.2).sum ≤
      ((foldKept r wr muN muD [] cl).map fun x => (x.1 : ℝ≥0∞) * H x.2).sum := by
  have := foldKept_le_aux r wr muN muD H hH [] cl hcl (by simp)
  simpa using this

/-! ## The classes of one instance -/

/-- The intensity `μ/L` per instance of a class of intensity `μ` (at scale `2^128`) over the `L = 2^b` instances. -/
noncomputable def muInst (s : Statement) (m : ℕ) : ℝ≥0 := ⟨fxR m, fxR_nonneg m⟩ / 2 ^ s.b

/-- The intensity factor `mulUp(F_E or F_hi, π_r)` of load `r`. -/
def loadWr (s : Statement) (c : LawCoeffs) (r : ℕ) : ℕ := mulUp (if r ≤ s.RX then c.FE else c.Fhi) (c.pi.getD r 0)

/-- The folded classes `(weight over 2^(160 r), value over 2^44)` of load `r = RL + 1 + i` (as in `loadClasses`). -/
def loadCls (s : Statement) (c : LawCoeffs) (i : ℕ) : List (ℕ × ℕ) :=
  foldKept (s.RL + 1 + i) (loadWr s c (s.RL + 1 + i)) s.muMin.1 s.muMin.2 []
    (sortBy (fun a b => decide (b.2 ≤ a.2)) (instanceClasses (s.RL + 1 + i) (s.J.getD i 0)))

/-- One class of load `r = RL + 1 + i` for one instance: value `v`, intensity `μ/L`, probability
`P(load = r) P(class | r)`. -/
noncomputable def clsTuple (s : Statement) (c : LawCoeffs) (i : ℕ) (x : ℕ × ℕ) : ℝ × ℝ≥0 × ℝ :=
  ((x.2 : ℝ) / 2 ^ 44,
    muInst s (mulUp (loadWr s c (s.RL + 1 + i)) (cdiv x.1 (2 ^ (160 * (s.RL + 1 + i) - 128)))),
    poisR (lamS s) (s.RL + 1 + i) * x.1 / 2 ^ (160 * (s.RL + 1 + i)))

/-- All classes of loads `RL+1..RH` for one instance, in the order of `loadClasses`. -/
noncomputable def instCls (s : Statement) (c : LawCoeffs) : List (ℝ × ℝ≥0 × ℝ) :=
  (List.range (s.RH - s.RL)).flatMap fun i => (loadCls s c i).map (clsTuple s c i)

theorem instCls_map (s : Statement) (c : LawCoeffs) :
    (instCls s c).map (fun x => (x.1, x.2.1)) =
      (loadClasses s c).map fun cl => ((cl.prod : ℝ) / 2 ^ 44, muInst s cl.mu) := by
  unfold instCls loadClasses
  simp only [List.map_flatMap, List.map_map]
  congr 1

/-- The load splits used below: `1 ≤ RL < RX ≤ RH` and `J_r ≤ 16`. -/
theorem stmt_facts {s : Statement} (hs : statementOk s = true) :
    1 ≤ s.RL ∧ s.RL < s.RX ∧ s.RX ≤ s.RH ∧ ∀ j ∈ s.J, j ≤ 16 := by
  simp only [statementOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  exact ⟨hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩

/-- Every detail depth `J.getD i 0` is at most `16`. -/
theorem J_getD_le {s : Statement} (hs : statementOk s = true) (i : ℕ) : s.J.getD i 0 ≤ 16 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : s.J[i]? with
  | none => simp
  | some j => simpa using (stmt_facts hs).2.2.2 j (List.mem_of_getElem? h)

/-- The folded classes of every load have total weight `2^(160 r)`. -/
theorem loadCls_sum (s : Statement) (hs : statementOk s = true) (c : LawCoeffs) (i : ℕ) :
    ((loadCls s c i).map (·.1)).sum = 2 ^ (160 * (s.RL + 1 + i)) := by
  unfold loadCls
  rw [foldKept_sum, ((sortBy_perm _ _).map _).sum_eq, instanceClasses_sum _ _ (J_getD_le hs i)]

/-- **The class bound of load `r = RL + 1 + i`** with the checker's sort and folds (`i < RH − RL`). -/
theorem expect_valLaw_le_loadCls (s : Statement) (hs : statementOk s = true) (hk : forsTrees = 16)
    (ha : forsHeight = 10) (i : ℕ) (hi : i < s.RH - s.RL) (h : ℝ → ℝ≥0∞) (hh : Monotone h) :
    expect (valLaw (s.RL + 1 + i)) h ≤
        ((loadCls s (lawCoeffs s) i).map fun x =>
          ((x.1 : ℝ≥0∞) / 2 ^ (160 * (s.RL + 1 + i))) * h ((x.2 : ℝ) / 2 ^ 44)).sum ∧
      ((loadCls s (lawCoeffs s) i).map (·.1)).sum = 2 ^ (160 * (s.RL + 1 + i)) := by
  refine ⟨?_, loadCls_sum s hs _ i⟩
  have hJ := J_getD_le hs i
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ → ℝ≥0∞,
      H = fun n : ℕ => ((2 : ℝ≥0∞) ^ (160 * (s.RL + 1 + i)))⁻¹ * h ((n : ℝ) / 2 ^ 44) := ⟨_, rfl⟩
  have hH : Monotone H := fun a b hab => by
    rw [hHdef]
    exact mul_le_mul_right (hh (div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity))) _
  have hrw : ∀ l : List (ℕ × ℕ),
      (l.map fun x => ((x.1 : ℝ≥0∞) / 2 ^ (160 * (s.RL + 1 + i))) * h ((x.2 : ℝ) / 2 ^ 44)).sum =
        (l.map fun x => (x.1 : ℝ≥0∞) * H x.2).sum := fun l => by
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [hHdef, div_eq_mul_inv]
    ring
  have hsort : (sortBy (fun a b : ℕ × ℕ => decide (b.2 ≤ a.2))
      (instanceClasses (s.RL + 1 + i) (s.J.getD i 0))).Pairwise fun a b => b.2 ≤ a.2 :=
    (sortBy_pairwise _ (fun a b => by simp only [decide_eq_true_eq]; exact le_total _ _)
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega) _).imp
      fun hd => of_decide_eq_true hd
  rw [hrw]
  calc expect (valLaw (s.RL + 1 + i)) h
      ≤ ((instanceClasses (s.RL + 1 + i) (s.J.getD i 0)).map fun x => (x.1 : ℝ≥0∞) * H x.2).sum := by
        rw [← hrw]; exact expect_valLaw_le_classes hk ha _ _ hJ h hh
    _ = ((sortBy (fun a b : ℕ × ℕ => decide (b.2 ≤ a.2)) (instanceClasses (s.RL + 1 + i) (s.J.getD i 0))).map
          fun x => (x.1 : ℝ≥0∞) * H x.2).sum := ((sortBy_perm _ _).map _).sum_eq.symm
    _ ≤ _ := foldKept_le _ _ _ _ _ hsort H hH

/-! ## The per-instance domination -/

/-- The low law is supported on `[0, ∞)`. -/
theorem lowLaw_support_nonneg (hk : forsTrees = 16) (lam : ℝ≥0) (RL : ℕ) :
    ∀ x ∈ (lowLaw lam RL).support, 0 ≤ x := by
  intro x hx
  rw [lowLaw, PMF.mem_support_bind_iff] at hx
  obtain ⟨r, -, hx⟩ := hx
  exact (valLaw_support hk r x hx).1

/-- Adding an independent `𝓛_low` raises a nondecreasing test function. -/
theorem le_expect_lowLaw (hk : forsTrees = 16) (lam : ℝ≥0) (RL : ℕ) (g : ℝ → ℝ≥0∞) (hg : Monotone g)
    (v : ℝ) : g v ≤ expect (lowLaw lam RL) fun y => g (v + y) :=
  calc g v = expect (lowLaw lam RL) fun _ => g v := (expect_const _ _).symm
    _ ≤ _ := expect_mono_support _ fun y hy => hg (by linarith [lowLaw_support_nonneg hk lam RL y hy])

/-- Partial sums of the Poisson weights are at most `1`. -/
theorem poisR_sum_le_one (lam : ℝ≥0) (n : ℕ) : ∑ k ∈ Finset.range n, poisR lam k ≤ 1 := by
  have h : ENNReal.ofReal (∑ k ∈ Finset.range n, poisR lam k) ≤ 1 := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => poisR_nonneg lam.coe_nonneg k]
    calc ∑ k ∈ Finset.range n, ENNReal.ofReal (poisR lam k) = ∑ k ∈ Finset.range n, poisPMF lam k := rfl
      _ ≤ ∑' k, poisPMF lam k := sum_le_tsum _
      _ = 1 := PMF.tsum_coe _
  exact ENNReal.ofReal_le_one.1 h

/-- `Σ_ℕ x.1` cast to `ℝ`. -/
theorem cast_sum_fst (l : List (ℕ × ℕ)) :
    ((l.map fun x => (x.1 : ℝ)).sum) = (((l.map (·.1)).sum : ℕ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The class probabilities of load `r = RL + 1 + i` sum to `π_r`. -/
theorem sum_p_loadCls (s : Statement) (hs : statementOk s = true) (c : LawCoeffs) (i : ℕ) :
    ((loadCls s c i).map fun x => (clsTuple s c i x).2.2).sum = poisR (lamS s) (s.RL + 1 + i) := by
  have h := loadCls_sum s hs c i
  have hf : (fun x : ℕ × ℕ => (clsTuple s c i x).2.2) = fun x =>
      poisR (lamS s) (s.RL + 1 + i) / 2 ^ (160 * (s.RL + 1 + i)) * (x.1 : ℝ) := by
    funext x
    simp only [clsTuple]
    ring
  rw [hf, List.sum_map_mul_left, cast_sum_fst, h]
  push_cast
  field_simp

/-- The class probabilities of the loads `RL + 1 + f j`, `j < n`, sum to `Σ_j π_{RL+1+f j}`. -/
theorem sum_p_flatMap (s : Statement) (hs : statementOk s = true) (c : LawCoeffs) (n : ℕ) (f : ℕ → ℕ) :
    (((List.range n).flatMap fun j => (loadCls s c (f j)).map (clsTuple s c (f j))).map fun x => x.2.2).sum =
      ∑ j ∈ Finset.range n, poisR (lamS s) (s.RL + 1 + f j) := by
  rw [InstLaw.sum_map_flatMap, sum_map_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.map_map]
  exact sum_p_loadCls s hs c (f j)

/-- **The intensity of one class** dominates `K p` when `2^b K ≤ F_E` (exact) resp. `F_hi` (high). -/
theorem clsTuple_bound (s : Statement) (hs : statementOk s = true) (i : ℕ) (hi : i < s.RH - s.RL)
    (x : ℕ × ℕ) (K : ℝ)
    (hKW : (2 ^ s.b : ℝ) * K ≤
      fxR (if s.RL + 1 + i ≤ s.RX then (lawCoeffs s).FE else (lawCoeffs s).Fhi)) :
    0 ≤ (clsTuple s (lawCoeffs s) i x).2.2 ∧
      K * (clsTuple s (lawCoeffs s) i x).2.2 ≤ ((clsTuple s (lawCoeffs s) i x).2.1 : ℝ) := by
  have hπ : 0 ≤ poisR (lamS s) (s.RL + 1 + i) := poisR_nonneg (lamS s).coe_nonneg _
  have hq : 0 ≤ (x.1 : ℝ) / 2 ^ (160 * (s.RL + 1 + i)) := by positivity
  have hp : (clsTuple s (lawCoeffs s) i x).2.2 =
      poisR (lamS s) (s.RL + 1 + i) * ((x.1 : ℝ) / 2 ^ (160 * (s.RL + 1 + i))) := by
    simp only [clsTuple, mul_div_assoc]
  have hmu : ((clsTuple s (lawCoeffs s) i x).2.1 : ℝ) =
      fxR (mulUp (loadWr s (lawCoeffs s) (s.RL + 1 + i)) (cdiv x.1 (2 ^ (160 * (s.RL + 1 + i) - 128)))) /
        2 ^ s.b := by
    simp only [clsTuple, muInst]
    exact (NNReal.coe_div (⟨_, fxR_nonneg _⟩ : ℝ≥0) (2 ^ s.b)).trans
      (by rw [NNReal.coe_pow, NNReal.coe_ofNat]; rfl)
  refine ⟨by rw [hp]; exact mul_nonneg hπ hq, ?_⟩
  rw [hp, hmu, le_div_iff₀ (by positivity)]
  have h1 := le_fxR_classMu (loadWr s (lawCoeffs s) (s.RL + 1 + i)) x.1 (s.RL + 1 + i) (by omega)
  have h2 : fxR (if s.RL + 1 + i ≤ s.RX then (lawCoeffs s).FE else (lawCoeffs s).Fhi) *
      fxR ((piTab s).getD (s.RL + 1 + i) 0) ≤ fxR (loadWr s (lawCoeffs s) (s.RL + 1 + i)) :=
    le_fxR_mulUp _ _
  have h3 : poisR (lamS s) (s.RL + 1 + i) ≤ fxR ((piTab s).getD (s.RL + 1 + i) 0) :=
    poisR_le_piTab s hs _ (by omega)
  calc K * (poisR (lamS s) (s.RL + 1 + i) * ((x.1 : ℝ) / 2 ^ (160 * (s.RL + 1 + i)))) * 2 ^ s.b
      = (2 ^ s.b * K) * poisR (lamS s) (s.RL + 1 + i) * ((x.1 : ℝ) / 2 ^ (160 * (s.RL + 1 + i))) := by ring
    _ ≤ fxR (if s.RL + 1 + i ≤ s.RX then (lawCoeffs s).FE else (lawCoeffs s).Fhi) *
          fxR ((piTab s).getD (s.RL + 1 + i) 0) * ((x.1 : ℝ) / 2 ^ (160 * (s.RL + 1 + i))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hKW h3 hπ (fxR_nonneg _)) hq
    _ ≤ fxR (loadWr s (lawCoeffs s) (s.RL + 1 + i)) * ((x.1 : ℝ) / 2 ^ (160 * (s.RL + 1 + i))) :=
        mul_le_mul_of_nonneg_right h2 hq
    _ ≤ _ := h1

/-- The classes of one instance: the exact block (loads `≤ RX`) followed by the high block. -/
theorem instCls_split (s : Statement) (hs : statementOk s = true) (c : LawCoeffs) :
    instCls s c = (List.range (s.RX - s.RL)).flatMap (fun i => (loadCls s c i).map (clsTuple s c i)) ++
      (List.range (s.RH - s.RX)).flatMap
        (fun j => (loadCls s c (s.RX - s.RL + j)).map (clsTuple s c (s.RX - s.RL + j))) := by
  obtain ⟨-, h2, h3, -⟩ := stmt_facts hs
  unfold instCls
  rw [show s.RH - s.RL = (s.RX - s.RL) + (s.RH - s.RX) by omega, List.range_add, List.flatMap_append,
    List.flatMap_map]

/-- **The subset condition** for the classes of one instance. -/
theorem instCls_subset (s : Statement) (hs : statementOk s = true) (hc : coeffsOk s (lawCoeffs s) = true) :
    ∀ U : Multiset (ℝ × ℝ≥0 × ℝ),
      U ≤ ((instCls s (lawCoeffs s) : List (ℝ × ℝ≥0 × ℝ)) : Multiset _) →
      (U.map fun c => c.2.2).sum ≤ 1 - Real.exp (-(U.map fun c => (c.2.1 : ℝ)).sum) := by
  obtain ⟨-, hRLX, hRXH, -⟩ := stmt_facts hs
  obtain ⟨-, -, hPH, hFhi, hsE1, hsE, hcE, hFE⟩ := lawCoeffs_bounds s hs hc
  have hpos : 0 < oneMinusLamDn s (s.RX + 2) := by
    have hc' := hc
    simp only [coeffsOk, Bool.and_eq_true, decide_eq_true_eq] at hc'
    exact hc'.1.1.2
  have hPH0 : 0 ≤ fxR (lawCoeffs s).pH := fxR_nonneg _
  have ht : 0 < 1 - fxR (lawCoeffs s).pH := by linarith
  have hcE0 : 0 ≤ fxR (lawCoeffs s).cE := fxR_nonneg _
  rw [instCls_split s hs]
  refine subset_cond _ _ hPH hsE1 hcE ?_ ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hx
    obtain ⟨i, hi, y, -, rfl⟩ := hx
    have hle : s.RL + 1 + i ≤ s.RX := by omega
    have hK : (2 ^ s.b : ℝ) * (fxR (lawCoeffs s).cE / (1 - fxR (lawCoeffs s).pH)) ≤
        fxR (if s.RL + 1 + i ≤ s.RX then (lawCoeffs s).FE else (lawCoeffs s).Fhi) := by
      simp only [hle, ↓reduceIte]
      calc (2 ^ s.b : ℝ) * (fxR (lawCoeffs s).cE / (1 - fxR (lawCoeffs s).pH))
          = 2 ^ s.b / (1 - fxR (lawCoeffs s).pH) * fxR (lawCoeffs s).cE := by ring
        _ ≤ fxR (lawCoeffs s).Fhi * fxR (lawCoeffs s).cE := mul_le_mul_of_nonneg_right hFhi hcE0
        _ ≤ _ := hFE
    obtain ⟨h0, h1⟩ := clsTuple_bound s hs i (by omega) y _ hK
    refine ⟨h0, ?_⟩
    calc fxR (lawCoeffs s).cE * (clsTuple s (lawCoeffs s) i y).2.2 / (1 - fxR (lawCoeffs s).pH)
        = fxR (lawCoeffs s).cE / (1 - fxR (lawCoeffs s).pH) * (clsTuple s (lawCoeffs s) i y).2.2 := by ring
      _ ≤ _ := h1
  · intro x hx
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hx
    obtain ⟨j, hj, y, -, rfl⟩ := hx
    have hle : ¬ s.RL + 1 + (s.RX - s.RL + j) ≤ s.RX := by omega
    have hK : (2 ^ s.b : ℝ) * (1 / (1 - fxR (lawCoeffs s).pH)) ≤
        fxR (if s.RL + 1 + (s.RX - s.RL + j) ≤ s.RX then (lawCoeffs s).FE else (lawCoeffs s).Fhi) := by
      simp only [hle, ↓reduceIte]
      calc (2 ^ s.b : ℝ) * (1 / (1 - fxR (lawCoeffs s).pH)) = 2 ^ s.b / (1 - fxR (lawCoeffs s).pH) := by ring
        _ ≤ _ := hFhi
    obtain ⟨h0, h1⟩ := clsTuple_bound s hs (s.RX - s.RL + j) (by omega) y _ hK
    refine ⟨h0, ?_⟩
    calc (clsTuple s (lawCoeffs s) (s.RX - s.RL + j) y).2.2 / (1 - fxR (lawCoeffs s).pH)
        = 1 / (1 - fxR (lawCoeffs s).pH) * (clsTuple s (lawCoeffs s) (s.RX - s.RL + j) y).2.2 := by ring
      _ ≤ _ := h1
  · refine (le_of_eq (sum_p_flatMap s hs _ _ fun i => i)).trans ?_
    rw [div_le_iff₀ ht] at hsE
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) hsE
    simp only [Finset.mem_range] at hi
    exact poisR_le_piTab s hs _ (by omega)
  · refine (le_of_eq (sum_p_flatMap s hs _ _ fun j => s.RX - s.RL + j)).trans ?_
    have htail := tail_le_tailUp s hs s.RX (by omega) hpos
    have hsplit := Finset.sum_range_add (fun k => poisR (lamS s) k) (s.RX + 1) (s.RH - s.RX)
    have hle1 := poisR_sum_le_one (lamS s) (s.RX + 1 + (s.RH - s.RX))
    have heq : ∑ j ∈ Finset.range (s.RH - s.RX), poisR (lamS s) (s.RL + 1 + (s.RX - s.RL + j)) =
        ∑ j ∈ Finset.range (s.RH - s.RX), poisR (lamS s) (s.RX + 1 + j) :=
      Finset.sum_congr rfl fun j _ => by congr 1; omega
    rw [heq]
    show _ ≤ fxR (tailUp s (piTab s) s.RX)
    linarith

/-- **The per-instance domination** (SOUNDNESS-exactlow §3–§4): `T = V·1[r ≤ RH]` is stochastically below
`𝓛_low + Σ_c v_c Pois(μ_c/L)`. -/
theorem instT_stLe (s : Statement) (hs : statementOk s = true) (hc : coeffsOk s (lawCoeffs s) = true)
    (hk : forsTrees = 16) (ha : forsHeight = 10) :
    StLe ((instData (lamS s)).map fun w => if Multiset.card w ≤ s.RH then instValue w else 0)
      (poisSum (lowLaw (lamS s) s.RL)
        ((loadClasses s (lawCoeffs s)).map fun cl => ((cl.prod : ℝ) / 2 ^ 44, muInst s cl.mu))) := by
  obtain ⟨-, hRLX, hRXH, -⟩ := stmt_facts hs
  unfold StLe
  intro g hg
  have hLnn := lowLaw_support_nonneg hk (lamS s) s.RL
  have hg0 : g 0 ≤ expect (lowLaw (lamS s) s.RL) g := by
    simpa using le_expect_lowLaw hk (lamS s) s.RL g hg 0
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ≥0∞, φ = fun r => if r ≤ s.RH then expect (valLaw r) g else g 0 :=
    ⟨_, rfl⟩
  have hLHS : expect ((instData (lamS s)).map fun w => if Multiset.card w ≤ s.RH then instValue w else 0) g =
      ∑' r, poisPMF (lamS s) r * φ r := by
    rw [expect_map, instData, expect_bind]
    show ∑' r, poisPMF (lamS s) r * expect (tuplesLaw r) _ = _
    refine tsum_congr fun r => ?_
    congr 1
    rw [expect_congr_support (tuplesLaw r) (g := fun w => g (if r ≤ s.RH then instValue w else 0))
      fun w hw => by rw [tuplesLaw_card r w hw], hφ]
    by_cases hr : r ≤ s.RH
    · simp only [hr, ↓reduceIte]
      rw [valLaw, expect_map]
    · simp only [hr, ↓reduceIte]
      exact expect_const _ _
  have hdec : ∀ F : ℕ → ℝ≥0∞, ∑' r, F r = ∑ r ∈ Finset.range (s.RL + 1), F r +
      ∑ i ∈ Finset.range (s.RH - s.RL), F (s.RL + 1 + i) + ∑' k, F (k + (s.RH + 1)) := by
    intro F
    rw [← Finset.sum_range_add, show s.RL + 1 + (s.RH - s.RL) = s.RH + 1 by omega]
    exact (Summable.sum_add_tsum_nat_add' (f := F) (k := s.RH + 1) CompleteLattice.summable).symm
  obtain ⟨Plow, hPlow⟩ : ∃ P : ℝ≥0∞, P = ∑ r ∈ Finset.range (s.RL + 1), poisPMF (lamS s) r :=
    ⟨_, rfl⟩
  have hPlow0 : Plow ≠ 0 := by
    have := poisR_sum_pos (lamS s) s.RL
    rw [hPlow]
    rw [show (∑ r ∈ Finset.range (s.RL + 1), poisPMF (lamS s) r) =
        ∑ r ∈ Finset.range (s.RL + 1), ENNReal.ofReal (poisR (lamS s) r) from rfl,
      ← ENNReal.ofReal_sum_of_nonneg fun r _ => poisR_nonneg (lamS s).coe_nonneg r]
    exact (ENNReal.ofReal_pos.2 this).ne'
  have hPlowT : Plow ≠ ⊤ := by rw [hPlow]; exact ENNReal.sum_ne_top.2 fun r _ => PMF.apply_ne_top _ _
  have hlow : ∑ r ∈ Finset.range (s.RL + 1), poisPMF (lamS s) r * φ r =
      Plow * expect (lowLaw (lamS s) s.RL) g := by
    have h1 : ∑ r ∈ Finset.range (s.RL + 1), poisPMF (lamS s) r * φ r =
        ∑ r ∈ Finset.range (s.RL + 1), poisPMF (lamS s) r * expect (valLaw r) g :=
      Finset.sum_congr rfl fun r hr => by
        simp only [Finset.mem_range] at hr
        simp only [hφ, show r ≤ s.RH by omega, ↓reduceIte]
    rw [expect_lowLaw, ← hPlow, h1, mul_comm Plow, mul_assoc, ENNReal.inv_mul_cancel hPlow0 hPlowT, mul_one]
  have hmid : ∑ i ∈ Finset.range (s.RH - s.RL), poisPMF (lamS s) (s.RL + 1 + i) * φ (s.RL + 1 + i) ≤
      ((instCls s (lawCoeffs s)).map fun c =>
        ENNReal.ofReal c.2.2 * expect (lowLaw (lamS s) s.RL) fun x => g (c.1 + x)).sum := by
    unfold instCls
    rw [InstLaw.sum_map_flatMap, sum_map_range]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hr : s.RL + 1 + i ≤ s.RH := by omega
    simp only [hφ, hr, ↓reduceIte]
    obtain ⟨hb, -⟩ := expect_valLaw_le_loadCls s hs hk ha i hi g hg
    rw [List.map_map]
    calc poisPMF (lamS s) (s.RL + 1 + i) * expect (valLaw (s.RL + 1 + i)) g
        ≤ poisPMF (lamS s) (s.RL + 1 + i) * ((loadCls s (lawCoeffs s) i).map fun x =>
            ((x.1 : ℝ≥0∞) / 2 ^ (160 * (s.RL + 1 + i))) * g ((x.2 : ℝ) / 2 ^ 44)).sum :=
          mul_le_mul_right hb _
      _ = ((loadCls s (lawCoeffs s) i).map fun x => poisPMF (lamS s) (s.RL + 1 + i) *
            ((x.1 : ℝ≥0∞) / 2 ^ (160 * (s.RL + 1 + i))) * g ((x.2 : ℝ) / 2 ^ 44)).sum := by
          rw [← List.sum_map_mul_left]
          congr 1
          refine List.map_congr_left fun x _ => ?_
          ring
      _ ≤ _ := by
          refine List.sum_le_sum fun x _ => ?_
          show _ ≤ ENNReal.ofReal (poisR (lamS s) (s.RL + 1 + i) * x.1 / 2 ^ (160 * (s.RL + 1 + i))) *
            expect (lowLaw (lamS s) s.RL) fun y => g ((x.2 : ℝ) / 2 ^ 44 + y)
          have hof : ENNReal.ofReal (poisR (lamS s) (s.RL + 1 + i) * x.1 / 2 ^ (160 * (s.RL + 1 + i))) =
              poisPMF (lamS s) (s.RL + 1 + i) * ((x.1 : ℝ≥0∞) / 2 ^ (160 * (s.RL + 1 + i))) := by
            rw [mul_div_assoc, ENNReal.ofReal_mul (poisR_nonneg (lamS s).coe_nonneg _),
              ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
              ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
            rfl
          rw [hof]
          exact mul_le_mul_right (le_expect_lowLaw hk _ _ g hg _) _
  have hheavy : ∑' k, poisPMF (lamS s) (k + (s.RH + 1)) * φ (k + (s.RH + 1)) ≤
      (∑' k, poisPMF (lamS s) (k + (s.RH + 1))) * expect (lowLaw (lamS s) s.RL) g := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun k => ?_
    have hk' : ¬ k + (s.RH + 1) ≤ s.RH := by omega
    simp only [hφ, hk', ↓reduceIte]
    exact mul_le_mul_right hg0 _
  have hmass : Plow + ∑' k, poisPMF (lamS s) (k + (s.RH + 1)) =
      ENNReal.ofReal (1 - ((instCls s (lawCoeffs s)).map fun c => c.2.2).sum) := by
    have h1 := hdec fun r => poisPMF (lamS s) r
    rw [PMF.tsum_coe] at h1
    have hB : ENNReal.ofReal ((instCls s (lawCoeffs s)).map fun c => c.2.2).sum =
        ∑ i ∈ Finset.range (s.RH - s.RL), poisPMF (lamS s) (s.RL + 1 + i) := by
      rw [show ((instCls s (lawCoeffs s)).map fun c => c.2.2).sum =
          ∑ i ∈ Finset.range (s.RH - s.RL), poisR (lamS s) (s.RL + 1 + i) from sum_p_flatMap s hs _ _ fun i => i,
        ENNReal.ofReal_sum_of_nonneg fun i _ => poisR_nonneg (lamS s).coe_nonneg _]
      rfl
    have hBT : ∑ i ∈ Finset.range (s.RH - s.RL), poisPMF (lamS s) (s.RL + 1 + i) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _
    have hnn : 0 ≤ ((instCls s (lawCoeffs s)).map fun c => c.2.2).sum := by
      exact (Finset.sum_nonneg fun i _ => poisR_nonneg (lamS s).coe_nonneg _).trans_eq
        (sum_p_flatMap s hs _ _ fun i => i).symm
    rw [ENNReal.ofReal_sub 1 hnn, ENNReal.ofReal_one, hB, h1, ← hPlow]
    symm
    exact ENNReal.sub_eq_of_eq_add hBT (by ring)
  have hmem : ∀ c ∈ instCls s (lawCoeffs s), ∃ i x, c = clsTuple s (lawCoeffs s) i x := by
    intro c hc
    unfold instCls at hc
    simp only [List.mem_flatMap, List.mem_map] at hc
    obtain ⟨i, -, x, -, rfl⟩ := hc
    exact ⟨i, x, rfl⟩
  have hv : ∀ c ∈ instCls s (lawCoeffs s), 0 ≤ c.1 := fun c hc => by
    obtain ⟨i, x, rfl⟩ := hmem c hc
    simp only [clsTuple]
    positivity
  have hp : ∀ c ∈ instCls s (lawCoeffs s), 0 ≤ c.2.2 := fun c hc => by
    obtain ⟨i, x, rfl⟩ := hmem c hc
    simp only [clsTuple]
    exact div_nonneg (mul_nonneg (poisR_nonneg (lamS s).coe_nonneg _) (Nat.cast_nonneg _)) (by positivity)
  have hd := hdec fun r => poisPMF (lamS s) r * φ r
  rw [hLHS, hd, hlow, ← instCls_map]
  calc Plow * expect (lowLaw (lamS s) s.RL) g +
        ∑ i ∈ Finset.range (s.RH - s.RL), poisPMF (lamS s) (s.RL + 1 + i) * φ (s.RL + 1 + i) +
        ∑' k, poisPMF (lamS s) (k + (s.RH + 1)) * φ (k + (s.RH + 1))
      ≤ Plow * expect (lowLaw (lamS s) s.RL) g +
        ((instCls s (lawCoeffs s)).map fun c =>
          ENNReal.ofReal c.2.2 * expect (lowLaw (lamS s) s.RL) fun x => g (c.1 + x)).sum +
        (∑' k, poisPMF (lamS s) (k + (s.RH + 1))) * expect (lowLaw (lamS s) s.RL) g :=
        add_le_add (add_le_add le_rfl hmid) hheavy
    _ = (Plow + ∑' k, poisPMF (lamS s) (k + (s.RH + 1))) * expect (lowLaw (lamS s) s.RL) g +
        ((instCls s (lawCoeffs s)).map fun c =>
          ENNReal.ofReal c.2.2 * expect (lowLaw (lamS s) s.RL) fun x => g (c.1 + x)).sum := by ring
    _ ≤ _ := by
        rw [hmass]
        exact oneHot_le_poisSum _ hLnn _ hv hp (instCls_subset s hs hc) g hg

/-! ## The heavy part -/

/-- **The heavy part** (SOUNDNESS-exactlow §4; PHASE2-v2 §2.7): `L E[V·1[r > RH]] ≤ F_hi π_{RH+1} (RH+1)^16
2^-44/(1 − ρ)`. -/
theorem expect_heavy_le (s : Statement) (hs : statementOk s = true) (hc : coeffsOk s (lawCoeffs s) = true)
    (hk : forsTrees = 16) :
    (2 ^ s.b : ℝ≥0∞) * expect (instData (lamS s))
        (fun w => ENNReal.ofReal (if Multiset.card w ≤ s.RH then 0 else instValue w)) ≤
      ENNReal.ofReal (fxR (mulUp (lawCoeffs s).Fhi ((lawCoeffs s).pi.getD (s.RH + 1) 0)) *
        ((s.RH + 1 : ℕ) : ℝ) ^ 16 / 2 ^ 44 / (1 - heavyRatio s)) := by
  obtain ⟨-, -, hPH, hFhi, -⟩ := lawCoeffs_bounds s hs hc
  obtain ⟨hρ0, hρ1⟩ := heavyRatio_lt_one s hs
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = fxR ((piTab s).getD (s.RH + 1) 0) * ((s.RH + 1 : ℕ) : ℝ) ^ 16 / (1 - heavyRatio s) / 2 ^ 44 :=
    ⟨_, rfl⟩
  have hE : expect (instData (lamS s))
      (fun w => ENNReal.ofReal (if Multiset.card w ≤ s.RH then 0 else instValue w)) ≤ ENNReal.ofReal B := by
    rw [instData, expect_bind]
    show ∑' r, poisPMF (lamS s) r * expect (tuplesLaw r) _ ≤ _
    calc ∑' r, poisPMF (lamS s) r * expect (tuplesLaw r)
          (fun w => ENNReal.ofReal (if Multiset.card w ≤ s.RH then 0 else instValue w))
        ≤ ∑' r, ENNReal.ofReal (if s.RH < r then poisR (lamS s) r * (r : ℝ) ^ 16 / 2 ^ 44 else 0) := by
          refine tsum_le_tsum fun r => ?_
          rw [expect_congr_support (tuplesLaw r)
            (g := fun w => ENNReal.ofReal (if r ≤ s.RH then 0 else instValue w))
            fun w hw => by rw [tuplesLaw_card r w hw]]
          by_cases hr : r ≤ s.RH
          · have hr' : ¬ s.RH < r := by omega
            simp only [hr, hr', ↓reduceIte, ENNReal.ofReal_zero, expect_const, mul_zero, le_refl]
          · have hr' : s.RH < r := by omega
            simp only [hr, hr', ↓reduceIte]
            rw [poisPMF_apply_eq_poisR, mul_div_assoc, ENNReal.ofReal_mul (poisR_nonneg (lamS s).coe_nonneg r)]
            refine mul_le_mul_right ?_ _
            calc expect (tuplesLaw r) (fun w => ENNReal.ofReal (instValue w)) =
                  expect (valLaw r) ENNReal.ofReal := by rw [valLaw, expect_map]
              _ ≤ expect (valLaw r) fun _ => ENNReal.ofReal ((r : ℝ) ^ 16 / 2 ^ 44) :=
                  expect_mono_support _ fun x hx => ENNReal.ofReal_le_ofReal (valLaw_support hk r x hx).2
              _ = _ := expect_const _ _
      _ ≤ ENNReal.ofReal B := by
          refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => by
            split_ifs
            · exact div_nonneg (mul_nonneg (poisR_nonneg (lamS s).coe_nonneg r) (by positivity)) (by positivity)
            · exact le_rfl]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.sum_filter, ← Finset.sum_div, hB]
          exact div_le_div_of_nonneg_right (heavy_sum_le s hs N) (by positivity)
  have hm : (2 ^ s.b : ℝ) * fxR ((piTab s).getD (s.RH + 1) 0) ≤
      fxR (mulUp (lawCoeffs s).Fhi ((lawCoeffs s).pi.getD (s.RH + 1) 0)) := by
    have hP0 := fxR_nonneg (lawCoeffs s).pH
    have h1 : (2 ^ s.b : ℝ) ≤ fxR (lawCoeffs s).Fhi :=
      le_trans (le_div_self (by positivity) (by linarith) (by linarith)) hFhi
    exact (mul_le_mul_of_nonneg_right h1 (fxR_nonneg _)).trans (le_fxR_mulUp _ _)
  calc (2 ^ s.b : ℝ≥0∞) * expect (instData (lamS s))
        (fun w => ENNReal.ofReal (if Multiset.card w ≤ s.RH then 0 else instValue w))
      ≤ 2 ^ s.b * ENNReal.ofReal B := mul_le_mul_right hE _
    _ = ENNReal.ofReal (2 ^ s.b * B) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hK : 0 ≤ ((s.RH + 1 : ℕ) : ℝ) ^ 16 / 2 ^ 44 / (1 - heavyRatio s) :=
          div_nonneg (by positivity) (by linarith)
        calc 2 ^ s.b * B = (2 ^ s.b * fxR ((piTab s).getD (s.RH + 1) 0)) *
              (((s.RH + 1 : ℕ) : ℝ) ^ 16 / 2 ^ 44 / (1 - heavyRatio s)) := by rw [hB]; ring
          _ ≤ fxR (mulUp (lawCoeffs s).Fhi ((lawCoeffs s).pi.getD (s.RH + 1) 0)) *
              (((s.RH + 1 : ℕ) : ℝ) ^ 16 / 2 ^ 44 / (1 - heavyRatio s)) := mul_le_mul_of_nonneg_right hm hK
          _ = _ := by ring

end leanSphincs.V2
