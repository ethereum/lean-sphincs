module

public import Proof.V2.Lib.Expect
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

/-!
# Independent sums, the stochastic order and Poisson laws

The probability toolkit of the load law (`Proof/V2/Cert/Sound.lean`, `law_sound`; SOUNDNESS-exactlow §6 (T1)–(T3)
in test-function form):
- `conv μ ν`, the law of the sum of independent variables (on any additive commutative monoid), and `iidSum n μ`,
  the sum of `n` independent copies;
- `StLe μ ν`, the stochastic order on `ℝ`: `E_μ g ≤ E_ν g` for every nondecreasing `g : ℝ → ℝ≥0∞`. It is
  preserved by independent sums (`StLe.conv`, `StLe.iidSum`);
- `poisPMF a`, the Poisson law, with `conv (poisPMF a) (poisPMF b) = poisPMF (a + b)`;
- `poisSum base cs`, the law of `X + Σ_c v_c Z_c` with `X ∼ base` and independent `Z_c ∼ Pois(b_c)`, and the
  **one-hot domination** `oneHot_le_poisSum` (SOUNDNESS-exactlow §3, PHASE2-v2 §2.5): a one-hot class vector with
  class probabilities `p_c` is dominated by independent Poisson counts once every set `U` of classes has
  `Σ_U p ≤ 1 − exp(−Σ_U b)`. Its proof is the top-nonzero lower bound `poisSum_lower` and the chain
  majorization `chain_le`;
- `LipUp u ψ`, nondecreasing and `u`-Lipschitz upward, with the truncation bound `expect_add_le`;
- the Markov bound `expect_indicator_gt_le` and the moment generating function of `iidSum`.
-/

open ENNReal NNReal

namespace leanSphincs.V2

/-! ## Independent sums -/

section Conv

variable {α β : Type} [AddCommMonoid α] [AddCommMonoid β]

/-- The law of `X + Y` for independent `X ∼ μ`, `Y ∼ ν`. -/
noncomputable def conv (μ ν : PMF α) : PMF α := μ.bind fun x => ν.map fun y => x + y

theorem expect_conv (μ ν : PMF α) (g : α → ℝ≥0∞) :
    expect (conv μ ν) g = expect μ fun x => expect ν fun y => g (x + y) := by
  unfold conv
  rw [expect_bind]
  simp_rw [expect_map]

/-- Two laws with the same expectations are equal. -/
theorem PMF.ext_expect {γ : Type} {μ ν : PMF γ} (h : ∀ g : γ → ℝ≥0∞, expect μ g = expect ν g) : μ = ν := by
  classical
  ext a
  have := h fun b => if b = a then 1 else 0
  simpa [expect, tsum_ite_eq] using this

theorem expect_comm {γ δ : Type} (μ : PMF γ) (ν : PMF δ) (g : γ → δ → ℝ≥0∞) :
    (expect μ fun x => expect ν fun y => g x y) = expect ν fun y => expect μ fun x => g x y := by
  unfold expect
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun y => tsum_congr fun x => by ring

theorem conv_comm (μ ν : PMF α) : conv μ ν = conv ν μ :=
  PMF.ext_expect fun g => by
    rw [expect_conv, expect_conv, expect_comm]
    simp_rw [add_comm]

theorem conv_assoc (μ ν κ : PMF α) : conv (conv μ ν) κ = conv μ (conv ν κ) :=
  PMF.ext_expect fun g => by
    simp only [expect_conv, add_assoc]

theorem conv_pure_zero (μ : PMF α) : conv μ (PMF.pure 0) = μ :=
  PMF.ext_expect fun g => by simp [expect_conv, expect_pure]

theorem pure_zero_conv (μ : PMF α) : conv (PMF.pure 0) μ = μ := by
  rw [conv_comm, conv_pure_zero]

theorem conv_left_comm (μ ν κ : PMF α) : conv μ (conv ν κ) = conv ν (conv μ κ) := by
  rw [← conv_assoc, conv_comm μ ν, conv_assoc]

theorem map_conv (f : α →+ β) (μ ν : PMF α) : (conv μ ν).map f = conv (μ.map f) (ν.map f) :=
  PMF.ext_expect fun g => by simp only [expect_map, expect_conv, map_add]

/-- `n` independent copies of `μ`, summed. -/
noncomputable def iidSum : ℕ → PMF α → PMF α
  | 0, _ => PMF.pure 0
  | n + 1, μ => conv μ (iidSum n μ)

theorem iidSum_zero (μ : PMF α) : iidSum 0 μ = PMF.pure 0 := rfl

theorem iidSum_succ (n : ℕ) (μ : PMF α) : iidSum (n + 1) μ = conv μ (iidSum n μ) := rfl

theorem map_iidSum (f : α →+ β) (n : ℕ) (μ : PMF α) : (iidSum n μ).map f = iidSum n (μ.map f) := by
  induction n with
  | zero => simp [iidSum, PMF.pure_map]
  | succ n ih => rw [iidSum_succ, map_conv, ih, iidSum_succ]

theorem iidSum_conv (n : ℕ) (μ ν : PMF α) : iidSum n (conv μ ν) = conv (iidSum n μ) (iidSum n ν) := by
  induction n with
  | zero => simp [iidSum, conv_pure_zero]
  | succ n ih =>
    rw [iidSum_succ, ih, iidSum_succ, iidSum_succ, conv_assoc, conv_assoc, conv_left_comm ν]

theorem iidSum_pure_zero (n : ℕ) : iidSum n (PMF.pure (0 : α)) = PMF.pure 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iidSum_succ, ih, conv_pure_zero]

end Conv

/-! ## The stochastic order on `ℝ` -/

/-- `μ ≤st ν`: `E_μ g ≤ E_ν g` for every nondecreasing `g : ℝ → ℝ≥0∞`. -/
def StLe (μ ν : PMF ℝ) : Prop := ∀ g : ℝ → ℝ≥0∞, Monotone g → expect μ g ≤ expect ν g

theorem StLe.refl (μ : PMF ℝ) : StLe μ μ := fun _ _ => le_rfl

theorem StLe.trans {μ ν κ : PMF ℝ} (h₁ : StLe μ ν) (h₂ : StLe ν κ) : StLe μ κ :=
  fun g hg => (h₁ g hg).trans (h₂ g hg)

/-- Independent sums preserve `≤st` (SOUNDNESS-exactlow §6 (T2)). -/
theorem StLe.conv {μ μ' ν ν' : PMF ℝ} (h₁ : StLe μ μ') (h₂ : StLe ν ν') : StLe (conv μ ν) (conv μ' ν') := by
  intro g hg
  rw [expect_conv, expect_conv]
  calc (expect μ fun x => expect ν fun y => g (x + y))
      ≤ expect μ fun x => expect ν' fun y => g (x + y) :=
        expect_mono _ fun x => h₂ _ fun y y' hy => hg (by linarith)
    _ ≤ expect μ' fun x => expect ν' fun y => g (x + y) :=
        h₁ _ fun x x' hx => expect_mono _ fun y => hg (by linarith)

theorem StLe.iidSum {μ ν : PMF ℝ} (h : StLe μ ν) (n : ℕ) : StLe (iidSum n μ) (iidSum n ν) := by
  induction n with
  | zero => exact StLe.refl _
  | succ n ih => exact h.conv ih

/-- Raising the values pointwise raises the law (SOUNDNESS-exactlow §6 (T3)). -/
theorem stLe_map {γ : Type} (μ : PMF γ) {f f' : γ → ℝ} (h : ∀ x, f x ≤ f' x) : StLe (μ.map f) (μ.map f') :=
  fun g hg => by
    rw [expect_map, expect_map]
    exact expect_mono _ fun x => hg (h x)

/-- A law supported on `[0, ∞)` added to `X` raises `X`. -/
theorem le_expect_conv_of_nonneg (μ ν : PMF ℝ) (hν : ∀ y ∈ ν.support, 0 ≤ y) (g : ℝ → ℝ≥0∞) (hg : Monotone g) :
    expect μ g ≤ expect (conv μ ν) g := by
  rw [expect_conv]
  refine expect_mono _ fun x => ?_
  calc g x = expect ν fun _ => g x := (expect_const _ _).symm
    _ ≤ expect ν fun y => g (x + y) :=
        expect_mono_support _ fun y hy => hg (by linarith [hν y hy])

/-! ## Poisson laws -/

theorem hasSum_ofReal_poisson (a : ℝ≥0) :
    HasSum (fun n : ℕ => ENNReal.ofReal (Real.exp (-(a : ℝ)) * (a : ℝ) ^ n / n.factorial)) 1 := by
  have h := ProbabilityTheory.hasSum_one_poissonMeasure a
  rw [CompleteLattice.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable,
    h.tsum_eq, ENNReal.ofReal_one]

/-- The Poisson weight `e^{−a} a^n / n!`. -/
noncomputable def poisR (a : ℝ) (n : ℕ) : ℝ := Real.exp (-a) * a ^ n / n.factorial

theorem poisR_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ poisR a n := by
  unfold poisR
  positivity

/-- The Poisson law with mean `a`. -/
noncomputable def poisPMF (a : ℝ≥0) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (Real.exp (-(a : ℝ)) * (a : ℝ) ^ n / n.factorial), hasSum_ofReal_poisson a⟩

theorem poisPMF_apply (a : ℝ≥0) (n : ℕ) :
    poisPMF a n = ENNReal.ofReal (Real.exp (-(a : ℝ)) * (a : ℝ) ^ n / n.factorial) := rfl

theorem poisPMF_apply_eq_poisR (a : ℝ≥0) (n : ℕ) : poisPMF a n = ENNReal.ofReal (poisR a n) := rfl

theorem poisPMF_zero_apply (a : ℝ≥0) : poisPMF a 0 = ENNReal.ofReal (Real.exp (-(a : ℝ))) := by
  simp [poisPMF_apply]

/-- The mass of an independent sum on `ℕ` at `n`, as a sum over the splittings `n = k + (n - k)`. -/
theorem conv_apply_nat (μ ν : PMF ℕ) (n : ℕ) :
    conv μ ν n = ∑ k ∈ Finset.range (n + 1), μ k * ν (n - k) := by
  have h1 : ∀ (κ : PMF ℕ) (m : ℕ), κ m = expect κ fun j => if j = m then 1 else 0 := fun κ m => by
    simp [expect, tsum_ite_eq]
  rw [h1 (conv μ ν) n, expect_conv]
  have h2 : ∀ x, (expect ν fun y => if x + y = n then (1 : ℝ≥0∞) else 0) = if x ≤ n then ν (n - x) else 0 := by
    intro x
    split_ifs with hx
    · rw [h1 ν (n - x)]
      congr 1
      funext y
      simp only [show (x + y = n) ↔ (y = n - x) by omega]
    · have : ∀ y, ¬ (x + y = n) := fun y => by omega
      simp [expect, this]
  simp_rw [h2]
  unfold expect
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk => by
    rw [Finset.mem_range] at hk
    simp [show ¬ k ≤ n by omega]]
  exact Finset.sum_congr rfl fun k hk => by
    rw [Finset.mem_range] at hk
    simp [show k ≤ n by omega]

/-- **Sums of independent Poisson variables are Poisson.** -/
theorem conv_poisPMF (a b : ℝ≥0) : conv (poisPMF a) (poisPMF b) = poisPMF (a + b) := by
  ext n
  rw [conv_apply_nat]
  simp_rw [poisPMF_apply_eq_poisR]
  rw [Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_mul (poisR_nonneg a.coe_nonneg k)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (poisR_nonneg a.coe_nonneg _) (poisR_nonneg b.coe_nonneg _)]
  congr 1
  simp only [poisR, NNReal.coe_add, add_pow, neg_add, Real.exp_add, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [Nat.cast_choose ℝ hk]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem iidSum_poisPMF (n : ℕ) (a : ℝ≥0) : iidSum n (poisPMF a) = poisPMF (n * a) := by
  induction n with
  | zero =>
    ext k
    rcases k with _ | k <;> simp [iidSum, poisPMF_apply, PMF.pure_apply]
  | succ n ih => rw [iidSum_succ, ih, conv_poisPMF]; congr 1; push_cast; ring

/-- `v Z` for `Z ∼ Pois(b)`. -/
noncomputable def poisVal (v : ℝ) (b : ℝ≥0) : PMF ℝ := (poisPMF b).map fun k : ℕ => v * (k : ℝ)

theorem poisVal_support_nonneg {v : ℝ} (hv : 0 ≤ v) (b : ℝ≥0) : ∀ x ∈ (poisVal v b).support, 0 ≤ x := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  exact mul_nonneg hv (Nat.cast_nonneg _)

theorem iidSum_poisVal (n : ℕ) (v : ℝ) (b : ℝ≥0) : iidSum n (poisVal v b) = poisVal v (n * b) := by
  have := map_iidSum (AddMonoidHom.mk' (fun k : ℕ => v * k) fun x y => by push_cast; ring) n (poisPMF b)
  rw [poisVal, poisVal, ← iidSum_poisPMF]
  exact this.symm

/-! ## Independent Poisson classes -/

/-- `X + Σ_c v_c Z_c` with `X ∼ base` and independent `Z_c ∼ Pois(b_c)`, for the classes `c = (v_c, b_c)`. -/
noncomputable def poisSum (base : PMF ℝ) : List (ℝ × ℝ≥0) → PMF ℝ
  | [] => base
  | c :: cs => conv (poisVal c.1 c.2) (poisSum base cs)

theorem poisSum_nil (base : PMF ℝ) : poisSum base [] = base := rfl

theorem poisSum_cons (base : PMF ℝ) (c : ℝ × ℝ≥0) (cs : List (ℝ × ℝ≥0)) :
    poisSum base (c :: cs) = conv (poisVal c.1 c.2) (poisSum base cs) := rfl

theorem poisSum_eq_conv (base : PMF ℝ) (cs : List (ℝ × ℝ≥0)) :
    poisSum base cs = conv base (poisSum (PMF.pure 0) cs) := by
  induction cs with
  | nil => exact (conv_pure_zero base).symm
  | cons c cs ih => rw [poisSum_cons, poisSum_cons, ih, conv_left_comm]

theorem poisSum_append (base : PMF ℝ) (cs ds : List (ℝ × ℝ≥0)) :
    poisSum base (cs ++ ds) = poisSum (poisSum base ds) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.cons_append, poisSum_cons, ih, poisSum_cons]

theorem poisSum_perm (base : PMF ℝ) {cs ds : List (ℝ × ℝ≥0)} (h : cs.Perm ds) :
    poisSum base cs = poisSum base ds := by
  induction h with
  | nil => rfl
  | cons c _ ih => rw [poisSum_cons, poisSum_cons, ih]
  | swap c d cs => simp only [poisSum_cons, conv_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem iidSum_poisSum (n : ℕ) (base : PMF ℝ) (cs : List (ℝ × ℝ≥0)) :
    iidSum n (poisSum base cs) = poisSum (iidSum n base) (cs.map fun c => (c.1, n * c.2)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [poisSum_cons, iidSum_conv, ih, iidSum_poisVal, List.map_cons]

/-- An independent sum of laws supported on `[0, ∞)` is supported on `[0, ∞)`. -/
theorem conv_support_nonneg {μ ν : PMF ℝ} (hμ : ∀ x ∈ μ.support, 0 ≤ x) (hν : ∀ x ∈ ν.support, 0 ≤ x) :
    ∀ x ∈ (conv μ ν).support, 0 ≤ x := by
  intro x hx
  rw [conv, PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy, hx⟩ := hx
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  exact add_nonneg (hμ y hy) (hν z hz)

theorem poisSum_support_nonneg {base : PMF ℝ} (hb : ∀ x ∈ base.support, 0 ≤ x) {cs : List (ℝ × ℝ≥0)}
    (hv : ∀ c ∈ cs, 0 ≤ c.1) : ∀ x ∈ (poisSum base cs).support, 0 ≤ x := by
  induction cs with
  | nil => exact hb
  | cons c cs ih =>
    rw [poisSum_cons]
    exact conv_support_nonneg (poisVal_support_nonneg (hv c List.mem_cons_self) _)
      (ih fun c' hc => hv c' (List.mem_cons_of_mem _ hc))

/-! ## Chain majorization and the one-hot domination (SOUNDNESS-exactlow §3, PHASE2-v2 §2.5) -/

/-- Chain majorization with carried offsets: prefix masses `A ≤ B` already weighted by an upper bound `Gt` of
the remaining `G_i` and of `G₀`. The case `A = B = 0`, `Gt = ⊤` is `chain_le`. -/
theorem chain_le_aux (G₀ : ℝ≥0∞) (xs : List (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞))
    (hG : xs.Pairwise fun x y => y.2.2 ≤ x.2.2) (hG₀ : ∀ x ∈ xs, G₀ ≤ x.2.2) :
    ∀ A B Gt a b : ℝ≥0∞, (∀ x ∈ xs, x.2.2 ≤ Gt) → G₀ ≤ Gt →
      (∀ k, A + ((xs.take k).map (·.1)).sum ≤ B + ((xs.take k).map (·.2.1)).sum) →
      A + (xs.map (·.1)).sum + a = B + (xs.map (·.2.1)).sum + b →
      A * Gt + a * G₀ + (xs.map fun x => x.1 * x.2.2).sum ≤
        B * Gt + b * G₀ + (xs.map fun x => x.2.1 * x.2.2).sum := by
  induction xs with
  | nil =>
    intro A B Gt a b _ hGt hpre hab
    have hAB : A ≤ B := by simpa using hpre 0
    simp only [List.map_nil, List.sum_nil, add_zero] at hab ⊢
    by_cases hB : B = ⊤
    · by_cases hGt0 : Gt = 0
      · have h0 : G₀ = 0 := le_antisymm (hGt.trans hGt0.le) bot_le
        simp [hGt0, h0]
      · rw [hB, ENNReal.top_mul hGt0, top_add]
        exact le_top
    · have hA : A ≠ ⊤ := ne_top_of_le_ne_top hB hAB
      have ha : a = (B - A) + b := by
        refine (ENNReal.add_right_inj hA).1 ?_
        rw [← add_assoc, add_tsub_cancel_of_le hAB, hab]
      calc A * Gt + a * G₀ = A * Gt + (B - A) * G₀ + b * G₀ := by rw [ha, add_mul, add_assoc]
        _ ≤ A * Gt + (B - A) * Gt + b * G₀ := by gcongr
        _ = B * Gt + b * G₀ := by rw [← add_mul, add_tsub_cancel_of_le hAB]
  | cons x xs ih =>
    intro A B Gt a b hGt _ hpre hab
    rw [List.pairwise_cons] at hG
    have hx : x.2.2 ≤ Gt := hGt x List.mem_cons_self
    have hAB : A ≤ B := by simpa using hpre 0
    have ih' := ih hG.2 (fun y hy => hG₀ y (List.mem_cons_of_mem _ hy)) (A + x.1) (B + x.2.1) x.2.2 a b
      (fun y hy => hG.1 y hy) (hG₀ x List.mem_cons_self)
      (fun k => by simpa [add_assoc] using hpre (k + 1)) (by simpa [add_assoc] using hab)
    obtain ⟨D, rfl⟩ : ∃ D, Gt = x.2.2 + D := ⟨Gt - x.2.2, (add_tsub_cancel_of_le hx).symm⟩
    simp only [List.map_cons, List.sum_cons]
    calc A * (x.2.2 + D) + a * G₀ + (x.1 * x.2.2 + (xs.map fun x => x.1 * x.2.2).sum)
        = A * D + ((A + x.1) * x.2.2 + a * G₀ + (xs.map fun x => x.1 * x.2.2).sum) := by ring
      _ ≤ A * D + ((B + x.2.1) * x.2.2 + b * G₀ + (xs.map fun x => x.2.1 * x.2.2).sum) := by gcongr
      _ ≤ B * D + ((B + x.2.1) * x.2.2 + b * G₀ + (xs.map fun x => x.2.1 * x.2.2).sum) := by gcongr
      _ = B * (x.2.2 + D) + b * G₀ + (x.2.1 * x.2.2 + (xs.map fun x => x.2.1 * x.2.2).sum) := by ring

/-- **Chain majorization** (Abel summation, in `ℝ≥0∞`): along a list of points `(p_i, β_i, G_i)` with `G`
nonincreasing and bounded below by `G₀`, if every prefix has `Σ p ≤ Σ β` and the total masses `Σ p + a = Σ β + b`
agree, then `a G₀ + Σ p_i G_i ≤ b G₀ + Σ β_i G_i`. -/
theorem chain_le (G₀ : ℝ≥0∞) (xs : List (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞))
    (hG : xs.Pairwise fun x y => y.2.2 ≤ x.2.2) (hG₀ : ∀ x ∈ xs, G₀ ≤ x.2.2)
    (hpre : ∀ k, ((xs.take k).map (·.1)).sum ≤ ((xs.take k).map (·.2.1)).sum)
    (a b : ℝ≥0∞) (hab : (xs.map (·.1)).sum + a = (xs.map (·.2.1)).sum + b) (hfin : b ≠ ⊤) :
    a * G₀ + (xs.map fun x => x.1 * x.2.2).sum ≤ b * G₀ + (xs.map fun x => x.2.1 * x.2.2).sum := by
  have h := chain_le_aux G₀ xs hG hG₀ 0 0 ⊤ a b (fun _ _ => le_top) le_top (fun k => by simpa using hpre k)
    (by simpa using hab)
  simpa using h

/-- The probability `e^{−Σ_{i<k} b_i}(1 − e^{−b_k})` that class `k` is the first nonzero one. -/
noncomputable def topProb (cs : List (ℝ × ℝ≥0)) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((cs.take k).map fun c => (c.2 : ℝ)).sum) *
    (1 - Real.exp (-((cs.getD k (0, 0)).2 : ℝ))))

theorem topProb_cons_zero (c : ℝ × ℝ≥0) (cs : List (ℝ × ℝ≥0)) :
    topProb (c :: cs) 0 = 1 - ENNReal.ofReal (Real.exp (-(c.2 : ℝ))) := by
  rw [topProb, List.take_zero, List.map_nil, List.sum_nil, neg_zero, Real.exp_zero, one_mul, List.getD_cons_zero,
    ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]

theorem topProb_cons_succ (c : ℝ × ℝ≥0) (cs : List (ℝ × ℝ≥0)) (k : ℕ) :
    topProb (c :: cs) (k + 1) = ENNReal.ofReal (Real.exp (-(c.2 : ℝ))) * topProb cs k := by
  rw [topProb, topProb, List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, neg_add, Real.exp_add, mul_assoc]

/-- An expectation on `ℕ`, split at `0`. -/
theorem expect_nat_eq_zero_add (μ : PMF ℕ) (f : ℕ → ℝ≥0∞) :
    expect μ f = μ 0 * f 0 + ∑' z : ℕ, μ (z + 1) * f (z + 1) :=
  tsum_eq_zero_add' CompleteLattice.summable

/-- **The top-nonzero lower bound**: with `Z_c ∼ Pois(b_c)` independent and nonnegative values,
`E g(X + Σ v_c Z_c) ≥ e^{−Σ b} E g(X) + Σ_k P(top = k) E g(X + v_k)`, where `top` is the first class (in list
order) with `Z_c ≥ 1`. -/
theorem poisSum_lower (base : PMF ℝ) (hb : ∀ x ∈ base.support, 0 ≤ x) (cs : List (ℝ × ℝ≥0))
    (hv : ∀ c ∈ cs, 0 ≤ c.1) (g : ℝ → ℝ≥0∞) (hg : Monotone g) :
    ENNReal.ofReal (Real.exp (-(cs.map fun c => (c.2 : ℝ)).sum)) * expect base g +
        ((List.range cs.length).map fun k => topProb cs k * expect base fun x => g ((cs.getD k (0, 0)).1 + x)).sum ≤
      expect (poisSum base cs) g := by
  induction cs with
  | nil => simp [poisSum_nil]
  | cons c cs ih =>
    have hv' : ∀ c ∈ cs, 0 ≤ c.1 := fun c' hc => hv c' (List.mem_cons_of_mem _ hc)
    have hc : 0 ≤ c.1 := hv c List.mem_cons_self
    specialize ih hv'
    have hF : ∀ z : ℕ, (expect base fun x => g (c.1 + x)) ≤
        expect (poisSum base cs) fun y => g (c.1 * ((z + 1 : ℕ) : ℝ) + y) := by
      intro z
      have h1 : (1 : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by push_cast; linarith [(z.cast_nonneg : (0 : ℝ) ≤ z)]
      calc (expect base fun x => g (c.1 + x))
          ≤ expect (poisSum base cs) fun x => g (c.1 + x) := by
            rw [poisSum_eq_conv base cs]
            exact le_expect_conv_of_nonneg _ _ (poisSum_support_nonneg (by simp) hv') _
              fun x y hxy => hg (by linarith)
        _ ≤ _ := expect_mono _ fun y => hg (by nlinarith)
    have hmass : (∑' z : ℕ, poisPMF c.2 (z + 1)) = 1 - ENNReal.ofReal (Real.exp (-(c.2 : ℝ))) := by
      have h := (poisPMF c.2).tsum_coe
      rw [tsum_eq_zero_add' CompleteLattice.summable, poisPMF_zero_apply] at h
      rw [← h, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
    have hE : expect (poisSum base (c :: cs)) g = poisPMF c.2 0 * expect (poisSum base cs) g +
        ∑' z : ℕ, poisPMF c.2 (z + 1) * expect (poisSum base cs) fun y => g (c.1 * ((z + 1 : ℕ) : ℝ) + y) := by
      rw [poisSum_cons, expect_conv, poisVal, expect_map, expect_nat_eq_zero_add (poisPMF c.2)]
      simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [hE, poisPMF_zero_apply]
    calc _ = ENNReal.ofReal (Real.exp (-(c.2 : ℝ))) *
            (ENNReal.ofReal (Real.exp (-(cs.map fun c => (c.2 : ℝ)).sum)) * expect base g +
              ((List.range cs.length).map fun k =>
                topProb cs k * expect base fun x => g ((cs.getD k (0, 0)).1 + x)).sum) +
          (∑' z : ℕ, poisPMF c.2 (z + 1)) * expect base fun x => g (c.1 + x) := by
          rw [hmass, List.map_cons, List.sum_cons, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
            List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
            topProb_cons_zero, List.getD_cons_zero]
          simp only [Function.comp_def, Nat.succ_eq_add_one, topProb_cons_succ, List.getD_cons_succ, mul_assoc,
            List.sum_map_mul_left]
          ring
      _ ≤ _ := by
          rw [← ENNReal.tsum_mul_right]
          refine add_le_add (mul_le_mul' le_rfl ih) (_root_.tsum_le_tsum fun z => mul_le_mul' le_rfl (hF z))

/-! ## Index sums along lists -/

/-- A prefix sum along a list, as a sum over indices. -/
theorem sum_map_take_eq {γ M : Type} [AddCommMonoid M] (l : List γ) (f : γ → M) (d : γ) (m : ℕ) :
    ((l.take m).map f).sum = ∑ i ∈ Finset.range (min m l.length), f (l.getD i d) := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [List.take_succ_cons, List.map_cons, List.sum_cons, ih, List.length_cons,
        show min (m + 1) (l.length + 1) = min m l.length + 1 by omega, Finset.sum_range_succ', add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero]

/-- A sum along a list, as a sum over indices. -/
theorem sum_map_eq_sum_range {γ M : Type} [AddCommMonoid M] (l : List γ) (f : γ → M) (d : γ) :
    (l.map f).sum = ∑ i ∈ Finset.range l.length, f (l.getD i d) := by
  simpa using sum_map_take_eq l f d l.length

theorem sum_map_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The total rate `Σ_{i<k} b_i` of the first `k` classes. -/
noncomputable def prefixRate (es : List (ℝ × ℝ≥0)) (k : ℕ) : ℝ := ((es.take k).map fun c => (c.2 : ℝ)).sum

theorem prefixRate_succ (es : List (ℝ × ℝ≥0)) (k : ℕ) :
    prefixRate es (k + 1) = prefixRate es k + ((es.getD k (0, 0)).2 : ℝ) := by
  rw [prefixRate, prefixRate, List.take_add_one, List.map_append, List.sum_append, List.getD_eq_getElem?_getD]
  cases es[k]? <;> simp

theorem topProb_eq_sub (es : List (ℝ × ℝ≥0)) (k : ℕ) :
    topProb es k = ENNReal.ofReal (Real.exp (-prefixRate es k) - Real.exp (-prefixRate es (k + 1))) := by
  rw [prefixRate_succ, neg_add, Real.exp_add, topProb, prefixRate]
  congr 1
  ring

/-- The probability that one of the first `m` classes is nonzero: `Σ_{i<m} P(top = i) = 1 − e^{−Σ_{i<m} b_i}`. -/
theorem sum_topProb (es : List (ℝ × ℝ≥0)) (m : ℕ) :
    ∑ i ∈ Finset.range m, topProb es i = ENNReal.ofReal (1 - Real.exp (-prefixRate es m)) := by
  have hmono : ∀ i, Real.exp (-prefixRate es (i + 1)) ≤ Real.exp (-prefixRate es i) := fun i => by
    rw [Real.exp_le_exp, prefixRate_succ]
    linarith [((es.getD i (0, 0)).2).coe_nonneg]
  simp_rw [topProb_eq_sub]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.2 (hmono i),
    Finset.sum_range_sub' (fun i => Real.exp (-prefixRate es i))]
  simp [prefixRate]

/-- `oneHot_le_poisSum` for classes sorted by nonincreasing value. -/
theorem oneHot_le_poisSum_of_sorted (base : PMF ℝ) (hb : ∀ x ∈ base.support, 0 ≤ x)
    (ds : List (ℝ × ℝ≥0 × ℝ)) (hsort : ds.Pairwise fun x y => y.1 ≤ x.1)
    (hv : ∀ c ∈ ds, 0 ≤ c.1) (hp : ∀ c ∈ ds, 0 ≤ c.2.2)
    (hsub : ∀ U : Multiset (ℝ × ℝ≥0 × ℝ), U ≤ (ds : Multiset _) →
      (U.map fun c => c.2.2).sum ≤ 1 - Real.exp (-(U.map fun c => (c.2.1 : ℝ)).sum))
    (g : ℝ → ℝ≥0∞) (hg : Monotone g) :
    ENNReal.ofReal (1 - (ds.map fun c => c.2.2).sum) * expect base g +
        (ds.map fun c => ENNReal.ofReal c.2.2 * expect base fun x => g (c.1 + x)).sum ≤
      expect (poisSum base (ds.map fun c => (c.1, c.2.1))) g := by
  have hlow := poisSum_lower base hb (ds.map fun c => (c.1, c.2.1)) (by
    simp only [List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    exact hv x hx) g hg
  refine le_trans ?_ hlow
  set es := ds.map fun c => (c.1, c.2.1) with hes_def
  have hesl : es.length = ds.length := by simp [hes_def]
  have hd : ∀ k, ds.getD k (0, 0, 0) ∈ ds ∨ ds.getD k (0, 0, 0) = (0, 0, 0) := by
    intro k
    rw [List.getD_eq_getElem?_getD]
    cases h : ds[k]? with
    | none => right; rfl
    | some x => left; exact List.mem_of_getElem? h
  have hvk : ∀ k, 0 ≤ (ds.getD k (0, 0, 0)).1 := fun k => by
    rcases hd k with h | h
    · exact hv _ h
    · rw [h]
  have hpk : ∀ k, 0 ≤ (ds.getD k (0, 0, 0)).2.2 := fun k => by
    rcases hd k with h | h
    · exact hp _ h
    · rw [h]
  have hes : ∀ k, es.getD k (0, 0) = ((ds.getD k (0, 0, 0)).1, (ds.getD k (0, 0, 0)).2.1) := by
    intro k
    simp only [hes_def, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ds[k]? <;> rfl
  have hesb : ∀ m, prefixRate es m = ((ds.take m).map fun c => (c.2.1 : ℝ)).sum := by
    intro m
    simp [prefixRate, hes_def, ← List.map_take, List.map_map, Function.comp_def]
  have hpS : (ds.map fun c => c.2.2).sum = ∑ i ∈ Finset.range ds.length, (ds.getD i (0, 0, 0)).2.2 :=
    sum_map_eq_sum_range _ _ _
  have hp1 : (ds.map fun c => c.2.2).sum ≤ 1 := by
    have := hsub ↑ds le_rfl
    simp only [Multiset.map_coe, Multiset.sum_coe] at this
    linarith [Real.exp_pos (-(ds.map fun c => (c.2.1 : ℝ)).sum)]
  have hB : 0 ≤ (es.map fun c => (c.2 : ℝ)).sum := by
    refine List.sum_nonneg ?_
    simp only [List.mem_map]
    rintro _ ⟨c, -, rfl⟩
    exact c.2.coe_nonneg
  have hpr : prefixRate es ds.length = (es.map fun c => (c.2 : ℝ)).sum := by
    rw [prefixRate, ← hesl, List.take_length]
  have key := chain_le (expect base g) ((List.range ds.length).map fun k =>
      (ENNReal.ofReal (ds.getD k (0, 0, 0)).2.2, topProb es k,
        expect base fun x => g ((ds.getD k (0, 0, 0)).1 + x)))
    (by
      rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj hij => ?_
      rw [List.mem_range] at hi hj
      refine expect_mono _ fun x => hg ?_
      have := List.pairwise_iff_getElem.1 hsort i j hi hj hij
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
      linarith)
    (by
      simp only [List.mem_map, List.mem_range]
      rintro _ ⟨k, -, rfl⟩
      exact expect_mono _ fun x => hg (by linarith [hvk k]))
    (by
      intro k
      rw [← List.map_take, List.take_range, List.map_map, List.map_map, sum_map_range, sum_map_range]
      simp only [Function.comp_def]
      rw [sum_topProb, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hpk i]
      apply ENNReal.ofReal_le_ofReal
      have hm : min (min k ds.length) ds.length = min k ds.length := min_eq_left (min_le_right _ _)
      have h1 := sum_map_take_eq ds (fun c => c.2.2) (0, 0, 0) (min k ds.length)
      rw [hm] at h1
      rw [← h1, hesb]
      have := hsub ↑(ds.take (min k ds.length)) (Multiset.coe_le.2 (List.take_sublist _ _).subperm)
      simpa only [Multiset.map_coe, Multiset.sum_coe] using this)
    (ENNReal.ofReal (1 - (ds.map fun c => c.2.2).sum)) (ENNReal.ofReal (Real.exp (-(es.map fun c => (c.2 : ℝ)).sum)))
    (by
      rw [List.map_map, List.map_map, sum_map_range, sum_map_range]
      simp only [Function.comp_def]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hpk i, ← hpS, sum_topProb, hpr,
        ← ENNReal.ofReal_add (List.sum_nonneg ?_) (by linarith),
        ← ENNReal.ofReal_add (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hB)]) (Real.exp_pos _).le]
      · congr 1
        ring
      · simp only [List.mem_map]
        rintro _ ⟨c, hc, rfl⟩
        exact hp c hc)
    ENNReal.ofReal_ne_top
  calc _ = ENNReal.ofReal (1 - (ds.map fun c => c.2.2).sum) * expect base g +
        ∑ k ∈ Finset.range ds.length,
          ENNReal.ofReal (ds.getD k (0, 0, 0)).2.2 * expect base (fun x => g ((ds.getD k (0, 0, 0)).1 + x)) := by
        rw [sum_map_eq_sum_range ds (fun c => ENNReal.ofReal c.2.2 * expect base fun x => g (c.1 + x)) (0, 0, 0)]
    _ ≤ ENNReal.ofReal (Real.exp (-(es.map fun c => (c.2 : ℝ)).sum)) * expect base g +
        ∑ k ∈ Finset.range ds.length,
          topProb es k * expect base (fun x => g ((ds.getD k (0, 0, 0)).1 + x)) := by
        simpa only [List.map_map, Function.comp_def, sum_map_range] using key
    _ = _ := by
        rw [sum_map_range, hesl]
        refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
        rw [hes]

/-- **One-hot domination** (SOUNDNESS-exactlow §3 coupling, PHASE2-v2 §2.5 Strassen criterion, in test-function
form). A random variable that is `X ∼ base` with probability `1 − Σ p` and `X + v_c` with probability `p_c`
(`X` independent of the class) is dominated by `X + Σ_c v_c Z_c` with independent `Z_c ∼ Pois(b_c)`, provided
every sub-multiset `U` of the classes has `Σ_U p ≤ 1 − exp(−Σ_U b)`. The classes are `(v_c, b_c, p_c)`. -/
theorem oneHot_le_poisSum (base : PMF ℝ) (hb : ∀ x ∈ base.support, 0 ≤ x) (cs : List (ℝ × ℝ≥0 × ℝ))
    (hv : ∀ c ∈ cs, 0 ≤ c.1) (hp : ∀ c ∈ cs, 0 ≤ c.2.2)
    (hsub : ∀ U : Multiset (ℝ × ℝ≥0 × ℝ), U ≤ (cs : Multiset _) →
      (U.map fun c => c.2.2).sum ≤ 1 - Real.exp (-(U.map fun c => (c.2.1 : ℝ)).sum))
    (g : ℝ → ℝ≥0∞) (hg : Monotone g) :
    ENNReal.ofReal (1 - (cs.map fun c => c.2.2).sum) * expect base g +
        (cs.map fun c => ENNReal.ofReal c.2.2 * expect base fun x => g (c.1 + x)).sum ≤
      expect (poisSum base (cs.map fun c => (c.1, c.2.1))) g := by
  obtain ⟨ds, hperm, hsort⟩ : ∃ ds : List (ℝ × ℝ≥0 × ℝ), ds.Perm cs ∧ ds.Pairwise fun x y => y.1 ≤ x.1 :=
    ⟨cs.mergeSort fun x y => decide (y.1 ≤ x.1), List.mergeSort_perm _ _,
      (List.pairwise_mergeSort (fun a b c hab hbc => by
          simp only [decide_eq_true_eq] at hab hbc ⊢
          linarith)
        (fun a b => by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact le_total _ _) cs).imp fun h => by simpa using h⟩
  have h := oneHot_le_poisSum_of_sorted base hb ds hsort (fun c hc => hv c (hperm.subset hc))
    (fun c hc => hp c (hperm.subset hc)) (by rw [Multiset.coe_eq_coe.2 hperm]; exact hsub) g hg
  rwa [(hperm.map fun c => c.2.2).sum_eq,
    (hperm.map fun c => ENNReal.ofReal c.2.2 * expect base fun x => g (c.1 + x)).sum_eq,
    poisSum_perm base (hperm.map fun c => (c.1, c.2.1))] at h

/-! ## Truncation: nondecreasing, `u`-Lipschitz upward functions -/

/-- `ψ` is nondecreasing and `ψ(x + r) ≤ ψ(x) + u r` for `r ≥ 0`. -/
def LipUp (u : ℝ) (ψ : ℝ → ℝ≥0∞) : Prop :=
  Monotone ψ ∧ ∀ x r : ℝ, 0 ≤ r → ψ (x + r) ≤ ψ x + ENNReal.ofReal (u * r)

theorem LipUp.comp_add {u : ℝ} {ψ : ℝ → ℝ≥0∞} (h : LipUp u ψ) (c : ℝ) : LipUp u fun x => ψ (c + x) :=
  ⟨fun x y hxy => h.1 (by linarith), fun x r hr => by simpa [add_assoc] using h.2 (c + x) r hr⟩

/-- **Truncation**: `E ψ(a + e) ≤ E ψ(a) + u E e` for `e ≥ 0` (`φ(Y + R) ≤ φ(Y) + u R`, SOUNDNESS-exactlow §0). -/
theorem expect_add_le {γ : Type} (μ : PMF γ) (a e : γ → ℝ) (he : ∀ k, 0 ≤ e k) {u : ℝ} (hu : 0 ≤ u)
    {ψ : ℝ → ℝ≥0∞} (hψ : LipUp u ψ) :
    expect μ (fun k => ψ (a k + e k)) ≤
      expect μ (fun k => ψ (a k)) + ENNReal.ofReal u * expect μ fun k => ENNReal.ofReal (e k) := by
  rw [← expect_const_mul, ← expect_add]
  refine expect_mono _ fun k => (hψ.2 _ _ (he k)).trans ?_
  rw [ENNReal.ofReal_mul hu]

/-- Truncation of one independent summand: if `f k ≤ f' k + e k` with `e ≥ 0`, then
`E ψ(f(K) + Y) ≤ E ψ(f'(K) + Y) + u E e(K)` for independent `K ∼ κ`, `Y ∼ ν`. -/
theorem expect_conv_map_le {γ : Type} (κ : PMF γ) (ν : PMF ℝ) (f f' e : γ → ℝ) (hf : ∀ k, f k ≤ f' k + e k)
    (he : ∀ k, 0 ≤ e k) {u : ℝ} (hu : 0 ≤ u) {ψ : ℝ → ℝ≥0∞} (hψ : LipUp u ψ) :
    expect (conv (κ.map f) ν) ψ ≤
      expect (conv (κ.map f') ν) ψ + ENNReal.ofReal u * expect κ fun k => ENNReal.ofReal (e k) := by
  simp only [expect_conv, expect_map]
  calc (expect κ fun k => expect ν fun y => ψ (f k + y))
      ≤ expect κ fun k => expect ν fun y => ψ (f' k + y + e k) :=
        expect_mono _ fun k => expect_mono _ fun y => hψ.1 (by linarith [hf k])
    _ ≤ expect κ fun k => expect ν fun y => ψ (f' k + y) + ENNReal.ofReal u * ENNReal.ofReal (e k) :=
        expect_mono _ fun k => expect_mono _ fun y => (hψ.2 _ _ (he k)).trans (by rw [ENNReal.ofReal_mul hu])
    _ = _ := by
        rw [← expect_const_mul, ← expect_add]
        refine congrArg (expect κ) (funext fun k => ?_)
        rw [expect_add, expect_const]

/-! ## Markov's bound and moment generating functions -/

/-- **Markov / Chernoff**: `P(X > t) ≤ e^{−θ t} E e^{θ X}` for `θ ≥ 0`. -/
theorem expect_indicator_gt_le (μ : PMF ℝ) (t θ : ℝ) (hθ : 0 ≤ θ) :
    expect μ (fun x => if t < x then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (-(θ * t))) * expect μ fun x => ENNReal.ofReal (Real.exp (θ * x)) := by
  rw [← expect_const_mul]
  refine expect_mono _ fun x => ?_
  split_ifs with h
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.one_le_ofReal]
    exact Real.one_le_exp (by nlinarith)
  · exact bot_le

/-- The moment generating function of an independent sum is the product. -/
theorem expect_exp_conv (μ ν : PMF ℝ) (θ : ℝ) :
    expect (conv μ ν) (fun x => ENNReal.ofReal (Real.exp (θ * x))) =
      expect μ (fun x => ENNReal.ofReal (Real.exp (θ * x))) * expect ν fun x => ENNReal.ofReal (Real.exp (θ * x)) := by
  rw [expect_conv]
  have h : ∀ x, (expect ν fun y => ENNReal.ofReal (Real.exp (θ * (x + y)))) =
      (expect ν fun y => ENNReal.ofReal (Real.exp (θ * y))) * ENNReal.ofReal (Real.exp (θ * x)) := by
    intro x
    rw [mul_comm, ← expect_const_mul]
    congr 1
    funext y
    rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [h]
  rw [expect_const_mul]
  exact mul_comm _ _

theorem expect_exp_iidSum (n : ℕ) (μ : PMF ℝ) (θ : ℝ) :
    expect (iidSum n μ) (fun x => ENNReal.ofReal (Real.exp (θ * x))) =
      (expect μ fun x => ENNReal.ofReal (Real.exp (θ * x))) ^ n := by
  induction n with
  | zero => simp [iidSum, expect_pure]
  | succ n ih => rw [iidSum_succ, expect_exp_conv, ih, pow_succ, mul_comm]

end leanSphincs.V2
