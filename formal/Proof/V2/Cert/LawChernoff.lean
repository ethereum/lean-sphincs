module

public import Proof.V2.Cert.LawLow
public import Proof.V2.Cert.LawPipe

@[expose] public section

/-!
# The low sum: cumulant, Chernoff walk and `Q_low` (SOUNDNESS-exactlow §2; PHASE2-v2 §2.4)

`S` is the sum of `L = 2^b` independent copies of `𝓛_low` (`lowLaw`). This file proves
- **the cumulant** (`expect_exp_lowSum_le`): `E e^{θ S} ≤ exp(kUp θ)` (the per-load bound, `1 + y ≤ e^y`,
  `P(load ≤ RL) ≥ 1 − p_low` and `F ≥ L/(1 − p_low)`);
- **the Chernoff walk** (`chernoffGo_spec`, `ChernoffOk`): every point of the table has `P(S > t_j) ≤ B_j`, the
  `B_j` are nonincreasing and at most `1`, the indices are consecutive, and every point bounds the overflow
  `E(S − t_j)⁺ ≤ B_j^raw/θ_j`;
- **`Q_low` dominates** `min(S, t_J)` on the fine grid (`lawDom_qLow`): the pointwise telescoping bound
  `g(min(x, t_J)) ≤ g(t_0) + Σ_j 1[x > t_j](g(t_{j+1}) − g(t_j))`, `P(S > t_j) ≤ B_j`, and Abel summation of `Q_low`.
-/

open ENNReal NNReal

namespace leanSphincs.V2

open Cert

variable [Params]

/-! ## The low sum -/

/-- **The low cumulant** (PHASE2-v2 §2.4): `E e^{θ S} ≤ exp(kUp θ)` for the sum `S` of `L = 2^b` low instances,
`θ = TH/2^128`. -/
theorem expect_exp_lowSum_le (s : Statement) (hs : statementOk s = true) (hc : coeffsOk s (lawCoeffs s) = true)
    (hk : forsTrees = 16) (ha : forsHeight = 10) (TH : ℕ) :
    expect (iidSum (2 ^ s.b) (lowLaw (lamS s) s.RL)) (fun x => ENNReal.ofReal (Real.exp (fxR TH * x))) ≤
      ENNReal.ofReal (Real.exp (fxR (kUp (lowRows s (lawCoeffs s)) TH))) := by
  set c := lawCoeffs s with hcdef
  set P := ∑ r ∈ Finset.range (s.RL + 1), poisR (lamS s) r with hP
  set Y := ∑ r ∈ Finset.range s.RL, poisR (lamS s) (r + 1) * lowY (fxR TH) (r + 1) with hY
  have hθ := fxR_nonneg TH
  have hP0 : 0 < P := poisR_sum_pos _ _
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun r _ => mul_nonneg (poisR_nonneg (lamS s).coe_nonneg _) (lowY_nonneg hθ _)
  obtain ⟨-, hF, -⟩ := lawCoeffs_bounds s hs hc
  have hcOk := hc
  simp only [coeffsOk, Bool.and_eq_true, decide_eq_true_eq] at hcOk
  have hsOk := hs
  simp only [statementOk, Bool.and_eq_true, decide_eq_true_eq] at hsOk
  have hRL : s.RL + 1 ≤ s.RH + 2 := by omega
  have htail := tail_le_tailUp s hs s.RL hRL hcOk.1.1.1.1
  have hPl : 1 - fxR c.pLow ≤ P := by
    have : fxR c.pLow = fxR (tailUp s (piTab s) s.RL) := rfl
    linarith
  have hpl1 : 0 < 1 - fxR c.pLow := by linarith [(lawCoeffs_bounds s hs hc).1]
  have hLP : (2 ^ s.b : ℝ) / P ≤ fxR c.F :=
    (div_le_div_of_nonneg_left (by positivity) hpl1 hPl).trans hF
  have hrow : ∀ r ∈ Finset.range s.RL, fxR c.F * (poisR (lamS s) (r + 1) * lowY (fxR TH) (r + 1)) ≤
      (fun x : LowRow => fxR x.w * (fxR TH * fxR x.m1 +
        fxR x.q * (Real.exp (fxR TH * fxR x.V) - 1 - fxR TH * fxR x.V))) (lowRow c.F c.pi (r + 1)) := by
    intro r hr
    have hr' : r + 1 ≤ s.RH + 2 := by have := Finset.mem_range.1 hr; omega
    obtain ⟨hw, hm, hq, hV⟩ := lowRow_bounds c.F c.pi (r + 1) (Nat.le_add_left 1 r)
    have hpi : poisR (lamS s) (r + 1) ≤ fxR (c.pi.getD (r + 1) 0) := poisR_le_piTab s hs (r + 1) hr'
    have hC : 0 ≤ Real.exp (fxR TH * fxR (lowRow c.F c.pi (r + 1)).V) - 1 -
        fxR TH * fxR (lowRow c.F c.pi (r + 1)).V := by
      have := Real.add_one_le_exp (fxR TH * fxR (lowRow c.F c.pi (r + 1)).V)
      linarith
    have hy : lowY (fxR TH) (r + 1) ≤ fxR TH * fxR (lowRow c.F c.pi (r + 1)).m1 +
        fxR (lowRow c.F c.pi (r + 1)).q * (Real.exp (fxR TH * fxR (lowRow c.F c.pi (r + 1)).V) - 1 -
          fxR TH * fxR (lowRow c.F c.pi (r + 1)).V) := by
      unfold lowY
      rw [hV] at hC ⊢
      exact add_le_add (mul_le_mul_of_nonneg_left hm hθ) (mul_le_mul_of_nonneg_right hq hC)
    rw [← mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hpi (fxR_nonneg _)).trans hw) hy (lowY_nonneg hθ _)
      (fxR_nonneg _)
  have hFY : (2 ^ s.b : ℝ) / P * Y ≤ fxR (kUp (lowRows s c) TH) := by
    calc (2 ^ s.b : ℝ) / P * Y ≤ fxR c.F * Y := mul_le_mul_of_nonneg_right hLP hY0
      _ ≤ ∑ r ∈ Finset.range s.RL, (fun x : LowRow => fxR x.w * (fxR TH * fxR x.m1 +
            fxR x.q * (Real.exp (fxR TH * fxR x.V) - 1 - fxR TH * fxR x.V))) (lowRow c.F c.pi (r + 1)) := by
          rw [hY, Finset.mul_sum]
          exact Finset.sum_le_sum hrow
      _ = ((lowRows s c).map fun x : LowRow => fxR x.w * (fxR TH * fxR x.m1 +
            fxR x.q * (Real.exp (fxR TH * fxR x.V) - 1 - fxR TH * fxR x.V))).sum := by
          rw [lowRows, List.map_map, list_sum_map_range]
          rfl
      _ ≤ _ := le_fxR_kUp _ _
  rw [expect_exp_iidSum]
  calc (expect (lowLaw (lamS s) s.RL) fun x => ENNReal.ofReal (Real.exp (fxR TH * x))) ^ 2 ^ s.b
      ≤ (ENNReal.ofReal (1 + Y / P)) ^ 2 ^ s.b := by
        gcongr
        exact expect_exp_lowLaw_le hk ha _ _ hθ
    _ = ENNReal.ofReal ((1 + Y / P) ^ 2 ^ s.b) := (ENNReal.ofReal_pow (by positivity) _).symm
    _ ≤ ENNReal.ofReal (Real.exp (Y / P) ^ 2 ^ s.b) := by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
        linarith [Real.add_one_le_exp (Y / P)]
    _ = ENNReal.ofReal (Real.exp ((2 ^ s.b : ℝ) / P * Y)) := by
        rw [← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hFY)

/-! ## The Chernoff walk -/

/-- The tail bounds that a Chernoff table certifies for the law `μ` on the grid `δ`: consecutive indices, the bounds
`B` nonincreasing and at most `1`, `P(S > t_j) ≤ B_j`, and at every point `θ > 0` with `E(S − t_j)⁺ ≤ B_raw/θ`. -/
def ChernoffOk (μ : PMF ℝ) (δ : ℝ) (tab : List ChernoffPt) : Prop :=
  tab.IsChain (fun p q => q.B ≤ p.B ∧ q.idx = p.idx + 1) ∧
    ∀ p ∈ tab, p.B ≤ Fx ∧ expect μ (fun x => if p.idx * δ < x then 1 else 0) ≤ ENNReal.ofReal (fxR p.B) ∧
      0 < p.TH ∧ expect μ (fun x => ENNReal.ofReal (x - p.idx * δ)) ≤ ENNReal.ofReal (fxR (divUp p.Braw p.TH))

/-- **One Chernoff point** (Markov on `e^{θ S}`): with `B_raw ≥ e^{K − θ t}`, `P(S > t) ≤ min(B_raw, B_prev, 1)` and
`E(S − t)⁺ ≤ B_raw/θ`. -/
theorem chernoff_point (GF : ℕ) (rows : List LowRow) (μ : PMF ℝ)
    (hK : ∀ TH : ℕ, expect μ (fun x => ENNReal.ofReal (Real.exp (fxR TH * x))) ≤
      ENNReal.ofReal (Real.exp (fxR (kUp rows TH))))
    (idx prevB TH Braw : ℕ) (hTH : 0 < TH)
    (hB : Real.exp (fxR (kUp rows TH) - fxR TH * ((idx : ℝ) / 2 ^ GF)) ≤ fxR Braw)
    (hprev : expect μ (fun x => if idx * ((2 : ℝ) ^ GF)⁻¹ < x then 1 else 0) ≤ ENNReal.ofReal (fxR prevB)) :
    min Braw (min prevB Fx) ≤ Fx ∧
      expect μ (fun x => if idx * ((2 : ℝ) ^ GF)⁻¹ < x then 1 else 0) ≤
        ENNReal.ofReal (fxR (min Braw (min prevB Fx))) ∧
      expect μ (fun x => ENNReal.ofReal (x - idx * ((2 : ℝ) ^ GF)⁻¹)) ≤ ENNReal.ofReal (fxR (divUp Braw TH)) := by
  set t : ℝ := idx * ((2 : ℝ) ^ GF)⁻¹ with ht
  set θ := fxR TH
  have hθ : 0 < θ := div_pos (Nat.cast_pos.2 hTH) (by positivity)
  rw [div_eq_mul_inv, ← ht] at hB
  have hM : expect μ (fun x => if t < x then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (fxR (kUp rows TH) - θ * t)) := by
    calc _ ≤ ENNReal.ofReal (Real.exp (-(θ * t))) * expect μ fun x => ENNReal.ofReal (Real.exp (θ * x)) :=
          expect_indicator_gt_le μ t θ hθ.le
      _ ≤ ENNReal.ofReal (Real.exp (-(θ * t))) * ENNReal.ofReal (Real.exp (fxR (kUp rows TH))) :=
          mul_le_mul_right (hK TH) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          ring_nf
  refine ⟨min_le_of_right_le (min_le_right _ _), ?_, ?_⟩
  · rw [fxR_min, fxR_min, ENNReal.ofReal_mono.map_min, ENNReal.ofReal_mono.map_min, fxR_Fx, ENNReal.ofReal_one]
    refine le_min (hM.trans (ENNReal.ofReal_le_ofReal hB)) (le_min hprev (expect_le_const _ fun x => ?_))
    split_ifs <;> simp
  · calc expect μ (fun x => ENNReal.ofReal (x - t))
        ≤ expect μ (fun x => ENNReal.ofReal (Real.exp (-(θ * t)) / θ) * ENNReal.ofReal (Real.exp (θ * x))) := by
          refine expect_mono _ fun x => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := Real.add_one_le_exp (θ * (x - t))
          have h2 : Real.exp (-(θ * t)) / θ * Real.exp (θ * x) = Real.exp (θ * (x - t)) / θ := by
            rw [div_mul_eq_mul_div, ← Real.exp_add]
            ring_nf
          rw [h2, le_div_iff₀ hθ]
          nlinarith
      _ = ENNReal.ofReal (Real.exp (-(θ * t)) / θ) * expect μ fun x => ENNReal.ofReal (Real.exp (θ * x)) :=
          expect_const_mul _ _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(θ * t)) / θ) * ENNReal.ofReal (Real.exp (fxR (kUp rows TH))) :=
          mul_le_mul_right (hK TH) _
      _ = ENNReal.ofReal (Real.exp (fxR (kUp rows TH) - θ * t) / θ) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [sub_eq_add_neg, Real.exp_add]
          ring
      _ ≤ ENNReal.ofReal (fxR Braw / fxR TH) := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hB hθ.le)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_fxR_divUp _ hTH)

/-- **The Chernoff walk** (SOUNDNESS-exactlow §2): a table produced by `chernoffGo` from `idx` with
`P(S > idx 2^-GF) ≤ B_prev` is nonempty, starts at `idx` below `B_prev`, and satisfies `ChernoffOk`. -/
theorem chernoffGo_spec (GF lowTail : ℕ) (rows : List LowRow) (μ : PMF ℝ) (hGF : GF ≤ 128)
    (hK : ∀ TH : ℕ, expect μ (fun x => ENNReal.ofReal (Real.exp (fxR TH * x))) ≤
      ENNReal.ofReal (Real.exp (fxR (kUp rows TH)))) (ths : List ℕ) :
    ∀ (idx prevB : ℕ) (tab : List ChernoffPt),
      expect μ (fun x => if idx * ((2 : ℝ) ^ GF)⁻¹ < x then 1 else 0) ≤ ENNReal.ofReal (fxR prevB) →
      chernoffGo GF lowTail rows ths idx prevB = some tab →
      tab ≠ [] ∧ (∀ p ∈ tab.head?, p.idx = idx ∧ p.B ≤ prevB) ∧ ChernoffOk μ ((2 : ℝ) ^ GF)⁻¹ tab := by
  induction ths with
  | nil => intro idx prevB tab _ h; simp [chernoffGo] at h
  | cons th rest ih =>
    intro idx prevB tab hprev h
    obtain ⟨Braw, hBdef⟩ : ∃ Braw, Braw = (let m := mulDn (th * 2 ^ 88) (idx * 2 ^ (128 - GF))
        if m ≤ kUp rows (th * 2 ^ 88) then expUp (kUp rows (th * 2 ^ 88) - m)
        else expNegUp (m - kUp rows (th * 2 ^ 88))) := ⟨_, rfl⟩
    have e : chernoffGo GF lowTail rows (th :: rest) idx prevB =
        if min Braw (min prevB Fx) < lowTail then
          (if rest.isEmpty ∧ 1 ≤ th then some [⟨idx, min Braw (min prevB Fx), th * 2 ^ 88, Braw⟩] else none)
        else if 1 ≤ th then (chernoffGo GF lowTail rows rest (idx + 1) (min Braw (min prevB Fx))).map
          (⟨idx, min Braw (min prevB Fx), th * 2 ^ 88, Braw⟩ :: ·) else none := by
      rw [hBdef]; rfl
    have hBr : Real.exp (fxR (kUp rows (th * 2 ^ 88)) - fxR (th * 2 ^ 88) * ((idx : ℝ) / 2 ^ GF)) ≤ fxR Braw := by
      rw [hBdef]; exact le_fxR_braw GF (th * 2 ^ 88) _ idx hGF
    have hpt := fun (hth : 1 ≤ th) =>
      chernoff_point GF rows μ hK idx prevB (th * 2 ^ 88) Braw (Nat.mul_pos hth (by positivity)) hBr hprev
    rw [e] at h
    by_cases h1 : min Braw (min prevB Fx) < lowTail
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : rest.isEmpty = true ∧ 1 ≤ th
      · simp only [h2, and_self, ↓reduceIte, Option.some.injEq] at h
        subst h
        obtain ⟨hB1, hB2, hB3⟩ := hpt h2.2
        refine ⟨List.cons_ne_nil _ _, ?_, List.isChain_singleton _, ?_⟩
        · simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', true_and]
          exact min_le_of_right_le (min_le_left _ _)
        · simp only [List.mem_singleton, forall_eq]
          exact ⟨hB1, hB2, Nat.mul_pos h2.2 (by positivity), hB3⟩
      · simp only [h2, ↓reduceIte, reduceCtorEq] at h
    · simp only [h1, ↓reduceIte] at h
      by_cases h3 : 1 ≤ th
      · simp only [h3, ↓reduceIte] at h
        obtain ⟨hB1, hB2, hB3⟩ := hpt h3
        rw [Option.map_eq_some_iff] at h
        obtain ⟨tab', h', rfl⟩ := h
        have hprev' : expect μ (fun x => if ((idx + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ GF)⁻¹ < x then 1 else 0) ≤
            ENNReal.ofReal (fxR (min Braw (min prevB Fx))) := by
          refine le_trans (expect_mono _ fun x => ?_) hB2
          have : (idx : ℝ) * ((2 : ℝ) ^ GF)⁻¹ ≤ ((idx + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ GF)⁻¹ :=
            mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
          by_cases ha : ((idx + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ GF)⁻¹ < x
          · simp only [ha, ↓reduceIte, this.trans_lt ha, le_refl]
          · simp only [ha, ↓reduceIte, zero_le]
        obtain ⟨hne, hhead, hchain, hall⟩ := ih (idx + 1) _ tab' hprev' h'
        refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', true_and]
          exact min_le_of_right_le (min_le_left _ _)
        · rw [List.isChain_cons]
          refine ⟨fun q hq => ?_, hchain⟩
          obtain ⟨hq1, hq2⟩ := hhead q hq
          exact ⟨hq2, hq1⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨hB1, hB2, Nat.mul_pos h3 (by positivity), hB3⟩
          · exact hall p hp
      · simp [h3] at h

/-! ## `Q_low` dominates the truncated low sum -/

/-- `Σ_{(p, q) consecutive} B_p (g(t_q) − g(t_p))`. -/
noncomputable def tailSum (δ : ℝ) (g : ℝ → ℝ≥0∞) : List ChernoffPt → ℝ≥0∞
  | p :: q :: rest => ENNReal.ofReal (fxR p.B) * (g (q.idx * δ) - g (p.idx * δ)) + tailSum δ g (q :: rest)
  | _ => 0

/-- `Σ_{(p, q) consecutive} 1[x > t_p] (g(t_q) − g(t_p))`. -/
noncomputable def telSum (δ : ℝ) (g : ℝ → ℝ≥0∞) (x : ℝ) : List ChernoffPt → ℝ≥0∞
  | p :: q :: rest => (if p.idx * δ < x then g (q.idx * δ) - g (p.idx * δ) else 0) + telSum δ g x (q :: rest)
  | _ => 0

/-- The pointwise telescoping bound `g(min(x, t_J)) ≤ g(t_0) + Σ_j 1[x > t_j] (g(t_{j+1}) − g(t_j))`. -/
theorem le_telSum {δ : ℝ} (hδ : 0 ≤ δ) {g : ℝ → ℝ≥0∞} (hg : Monotone g) (x : ℝ) (rest : List ChernoffPt) :
    ∀ p : ChernoffPt, (p :: rest).IsChain (fun a b => a.idx ≤ b.idx) →
      g (min x (((p :: rest).getLast (List.cons_ne_nil _ _)).idx * δ)) ≤ g (p.idx * δ) + telSum δ g x (p :: rest) := by
  induction rest with
  | nil =>
    intro p _
    simp only [List.getLast_singleton, telSum, add_zero]
    exact hg (min_le_right _ _)
  | cons q rest ih =>
    intro p hc
    rw [List.isChain_cons_cons] at hc
    have hpq : g (p.idx * δ) ≤ g (q.idx * δ) := hg (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc.1) hδ)
    rw [List.getLast_cons (List.cons_ne_nil _ _), telSum]
    by_cases hx : (p.idx : ℝ) * δ < x
    · simp only [hx, ↓reduceIte]
      rw [← add_assoc, add_tsub_cancel_of_le hpq]
      exact ih q hc.2
    · simp only [hx, ↓reduceIte, zero_add]
      exact (hg ((min_le_left _ _).trans (not_lt.1 hx))).trans le_self_add

/-- `E telSum ≤ tailSum` from `P(S > t_p) ≤ B_p`. -/
theorem expect_telSum_le (μ : PMF ℝ) (δ : ℝ) (g : ℝ → ℝ≥0∞) (tab : List ChernoffPt)
    (h : ∀ p ∈ tab, expect μ (fun x => if p.idx * δ < x then 1 else 0) ≤ ENNReal.ofReal (fxR p.B)) :
    expect μ (fun x => telSum δ g x tab) ≤ tailSum δ g tab := by
  induction tab with
  | nil => simp [telSum, tailSum, expect_const]
  | cons p rest ih =>
    cases rest with
    | nil => simp [telSum, tailSum, expect_const]
    | cons q rest =>
      simp only [telSum, tailSum]
      rw [expect_add]
      refine add_le_add ?_ (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
      calc expect μ (fun x => if p.idx * δ < x then g (q.idx * δ) - g (p.idx * δ) else 0)
          = expect μ (fun x => (g (q.idx * δ) - g (p.idx * δ)) * if p.idx * δ < x then 1 else 0) := by
            congr 1
            funext x
            split_ifs <;> simp
        _ = (g (q.idx * δ) - g (p.idx * δ)) * expect μ (fun x => if p.idx * δ < x then 1 else 0) :=
            expect_const_mul _ _ _
        _ ≤ (g (q.idx * δ) - g (p.idx * δ)) * ENNReal.ofReal (fxR p.B) :=
            mul_le_mul_right (h p List.mem_cons_self) _
        _ = _ := mul_comm _ _

/-- `E_{qLowGo} g = B_0 g(t_1) + Σ_{j ≥ 1} B_j (g(t_{j+1}) − g(t_j))` (Abel summation). -/
theorem lawExp_qLowGo {δ : ℝ} (hδ : 0 ≤ δ) {g : ℝ → ℝ≥0∞} (hg : Monotone g) (rest : List ChernoffPt) :
    ∀ p q : ChernoffPt, (p :: q :: rest).IsChain (fun a b => b.B ≤ a.B ∧ a.idx ≤ b.idx) →
      lawExp δ (qLowGo (p :: q :: rest)) g = ENNReal.ofReal (fxR p.B) * g (q.idx * δ) + tailSum δ g (q :: rest) := by
  induction rest with
  | nil =>
    intro p q _
    simp [qLowGo, lawExp, tailSum]
  | cons r rest ih =>
    intro p q hc
    rw [List.isChain_cons_cons] at hc
    have hc2 := hc.2
    rw [List.isChain_cons_cons] at hc2
    have hqr : g (q.idx * δ) ≤ g (r.idx * δ) := hg (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc2.1.2) hδ)
    have hpq : ENNReal.ofReal (fxR q.B) ≤ ENNReal.ofReal (fxR p.B) := ENNReal.ofReal_le_ofReal (fxR_le_fxR hc.1.1)
    rw [show qLowGo (p :: q :: r :: rest) = (q.idx, p.B - q.B) :: qLowGo (q :: r :: rest) from rfl,
      lawExp_cons, ih q r hc.2, tailSum, fxR_sub hc.1.1, ENNReal.ofReal_sub _ (fxR_nonneg _)]
    simp only
    set a := ENNReal.ofReal (fxR p.B)
    set b := ENNReal.ofReal (fxR q.B)
    set x := g (q.idx * δ)
    set y := g (r.idx * δ)
    calc (a - b) * x + (b * y + tailSum δ g (r :: rest))
        = (a - b) * x + (b * (x + (y - x)) + tailSum δ g (r :: rest)) := by rw [add_tsub_cancel_of_le hqr]
      _ = ((a - b) + b) * x + (b * (y - x) + tailSum δ g (r :: rest)) := by ring
      _ = a * x + (b * (y - x) + tailSum δ g (r :: rest)) := by rw [tsub_add_cancel_of_le hpq]

/-- **`Q_low` dominates** `min(S, t_J)` (SOUNDNESS-exactlow §2): with `P(S > t_j) ≤ B_j`, `B` nonincreasing,
`E g(min(S, t_J)) ≤ E_{Q_low} g` for every nondecreasing `g`. -/
theorem lawDom_qLow (μ : PMF ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (tab : List ChernoffPt) (hne : tab ≠ [])
    (h : ChernoffOk μ δ tab) :
    LawDom δ (qLow tab) (μ.map fun x => min x ((tab.getLast hne).idx * δ)) := by
  intro g hg
  rw [expect_map]
  obtain ⟨hchain, hall⟩ := h
  match tab, hne, hchain, hall with
  | [p], _, _, _ =>
    simp only [List.getLast_singleton, qLow, lawExp, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, fxR_Fx, ENNReal.ofReal_one, one_mul]
    exact expect_le_const _ fun x => hg (min_le_right _ _)
  | p :: q :: rest, hne, hchain, hall =>
    have hpB : p.B ≤ Fx := (hall p List.mem_cons_self).1
    have hc1 : (p :: q :: rest).IsChain (fun a b => a.idx ≤ b.idx) :=
      hchain.imp fun a b hab => by omega
    have hc2 : (p :: q :: rest).IsChain (fun a b => b.B ≤ a.B ∧ a.idx ≤ b.idx) :=
      hchain.imp fun a b hab => ⟨hab.1, by omega⟩
    have hpq : g (p.idx * δ) ≤ g (q.idx * δ) := by
      rw [List.isChain_cons_cons] at hc1
      exact hg (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc1.1) hδ)
    have hc : ENNReal.ofReal (fxR p.B) ≤ 1 := ENNReal.ofReal_le_one.2 (fxR_le_one hpB)
    calc expect μ (fun x => g (min x (((p :: q :: rest).getLast hne).idx * δ)))
        ≤ expect μ (fun x => g (p.idx * δ) + telSum δ g x (p :: q :: rest)) :=
          expect_mono _ fun x => le_telSum hδ hg x (q :: rest) p hc1
      _ = g (p.idx * δ) + expect μ (fun x => telSum δ g x (p :: q :: rest)) := by
          rw [expect_add, expect_const]
      _ ≤ g (p.idx * δ) + tailSum δ g (p :: q :: rest) :=
          add_le_add le_rfl (expect_telSum_le μ δ g _ fun a ha => (hall a ha).2.1)
      _ = lawExp δ (qLow (p :: q :: rest)) g := by
          simp only [qLow]
          rw [lawExp_cons, lawExp_qLowGo hδ hg rest p q hc2, tailSum, fxR_sub hpB, fxR_Fx,
            ENNReal.ofReal_sub _ (fxR_nonneg _), ENNReal.ofReal_one]
          simp only
          set c := ENNReal.ofReal (fxR p.B)
          set x := g (p.idx * δ)
          set y := g (q.idx * δ)
          calc x + (c * (y - x) + tailSum δ g (q :: rest))
              = ((1 - c) + c) * x + (c * (y - x) + tailSum δ g (q :: rest)) := by
                rw [tsub_add_cancel_of_le hc, one_mul]
            _ = (1 - c) * x + (c * (x + (y - x)) + tailSum δ g (q :: rest)) := by ring
            _ = (1 - c) * x + (c * y + tailSum δ g (q :: rest)) := by rw [add_tsub_cancel_of_le hpq]

theorem qLowGo_keys : ∀ (p : ChernoffPt) (rest : List ChernoffPt),
    (qLowGo (p :: rest)).map (·.1) = rest.map (·.idx)
  | _, [] => rfl
  | _, [_] => rfl
  | p, q :: r :: rest => by
    rw [show qLowGo (p :: q :: r :: rest) = (q.idx, p.B - q.B) :: qLowGo (q :: r :: rest) from rfl,
      List.map_cons, qLowGo_keys q (r :: rest)]
    rfl

/-- The keys of `Q_low` are the indices of the table. -/
theorem qLow_keys (tab : List ChernoffPt) : (qLow tab).map (·.1) = tab.map (·.idx) := by
  match tab with
  | [] => rfl
  | [p] => rfl
  | p :: q :: rest =>
    rw [show qLow (p :: q :: rest) = (p.idx, Fx - p.B) :: qLowGo (p :: q :: rest) from rfl, List.map_cons,
      qLowGo_keys]
    rfl

theorem keysSorted_qLow {μ : PMF ℝ} {δ : ℝ} {tab : List ChernoffPt} (h : ChernoffOk μ δ tab) :
    KeysSorted (qLow tab) := by
  have h1 : (tab.map (·.idx)).IsChain (· ≤ ·) :=
    (List.isChain_map _).2 (h.1.imp fun a b hab => by omega)
  rw [keysSorted_iff, qLow_keys]
  exact List.isChain_iff_pairwise.1 h1

end leanSphincs.V2
