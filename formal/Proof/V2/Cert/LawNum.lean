module

public import Proof.V2.Cert.Law
public import Proof.V2.Cert.Round
public import Proof.V2.Lib.StochOrder

@[expose] public section

/-!
# The fixed-point quantities of the load law (SOUNDNESS-exactlow §2–§4, §7; PHASE2-v2 §2.4, §2.7, §2.8)

Every rounding of `lawCoeffs`, `lowRow`, `kUp`, the Chernoff walk and `t1Frac` goes the safe way
(SOUNDNESS-exactlow §7):
- `λ = Λ/2^b` is exact (`fxR_lamFx`, `b ≤ 128`), and `π^up_r ≥ e^{−λ}λ^r/r!` (`poisR_le_piTab`);
- the geometric tails `p_low ≥ P(load > RL)`, `p_H ≥ P(load > RX)` (`tail_le_tailUp`, needs `λ < R + 2`);
- `F ≥ L/(1 − p_low)`, `F_hi ≥ L/(1 − p_H)`, `s_E ≥ Σ_{RL<r≤RX} π^up_r/(1 − p_H)`, `c_E ≥ 1 + s_E/(2(1 − s_E))`,
  `F_E ≥ F_hi c_E` (`lawCoeffs_bounds`);
- a class intensity `mulUp(w_r, ⌈p/2^(160r−128)⌉) ≥ w_r p/2^(160 r)` (`le_fxR_classMu`);
- the rows of the low part (`lowRow_bounds`) and the cumulant `kUp` (`le_fxR_kUp`);
- one Chernoff point: `B_raw ≥ e^{K − θ t}` (`le_fxR_braw`);
- `T₁ = low overflow + trunc + heavy` (`t1Frac_eq`) and the heavy geometric series (`heavy_sum_le`).
-/

open ENNReal NNReal

namespace leanSphincs.V2

open Cert

/-- `λ = (N_sig + dP)/2^b`. -/
noncomputable def lamS (s : Statement) : ℝ≥0 := ((s.Nsig + s.dP : ℕ) : ℝ≥0) / 2 ^ s.b

theorem coe_lamS (s : Statement) : ((lamS s : ℝ≥0) : ℝ) = ((s.Nsig + s.dP : ℕ) : ℝ) / 2 ^ s.b := by
  simp [lamS]

/-! ## Helpers -/

/-- The preconditions of `statementOk` used below: `b ≤ 128`, `λ < RL + 2` and the heavy ratio inequality. -/
theorem statementOk_facts {s : Statement} (hs : statementOk s = true) :
    s.b ≤ 128 ∧ s.Nsig + s.dP < (s.RL + 2) * 2 ^ s.b ∧
      (s.Nsig + s.dP) * (s.RH + 2) ^ 16 < 2 ^ s.b * (s.RH + 2) * (s.RH + 1) ^ 16 := by
  unfold statementOk at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  exact ⟨hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hs.1.1.1.1.1.1.2, hs.1.1.1.1.1.2⟩

/-- The heavy ratio inequality with the factor `RH + 2` cancelled: `Λ (RH+2)^15 < 2^b (RH+1)^16`. -/
theorem heavy_nat_lt {s : Statement} (hs : statementOk s = true) :
    (s.Nsig + s.dP) * (s.RH + 1 + 1) ^ 15 < 2 ^ s.b * (s.RH + 1) ^ 16 := by
  have h := (statementOk_facts hs).2.2
  have h' : (s.Nsig + s.dP) * (s.RH + 1 + 1) ^ 15 * (s.RH + 2) < 2 ^ s.b * (s.RH + 1) ^ 16 * (s.RH + 2) := by
    calc (s.Nsig + s.dP) * (s.RH + 1 + 1) ^ 15 * (s.RH + 2) = (s.Nsig + s.dP) * (s.RH + 2) ^ 16 := by ring
      _ < 2 ^ s.b * (s.RH + 2) * (s.RH + 1) ^ 16 := h
      _ = 2 ^ s.b * (s.RH + 1) ^ 16 * (s.RH + 2) := by ring
  exact Nat.lt_of_mul_lt_mul_right h'

theorem lamFx_eq {s : Statement} (hb : s.b ≤ 128) : lamFx s = (s.Nsig + s.dP) * 2 ^ (128 - s.b) := by
  have hP : 0 < 2 ^ s.b := by positivity
  have hF : Fx = 2 ^ s.b * 2 ^ (128 - s.b) := by rw [← pow_add, Nat.add_sub_cancel' hb]; rfl
  unfold lamFx upQ cdiv
  rw [hF, show (s.Nsig + s.dP) * (2 ^ s.b * 2 ^ (128 - s.b)) = 2 ^ s.b * ((s.Nsig + s.dP) * 2 ^ (128 - s.b)) by
    ring, Nat.add_sub_assoc (Nat.one_le_iff_ne_zero.2 hP.ne'), Nat.mul_add_div hP,
    Nat.div_eq_of_lt (by omega), add_zero]

/-- The recurrence of the Poisson weights: `p_{n+1} = p_n a/(n+1)`. -/
theorem poisR_succ (a : ℝ) (n : ℕ) : poisR a (n + 1) = poisR a n * a / (n + 1) := by
  unfold poisR
  rw [pow_succ, Nat.factorial_succ]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem poisR_zero (a : ℝ) : poisR a 0 = Real.exp (-a) := by simp [poisR]

theorem length_poisTabGo (LAM : ℕ) : ∀ (n r t : ℕ), (poisTabGo LAM n r t).length = n + 1
  | 0, _, _ => rfl
  | n + 1, r, t => by simp [poisTabGo, length_poisTabGo LAM n]

/-- Along `poisTabGo`, each entry bounds the Poisson weight of its load from above. -/
theorem poisR_le_poisTabGo {a : ℝ} {LAM : ℕ} (hL : fxR LAM = a) :
    ∀ (n r t i : ℕ), poisR a r ≤ fxR t → i ≤ n → poisR a (r + i) ≤ fxR ((poisTabGo LAM n r t).getD i 0)
  | 0, r, t, 0, ht, _ => by simpa [poisTabGo] using ht
  | n + 1, r, t, 0, ht, _ => by simpa [poisTabGo] using ht
  | 0, _, _, i + 1, _, hi => absurd hi (by omega)
  | n + 1, r, t, i + 1, ht, hi => by
    rw [poisTabGo, List.getD_cons_succ, show r + (i + 1) = (r + 1) + i by ring]
    refine poisR_le_poisTabGo hL n (r + 1) _ i ?_ (by omega)
    have ha : 0 ≤ a := hL ▸ fxR_nonneg LAM
    rw [poisR_succ]
    calc poisR a r * a / ((r : ℝ) + 1) ≤ fxR t * a / ((r : ℝ) + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht ha) (by positivity)
      _ = fxR t * fxR LAM / ((r + 1 : ℕ) : ℝ) := by rw [hL]; push_cast; ring
      _ ≤ fxR (mulUp t LAM) / ((r + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (le_fxR_mulUp t LAM) (by positivity)
      _ ≤ fxR (cdiv (mulUp t LAM) (r + 1)) := le_fxR_ceilDiv _ (by omega)

theorem fxR_sum_range (f : ℕ → ℕ) (n : ℕ) :
    fxR ((List.range n).map f).sum = ∑ i ∈ Finset.range n, fxR (f i) := by
  induction n with
  | zero => simp [fxR_zero]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, fxR_add, ih, Finset.sum_range_succ]
    simp

/-- `⌈a 2^128/d⌉` at scale `2^128` is at least `a/d`. -/
theorem le_fxR_cdiv (a d : ℕ) (hd : 0 < d) : (a : ℝ) / d ≤ fxR (cdiv (a * Fx) d) := by
  unfold fxR cdiv
  have h := le_natCast_ceilDiv (a * Fx) hd
  rw [Nat.cast_mul, cast_Fx] at h
  rw [le_div_iff₀ (by positivity)]
  calc (a : ℝ) / d * 2 ^ 128 = (a * 2 ^ 128) / d := by ring
    _ ≤ _ := h

/-! ## Load probabilities -/

/-- `λ` is exact at scale `2^128` (`b ≤ 128`). -/
theorem fxR_lamFx (s : Statement) (hs : statementOk s = true) : fxR (lamFx s) = lamS s := by
  have hb := (statementOk_facts hs).1
  rw [coe_lamS, lamFx_eq hb]
  unfold fxR
  have h2 : (2 : ℝ) ^ 128 = 2 ^ s.b * 2 ^ (128 - s.b) := by rw [← pow_add, Nat.add_sub_cancel' hb]
  rw [div_eq_div_iff (by positivity) (by positivity), h2]
  push_cast
  ring

theorem piTab_length (s : Statement) : (piTab s).length = s.RH + 3 :=
  length_poisTabGo _ _ _ _

/-- `π^up_r ≥ e^{−λ}λ^r/r!` for `r ≤ RH + 2` (rounded up at every step). -/
theorem poisR_le_piTab (s : Statement) (hs : statementOk s = true) (r : ℕ) (hr : r ≤ s.RH + 2) :
    poisR (lamS s) r ≤ fxR ((piTab s).getD r 0) := by
  have hL := fxR_lamFx s hs
  have h0 : poisR (lamS s) 0 ≤ fxR (expNegUp (lamFx s)) := by
    have := le_fxR_expNegUp (lamFx s)
    rwa [hL, ← poisR_zero] at this
  have := poisR_le_poisTabGo hL (s.RH + 2) 0 _ r h0 hr
  rw [zero_add] at this
  exact this

/-- **The geometric tail** (SOUNDNESS-exactlow §2): `P(load > R) ≤ π^up_{R+1}/dn(1 − λ/(R+2))` for `λ < R + 2`. -/
theorem tail_le_tailUp (s : Statement) (hs : statementOk s = true) (R : ℕ) (hR : R + 1 ≤ s.RH + 2)
    (hpos : 0 < oneMinusLamDn s (R + 2)) :
    1 - ∑ k ∈ Finset.range (R + 1), poisR (lamS s) k ≤ fxR (tailUp s (piTab s) R) := by
  set a : ℝ := (lamS s : ℝ) with ha_def
  have ha : 0 ≤ a := NNReal.coe_nonneg _
  have hlt : s.Nsig + s.dP < (R + 2) * 2 ^ s.b := by
    by_contra h
    push Not at h
    have : oneMinusLamDn s (R + 2) = 0 := by
      unfold oneMinusLamDn
      rw [Nat.sub_eq_zero_of_le h]
      simp
    omega
  have hR2 : a < R + 2 := by
    rw [ha_def, coe_lamS, div_lt_iff₀ (by positivity)]
    exact_mod_cast hlt
  have hρ0 : 0 ≤ a / (R + 2) := by positivity
  have hρ1 : a / (R + 2) < 1 := (div_lt_one (by positivity)).2 hR2
  have hbound : ∀ k : ℕ, poisR a (k + (R + 1)) ≤ poisR a (R + 1) * (a / (R + 2)) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k + 1 + (R + 1) = (k + (R + 1)) + 1 by ring, poisR_succ, pow_succ]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc poisR a (k + (R + 1)) * a / (((k + (R + 1) : ℕ) : ℝ) + 1)
          ≤ poisR a (R + 1) * (a / (R + 2)) ^ k * a / (((k + (R + 1) : ℕ) : ℝ) + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih ha) (by positivity)
        _ ≤ poisR a (R + 1) * (a / (R + 2)) ^ k * a / ((R : ℝ) + 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (poisR_nonneg ha _) (by positivity)) ha)
              (by positivity) (by push_cast; linarith)
        _ = poisR a (R + 1) * ((a / (R + 2)) ^ k * (a / (R + 2))) := by ring
  have hsum : HasSum (fun n => poisR a n) 1 := ProbabilityTheory.hasSum_one_poissonMeasure (lamS s)
  have hsplit := hsum.summable.sum_add_tsum_nat_add (R + 1)
  rw [hsum.tsum_eq] at hsplit
  have htail : 1 - ∑ k ∈ Finset.range (R + 1), poisR a k = ∑' i, poisR a (i + (R + 1)) := by linarith
  rw [htail]
  have hgeom : Summable (fun k : ℕ => poisR a (R + 1) * (a / (R + 2)) ^ k) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have hP := poisR_le_piTab s hs (R + 1) hR
  have hDpos : 0 < fxR (oneMinusLamDn s (R + 2)) := by
    unfold fxR
    have : (0 : ℝ) < oneMinusLamDn s (R + 2) := by exact_mod_cast hpos
    positivity
  have hD : fxR (oneMinusLamDn s (R + 2)) ≤ 1 - a / (R + 2) := by
    unfold oneMinusLamDn
    refine (fxR_div_le _ _).trans (le_of_eq ?_)
    rw [fxR_natMul, fxR_Fx, mul_one, Nat.cast_sub hlt.le, ha_def, coe_lamS]
    have h1 : (2 : ℝ) ^ s.b ≠ 0 := by positivity
    have h2 : (R : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
  calc ∑' i, poisR a (i + (R + 1)) ≤ ∑' k : ℕ, poisR a (R + 1) * (a / (R + 2)) ^ k :=
        Summable.tsum_le_tsum hbound ((_root_.summable_nat_add_iff (R + 1)).2 hsum.summable) hgeom
    _ = poisR a (R + 1) / (1 - a / (R + 2)) := by
        rw [_root_.tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
        exact (div_eq_mul_inv _ _).symm
    _ ≤ fxR ((piTab s).getD (R + 1) 0) / fxR (oneMinusLamDn s (R + 2)) :=
        div_le_div₀ (fxR_nonneg _) hP hDpos hD
    _ ≤ fxR (tailUp s (piTab s) R) := le_fxR_divUp _ (pos_of_fxR_pos hDpos)

/-! ## The coefficients (SOUNDNESS-exactlow §2–§4) -/

/-- The real bounds behind `lawCoeffs`, under `coeffsOk`. -/
theorem lawCoeffs_bounds (s : Statement) (hs : statementOk s = true) (hc : coeffsOk s (lawCoeffs s) = true) :
    fxR (lawCoeffs s).pLow < 1 ∧ (2 ^ s.b : ℝ) / (1 - fxR (lawCoeffs s).pLow) ≤ fxR (lawCoeffs s).F ∧
    fxR (lawCoeffs s).pH < 1 ∧ (2 ^ s.b : ℝ) / (1 - fxR (lawCoeffs s).pH) ≤ fxR (lawCoeffs s).Fhi ∧
    fxR (lawCoeffs s).sE < 1 ∧
    (∑ i ∈ Finset.range (s.RX - s.RL), fxR ((piTab s).getD (s.RL + 1 + i) 0)) / (1 - fxR (lawCoeffs s).pH) ≤
      fxR (lawCoeffs s).sE ∧
    1 + fxR (lawCoeffs s).sE / (2 * (1 - fxR (lawCoeffs s).sE)) ≤ fxR (lawCoeffs s).cE ∧
    fxR (lawCoeffs s).Fhi * fxR (lawCoeffs s).cE ≤ fxR (lawCoeffs s).FE := by
  simp only [coeffsOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨-, hpL⟩, -⟩, hpH⟩, hsE⟩ := hc
  have hlt : ∀ {x : ℕ}, x < Fx → fxR x < 1 := fun h => by rw [← fxR_Fx]; exact fxR_lt_fxR.2 h
  have hsub : ∀ {x : ℕ}, x < Fx → fxR (Fx - x) = 1 - fxR x := fun h => by rw [fxR_sub h.le, fxR_Fx]
  have hpos : ∀ {x : ℕ}, x < Fx → 0 < Fx - x := fun h => Nat.sub_pos_of_lt h
  have hL : fxR (2 ^ s.b * Fx) = 2 ^ s.b := by rw [fxR_natMul, fxR_Fx, mul_one]; push_cast; ring
  refine ⟨hlt hpL, ?_, hlt hpH, ?_, hlt hsE, ?_, ?_, le_fxR_mulUp _ _⟩
  · have := le_fxR_divUp (2 ^ s.b * Fx) (hpos hpL)
    rw [hL, hsub hpL] at this
    exact this
  · have := le_fxR_divUp (2 ^ s.b * Fx) (hpos hpH)
    rw [hL, hsub hpH] at this
    exact this
  · have := le_fxR_divUp ((List.range (s.RX - s.RL)).map fun i => (piTab s).getD (s.RL + 1 + i) 0).sum
      (hpos hpH)
    rw [hsub hpH, fxR_sum_range] at this
    exact this
  · have h2 : 0 < 2 * (Fx - (lawCoeffs s).sE) := by have := hpos hsE; omega
    have := le_fxR_divUp (lawCoeffs s).sE h2
    rw [fxR_natMul, hsub hsE] at this
    show _ ≤ fxR (Fx + divUp (lawCoeffs s).sE (2 * (Fx - (lawCoeffs s).sE)))
    rw [fxR_add, fxR_Fx]
    push_cast at this
    linarith

/-- A class intensity: `mulUp(w, ⌈p/2^(160r−128)⌉)/2^128 ≥ (w/2^128)(p/2^(160 r))`. -/
theorem le_fxR_classMu (w p r : ℕ) (hr : 1 ≤ r) :
    fxR w * ((p : ℝ) / 2 ^ (160 * r)) ≤ fxR (mulUp w (cdiv p (2 ^ (160 * r - 128)))) := by
  refine le_trans ?_ (le_fxR_mulUp w _)
  refine mul_le_mul_of_nonneg_left ?_ (fxR_nonneg w)
  have hk : 0 < 2 ^ (160 * r - 128) := by positivity
  have h := le_natCast_ceilDiv p hk
  unfold fxR cdiv
  have he : (2 : ℝ) ^ (160 * r) = 2 ^ (160 * r - 128) * 2 ^ 128 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [he, ← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast h

/-! ## The low part (PHASE2-v2 §2.4) -/

/-- The rows of the low part: `w ≥ F π^up_r`, `m1 ≥ E[V | r]`, `q ≥ E[V² | r]/v_r²`, `V = v_r 2^128`. -/
theorem lowRow_bounds (F : ℕ) (pi : List ℕ) (r : ℕ) (hr : 1 ≤ r) :
    fxR F * fxR (pi.getD r 0) ≤ fxR (lowRow F pi r).w ∧
    (treeMom r 1 : ℝ) ^ 16 / 2 ^ (160 * r + 44) ≤ fxR (lowRow F pi r).m1 ∧
    (treeMom r 2 : ℝ) ^ 16 / (2 ^ (160 * r) * (r : ℝ) ^ 32) ≤ fxR (lowRow F pi r).q ∧
    fxR (lowRow F pi r).V = (r : ℝ) ^ 16 / 2 ^ 44 := by
  refine ⟨le_fxR_mulUp F (pi.getD r 0), ?_, ?_, ?_⟩
  · have := le_fxR_cdiv (treeMom r 1 ^ 16) (2 ^ (160 * r + 44)) (by positivity)
    push_cast at this
    exact this
  · have := le_fxR_cdiv (treeMom r 2 ^ 16) (2 ^ (160 * r) * r ^ 32)
      (Nat.mul_pos (by positivity) (pow_pos (by omega) 32))
    push_cast at this
    exact this
  · show fxR (r ^ 16 * 2 ^ 84) = _
    unfold fxR
    rw [div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    ring

/-- One row of the cumulant: `w (θ m1 + q (e^{θ v} − 1 − θ v))` rounded up. -/
theorem le_fxR_kUp_row (x : LowRow) (TH : ℕ) :
    fxR x.w * (fxR TH * fxR x.m1 + fxR x.q * (Real.exp (fxR TH * fxR x.V) - 1 - fxR TH * fxR x.V)) ≤
      fxR (mulUp x.w (mulUp TH x.m1 + mulUp x.q (expUp (mulUp TH x.V) - Fx - mulDn TH x.V))) := by
  refine le_trans ?_ (le_fxR_mulUp _ _)
  refine mul_le_mul_of_nonneg_left ?_ (fxR_nonneg _)
  rw [fxR_add]
  have hX : Real.exp (fxR TH * fxR x.V) - 1 - fxR TH * fxR x.V ≤
      fxR (expUp (mulUp TH x.V) - Fx - mulDn TH x.V) := by
    have e1 := expUp_ge (mulUp TH x.V)
    have e2 := Real.exp_le_exp.2 (le_fxR_mulUp TH x.V)
    have e3 := fxR_mulDn_le TH x.V
    have s1 := sub_le_fxR_sub (expUp (mulUp TH x.V) - Fx) (mulDn TH x.V)
    have s2 := sub_le_fxR_sub (expUp (mulUp TH x.V)) Fx
    rw [fxR_Fx] at s2
    linarith
  have h1 := le_fxR_mulUp TH x.m1
  have h2 := le_fxR_mulUp x.q (expUp (mulUp TH x.V) - Fx - mulDn TH x.V)
  have h3 := mul_le_mul_of_nonneg_left hX (fxR_nonneg x.q)
  linarith

/-- **The cumulant** `kUp ≥ Σ_r w_r (θ m1_r + q_r (e^{θ v_r} − 1 − θ v_r))`, `θ = TH/2^128`. -/
theorem le_fxR_kUp (rows : List LowRow) (TH : ℕ) :
    (rows.map fun x => fxR x.w * (fxR TH * fxR x.m1 +
        fxR x.q * (Real.exp (fxR TH * fxR x.V) - 1 - fxR TH * fxR x.V))).sum ≤ fxR (kUp rows TH) := by
  induction rows with
  | nil => simp [kUp, fxR_zero]
  | cons x rows ih =>
    have e : kUp (x :: rows) TH =
        mulUp x.w (mulUp TH x.m1 + mulUp x.q (expUp (mulUp TH x.V) - Fx - mulDn TH x.V)) + kUp rows TH := rfl
    rw [e, fxR_add, List.map_cons, List.sum_cons]
    exact add_le_add (le_fxR_kUp_row x TH) ih

/-- **One Chernoff point**: `B_raw ≥ e^{K − θ t}` at `t = idx 2^-GF`, `θ = TH/2^128` (`GF ≤ 128`). -/
theorem le_fxR_braw (GF TH K idx : ℕ) (hGF : GF ≤ 128) :
    Real.exp (fxR K - fxR TH * ((idx : ℝ) / 2 ^ GF)) ≤
      fxR (let m := mulDn TH (idx * 2 ^ (128 - GF)); if m ≤ K then expUp (K - m) else expNegUp (m - K)) := by
  have ht : fxR (idx * 2 ^ (128 - GF)) = (idx : ℝ) / 2 ^ GF := by
    unfold fxR
    rw [div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hGF]
  have hm : fxR (mulDn TH (idx * 2 ^ (128 - GF))) ≤ fxR TH * ((idx : ℝ) / 2 ^ GF) := by
    rw [← ht]
    exact fxR_mulDn_le _ _
  dsimp only
  split_ifs with h
  · refine le_trans ?_ (expUp_ge _)
    rw [fxR_sub h]
    exact Real.exp_le_exp.2 (by linarith)
  · push Not at h
    refine le_trans ?_ (le_fxR_expNegUp _)
    rw [fxR_sub h.le]
    exact Real.exp_le_exp.2 (by linarith)

/-! ## `T₁` (SOUNDNESS-exactlow §5; PHASE2-v2 §2.7) -/

/-- The ratio `λ/(RH+2) · ((RH+2)/(RH+1))^16` of the heavy series. -/
noncomputable def heavyRatio (s : Statement) : ℝ :=
  (lamS s : ℝ) / (s.RH + 2) * (((s.RH + 2 : ℕ) : ℝ) / (s.RH + 1 : ℕ)) ^ 16

/-- The heavy ratio as one fraction: `λ (R₁ + 1)^15 / R₁^16` with `R₁ = RH + 1`. -/
theorem heavyRatio_eq' (s : Statement) : heavyRatio s =
    (lamS s : ℝ) * (((s.RH + 1 : ℕ) : ℝ) + 1) ^ 15 / ((s.RH + 1 : ℕ) : ℝ) ^ 16 := by
  unfold heavyRatio
  have h1 : ((s.RH : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((s.RH : ℝ) + 2) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem heavyRatio_lt_one (s : Statement) (hs : statementOk s = true) : 0 ≤ heavyRatio s ∧ heavyRatio s < 1 := by
  rw [heavyRatio_eq', coe_lamS]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  have h := heavy_nat_lt hs
  have h' : ((s.Nsig + s.dP : ℕ) : ℝ) * (((s.RH + 1 : ℕ) : ℝ) + 1) ^ 15 <
      2 ^ s.b * ((s.RH + 1 : ℕ) : ℝ) ^ 16 := by exact_mod_cast h
  calc ((s.Nsig + s.dP : ℕ) : ℝ) / 2 ^ s.b * (((s.RH + 1 : ℕ) : ℝ) + 1) ^ 15
      = ((s.Nsig + s.dP : ℕ) : ℝ) * (((s.RH + 1 : ℕ) : ℝ) + 1) ^ 15 / 2 ^ s.b := by ring
    _ < 2 ^ s.b * ((s.RH + 1 : ℕ) : ℝ) ^ 16 / 2 ^ s.b := div_lt_div_of_pos_right h' (by positivity)
    _ = ((s.RH + 1 : ℕ) : ℝ) ^ 16 := by field_simp

/-- One step of the heavy series: `p_{r+1}(r+1)^16 ≤ p_r r^16 · a(R₁+1)^15/R₁^16` for `r ≥ R₁ ≥ 1`. -/
theorem heavy_step {a : ℝ} (ha : 0 ≤ a) {R1 r : ℕ} (h1 : 1 ≤ R1) (hr : R1 ≤ r) :
    poisR a (r + 1) * ((r + 1 : ℕ) : ℝ) ^ 16 ≤
      poisR a r * (r : ℝ) ^ 16 * (a * ((R1 : ℝ) + 1) ^ 15 / (R1 : ℝ) ^ 16) := by
  have hRr : (R1 : ℝ) ≤ r := by exact_mod_cast hr
  have hR0 : (0 : ℝ) < R1 := by exact_mod_cast h1
  have key : ((r : ℝ) + 1) ^ 15 * (R1 : ℝ) ^ 16 ≤ (r : ℝ) ^ 16 * ((R1 : ℝ) + 1) ^ 15 := by
    have e1 : ((r : ℝ) + 1) * R1 ≤ r * ((R1 : ℝ) + 1) := by
      calc ((r : ℝ) + 1) * R1 = r * R1 + R1 := by ring
        _ ≤ r * R1 + r := by linarith
        _ = r * ((R1 : ℝ) + 1) := by ring
    have e2 := pow_le_pow_left₀ (by positivity) e1 15
    calc ((r : ℝ) + 1) ^ 15 * (R1 : ℝ) ^ 16 = (((r : ℝ) + 1) * R1) ^ 15 * R1 := by ring
      _ ≤ ((r : ℝ) * ((R1 : ℝ) + 1)) ^ 15 * r := mul_le_mul e2 hRr hR0.le (by positivity)
      _ = (r : ℝ) ^ 16 * ((R1 : ℝ) + 1) ^ 15 := by ring
  have hp := poisR_nonneg ha r
  have hne : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [poisR_succ]
  push_cast
  calc poisR a r * a / ((r : ℝ) + 1) * ((r : ℝ) + 1) ^ 16 = poisR a r * a * ((r : ℝ) + 1) ^ 15 := by
        field_simp
    _ ≤ poisR a r * a * ((r : ℝ) ^ 16 * ((R1 : ℝ) + 1) ^ 15 / (R1 : ℝ) ^ 16) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp ha)
        rw [le_div_iff₀ (by positivity)]
        exact key
    _ = poisR a r * (r : ℝ) ^ 16 * (a * ((R1 : ℝ) + 1) ^ 15 / (R1 : ℝ) ^ 16) := by ring

/-- The heavy terms decay geometrically from `R₁`. -/
theorem heavy_geom {a : ℝ} (ha : 0 ≤ a) {R1 : ℕ} (h1 : 1 ≤ R1) (k : ℕ) :
    poisR a (R1 + k) * ((R1 + k : ℕ) : ℝ) ^ 16 ≤
      poisR a R1 * (R1 : ℝ) ^ 16 * (a * ((R1 : ℝ) + 1) ^ 15 / (R1 : ℝ) ^ 16) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hq : 0 ≤ a * ((R1 : ℝ) + 1) ^ 15 / (R1 : ℝ) ^ 16 := by positivity
    calc poisR a (R1 + (k + 1)) * ((R1 + (k + 1) : ℕ) : ℝ) ^ 16
        ≤ poisR a (R1 + k) * ((R1 + k : ℕ) : ℝ) ^ 16 * (a * ((R1 : ℝ) + 1) ^ 15 / (R1 : ℝ) ^ 16) :=
          heavy_step ha h1 (Nat.le_add_right R1 k)
      _ ≤ poisR a R1 * (R1 : ℝ) ^ 16 * (a * ((R1 : ℝ) + 1) ^ 15 / (R1 : ℝ) ^ 16) ^ k *
            (a * ((R1 : ℝ) + 1) ^ 15 / (R1 : ℝ) ^ 16) := mul_le_mul_of_nonneg_right ih hq
      _ = _ := by ring

/-- **The heavy series**: `Σ_{RH < r < N} e^{−λ}λ^r/r! · r^16 ≤ π^up_{RH+1}(RH+1)^16/(1 − ratio)`. -/
theorem heavy_sum_le (s : Statement) (hs : statementOk s = true) (N : ℕ) :
    ∑ r ∈ (Finset.range N).filter (s.RH < ·), poisR (lamS s) r * (r : ℝ) ^ 16 ≤
      fxR ((piTab s).getD (s.RH + 1) 0) * ((s.RH + 1 : ℕ) : ℝ) ^ 16 / (1 - heavyRatio s) := by
  have ha : 0 ≤ (lamS s : ℝ) := NNReal.coe_nonneg _
  obtain ⟨hρ0, hρ1⟩ := heavyRatio_lt_one s hs
  have hρ := heavyRatio_eq' s
  have hf : (Finset.range N).filter (s.RH < ·) = Finset.Ico (s.RH + 1) N := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hf, Finset.sum_Ico_eq_sum_range]
  have hP := poisR_le_piTab s hs (s.RH + 1) (by omega)
  have hgeom := summable_geometric_of_lt_one hρ0 hρ1
  have hpart : ∑ k ∈ Finset.range (N - (s.RH + 1)), heavyRatio s ^ k ≤ (1 - heavyRatio s)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hρ0 hρ1]
    exact hgeom.sum_le_tsum _ (fun i _ => pow_nonneg hρ0 i)
  have hA : 0 ≤ poisR (lamS s) (s.RH + 1) * ((s.RH + 1 : ℕ) : ℝ) ^ 16 :=
    mul_nonneg (poisR_nonneg ha _) (by positivity)
  calc ∑ k ∈ Finset.range (N - (s.RH + 1)), poisR (lamS s) (s.RH + 1 + k) * ((s.RH + 1 + k : ℕ) : ℝ) ^ 16
      ≤ ∑ k ∈ Finset.range (N - (s.RH + 1)),
          poisR (lamS s) (s.RH + 1) * ((s.RH + 1 : ℕ) : ℝ) ^ 16 * heavyRatio s ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hρ]
        exact heavy_geom ha (Nat.le_add_left 1 s.RH) k
    _ = poisR (lamS s) (s.RH + 1) * ((s.RH + 1 : ℕ) : ℝ) ^ 16 *
          ∑ k ∈ Finset.range (N - (s.RH + 1)), heavyRatio s ^ k := by rw [Finset.mul_sum]
    _ ≤ poisR (lamS s) (s.RH + 1) * ((s.RH + 1 : ℕ) : ℝ) ^ 16 * (1 - heavyRatio s)⁻¹ :=
        mul_le_mul_of_nonneg_left hpart hA
    _ ≤ fxR ((piTab s).getD (s.RH + 1) 0) * ((s.RH + 1 : ℕ) : ℝ) ^ 16 * (1 - heavyRatio s)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (by positivity))
          (inv_nonneg.2 (by linarith))
    _ = _ := by rw [div_eq_mul_inv]

/-- The arithmetic of `t1Frac`: with `H = 2^b R₁^16 − Λ(R₁+1)^15 > 0`,
`((T 2^44 + tr) H + M R₁^16 2^b R₁^16)/(2^172 H) = T/2^128 + tr/2^172 + (M/2^128) R₁^16 2^-44/(1 − ratio)`. -/
theorem t1Frac_eq_aux (s : Statement) (hs : statementOk s = true) (T tr M H : ℕ)
    (hH : H = 2 ^ s.b * (s.RH + 1) ^ 16 - (s.Nsig + s.dP) * (s.RH + 1 + 1) ^ 15) :
    0 < 2 ^ 172 * H ∧
    (((T * 2 ^ 44 + tr) * H + M * (s.RH + 1) ^ 16 * 2 ^ s.b * (s.RH + 1) ^ 16 : ℕ) : ℝ) / ((2 ^ 172 * H : ℕ) : ℝ) =
      fxR T + (tr : ℝ) / 2 ^ 172 + fxR M * ((s.RH + 1 : ℕ) : ℝ) ^ 16 / 2 ^ 44 / (1 - heavyRatio s) := by
  have hlt := heavy_nat_lt hs
  have hHpos : 0 < H := hH ▸ Nat.sub_pos_of_lt hlt
  refine ⟨by positivity, ?_⟩
  have hHR : (H : ℝ) = 2 ^ s.b * ((s.RH : ℝ) + 1) ^ 16 - ((s.Nsig : ℝ) + s.dP) * ((s.RH : ℝ) + 1 + 1) ^ 15 := by
    rw [hH, Nat.cast_sub hlt.le]
    push_cast
    ring
  have hHne : (H : ℝ) ≠ 0 := by exact_mod_cast hHpos.ne'
  have h1 : 1 - heavyRatio s = (H : ℝ) / (2 ^ s.b * ((s.RH : ℝ) + 1) ^ 16) := by
    rw [heavyRatio_eq', coe_lamS, hHR]
    have : ((s.RH : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [h1]
  unfold fxR
  have : ((s.RH : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **`T₁` as its three parts**: the low overflow `B_raw/θ` of the last Chernoff point, the truncation excess
`Σ prod ex / 2^172` and the heavy bound `F_hi π^up_{RH+1}(RH+1)^16 2^-44/(1 − ratio)`. -/
theorem t1Frac_eq (s : Statement) (hs : statementOk s = true) (c : LawCoeffs) (tab : List ChernoffPt)
    (d : LawData) :
    0 < (t1Frac s c tab d).2 ∧
    ((t1Frac s c tab d).1 : ℝ) / (t1Frac s c tab d).2 =
      fxR (divUp (tab.getLastD ⟨0, 0, 0, 0⟩).Braw (tab.getLastD ⟨0, 0, 0, 0⟩).TH) +
      (((((exactClasses s c).zip d.windows).map fun x => x.1.prod * (windowPm x.1.mu x.2.1 x.2.2).2).sum +
        (((highClasses s c).zip d.kmax).map fun x => x.1.prod * (poisTable x.1.mu x.2).2).sum : ℕ) : ℝ) / 2 ^ 172 +
      fxR (mulUp c.Fhi (c.pi.getD (s.RH + 1) 0)) * ((s.RH + 1 : ℕ) : ℝ) ^ 16 / 2 ^ 44 / (1 - heavyRatio s) :=
  t1Frac_eq_aux s hs _ _ _ _ rfl

end leanSphincs.V2
