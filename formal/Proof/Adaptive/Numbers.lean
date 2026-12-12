module

public import Proof.Adaptive.Interface

@[expose] public section

/-! The numbers of the adaptive signing bound: a certificate for each key, over `limit + 1`
signatures (`CertificateN`). Each `T` is the least for which such numbers exist: the main inequality
asks `(T + 1) log z ≥ log ((N + 1) Mg z Mc³) + 160 log 2` (up to the room `2^-180`), whose right
side over `log z` is at least 276,128.72 for the standard users and 284,820.29 for the automated
users. -/

open ENNReal

namespace leanSphincs.Signing

/-- The main inequality of `CertificateN` over the reals, from bounds on its powers. -/
theorem real_mainN {rg rc z Mg Mc L : ℝ} {n N : ℕ} (hrg : 0 ≤ rg) (hrc : 0 ≤ rc) (hz : 1 ≤ z)
    (hMg : 0 ≤ Mg) (hMc : 0 ≤ Mc) (hL : 0 < L) (hlow : L ≤ z ^ n) (hup : z ^ n ≤ 2 ^ 250)
    (hg : (rg * z) ^ 2 ^ 32 ≤ (1 / 2) ^ 400) (hc : (rc * z) ^ 2 ^ 32 ≤ (1 / 2) ^ 400)
    (h : ((N + 1 : ℕ) : ℝ) * ((Mg + 2 ^ 250 * (1 / 2) ^ 400) * z ^ 1 *
        (Mc + 2 ^ 250 * (1 / 2) ^ 400) ^ 3 / L) + 2⁻¹ ^ 180 ≤ 2⁻¹ ^ 160) :
    ((N + 1 : ℕ) : ℝ) * ((Mg + z ^ n * (rg * z) ^ 2 ^ 32) * z ^ 1 *
        (Mc + z ^ n * (rc * z) ^ 2 ^ 32) ^ 3 / z ^ n) + 2⁻¹ ^ 180 ≤ 2⁻¹ ^ 160 := by
  have hz0 : 0 ≤ z := by linarith
  have h1 : z ^ n * (rg * z) ^ 2 ^ 32 ≤ 2 ^ 250 * (1 / 2) ^ 400 :=
    mul_le_mul hup hg (by positivity) (by positivity)
  have h2 : z ^ n * (rc * z) ^ 2 ^ 32 ≤ 2 ^ 250 * (1 / 2) ^ 400 :=
    mul_le_mul hup hc (by positivity) (by positivity)
  refine le_trans ?_ h
  gcongr

/-- A certificate over the reals is a certificate. -/
theorem certificateN_of_real {rg rc z Mg Mc : ℝ} {T N : ℕ} (hrg0 : 0 ≤ rg) (hrg1 : rg ≤ 1)
    (hrc0 : 0 ≤ rc) (hrc1 : rc ≤ 1) (hz : 1 ≤ z)
    (hMg : (1 - rg) * z + rg * z * Mg ≤ Mg) (hzMg : z ≤ Mg)
    (hMc : (1 - rc) * z + rc * z * Mc ≤ Mc) (hzMc : z ≤ Mc)
    (h : ((N + 1 : ℕ) : ℝ) * ((Mg + z ^ (T + 1) * (rg * z) ^ 2 ^ 32) * z ^ 1 *
        (Mc + z ^ (T + 1) * (rc * z) ^ 2 ^ 32) ^ 3 / z ^ (T + 1)) + 2⁻¹ ^ 180 ≤ 2⁻¹ ^ 160) :
    CertificateN (ENNReal.ofReal rg) (ENNReal.ofReal rc) T N := by
  have hz0 : 0 < z := by linarith
  have hMg0 : 0 ≤ Mg := by linarith
  have hMc0 : 0 ≤ Mc := by linarith
  have fix : ∀ r M : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ M → (1 - r) * z + r * z * M ≤ M →
      (1 - ENNReal.ofReal r) * ENNReal.ofReal z +
        ENNReal.ofReal r * ENNReal.ofReal z * ENNReal.ofReal M ≤ ENNReal.ofReal M := by
    intro r M hr0 hr1 hM0 hle
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0, ← ENNReal.ofReal_mul (sub_nonneg.2 hr1),
      ← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_mul (mul_nonneg hr0 hz0.le),
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hr1) hz0.le)
        (mul_nonneg (mul_nonneg hr0 hz0.le) hM0)]
    exact ENNReal.ofReal_le_ofReal hle
  refine ⟨ENNReal.ofReal z, ENNReal.ofReal Mg, ENNReal.ofReal Mc, ?_, ENNReal.ofReal_ne_top,
    fix rg Mg hrg0 hrg1 hMg0 hMg, ENNReal.ofReal_le_ofReal hzMg,
    fix rc Mc hrc0 hrc1 hMc0 hMc, ENNReal.ofReal_le_ofReal hzMc, ?_⟩
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hz
  · have key := ENNReal.ofReal_le_ofReal h
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_pow,
      ENNReal.ofReal_div_of_pos, ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat] at key
    exact key

set_option exponentiation.threshold 600 in
/-- The standard users: 276,129 search queries over 89,601 signatures, at `z = 2063 / 2062`. -/
theorem certificateN_standard :
    CertificateN (1 - ((2 : ℝ≥0∞) ^ 8)⁻¹) rejectShare 276_129 89_600 := by
  have hg : (1 - ((2 : ℝ≥0∞) ^ 8)⁻¹) = ENNReal.ofReal (1 - (2 ^ 8)⁻¹) := by
    simp (disch := positivity) only [ENNReal.ofReal_sub, ENNReal.ofReal_one,
      ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_pow, ENNReal.ofReal_ofNat]
  rw [hg, rejectShare_eq]
  refine certificateN_of_real (z := 2063 / 2062) (Mg := 2063 / 1807)
    (Mc := 11675586646231701179153967513693732153916741355 /
      257605104584022130687679758097771062854768363)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  refine real_mainN (L := 13927488027229803695560897703231573548777280214177208745250)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ (by norm_num)
  · exact le_pow_of_nat (a := 2062) (b := 2063)
      (c := 13927488027229803695560897703231573548777280214177208745250) (by norm_num) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact pow_le_of_nat (a := 2062) (b := 2063) (by norm_num) (by norm_num) (by decide +kernel)
  · exact pow_le_tiny (c := 526065) (d := 527872) 8 24 (by norm_num) (by norm_num) rfl
      (by norm_num) (by decide +kernel)
  · exact pow_le_tiny (c := 23543620333772930175806797672280773998706933541141)
      (d := 23543877938877514197937485352038871769769788309504) 16 16 (by norm_num) (by norm_num) rfl
      (by norm_num) (by decide +kernel)

set_option exponentiation.threshold 600 in
/-- The automated users: 284,821 search queries over 6,930,001 signatures, at `z = 2061 / 2060`. -/
theorem certificateN_automated :
    CertificateN (1 - ((2 : ℝ≥0∞) ^ 0)⁻¹) rejectShare 284_821 6_930_000 := by
  have hg : (1 - ((2 : ℝ≥0∞) ^ 0)⁻¹) = ENNReal.ofReal 0 := by simp
  rw [hg, rejectShare_eq]
  refine certificateN_of_real (z := 2061 / 2060) (Mg := 2061 / 2060)
    (Mc := 11664267609250381061675388776404644677276977185 /
      246286067602702013209101020808683586215004193)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  refine real_mainN (L := 1077294781161214439885047657953625329782656077471937197925022)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ (by norm_num)
  · exact le_pow_of_nat (a := 2060) (b := 2061)
      (c := 1077294781161214439885047657953625329782656077471937197925022) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact pow_le_of_nat (a := 2060) (b := 2061) (by norm_num) (by norm_num) (by decide +kernel)
  · rw [zero_mul, zero_pow (by norm_num)]
    positivity
  · exact pow_le_tiny (c := 23520795689726616137827343675506871164001449359327)
      (d := 23521041975794218839840552776527679847587664363520) 17 15 (by norm_num) (by norm_num) rfl
      (by norm_num) (by decide +kernel)

end leanSphincs.Signing

end
