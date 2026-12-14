module

public import Proof.Qrpm.Multi.Floor

@[expose] public section

/-!
# The two joint permutation switches and the public fields

Scalar arithmetic only. The amplitude charges of §2, unrounded, for `n` keys, `t` signing
attempts, `m` slots per layer, depth `q`, `M` SHAKE sources and `Nr` PRF requests:

* `switchAmp n t m q δ β = √β + √(n 2^28 δ) + √(t 2^35 δ) + √(829 δ) + 2 q √(m δ)` (`H(δ, β)`);
* `betaS n M = C 2^-256 + M² 2^-1600 + M 2^-512`, `deltaS n M = n 2^-256 + 2 M 2^-512` (SHAKE),
  `betaR Nr = Nr² 2^-1600`, `deltaR Nr = 2^-256 + Nr 2^-1456` (PRF), `C = pairCount n`;
* `fieldAmp n = √(C u)`, the split-off of noninjective public words;
* `switchRow p n B m q M Nr = H(δS, βS) + H(δR, βR) + √(C u)`, at `t = attempts p n B`.

At `0 < n ≤ 2^40`, `M ≤ n 2^184`, `Nr ≤ n 2^288`: both `δ ≤ 4 n 2^-256` (`deltaS_le`,
`deltaR_le`), both `β ≤ 4 (C + 1) 2^-256` (`betaS_le`, `betaR_le`); `switchAmp_le`: with
`t ≤ n 2^25` each `H` is at most `(4 q √m √n + 2^32 n) / 2^128`. `switchRow_le`: the whole row is at
most `2^-30 q √m / 2^72 + 2^-51 √n` (depth coefficient `8 √n / 2^56 ≤ 2^-33`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

noncomputable section

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `H(δ, β) = √β + √(n 2^28 δ) + √(t 2^35 δ) + √(829 δ) + 2 q √(m δ)`. -/
def switchAmp (n t m q : ℕ) (δ β : ℝ≥0∞) : ℝ≥0∞ :=
  β ^ (2⁻¹ : ℝ) + ((n : ℝ≥0∞) * 2 ^ 28 * δ) ^ (2⁻¹ : ℝ) + ((t : ℝ≥0∞) * 2 ^ 35 * δ) ^ (2⁻¹ : ℝ) +
    (829 * δ) ^ (2⁻¹ : ℝ) + 2 * q * ((m : ℝ≥0∞) * δ) ^ (2⁻¹ : ℝ)

/-- `βS = C 2^-256 + M² 2^-1600 + M 2^-512`. -/
def betaS (n M : ℕ) : ℝ≥0∞ :=
  (pairCount n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + (M : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1600)⁻¹ +
    M * ((2 : ℝ≥0∞) ^ 512)⁻¹

/-- `δS = n 2^-256 + 2 M 2^-512`. -/
def deltaS (n M : ℕ) : ℝ≥0∞ :=
  (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + 2 * M * ((2 : ℝ≥0∞) ^ 512)⁻¹

/-- `βR = Nr² 2^-1600`. -/
def betaR (Nr : ℕ) : ℝ≥0∞ := (Nr : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1600)⁻¹

/-- `δR = 2^-256 + Nr 2^-1456`. -/
def deltaR (Nr : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 256)⁻¹ + Nr * ((2 : ℝ≥0∞) ^ 1456)⁻¹

/-- `√(C u)`: noninjective public words. -/
def fieldAmp (n : ℕ) : ℝ≥0∞ := ((pairCount n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 144)⁻¹) ^ (2⁻¹ : ℝ)

/-- `H(δS, βS) + H(δR, βR) + √(C u)`. -/
def switchRow (p : Profile) (n B m q M Nr : ℕ) : ℝ≥0∞ :=
  switchAmp n (attempts p n B) m q (deltaS n M) (betaS n M) +
    switchAmp n (attempts p n B) m q (deltaR Nr) (betaR Nr) + fieldAmp n

/-! ## Monotonicity -/

theorem switchAmp_mono {n n' t t' m m' q q' : ℕ} {δ δ' β β' : ℝ≥0∞} (hn : n ≤ n') (ht : t ≤ t')
    (hm : m ≤ m') (hq : q ≤ q') (hδ : δ ≤ δ') (hβ : β ≤ β') :
    switchAmp n t m q δ β ≤ switchAmp n' t' m' q' δ' β' := by
  unfold switchAmp; gcongr

theorem betaS_mono {n n' M M' : ℕ} (hn : n ≤ n') (hM : M ≤ M') : betaS n M ≤ betaS n' M' := by
  have : pairCount n ≤ pairCount n' := pairCount_mono hn
  unfold betaS; gcongr

theorem deltaS_mono {n n' M M' : ℕ} (hn : n ≤ n') (hM : M ≤ M') : deltaS n M ≤ deltaS n' M' := by
  unfold deltaS; gcongr

theorem betaR_mono {N N' : ℕ} (h : N ≤ N') : betaR N ≤ betaR N' := by unfold betaR; gcongr

theorem deltaR_mono {N N' : ℕ} (h : N ≤ N') : deltaR N ≤ deltaR N' := by unfold deltaR; gcongr

theorem fieldAmp_mono {n n' : ℕ} (h : n ≤ n') : fieldAmp n ≤ fieldAmp n' := by
  have : pairCount n ≤ pairCount n' := pairCount_mono h
  unfold fieldAmp; gcongr

/-! ## The four switch parameters -/

theorem pairCount_add_one_le {n : ℕ} (h0 : 0 < n) : pairCount n + 1 ≤ n ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h0
  have h : pairCount (1 + k) ≤ (1 + k) * k := by
    rw [pairCount, Nat.choose_two_right, Nat.add_sub_cancel_left]
    exact Nat.div_le_self _ _
  nlinarith

theorem deltaS_le {n M : ℕ} (hM : M ≤ n * 2 ^ 184) :
    deltaS n M ≤ 4 * n * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have h := cast_le_users hM
  unfold deltaS
  calc _ ≤ (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + 2 * (n * 2 ^ 184) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
        gcongr
    _ = n * (((2 : ℝ≥0∞) ^ 256)⁻¹ + 2 * 2 ^ 184 * ((2 : ℝ≥0∞) ^ 512)⁻¹) := by ring
    _ ≤ n * (4 * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by gcongr; ennreal_num
    _ = _ := by ring

theorem deltaR_le {n Nr : ℕ} (h0 : 0 < n) (hN : Nr ≤ n * 2 ^ 288) :
    deltaR Nr ≤ 4 * n * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have h := cast_le_users hN
  unfold deltaR
  calc _ ≤ (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + (n * 2 ^ 288) * ((2 : ℝ≥0∞) ^ 1456)⁻¹ := by
        gcongr
        exact le_users h0 _
    _ = n * (((2 : ℝ≥0∞) ^ 256)⁻¹ + 2 ^ 288 * ((2 : ℝ≥0∞) ^ 1456)⁻¹) := by ring
    _ ≤ n * (4 * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by gcongr; ennreal_num
    _ = _ := by ring

theorem betaS_le {n M : ℕ} (hM : M ≤ n * 2 ^ 184) (hn : n ≤ 2 ^ 40) :
    betaS n M ≤ 4 * ((pairCount n : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have h := cast_le_abs hM hn
  unfold betaS
  calc _ ≤ (pairCount n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ +
        (2 ^ (40 + 184) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1600)⁻¹ +
        2 ^ (40 + 184) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by gcongr
    _ ≤ (pairCount n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
        rw [add_assoc]; gcongr; ennreal_num
    _ ≤ _ := by
        rw [← add_one_mul]
        gcongr
        exact le_mul_of_one_le_left zero_le (by norm_num)

theorem betaR_le {n Nr : ℕ} (hN : Nr ≤ n * 2 ^ 288) (hn : n ≤ 2 ^ 40) :
    betaR Nr ≤ 4 * ((pairCount n : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have h := cast_le_abs hN hn
  unfold betaR
  calc _ ≤ (2 ^ (40 + 288) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1600)⁻¹ := by gcongr
    _ ≤ 1 * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by ennreal_num
    _ ≤ _ := by
        gcongr
        calc (1 : ℝ≥0∞) ≤ (pairCount n : ℝ≥0∞) + 1 := le_add_self
          _ ≤ 4 * ((pairCount n : ℝ≥0∞) + 1) := le_mul_of_one_le_left zero_le (by norm_num)

/-! ## One switch -/

/-- **One switch**: `H(δ, β) ≤ (4 q √m √n + 2^32 n) / 2^128` at `δ ≤ 4 n 2^-256`,
`β ≤ 4 (C + 1) 2^-256` and `t ≤ n 2^25`. -/
theorem switchAmp_le {n t m q : ℕ} {δ β : ℝ≥0∞} (h0 : 0 < n) (ht : t ≤ n * 2 ^ 25)
    (hδ : δ ≤ 4 * n * ((2 : ℝ≥0∞) ^ 256)⁻¹)
    (hβ : β ≤ 4 * ((pairCount n : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ 256)⁻¹) :
    switchAmp n t m q δ β ≤
      4 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        2 ^ 32 * n * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  have hu : ((2 : ℝ≥0∞) ^ 256)⁻¹ = (((2 : ℝ≥0∞) ^ 128)⁻¹) ^ 2 := by
    rw [← ENNReal.inv_pow, ← pow_mul]
  have hn1 : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast h0
  have hnn : (n : ℝ≥0∞) ≤ (n : ℝ≥0∞) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_left zero_le hn1
  have hC : (pairCount n : ℝ≥0∞) + 1 ≤ (n : ℝ≥0∞) ^ 2 := by
    exact_mod_cast pairCount_add_one_le h0
  have ht' : (t : ℝ≥0∞) ≤ n * 2 ^ 25 := by exact_mod_cast ht
  have hsq : ((n : ℝ≥0∞) ^ (2⁻¹ : ℝ)) ^ 2 = n := Grades.sq_rpow_inv_two _
  -- the five roots
  have r1 : β ^ (2⁻¹ : ℝ) ≤ 2 * n * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
    refine root_le_of_le_sq (hβ.trans ?_)
    calc 4 * ((pairCount n : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ 256)⁻¹ ≤
          4 * (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by gcongr
      _ = _ := by rw [hu]; ring
  have r2 : ((n : ℝ≥0∞) * 2 ^ 28 * δ) ^ (2⁻¹ : ℝ) ≤ 2 ^ 15 * n * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
    refine root_le_of_le_sq ?_
    calc (n : ℝ≥0∞) * 2 ^ 28 * δ ≤ n * 2 ^ 28 * (4 * n * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by gcongr
      _ = _ := by rw [hu]; ring
  have r3 : ((t : ℝ≥0∞) * 2 ^ 35 * δ) ^ (2⁻¹ : ℝ) ≤ 2 ^ 31 * n * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
    refine root_le_of_le_sq ?_
    calc (t : ℝ≥0∞) * 2 ^ 35 * δ ≤ (n * 2 ^ 25) * 2 ^ 35 * (4 * n * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by
          gcongr
      _ = _ := by rw [hu]; ring
  have r4 : (829 * δ) ^ (2⁻¹ : ℝ) ≤ 58 * n * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
    refine root_le_of_le_sq ?_
    calc 829 * δ ≤ 829 * (4 * (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by
          gcongr; exact hδ.trans (by gcongr)
      _ = 3316 * (n : ℝ≥0∞) ^ 2 * (((2 : ℝ≥0∞) ^ 128)⁻¹) ^ 2 := by rw [hu]; ring
      _ ≤ 3364 * (n : ℝ≥0∞) ^ 2 * (((2 : ℝ≥0∞) ^ 128)⁻¹) ^ 2 := by gcongr; norm_num
      _ = _ := by ring
  have r5 : ((m : ℝ≥0∞) * δ) ^ (2⁻¹ : ℝ) ≤
      (m : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (2 * (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 128)⁻¹) := by
    rw [root_mul]
    gcongr
    refine root_le_of_le_sq (hδ.trans_eq ?_)
    rw [mul_pow, mul_pow, hsq, hu]; ring
  unfold switchAmp
  calc _ ≤ 2 * n * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 2 ^ 15 * n * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        2 ^ 31 * n * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 58 * n * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        2 * q * ((m : ℝ≥0∞) ^ (2⁻¹ : ℝ) *
          (2 * (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 128)⁻¹)) := by
        gcongr
    _ = 4 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        (2 + 2 ^ 15 + 2 ^ 31 + 58) * n * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by ring
    _ ≤ _ := by gcongr; norm_num

/-- **Both switches**: `H(δS, βS) + H(δR, βR) ≤ (8 q √m √n + 2^33 n) / 2^128`. -/
theorem switches_le (p : Profile) {n B m q M Nr : ℕ} (h0 : 0 < n) (hn : n ≤ 2 ^ 40)
    (hM : M ≤ n * 2 ^ 184) (hN : Nr ≤ n * 2 ^ 288) :
    switchAmp n (attempts p n B) m q (deltaS n M) (betaS n M) +
        switchAmp n (attempts p n B) m q (deltaR Nr) (betaR Nr) ≤
      8 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        2 ^ 33 * n * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  have ht := attempts_le p n B
  calc _ ≤ (4 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        2 ^ 32 * n * ((2 : ℝ≥0∞) ^ 128)⁻¹) +
        (4 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        2 ^ 32 * n * ((2 : ℝ≥0∞) ^ 128)⁻¹) :=
        add_le_add (switchAmp_le h0 ht (deltaS_le hM) (betaS_le hM hn))
          (switchAmp_le h0 ht (deltaR_le h0 hN) (betaR_le hN hn))
    _ = _ := by ring

/-- `√(C u) ≤ 2^-52 √n` below `2^40` keys. -/
theorem fieldAmp_le {n : ℕ} (hn : n ≤ 2 ^ 40) :
    fieldAmp n ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 52)⁻¹ := by
  have hC : (pairCount n : ℝ≥0∞) ≤ n * 2 ^ 40 := by
    have : pairCount n ≤ n * 2 ^ 40 := by
      rw [pairCount, Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le n 1).trans hn))
    exact_mod_cast this
  unfold fieldAmp
  calc _ ≤ ((n : ℝ≥0∞) * (2 ^ 40 * ((2 : ℝ≥0∞) ^ 144)⁻¹)) ^ (2⁻¹ : ℝ) := by
        rw [← mul_assoc]; gcongr
    _ ≤ _ := root_users_le (by ennreal_num)

/-- **The switch row**: `H(δS, βS) + H(δR, βR) + √(C u) ≤ 2^-30 q √m / 2^72 + 2^-51 √n`. -/
theorem switchRow_le (p : Profile) {n B m q M Nr : ℕ} (h0 : 0 < n) (hn : n ≤ 2 ^ 40)
    (hM : M ≤ n * 2 ^ 184) (hN : Nr ≤ n * 2 ^ 288) :
    switchRow p n B m q M Nr ≤ ((2 : ℝ≥0∞) ^ 30)⁻¹ * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) / 2 ^ 72 +
      (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 51)⁻¹ := by
  have hr := root_le_pow hn
  have hl := natCast_le_root hn
  set x := (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ))
  set r := (n : ℝ≥0∞) ^ (2⁻¹ : ℝ)
  unfold switchRow
  calc _ ≤ 8 * x * r * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 2 ^ 33 * n * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        r * ((2 : ℝ≥0∞) ^ 52)⁻¹ :=
        add_le_add (switches_le p h0 hn hM hN) (fieldAmp_le hn)
    _ ≤ 8 * x * 2 ^ 20 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 2 ^ 33 * (r * 2 ^ 20) * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
        r * ((2 : ℝ≥0∞) ^ 52)⁻¹ := by gcongr
    _ = (8 * 2 ^ 20 * ((2 : ℝ≥0∞) ^ 56)⁻¹) * x * ((2 : ℝ≥0∞) ^ 72)⁻¹ +
        r * (2 ^ 33 * 2 ^ 20 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 52)⁻¹) := by
        rw [show (2 : ℝ≥0∞) ^ 128 = 2 ^ 56 * 2 ^ 72 by rw [← pow_add],
          ENNReal.mul_inv (.inl (by positivity)) (.inl (by finiteness))]
        ring
    _ ≤ ((2 : ℝ≥0∞) ^ 30)⁻¹ * x * ((2 : ℝ≥0∞) ^ 72)⁻¹ + r * ((2 : ℝ≥0∞) ^ 51)⁻¹ := by
        gcongr <;> ennreal_num
    _ = _ := by rw [div_eq_mul_inv]

end
end leanSphincs.QuantumGame.Multi.Qrpm
