module

public import Proof.Qrpm.Multi.StaticCost

@[expose] public section

/-!
# The physical cut and the joint sector floors

Scalar arithmetic only. The probability charges of §§3.3 and 6.1, unrounded, as functions of the
actual counts (`R` structural rows, `N` static trials, `D` digest labels, `S` one-block candidate
labels), and their simplifications at `0 < n ≤ 2^40`, `R ≤ n 2^60`, `N ≤ n 2^47`, `D ≤ n 2^432`,
`S ≤ n 2^201`:

* `hwCeiling n R = n 2^-68 + R² 2^-1088 + n 2^720 (2 R 2^-1088 + R² (2^-1024 + 5 · 2^-1087))`
  (`E_hw`: digest apartness, a structural rate hitting a label, the eligible-pair union);
  `hwCeiling_le`: at most `n (2^-68 + 2^-103)`.
* `cutCeiling n R D = n 2^-148 + E_hw + D² 2^-1087 + D^17 2^-8192` (`E_cut`: local loads, global
  middle-rate injection and global capacity load 16); `cutCeiling_le`: at most `n 2^-67`.
* `sepCeiling I = I² 2^-1087 + (I + 1)² 2^-512 + (I (I + 1))² 2^-1087` (`E_sep`, `I = R + N`);
  `sepCeiling_le`: at most `2^-307` for `I ≤ 2^101`.
* `bookCost p n R N D S = n (2^-62 + 2^-140) + 2^-1856 + (R² + R N) 2^-1088 + E_sep (R + N)
  + N D 2^-1087 + 16 N L u + E_cut + E_dis` (`E_book`); `bookCost_le`: at most `n 2^-61`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

noncomputable section

set_option exponentiation.threshold 9000
set_option maxRecDepth 20000

/-- `E_hw = n 2^-68 + R² 2^-1088 + n 2^720 (2 R 2^-1088 + R² (2^-1024 + 5 · 2^-1087))`. -/
def hwCeiling (n R : ℕ) : ℝ≥0∞ :=
  n * ((2 : ℝ≥0∞) ^ 68)⁻¹ + (R : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
    n * 2 ^ 720 * (2 * R * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
      (R : ℝ≥0∞) ^ 2 * (((2 : ℝ≥0∞) ^ 1024)⁻¹ + 5 * ((2 : ℝ≥0∞) ^ 1087)⁻¹))

/-- `E_cut = n 2^-148 + E_hw + D² 2^-1087 + D^17 2^-8192`. -/
def cutCeiling (n R D : ℕ) : ℝ≥0∞ :=
  n * ((2 : ℝ≥0∞) ^ 148)⁻¹ + hwCeiling n R + (D : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ +
    (D : ℝ≥0∞) ^ 17 * ((2 : ℝ≥0∞) ^ 8192)⁻¹

/-- `E_sep = I² 2^-1087 + (I + 1)² 2^-512 + (I (I + 1))² 2^-1087`. -/
def sepCeiling (I : ℕ) : ℝ≥0∞ :=
  (I : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + ((I : ℝ≥0∞) + 1) ^ 2 * ((2 : ℝ≥0∞) ^ 512)⁻¹ +
    ((I : ℝ≥0∞) * (I + 1)) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹

/-- `E_book = n (2^-62 + 2^-140) + 2^-1856 + (R² + R N) 2^-1088 + E_sep (R + N) + N D 2^-1087
+ 16 N L u + E_cut + E_dis`. -/
def bookCost (p : Profile) (n R N D S : ℕ) : ℝ≥0∞ :=
  n * (((2 : ℝ≥0∞) ^ 62)⁻¹ + ((2 : ℝ≥0∞) ^ 140)⁻¹) + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
    ((R : ℝ≥0∞) ^ 2 + R * N) * ((2 : ℝ≥0∞) ^ 1088)⁻¹ + sepCeiling (R + N) +
    (N : ℝ≥0∞) * D * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + 16 * N * limit p * ((2 : ℝ≥0∞) ^ 144)⁻¹ +
    cutCeiling n R D + disabledCost S

/-! ## Monotonicity -/

theorem hwCeiling_mono {n n' R R' : ℕ} (hn : n ≤ n') (hR : R ≤ R') :
    hwCeiling n R ≤ hwCeiling n' R' := by
  unfold hwCeiling; gcongr

theorem cutCeiling_mono {n n' R R' D D' : ℕ} (hn : n ≤ n') (hR : R ≤ R') (hD : D ≤ D') :
    cutCeiling n R D ≤ cutCeiling n' R' D' := by
  unfold cutCeiling; gcongr; exact hwCeiling_mono hn hR

theorem sepCeiling_mono {I I' : ℕ} (h : I ≤ I') : sepCeiling I ≤ sepCeiling I' := by
  unfold sepCeiling; gcongr

theorem bookCost_mono (p : Profile) {n n' R R' N N' D D' S S' : ℕ} (hn : n ≤ n') (hR : R ≤ R')
    (hN : N ≤ N') (hD : D ≤ D') (hS : S ≤ S') :
    bookCost p n R N D S ≤ bookCost p n' R' N' D' S' := by
  unfold bookCost
  gcongr
  · exact sepCeiling_mono (Nat.add_le_add hR hN)
  · exact cutCeiling_mono hn hR hD
  · exact disabledCost_mono hS

/-! ## Simplifications -/

theorem le_users {n : ℕ} (h0 : 0 < n) (c : ℝ≥0∞) : c ≤ n * c :=
  le_mul_of_one_le_left zero_le (by exact_mod_cast h0)

theorem cast_le_abs {R n a : ℕ} (hR : R ≤ n * 2 ^ a) (hn : n ≤ 2 ^ 40) :
    (R : ℝ≥0∞) ≤ 2 ^ (40 + a) := by
  have : R ≤ 2 ^ (40 + a) := hR.trans (by rw [pow_add]; gcongr)
  exact_mod_cast this

theorem hwCeiling_le {n R : ℕ} (hR : R ≤ n * 2 ^ 60) (hn : n ≤ 2 ^ 40) :
    hwCeiling n R ≤ n * (((2 : ℝ≥0∞) ^ 68)⁻¹ + ((2 : ℝ≥0∞) ^ 103)⁻¹) := by
  have hsq := cast_sq_le_users hR hn
  have ha := cast_le_abs hR hn
  unfold hwCeiling
  calc _ ≤ n * ((2 : ℝ≥0∞) ^ 68)⁻¹ + (n * 2 ^ (40 + 2 * 60)) * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
        n * 2 ^ 720 * (2 * 2 ^ (40 + 60) * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
          (2 ^ (40 + 60)) ^ 2 * (((2 : ℝ≥0∞) ^ 1024)⁻¹ + 5 * ((2 : ℝ≥0∞) ^ 1087)⁻¹)) := by
        gcongr
    _ = n * (((2 : ℝ≥0∞) ^ 68)⁻¹ + (2 ^ 160 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
          2 ^ 720 * (2 * 2 ^ 100 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
          2 ^ 200 * (((2 : ℝ≥0∞) ^ 1024)⁻¹ + 5 * ((2 : ℝ≥0∞) ^ 1087)⁻¹)))) := by ring
    _ ≤ _ := by gcongr; ennreal_num

/-- `D^17 2^-8192 ≤ n 2^-208` for `D ≤ n 2^432`, `n ≤ 2^40`. -/
theorem load17_le {n D : ℕ} (hD : D ≤ n * 2 ^ 432) (hn : n ≤ 2 ^ 40) :
    (D : ℝ≥0∞) ^ 17 * ((2 : ℝ≥0∞) ^ 8192)⁻¹ ≤ n * ((2 : ℝ≥0∞) ^ 208)⁻¹ := by
  have hD' := cast_le_users hD
  have hDa := cast_le_abs hD hn
  have h16 : (D : ℝ≥0∞) ^ 16 ≤ 2 ^ (472 * 16) := by
    rw [pow_mul]; gcongr
  have h17 : (D : ℝ≥0∞) ^ 17 ≤ n * 2 ^ (432 + 472 * 16) :=
    calc (D : ℝ≥0∞) ^ 17 = D ^ 16 * D := pow_succ _ _
      _ ≤ 2 ^ (472 * 16) * (n * 2 ^ 432) := by gcongr
      _ = n * 2 ^ (432 + 472 * 16) := by rw [pow_add, mul_comm, mul_assoc]
  calc (D : ℝ≥0∞) ^ 17 * ((2 : ℝ≥0∞) ^ 8192)⁻¹ ≤
        n * 2 ^ (432 + 472 * 16) * ((2 : ℝ≥0∞) ^ (432 + 472 * 16 + 208))⁻¹ := by gcongr
    _ = _ := mul_pow_mul_inv_pow _ _ _

/-- **`E_cut ≤ n 2^-67`.** -/
theorem cutCeiling_le {n R D : ℕ} (hR : R ≤ n * 2 ^ 60) (hD : D ≤ n * 2 ^ 432) (hn : n ≤ 2 ^ 40) :
    cutCeiling n R D ≤ n * ((2 : ℝ≥0∞) ^ 67)⁻¹ := by
  have hDs := cast_sq_le_users hD hn
  unfold cutCeiling
  calc _ ≤ n * ((2 : ℝ≥0∞) ^ 148)⁻¹ + n * (((2 : ℝ≥0∞) ^ 68)⁻¹ + ((2 : ℝ≥0∞) ^ 103)⁻¹) +
        (n * 2 ^ (40 + 2 * 432)) * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + n * ((2 : ℝ≥0∞) ^ 208)⁻¹ := by
        refine add_le_add (add_le_add (add_le_add le_rfl (hwCeiling_le hR hn)) (by gcongr))
          (load17_le hD hn)
    _ = n * (((2 : ℝ≥0∞) ^ 148)⁻¹ + (((2 : ℝ≥0∞) ^ 68)⁻¹ + ((2 : ℝ≥0∞) ^ 103)⁻¹) +
        2 ^ 904 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + ((2 : ℝ≥0∞) ^ 208)⁻¹) := by ring
    _ ≤ _ := by gcongr; ennreal_num

/-- `E_sep ≤ 2^-307` for `I ≤ 2^101`. -/
theorem sepCeiling_le {I : ℕ} (hI : I ≤ 2 ^ 101) : sepCeiling I ≤ ((2 : ℝ≥0∞) ^ 307)⁻¹ := by
  have h : (I : ℝ≥0∞) ≤ 2 ^ 101 := by exact_mod_cast hI
  unfold sepCeiling
  calc _ ≤ (2 ^ 101 : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ +
        ((2 ^ 101 : ℝ≥0∞) + 1) ^ 2 * ((2 : ℝ≥0∞) ^ 512)⁻¹ +
        ((2 ^ 101 : ℝ≥0∞) * (2 ^ 101 + 1)) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ := by gcongr
    _ ≤ _ := by ennreal_num

/-- **`E_book ≤ n 2^-61`.** -/
theorem bookCost_le (p : Profile) {n R N D S : ℕ} (h0 : 0 < n) (hR : R ≤ n * 2 ^ 60)
    (hN : N ≤ n * 2 ^ 47) (hD : D ≤ n * 2 ^ 432) (hS : S ≤ n * 2 ^ 201) (hn : n ≤ 2 ^ 40) :
    bookCost p n R N D S ≤ n * ((2 : ℝ≥0∞) ^ 61)⁻¹ := by
  have hRa := cast_le_abs hR hn
  have hNa := cast_le_abs hN hn
  have hN' := cast_le_users hN
  have hDa := cast_le_abs hD hn
  have hL : (limit p : ℝ≥0∞) ≤ 2 ^ 17 := by exact_mod_cast limit_le p
  have hI : R + N ≤ 2 ^ 101 := by
    have h1 : R ≤ 2 ^ 100 := hR.trans (by rw [show 100 = 40 + 60 from rfl, pow_add]; gcongr)
    have h2 : N ≤ 2 ^ 87 := hN.trans (by rw [show 87 = 40 + 47 from rfl, pow_add]; gcongr)
    omega
  have h1 : ((2 : ℝ≥0∞) ^ 1856)⁻¹ ≤ n * ((2 : ℝ≥0∞) ^ 1088)⁻¹ :=
    le_trans (by gcongr <;> norm_num) (le_users h0 _)
  have h2 : ((R : ℝ≥0∞) ^ 2 + R * N) * ((2 : ℝ≥0∞) ^ 1088)⁻¹ ≤
      n * (((2 ^ (40 + 60) : ℝ≥0∞) ^ 2 + 2 ^ (40 + 60) * 2 ^ (40 + 47)) *
        ((2 : ℝ≥0∞) ^ 1088)⁻¹) :=
    le_trans (by gcongr) (le_users h0 _)
  have h3 : sepCeiling (R + N) ≤ n * ((2 : ℝ≥0∞) ^ 307)⁻¹ :=
    (sepCeiling_le hI).trans (le_users h0 _)
  unfold bookCost
  calc _ ≤ n * (((2 : ℝ≥0∞) ^ 62)⁻¹ + ((2 : ℝ≥0∞) ^ 140)⁻¹) + n * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
        n * (((2 ^ (40 + 60) : ℝ≥0∞) ^ 2 + 2 ^ (40 + 60) * 2 ^ (40 + 47)) *
          ((2 : ℝ≥0∞) ^ 1088)⁻¹) + n * ((2 : ℝ≥0∞) ^ 307)⁻¹ +
        (n * 2 ^ 47) * 2 ^ (40 + 432) * ((2 : ℝ≥0∞) ^ 1087)⁻¹ +
        16 * (n * 2 ^ 47) * 2 ^ 17 * ((2 : ℝ≥0∞) ^ 144)⁻¹ +
        n * ((2 : ℝ≥0∞) ^ 67)⁻¹ + n * ((2 : ℝ≥0∞) ^ 68)⁻¹ := by
        refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add le_rfl h1) h2) h3) (by gcongr)) (by gcongr)) (cutCeiling_le hR hD hn))
          (disabledCost_le hS hn)
    _ = n * (((2 : ℝ≥0∞) ^ 62)⁻¹ + ((2 : ℝ≥0∞) ^ 140)⁻¹ + ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
        ((2 ^ 100 : ℝ≥0∞) ^ 2 + 2 ^ 100 * 2 ^ 87) * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
        ((2 : ℝ≥0∞) ^ 307)⁻¹ +
        2 ^ 47 * 2 ^ 472 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + 16 * 2 ^ 47 * 2 ^ 17 * ((2 : ℝ≥0∞) ^ 144)⁻¹ +
        ((2 : ℝ≥0∞) ^ 67)⁻¹ + ((2 : ℝ≥0∞) ^ 68)⁻¹) := by ring
    _ ≤ _ := by gcongr; ennreal_num

end
end leanSphincs.QuantumGame.Multi.Qrpm
