module

public import Proof.Qrpm.Multi.Tables.Data
public import Proof.Qrom.Multi.Tables.Polynomial

@[expose] public section

/-!
# Polynomial form of a row

`(a + b + c)² ≤ 3 a² + 3 b² + 3 c²` on the three amplitudes of `ampAt`, with `3 k a(d)² ≤ c1`,
`3 · 161² k = c2` and `3 n / 2^54 ≤ 2^-floorBits` checked on integers. Beyond the work guard the
depth term alone is at least one, since `512 k ≤ c1`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves Parallel.Certificate
open Multi.Tables (rowPrice users_pos sq_add_three_le)
open scoped ENNReal

namespace Tables

theorem polyTest_valid (p : Profile) (l : Policy) (k : Fin 4) (mode : Mode) :
    polyTest p l k mode = true := by
  cases p <;> cases l <;> fin_cases k <;> cases mode <;> decide +kernel

theorem slots_eq (mode : Mode) (P : ℕ) :
    Parallel.Qrpm.slots mode P = Parallel.Qrpm.slots mode 1 * P := by
  cases mode <;> simp [Parallel.Qrpm.slots]

theorem c2_eq (mode : Mode) (P : ℕ) : c2 mode * P = 77763 * Parallel.Qrpm.slots mode P := by
  cases mode
  · rfl
  · simp only [c2, Parallel.Qrpm.slots]; ring

/-- The polynomial envelope of a row, in the useful range. -/
theorem row_closed (p : Profile) (l : Policy) (k : Fin 4) (mode : Mode) {P q : ℕ}
    (hw : Parallel.Qrpm.slots mode P * q ≤ 2^151) :
    rowRaw p l k (Parallel.Qrpm.slots mode P) q ≤ (↑(c1 p l k mode * P * q^2) : ℝ≥0∞) / 2^160 +
      ↑(c2 mode * P * q * limit p) / 2^160 + ((2 : ℝ≥0∞)^(floorBits k))⁻¹ := by
  have h := polyTest_valid p l k mode
  simp only [polyTest, decide_eq_true_eq] at h
  obtain ⟨hc, -, hf⟩ := h
  set km := Parallel.Qrpm.slots mode 1
  set c := coeffAt (rowPrice p l k)
  have ha : 3 * (km : ℝ≥0∞) * c ^ 2 ≤ c1 p l k mode := by
    calc 3 * (km : ℝ≥0∞) * c ^ 2 ≤ 3 * km * dyad (aHi p l k) 208 ^ 2 := by
          gcongr; exact (coeff_bracket p l k).2
      _ = dyad (3 * km * aHi p l k ^ 2) 416 := by
          rw [dyad_sq, ← Nat.cast_ofNat (n := 3), ← Nat.cast_mul, dyad_mul]
      _ ≤ dyad (c1 p l k mode) 0 := dyad_le.mpr (by rw [pow_zero, mul_one]; exact hc)
      _ = _ := by simp [dyad]
  have hm : ((Parallel.Qrpm.slots mode P : ℕ) : ℝ≥0∞) = km * P := by
    rw [slots_eq, Nat.cast_mul]
  have e160 : ((2 : ℝ≥0∞) ^ 80) ^ 2 = 2 ^ 160 := by rw [← pow_mul]
  rw [rowRaw, rawAt_of_range p _ _ (users_pos k) (users_le k) hw, ampAt, floor_amp]
  refine (sq_add_three_le ..).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [div_eq_mul_inv, mul_pow, mul_pow, mul_pow, Grades.sq_rpow_inv_two, ← ENNReal.inv_pow, e160,
      hm]
    calc _ = 3 * (km : ℝ≥0∞) * c ^ 2 * (P * (q : ℝ≥0∞) ^ 2 * (2^160)⁻¹) := by ring
      _ ≤ c1 p l k mode * (P * (q : ℝ≥0∞) ^ 2 * (2^160)⁻¹) := by gcongr
      _ = _ := by push_cast; simp only [div_eq_mul_inv]; ring
  · rw [mul_pow, Grades.sq_rpow_inv_two, c2_eq]
    push_cast
    simp only [div_eq_mul_inv]
    exact le_of_eq (by ring)
  · rw [dyad_sq, show 2 * 288 = 576 from rfl, ← Nat.cast_ofNat (n := 3), dyad_mul, ← one_div, ← Nat.cast_one (R := ℝ≥0∞)]
    exact dyad_le.mpr (by rw [one_mul]; exact hf)

/-- Beyond the work guard the depth term alone is at least one. -/
theorem one_le_poly (p : Profile) (l : Policy) (k : Fin 4) (mode : Mode) {P q : ℕ}
    (hw : 2^151 < Parallel.Qrpm.slots mode P * q) :
    1 ≤ (↑(c1 p l k mode * P * q^2) : ℝ≥0∞) / 2^160 := by
  have h := polyTest_valid p l k mode
  simp only [polyTest, decide_eq_true_eq] at h
  have hc := h.2.1
  rw [slots_eq] at hw
  have hq : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hw
  have hn : 2^160 ≤ c1 p l k mode * P * q^2 := calc
    2^160 = 512 * 2^151 := by norm_num
    _ ≤ 512 * (Parallel.Qrpm.slots mode 1 * P * q) := Nat.mul_le_mul_left _ hw.le
    _ = 512 * Parallel.Qrpm.slots mode 1 * (P * q) * 1 := by ring
    _ ≤ c1 p l k mode * (P * q) * q := Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) hq
    _ = _ := by ring
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), one_mul]
  exact_mod_cast hn

end Tables

end leanSphincs.QuantumGame.Multi.Qrpm
