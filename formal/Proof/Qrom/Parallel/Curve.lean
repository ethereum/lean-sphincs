module

public import Proof.Quantum.Curves.Static
public import Proof.Quantum.StaticWave.WotsBound

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel

open Spec StaticWave Stopped Curves
open scoped ENNReal

noncomputable section

def freshRate (p : Profile) : ℝ≥0∞ :=
  (6 * ((2 ^ 144)⁻¹ + priceBound p)) ^ (2⁻¹ : ℝ)

def reads (p : Profile) : ℕ := p.limit * (limit p + 3 * 2^18) + 829

def keys : Profile → ℕ
  | .standard => 2^20 + 2^15 + 2^10
  | .automated => 2^28 + 2^23 + 2^18

def commitment (p : Profile) : ℝ≥0∞ :=
  Wots.qromWotsLoss p + keys p * ((2^18 : ℝ≥0∞)^2 * (2^144)⁻¹)

def truncation (p : Profile) : ℝ≥0∞ := Wots.qromWotsLoss p + windowLoss p

def event (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  (q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 4096) * freshRate p + (2^44)⁻¹

def scan (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  ((↑(P * q) : ℝ≥0∞) * limit p / 2^144) ^ (2⁻¹ : ℝ)

def hidden (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  2 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2^72 + ((reads p : ℝ≥0∞) / 2^144) ^ (2⁻¹ : ℝ)

def keyLoss (P q : ℕ) : ℝ≥0∞ := 4 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2^128

/-- Coefficient of the square root of work times depth. -/
def alpha (p : Profile) : ℝ≥0∞ := freshRate p + 2 / 2^72 + 4 / 2^128

/-- Costs independent of both the width and depth, including one final verifier. -/
def floorAmp (p : Profile) : ℝ≥0∞ :=
  4096 * freshRate p + (2^44)⁻¹ + ((reads p : ℝ≥0∞) / 2^144) ^ (2⁻¹ : ℝ) +
    (commitment p + truncation p) ^ (2⁻¹ : ℝ)

def raw (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  (q * ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ) * alpha p) + scan p P q + floorAmp p)^2

def curve (p : Profile) (P q : ℕ) : ℝ≥0∞ := min 1 (raw p P q)

theorem raw_eq (p : Profile) (P q : ℕ) :
    raw p P q = (event p P q + scan p P q + hidden p P q + keyLoss P q +
      (commitment p + truncation p) ^ (2⁻¹ : ℝ))^2 := by
  unfold raw event hidden keyLoss floorAmp alpha
  simp only [div_eq_mul_inv]
  ring

theorem raw_mono (p : Profile) {P q P' q' : ℕ} (hw : P*q ≤ P'*q') (hq : q ≤ q') :
    raw p P q ≤ raw p P' q' := by
  have h : (q : ℝ≥0∞) * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤
      (q' : ℝ≥0∞) * (P' : ℝ≥0∞) ^ (2⁻¹ : ℝ) := by
    have hwq : (↑(P*q*q) : ℝ≥0∞) ≤ ↑(P'*q'*q') := by exact_mod_cast Nat.mul_le_mul hw hq
    have hsq (w k : ℕ) : (↑(w*k*k) : ℝ≥0∞) =
        ((k : ℝ≥0∞) * (w : ℝ≥0∞) ^ (2⁻¹ : ℝ))^2 := by
      rw [mul_pow, Grades.sq_rpow_inv_two, Nat.cast_mul, Nat.cast_mul]; ring
    rw [hsq, hsq] at hwq
    simpa only [Grades.rpow_inv_two_sq] using ENNReal.rpow_le_rpow hwq
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
  unfold raw scan
  rw [← mul_assoc, ← mul_assoc (q' : ℝ≥0∞)]
  gcongr

theorem curve_mono (p : Profile) {P q P' q' : ℕ} (hw : P*q ≤ P'*q') (hq : q ≤ q') :
    curve p P q ≤ curve p P' q' := min_le_min le_rfl (raw_mono p hw hq)

end
end leanSphincs.QuantumGame.Parallel
