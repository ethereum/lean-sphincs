module

public import Proof.Qrom.Parallel.Tables.Coefficients

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel.Certificate

open Spec Stopped Curves

/-- A common denominator of 2^416 for the two squared amplitudes that vary with work. -/
def window (p : Profile) (P q : ℕ) := P*q * limit p * 2^272

def lower (p : Profile) (P q : ℕ) := low q (P*slope p^2) (window p P q) (offset p)

def upper (p : Profile) (P q : ℕ) := high q (P*(slope p+1)^2) (window p P q) (offset p + 4098)

theorem window_eq (p : Profile) (P q : ℕ) :
    scan p P q = (dyad (window p P q) (2*208)) ^ (2⁻¹ : ℝ) := by
  unfold scan dyad window
  congr 1
  rw [← Nat.cast_mul]
  change dyad (P*q*limit p) 144 = dyad (P*q*limit p * 2^272) (2*208)
  apply le_antisymm <;> rw [dyad_le, show 2*208 = 272+144 by rfl, pow_add, ← mul_assoc]

theorem enclose (p : Profile) (P q : ℕ) :
    dyad (lower p P q ^ 2) 416 ≤ raw p P q ∧ raw p P q ≤ dyad (upper p P q ^ 2) 416 := by
  obtain ⟨al,au⟩ := alpha_bracket p
  obtain ⟨bl,bu⟩ := floor_bracket p
  obtain ⟨sl,su⟩ := radical (window p P q) 208
  have tl := (radical (P*slope p^2) 208).1
  have tu := (radical (P*(slope p+1)^2) 208).2
  rw [← products] at tl tu
  have ml := tl.trans (mul_le_mul_right al _)
  have mu := (mul_le_mul_right au ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ))).trans tu
  rw [raw, window_eq, show 416 = 2*208 by rfl, ← dyad_sq, ← dyad_sq]
  unfold lower low upper high
  constructor <;> rw [← dyad_add, ← dyad_add, ← dyad_mul] <;> gcongr

theorem raw_le {p : Profile} {P q n e : ℕ}
    (h : upper p P q ^ 2 * 2^e ≤ n * 2^416) : raw p P q ≤ dyad n e :=
  (enclose p P q).2.trans (dyad_le.mpr h)

theorem lt_raw {p : Profile} {P q n e : ℕ}
    (h : n * 2^416 < lower p P q ^ 2 * 2^e) : dyad n e < raw p P q :=
  lt_of_lt_of_le (dyad_lt.mpr h) (enclose p P q).1

end leanSphincs.QuantumGame.Parallel.Certificate
