module

public import Proof.Qrom.Parallel.Curve
public import Proof.Quantum.Parallel.Certificate

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open Spec Stopped StaticWave Curves Certificate

namespace Certificate

/-- Integer lower endpoints in units of 2⁻²⁰⁸ for the three profile-dependent radicals. -/
structure Radicals where
  fresh : ℕ
  read : ℕ
  static : ℕ

def coeff : Profile → Radicals
  | .standard =>
    ⟨994719337778608963307640446198162790672,
     199170769300526876928467793897808852440863198,
     185608061332930334259914891336429467424166304989⟩
  | .automated =>
    ⟨1335399119337009021707223750688179359983,
     2487754910569641592944003416479352983070505344,
     5939457962653770696317276522765742957573321759667⟩

def slope (p : Profile) := (coeff p).fresh + 2^129 + 2^82

def offset (p : Profile) :=
  4096 * (coeff p).fresh + 2^164 + (coeff p).read + (coeff p).static

def Bracket (x : ℝ≥0∞) (k : ℕ) : Prop := dyad k 208 ≤ x ∧ x ≤ dyad (k+1) 208

private theorem bracket {x : ℝ≥0∞} {k : ℕ} (lo : dyad k 208 ^ 2 ≤ x)
    (hi : x ≤ dyad (k+1) 208 ^ 2) : Bracket (x ^ (2⁻¹ : ℝ)) k :=
  ⟨sq_le_root lo, root_le_of_le_sq hi⟩

set_option maxRecDepth 20000 in
theorem fresh_bracket (p : Profile) : Bracket (freshRate p) (coeff p).fresh := by
  cases p <;> apply bracket <;> simp only [coeff, priceBound, dyad] <;> ennreal_num

theorem read_bracket (p : Profile) :
    Bracket (((reads p : ℝ≥0∞) / 2^160) ^ (2⁻¹ : ℝ)) (coeff p).read := by
  cases p <;> apply bracket <;> simp only [coeff, reads, Profile.limit, limit, dyad] <;> ennreal_num

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 20000 in
/-- The tiny losses `2^-347`, `2^-337` and `2^-800` are evaluated exactly. -/
theorem static_bracket (p : Profile) :
    Bracket ((commitment p + truncation p) ^ (2⁻¹ : ℝ)) (coeff p).static := by
  cases p <;> apply bracket <;>
    simp only [coeff, commitment, truncation, Wots.qromWotsLoss, keys, windowLoss, dyad] <;>
    ennreal_num

theorem alpha_bracket (p : Profile) : Bracket (alpha p) (slope p) := by
  have h (n : ℕ) : dyad n 208 + 2 / 2^80 + 4 / 2^128 = dyad (n + 2^129 + 2^82) 208 := by
    rw [← dyad_add, ← dyad_add]
    have h₁ : (2 : ℝ≥0∞)/2^80 = dyad (2^129) 208 := by
      apply le_antisymm <;> unfold dyad <;> ennreal_num
    have h₂ : (4 : ℝ≥0∞)/2^128 = dyad (2^82) 208 := by
      apply le_antisymm <;> unfold dyad <;> ennreal_num
    rw [h₁, h₂]
  obtain ⟨hl,hu⟩ := fresh_bracket p
  constructor
  · rw [slope, ← h, alpha]
    gcongr
  · rw [slope, show (coeff p).fresh + 2^129 + 2^82 + 1 = (coeff p).fresh+1 + 2^129 + 2^82 by ring,
      ← h, alpha]
    gcongr

theorem floor_bracket (p : Profile) : dyad (offset p) 208 ≤ floorAmp p ∧
    floorAmp p ≤ dyad (offset p + 4098) 208 := by
  have h (n r c : ℕ) : 4096 * dyad n 208 + (2^44)⁻¹ + dyad r 208 + dyad c 208 =
      dyad (4096*n + 2^164 + r + c) 208 := by
    rw [← dyad_add, ← dyad_add, ← dyad_add, ← dyad_mul, Nat.cast_ofNat]
    suffices (2^44 : ℝ≥0∞)⁻¹ = dyad (2^164) 208 by rw [this]
    apply le_antisymm <;> unfold dyad <;> ennreal_num
  obtain ⟨hl,hu⟩ := fresh_bracket p
  obtain ⟨rl,ru⟩ := read_bracket p
  obtain ⟨cl,cu⟩ := static_bracket p
  constructor
  · rw [offset, ← h, floorAmp]
    gcongr
  · have hh : offset p + 4098 = 4096*((coeff p).fresh+1) + 2^164 +
        ((coeff p).read+1) + ((coeff p).static+1) := by unfold offset; ring
    rw [hh, ← h, floorAmp]
    gcongr

end Certificate

end leanSphincs.QuantumGame.Parallel
