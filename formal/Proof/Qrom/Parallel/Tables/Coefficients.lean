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
    ⟨271568272587493669336029042896962126918457,
     48654481927171855000003185883026357116863485998,
     23757831850615082785269258398849794686933405338022⟩
  | .automated =>
    ⟨326011838183345801857899726066575278647595,
     441149380981993292232826124912049488664887667047,
     380125309609841324564305697457007691132372742210389⟩

def slope (p : Profile) := (coeff p).fresh + 2^137 + 2^82

def offset (p : Profile) :=
  4096 * (coeff p).fresh + 2^164 + (coeff p).read + (coeff p).static

def Bracket (x : ℝ≥0∞) (k : ℕ) : Prop := dyad k 208 ≤ x ∧ x ≤ dyad (k+1) 208

private theorem bracket {x : ℝ≥0∞} {k : ℕ} (lo : dyad k 208 ^ 2 ≤ x)
    (hi : x ≤ dyad (k+1) 208 ^ 2) : Bracket (x ^ (2⁻¹ : ℝ)) k :=
  ⟨sq_le_root lo, root_le_of_le_sq hi⟩

theorem fresh_bracket (p : Profile) : Bracket (freshRate p) (coeff p).fresh := by
  cases p <;> apply bracket <;> simp only [coeff, priceBound, dyad] <;> ennreal_num

theorem read_bracket (p : Profile) :
    Bracket (((reads p : ℝ≥0∞) / 2^144) ^ (2⁻¹ : ℝ)) (coeff p).read := by
  cases p <;> apply bracket <;> simp only [coeff, reads, Profile.limit, limit, dyad] <;> ennreal_num

theorem static_bracket (p : Profile) :
    Bracket ((commitment p + truncation p) ^ (2⁻¹ : ℝ)) (coeff p).static := by
  cases p <;> apply bracket <;>
    simp only [coeff, commitment, truncation, Wots.qromWotsLoss, keys, windowLoss, dyad] <;>
    ennreal_num

theorem alpha_bracket (p : Profile) : Bracket (alpha p) (slope p) := by
  have h (n : ℕ) : dyad n 208 + 2 / 2^72 + 4 / 2^128 = dyad (n + 2^137 + 2^82) 208 := by
    rw [← dyad_add, ← dyad_add]
    have h₁ : (2 : ℝ≥0∞)/2^72 = dyad (2^137) 208 := by
      apply le_antisymm <;> unfold dyad <;> ennreal_num
    have h₂ : (4 : ℝ≥0∞)/2^128 = dyad (2^82) 208 := by
      apply le_antisymm <;> unfold dyad <;> ennreal_num
    rw [h₁, h₂]
  obtain ⟨hl,hu⟩ := fresh_bracket p
  constructor
  · rw [slope, ← h, alpha]
    gcongr
  · rw [slope, show (coeff p).fresh + 2^137 + 2^82 + 1 = (coeff p).fresh+1 + 2^137 + 2^82 by ring,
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
