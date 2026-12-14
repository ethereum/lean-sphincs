module

public import Proof.Qrpm.Multi.Room
public import Proof.Qrpm.Parallel.Issue

@[expose] public section

/-!
# The per-attempt fee of the joint book

Scalar arithmetic only. The global guards exclude at most `2^105` sites per set at grade
`≤ 2^156` with the selected scalar allowance `2^76` (`exclusions_le`, `guard_fits`), so each guard
misses at most `guardFee = 2^-352` per read (`guard_frac_le`); a fresh capacity read crosses into
the short event with at most `crossingFee = 2^-176` (`c(T) ≤ 2^-184` on the union tables); the
just visited `h` pair is exempt. Per attempt of `L` stopped reads:

* `fSign_eq`: `fSign p = L (5 · 2^-88) + L (√guardFee + √guardFee)`, the shape of the parallel
  request rule (`Parallel.Qrpm.fees7`);
* `fSign_le`: hence `fSign p ≤ 2^-60` at `L ≤ 2^20`;
* `fees_le_fSign`: the crossings, exempt read and witness corrections `e ≤ crossingFee` of
  `crossing_small` plus both guards are at most `fSign p`;
* `fSign_majorizes`: `L (2 √crossingFee + 2 √(2 / 2^512) + 2 √guardFee) ≤ fSign p`;
* `guardFee_of_fits`: the `2^105` sites at grade `2^156` give a miss fraction below `guardFee`;
* `capFrac_le_crossingFee`: the union port fraction is below `crossingFee`;
* `calls_eq`: the scalar book's attempt allowance `Book.calls p s = s · attemptReads p`;
  `calls_one_le`: one attempt is at most `2^23` calls.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped
open Parallel.Qrpm (guardFee crossingFee guards_small root_guardFee crossingFee_root crossing_small)
open scoped ENNReal

set_option exponentiation.threshold 600

theorem fSign_eq (p : Profile) :
    fSign p = (limit p : ℝ≥0∞) * (5 * ((2 : ℝ≥0∞) ^ 88)⁻¹) +
      limit p * (guardFee ^ (2⁻¹ : ℝ) + guardFee ^ (2⁻¹ : ℝ)) := by
  rw [guards_small, fSign]
  ring

/-- **One attempt costs at most `2^-60`** in amplitude (`Parallel.Qrpm.fees7`). -/
theorem fSign_le (p : Profile) : fSign p ≤ ((2 : ℝ≥0∞) ^ 60)⁻¹ := by
  rw [fSign_eq]
  exact Parallel.Qrpm.fees7 p

/-- **The fees of one attempt**: `L` stopped reads with their crossings, exempt `h` read and two
witnesses of mass `e ≤ crossingFee`, and both guards. -/
theorem fees_le_fSign (p : Profile) {e : ℝ≥0∞} (he : e ≤ crossingFee) :
    (limit p : ℝ≥0∞) * (crossingFee ^ (2⁻¹ : ℝ) + crossingFee ^ (2⁻¹ : ℝ) +
        (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 2 * e ^ (2⁻¹ : ℝ)) +
      limit p * (guardFee ^ (2⁻¹ : ℝ) + guardFee ^ (2⁻¹ : ℝ)) ≤ fSign p := by
  rw [fSign_eq]
  gcongr
  exact crossing_small he

/-- **The plan's majorization**: `L (2 √crossingFee + 2 √(2 / 2^512) + 2 √guardFee) ≤ fSign`. -/
theorem fSign_majorizes (p : Profile) :
    (limit p : ℝ≥0∞) * (2 * crossingFee ^ (2⁻¹ : ℝ) +
        2 * (2 * ((2 : ℝ≥0∞) ^ 512)⁻¹) ^ (2⁻¹ : ℝ) + 2 * guardFee ^ (2⁻¹ : ℝ)) ≤ fSign p := by
  have hw : (2 * ((2 : ℝ≥0∞) ^ 512)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 88)⁻¹ :=
    Curves.root_le_of_le_sq (by ennreal_num)
  rw [crossingFee_root, root_guardFee, fSign]
  refine mul_le_mul' le_rfl ?_
  calc 2 * ((2 : ℝ≥0∞) ^ 88)⁻¹ + 2 * (2 * ((2 : ℝ≥0∞) ^ 512)⁻¹) ^ (2⁻¹ : ℝ) +
        2 * ((2 : ℝ≥0∞) ^ 176)⁻¹ ≤
      2 * ((2 : ℝ≥0∞) ^ 88)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 88)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 176)⁻¹ := by
        gcongr
    _ = 4 * ((2 : ℝ≥0∞) ^ 88)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 176)⁻¹ := by ring
    _ ≤ _ := by gcongr ?_ * _ + _; norm_num

/-- **The guard miss fraction at the global sites** is at most `guardFee`. -/
theorem guardFee_of_fits {G K : ℕ} (hG : G ≤ 2 ^ 156) (hK : K ≤ 2 ^ 105) :
    4 * ((G + 2 ^ 76 + K : ℕ) : ℝ≥0∞) / 2 ^ 512 ≤ guardFee :=
  guard_frac_le hG hK

/-- **The port fraction of the whole forest** is below the crossing allowance. -/
theorem capFrac_le_crossingFee {n R g f T : ℕ} (hR : R ≤ n * 2 ^ 64) (hn : n ≤ 2 ^ 40)
    (hg : g ≤ 2 ^ 155) (hf : f ≤ 2 ^ 119) (hT : T ≤ g + 3 * R + f + 3 * 920 + 2) :
    _root_.Quantum.Sponge.Short.capFrac T ≤ crossingFee :=
  (capFrac_union_le hR hn hg hf hT).trans
    (_root_.Quantum.Sponge.Short.inv_two_pow_le_inv_two_pow (by norm_num))

/-- The scalar book's attempt allowance is `attemptReads`: `Book.calls p s = s · 3 (L + 3 J)`. -/
theorem calls_eq (p : Profile) (s : ℕ) :
    _root_.leanSphincs.QuantumGame.Qrpm.Book.calls p s = s * attemptReads p := by
  have h : (letI := p.params; numLayers) = 3 := by cases p <;> rfl
  unfold _root_.leanSphincs.QuantumGame.Qrpm.Book.calls attemptReads
  simp only [h]
  ring

/-- One attempt of the scalar book is at most `2^23` calls. -/
theorem calls_one_le (p : Profile) : _root_.leanSphincs.QuantumGame.Qrpm.Book.calls p 1 ≤ 2 ^ 23 := by
  rw [calls_eq, one_mul]
  exact attemptReads_le p

end leanSphincs.QuantumGame.Multi.Qrpm
