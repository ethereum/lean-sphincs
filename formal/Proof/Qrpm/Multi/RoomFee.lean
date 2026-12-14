module

public import Proof.Qrpm.Multi.Room
public import Proof.Qrpm.Parallel.Guards
public import Proof.Qrpm.Parallel.Crossing

@[expose] public section

/-!
# The per-attempt fee of the joint book

Scalar arithmetic only. The global guards exclude at most `2^141` cells per set (`exclusions_le`),
so each guard misses at most `guardFee = 2^-368` per read (`guard_frac_le`); a fresh capacity read
crosses into the short event with at most `crossingFee = 2^-208` (`c(T) ≤ 2^-216`); the just
visited `h` pair is exempt. Per attempt of `L` stopped reads:

* `fSign_eq`: `fSign p = L (5 · 2^-104) + L (√guardFee + √guardFee)`, the shape of the scalar
  request rule (`Parallel.Qrpm.fees6`);
* `fees_le_fSign`: the crossings, exempt read and witness corrections `e ≤ crossingFee` of
  `crossing_small` plus both guards are at most `fSign p`;
* `fSign_majorizes`: `L (2 √crossingFee + 2 √(2 / 2^512) + 2 √guardFee) ≤ fSign p`;
* `guardFee_of_fits`: the `2^141` exclusions give a miss fraction below `guardFee`;
* `capFrac_le_crossingFee`: the union port fraction is below `crossingFee`;
* `calls_eq`: the scalar book's attempt allowance `Book.calls p s = s · attemptReads p`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped
open Parallel.Qrpm (guardFee crossingFee guards_small root_guardFee crossingFee_root crossing_small)
open scoped ENNReal

set_option exponentiation.threshold 600

theorem fSign_eq (p : Profile) :
    fSign p = (limit p : ℝ≥0∞) * (5 * ((2 : ℝ≥0∞) ^ 104)⁻¹) +
      limit p * (guardFee ^ (2⁻¹ : ℝ) + guardFee ^ (2⁻¹ : ℝ)) := by
  rw [guards_small, fSign]
  ring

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
  have hw : (2 * ((2 : ℝ≥0∞) ^ 512)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 104)⁻¹ :=
    Curves.root_le_of_le_sq (by ennreal_num)
  rw [crossingFee_root, root_guardFee, fSign]
  refine mul_le_mul' le_rfl ?_
  calc 2 * ((2 : ℝ≥0∞) ^ 104)⁻¹ + 2 * (2 * ((2 : ℝ≥0∞) ^ 512)⁻¹) ^ (2⁻¹ : ℝ) +
        2 * ((2 : ℝ≥0∞) ^ 184)⁻¹ ≤
      2 * ((2 : ℝ≥0∞) ^ 104)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 104)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 184)⁻¹ := by
        gcongr
    _ = 4 * ((2 : ℝ≥0∞) ^ 104)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 184)⁻¹ := by ring
    _ ≤ _ := by gcongr ?_ * _ + _; norm_num

/-- **The guard miss fraction at the global exclusions** is at most `guardFee`. -/
theorem guardFee_of_fits {G : ℕ} (hG : G ≤ 2 ^ 141) : 4 * (G : ℝ≥0∞) / 2 ^ 512 ≤ guardFee :=
  guard_frac_le hG

/-- **The port fraction of the whole forest** is below the crossing allowance. -/
theorem capFrac_le_crossingFee {n R g f T : ℕ} (hR : R ≤ n * 2 ^ 60) (hn : n ≤ 2 ^ 40)
    (hg : g ≤ 2 ^ 139) (hf : f ≤ 2 ^ 119) (hT : T ≤ g + 3 * R + f + 3 * 829 + 2) :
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

end leanSphincs.QuantumGame.Multi.Qrpm
