module

public import Proof.Qrpm.Wide.Award
public import Proof.Qrpm.Wide.Decouple
public import Proof.Qrpm.Wide.Hidden
public import Proof.Qrpm.Parallel.Pairing
public import Proof.Qrpm.Parallel.Play
public import Proof.Qrpm.Parallel.ProjectionGrouped
public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Games.Instances
public import Proof.Quantum.Parallel.DirectToChoice
public import Proof.Quantum.Parallel.Double
public import Proof.Quantum.Compat.Security
public import Proof.Qrpm.Parallel.Ledger
public import Proof.Qrpm.Parallel.Curve
public import Proof.Qrpm.Parallel.Private
public import Proof.Quantum.Budget.Game

@[expose] public section

/-!
# Security of the wide QRPM game

An adversary with at most `d` rounds of any width, `W` slots in all and `p.limit` signing
requests wins the direct permutation game with probability at most `wideCurve p d W`. The rows of
the ledger that grow with the depth pay `√(d W)` (the Book row, the grouped hybrid and the
original-permutation comparisons, at `(d W, 1)`); the rows that grow with the work pay `W`
(contact and window, at `(W, 1)`):

  `wideRaw p d W = (c √(d W) / 2^80 + 24 √(W L / 2^160) + 2^-wideFloorExp)^2`.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open leanSphincs.QuantumGame.Qrpm
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
open Paths Core GraphCost Spec Private Stopped QuantumBridge _root_.Quantum _root_.Quantum.Sponge
  Curves
open scoped ENNReal Classical

/-! ## The frozen game of any scalar adversary -/

section frozen

variable {M : Type} [Fintype M] [DecidableEq M] (p : Profile) (us : Req → Mark M)
  (uv : F → GraphKey.Mark M) (m : M)

/-- **The frozen game** of a scalar adversary with at most `W` calls, from a hybrid term `g` and
the sector assumption at the price `B^2`. -/
theorem frozen_root_le_sectors_of {b : QuantumGame.Adversary Ports} {W : ℕ}
    (hb : QuantumGame.Bounded b W p.limit) {g B : ℝ≥0∞}
    (hh : ∀ Pw π R, avg (Joint.restricted π p Pw R us uv m b) ≤
      (avg (Joint.bare π p Pw R us uv m b) ^ (2⁻¹ : ℝ) + g)^2)
    (hs : ∀ π Pw T y f, SplitSectors π p Pw T y f us uv m b (B ^ 2)) :
    avg (Load.frozenWin p b) ^ (2⁻¹ : ℝ) ≤
      B + unusableRow + contactRow p W 1 + windowRow p W 1 + g + projectionRow p := by
  have hb' : QuantumGame.Bounded b (W * 1) p.limit := by rwa [Nat.mul_one]
  have hS := scanCredit_root p W 1
  let C := ((6 * ((W * 1 : ℕ) : ℝ≥0∞) + graphReads p) * Joint.wtU) ^ (2⁻¹ : ℝ)
  have hp := splitWin_le p us uv m b (C := C)
    (fun π Pw T y f h ↦ (contact_gentle π p Pw T y f us uv m h hb').trans_eq (by rw [hS])) hs
    (Compare.root_mono (avg_uncutContact_le_work p us uv m _ hb'))
    Short.avg_permGood_not_sparseLines
  have hf := frozen_le_split p us uv m b
    (fun π Pw T y f h ↦ (window_pruned π p Pw T y f us uv m h hb').trans_eq (by rw [hS]))
    hh hp
  rw [add_assoc _ ((2 : ℝ≥0∞)^360)⁻¹] at hf
  have h1 : ((C + scanAmp p W 1)^2 + (B ^ 2 + (((2 : ℝ≥0∞)^81)⁻¹ + (2^1856)⁻¹))) ^
      (2⁻¹ : ℝ) ≤ C + scanAmp p W 1 + (B + unusableRow) := by
    refine (Curves.root_sq_add_le _ _).trans (add_le_add le_rfl ((Curves.root_add_le _ _).trans ?_))
    rw [Grades.rpow_inv_two_sq]
    rfl
  calc
    _ ≤ _ := (Compare.root_mono hf).trans (Curves.root_sq_add_le _ _)
    _ ≤ (C + scanAmp p W 1 + (B + unusableRow)) + scanAmp p W 1 + (2^46)⁻¹ +
        g + projectionRow p := by
      gcongr
      rfl
    _ = _ := by
      unfold contactRow windowRow
      ring

end frozen

variable (p : Profile) {a : Wide.Adversary Ports} {d W : ℕ}

/-- The fixed public experiment of a wide adversary. -/
noncomputable def wideFrozenAmount (d W : ℕ) : ℝ≥0∞ :=
  bookRow p (d * W) 1 + unusableRow + contactRow p W 1 + windowRow p W 1 +
    groupedRow p (d * W) 1 + projectionRow p

/-- **The frozen game of a wide adversary.** -/
theorem wide_frozen_root (hw : W ≤ 2^151) (ha : Wide.Bounded a d W p.limit) :
    avg (Load.frozenWin p (Wide.serial W a)) ^ (2⁻¹ : ℝ) ≤ wideFrozenAmount p d W :=
  frozen_root_le_sectors_of p keepUs keepUv () (Wide.bounded_serial W ha) (B := bookRow p (d * W) 1)
    (fun Pw π R ↦ (wide_hybrid_of π p Pw R keepUs keepUv ()
      (fun w d E _ ℓ ↦ Schedule.layerBlock _ Unit π d E ℓ)
      (fun w _ ↦ Schedule.layerBlock_grouping (P := w) π _) ha).trans_eq
        (by rw [hiddenAmp_eq_groupedRow]))
    (fun π Pw T y f ↦ splitSectors_of_play p _ (wide_split_play p hw ha) π Pw T y f)

/-! ## The wide ledger and curve -/

/-- **The wide ledger.** -/
noncomputable def wideLedger (d W : ℕ) : ℝ≥0∞ :=
  wideFrozenAmount p d W + staticRow p + comparisonRow (d * W) 1

/-- **The wide curve's amplitude**: the depth rows at `√(d W)`, the work rows at `W`. -/
noncomputable def wideRaw (d W : ℕ) : ℝ≥0∞ :=
  (coeff p * depthAmp (d * W) 1 + 24 * workAmp p W 1 + (2 ^ wideFloorExp p)⁻¹) ^ 2

noncomputable def wideCurve (d W : ℕ) : ℝ≥0∞ := min 1 (wideRaw p d W)

theorem wideLedger_le_amp (d W : ℕ) :
    wideLedger p d W ≤ coeff p * depthAmp (d * W) 1 + 24 * workAmp p W 1 + (2 ^ wideFloorExp p)⁻¹ := by
  have hS := scan_le p W 1
  unfold wideLedger wideFrozenAmount contactRow windowRow
  rw [comparison_eq]
  calc _ ≤ (6 * rateCoeff p * depthAmp (d * W) 1 + bookFixed p) +
        ((2 ^ 40)⁻¹ + (2 ^ 200)⁻¹) +
        ((49 / 20 * workAmp p W 1 + (2 ^ 56)⁻¹) + (10393 / 1000 * workAmp p W 1 + scanFloor p)) +
        ((10393 / 1000 * workAmp p W 1 + scanFloor p) + (2 ^ 46)⁻¹) +
        ((12 + (2 ^ 56)⁻¹) * depthAmp (d * W) 1 + (2 ^ 56)⁻¹) + ((2 ^ 180)⁻¹ + (2 ^ 70)⁻¹) +
        ((2 ^ 179)⁻¹ + (2 ^ 47)⁻¹ + (2 ^ 120)⁻¹ + wotsRoot p + (2 ^ 200)⁻¹) +
        (8 / 2 ^ 48 * depthAmp (d * W) 1 + (2 ^ 94)⁻¹) := by
        gcongr
        exacts [book_le p (d * W) 1, unusable_le, contact_root_le p W 1, grouped_le p (d * W) 1,
          projection_le p, static_le p]
    _ = (6 * rateCoeff p + (12 + (2 ^ 56)⁻¹) + 8 / 2 ^ 48) * depthAmp (d * W) 1 +
        (49 / 20 + 2 * (10393 / 1000)) * workAmp p W 1 +
        (bookFixed p + ((2 ^ 40)⁻¹ + (2 ^ 200)⁻¹) + 2 * (2 ^ 56)⁻¹ + 2 * scanFloor p +
          (2 ^ 46)⁻¹ + (2 ^ 180)⁻¹ + (2 ^ 70)⁻¹ + (2 ^ 179)⁻¹ + (2 ^ 47)⁻¹ + (2 ^ 120)⁻¹ +
          wotsRoot p + (2 ^ 200)⁻¹ + (2 ^ 94)⁻¹) := by ring
    _ ≤ _ := by
        gcongr ?_ * _ + ?_ * _ + ?_
        · cases p <;> simp only [rateCoeff, coeff] <;> push_cast <;> ennreal_num
        · ennreal_num
        · cases p <;> simp only [bookFixed, scanFloor, wotsRoot, wideFloorExp] <;> ennreal_num

theorem wideLedger_sq_le (d W : ℕ) : wideLedger p d W ^ 2 ≤ wideRaw p d W :=
  pow_le_pow_left' (wideLedger_le_amp p d W) 2

/-- Past `2^151` slots the work term alone exceeds one. -/
theorem wideCurve_large (hw : 2^151 < W) : wideCurve p d W = 1 := by
  refine min_eq_left ?_
  have hL : (1 : ℝ≥0∞) ≤ 576 * ((((W * 1) * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
    have hn : 2 ^ 160 ≤ 576 * ((W * 1) * limit p) := by
      have := one_le_stoppedLimit p
      calc 2 ^ 160 ≤ 576 * (2 ^ 151 * 1) := by norm_num
        _ ≤ 576 * ((W * 1) * limit p) := by gcongr; omega
    have hn' : ((2 : ℝ≥0∞) ^ 160) ≤ 576 * (((W * 1) * limit p : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hn
    have e : 576 * ((((W * 1) * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) =
        (576 * (((W * 1) * limit p : ℕ) : ℝ≥0∞)) / 2 ^ 160 := by
      rw [div_eq_mul_inv, ← mul_assoc]
    rw [e, ENNReal.le_div_iff_mul_le (by left; positivity) (by left; finiteness), one_mul]
    exact hn'
  have h24 : 24 * workAmp p W 1 =
      (576 * ((((W * 1) * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) := by
    rw [show (576 : ℝ≥0∞) = 24 ^ 2 by norm_num, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      Grades.rpow_inv_two_sq, workAmp]
  have h1 : (1 : ℝ≥0∞) ≤ 24 * workAmp p W 1 := by
    rw [h24]
    exact ENNReal.one_le_rpow hL (by norm_num)
  unfold wideRaw
  calc (1 : ℝ≥0∞) ≤ 24 * workAmp p W 1 := h1
    _ ≤ coeff p * depthAmp (d * W) 1 + 24 * workAmp p W 1 + (2 ^ wideFloorExp p)⁻¹ := by
      rw [add_assoc, add_comm, add_assoc]
      exact le_add_right le_rfl
    _ ≤ _ := by
      refine le_self_pow₀ ?_ (by norm_num)
      exact h1.trans (by rw [add_assoc, add_comm, add_assoc]; exact le_add_right le_rfl)

/-- **Security of the wide direct game.** -/
theorem wide_sampledWin_le (ha : Wide.Bounded a d W p.limit) :
    QuantumGame.sampledWin (uniform PermWorld) (fun w ↦ Wide.oracle (rpmAction w.1))
      (permHonest p) a ≤ wideCurve p d W := by
  have h1 : QuantumGame.sampledWin (uniform PermWorld) (fun w ↦ Wide.oracle (rpmAction w.1))
      (permHonest p) a ≤ 1 := by
    rw [QuantumGame.sampledWin_uniform]
    exact avg_le fun _ ↦ Compare.win_le_one _ _ _
  rcases le_or_gt W (2^151) with hw | hw
  · obtain ⟨b, hb, h⟩ := wide_sampledWin_to_frozenWin p ha
    have hst : frozenRest p (Wide.serial W b) ^ (2⁻¹ : ℝ) ≤ wideFrozenAmount p d W + staticRow p := by
      unfold frozenRest
      simp only [add_assoc]
      refine (Curves.root_add_le _ _).trans (add_le_add (wide_frozen_root p hw hb) ?_)
      unfold staticRow
      simp only [add_assoc, le_refl]
    exact le_min h1 (h.trans ((pow_le_pow_left' (add_le_add hst le_rfl) 2).trans
      (wideLedger_sq_le p d W)))
  · rw [wideCurve_large p hw]
    exact h1

end leanSphincs.QuantumGame.Parallel.Qrpm

end
