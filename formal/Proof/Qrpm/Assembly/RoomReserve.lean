module

public import Proof.Qrpm.Assembly.RoomExposure

@[expose] public section

/-!
# The initial reserve of the QRPM event at the room's sizes

The analogue of the QROM `InitialReserve`: the charge `chargeR p q = fresh + 2^-30`.

* `initial_room`: at the start (no bank, empty disclosure, `p.limit` signatures, `2^12` verifier
  reads and `6 q` sponge calls), `Cut.reserve 0 (forecast (6 · qrpmRate (2^79 + (2^79 - 1))) 0
  p.limit · w) w (2^12 + 6 q) (2^-44 + p.limit · 2^-57) ≤ chargeR p q · √w`; `initial_room_of` at
  any `T ≤ 2^80` entries.
* `chargeR_le`: `chargeR p q ^ 2 + 2^-57 ≤ (Curves.Qrpm.budget p q).event`, from the selection
  slack `√(2^-56) = 2^-28` of the event's classical term.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Room

open Spec StaticWave StaticWave.Cut Event

/-- The charge of the QRPM event: the fresh amplitude and `2^-30` for the verifier and the fixed
terms. -/
noncomputable def chargeR (p : Profile) (q : ℕ) : ℝ≥0∞ :=
  (Curves.Qrpm.budget p q).fresh + (2 ^ 30 : ℝ≥0∞)⁻¹

/-- Trading `2^-28` for `2^-30` frees `2^-57`. -/
theorem sq_slack (a : ℝ≥0∞) :
    (a + (2 ^ 30 : ℝ≥0∞)⁻¹) ^ 2 + (2 ^ 57 : ℝ≥0∞)⁻¹ ≤ (a + (2 ^ 28 : ℝ≥0∞)⁻¹) ^ 2 := by
  rw [add_sq, add_sq, add_assoc]
  refine add_le_add (add_le_add le_rfl (mul_le_mul_right ?_ _)) ?_
  · exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · ennreal_num

/-- **The event slack**: `(fresh + 2^-30)^2 + 2^-57 ≤ (budget p q).event`. -/
theorem chargeR_le (p : Profile) (q : ℕ) :
    chargeR p q ^ 2 + ((2 : ℝ≥0∞) ^ 57)⁻¹ ≤ (Curves.Qrpm.budget p q).event := by
  let l := Curves.Qrpm.budget p q
  have h : l.selection ≤ l.classical + l.linear := by
    refine le_trans ?_ le_self_add
    unfold Stopped.CostLedger.classical
    refine le_trans ?_ le_self_add
    exact (Stopped.Grades.sq_rpow_inv_two _).symm.le.trans
      (pow_le_pow_left' ((Compare.root_mono le_self_add).trans le_self_add) 2)
  have hs : (2 ^ 28 : ℝ≥0∞)⁻¹ ≤ (l.classical + l.linear) ^ (2⁻¹ : ℝ) := by
    refine le_trans ?_ (Compare.root_mono h)
    change (2 ^ 28 : ℝ≥0∞)⁻¹ ≤ ((2 ^ 56)⁻¹) ^ (2⁻¹ : ℝ)
    rw [Curves.root_inv_pow 28]
  refine le_trans (sq_slack _) (le_trans ?_ le_self_add)
  exact pow_le_pow_left' (add_le_add le_self_add hs) 2

/-- **The initial reserve** at any `T ≤ 2^80` entries. -/
theorem initial_room_of (p : Profile) (q : ℕ) (w : ℝ≥0∞) {T : ℕ} (hT : T ≤ 2 ^ 80) :
    letI := p.params
    reserve 0 (forecast (fun d ↦ 6 * qrpmRate T d) 0 p.limit * w) w (2^12 + 6 * q)
      ((2^44)⁻¹ + p.limit * (2^57)⁻¹) ≤ chargeR p q * w ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  have hq := fresh_room_le p q hT (le_refl p.limit)
  have hf := forecast_room_root p hT (le_refl p.limit)
  have hp : p.limit ≤ 2^26 := by cases p <;> decide
  have hc : ((p.limit : ℝ≥0∞) ≤ 2^26) := by exact_mod_cast hp
  have hk : (2 : ℝ≥0∞)^12 * (4 / 2^80) + ((2^44)⁻¹ + 2^26 * (2^57)⁻¹) ≤ (2^30)⁻¹ := by
    ennreal_num
  unfold reserve chargeR
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), zero_add,
    ENNReal.mul_rpow_of_nonneg _ w (by norm_num : (0 : ℝ) ≤ 2⁻¹), ← mul_assoc, ← add_mul,
    add_mul (2 ^ 12 : ℝ≥0∞), add_comm ((2 : ℝ≥0∞)^12 * _), add_assoc]
  exact mul_le_mul_left (add_le_add hq ((add_le_add (mul_le_mul_right hf _)
    (add_le_add le_rfl (mul_le_mul_left hc _))).trans hk)) _

/-- **The initial reserve of the room**: `Nh = 2^79` hardwired cells and `T = 2^79 - 1`
database entries. -/
theorem initial_room (p : Profile) (q : ℕ) (w : ℝ≥0∞) :
    letI := p.params
    reserve 0 (forecast (fun d ↦ 6 * qrpmRate (2^79 + (2^79 - 1)) d) 0 p.limit * w) w
      (2^12 + 6 * q) ((2^44)⁻¹ + p.limit * (2^57)⁻¹) ≤ chargeR p q * w ^ (2⁻¹ : ℝ) :=
  initial_room_of p q w (by norm_num)

end leanSphincs.QuantumGame.Qrpm.Room
