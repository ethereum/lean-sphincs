module

public import Proof.Qrpm.Multi.Polynomial

@[expose] public section

/-!
# Closed form of the curve

For every population `0 < n ≤ users k` at its policy cap, width `P` of either mode and depth `q`,

`curve ≤ min 1 (c1 P q² / 2^160 + c2 P q L / 2^160 + 2^-floorBits)`,

with `c2 = 77763` direct and `155526` coherent. Beyond the work guard the depth term alone exceeds one.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

/-- **Closed form** on every population `0 < n ≤ users k` at its policy cap, all widths and depths. -/
theorem curve_closed (p : Profile) (l : Policy) (k : Fin 4) (mode : Mode) {n P q : ℕ}
    (hn : 0 < n) (hu : n ≤ users k) :
    curve p n (cap p n l) (Parallel.Qrpm.slots mode P) q ≤
      min 1 ((↑(c1 p l k mode * P * q^2) : ℝ≥0∞) / 2^160 +
        ↑(c2 mode * P * q * Stopped.limit p) / 2^160 + ((2 : ℝ≥0∞)^(floorBits k))⁻¹) := by
  by_cases hw : Parallel.Qrpm.slots mode P * q ≤ 2^151
  · exact (Tables.curve_le_row p l k _ _ hn hu).trans
      (min_le_min le_rfl (Tables.row_closed p l k mode hw))
  · exact le_min le_rfl ((Tables.one_le_poly p l k mode (not_le.1 hw)).trans
      (le_self_add.trans le_self_add)) |>.trans' (curve_le_one ..)

end leanSphincs.QuantumGame.Multi.Qrpm
