module

public import Proof.Qrpm.Multi.Tables.Boundary

@[expose] public section

/-!
# Half-success work thresholds

At depth at most `depth i`, total work `P q ≤ work p l k mode i` keeps the certified curve at `1/2`
for every population `0 < n ≤ users k` at its policy cap. At depth `2^40` and up to `2^40` users
this covers `2^92` direct / `2^91` coherent queries for a shared cap and `2^78` / `2^77` for
per-user caps.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

theorem curve_work_half (p : Profile) (l : Policy) (k : Fin 4) (mode : Mode) (i : Fin 6)
    {n P q : ℕ} (hn : 0 < n) (hu : n ≤ users k) (hq : q ≤ Parallel.depth i)
    (hw : P * q ≤ work p l k mode i) :
    curve p n (cap p n l) (Parallel.Qrpm.slots mode P) q ≤ 2⁻¹ :=
  (Tables.curve_le_row p l k _ _ hn hu).trans ((Tables.row_mono p l k (slots_mul_le mode hw)
    hq).trans (Tables.row_half p l k mode i))

theorem users_three : users 3 = 2^40 := rfl

theorem depth_two : Parallel.depth 2 = 2^40 := rfl

theorem depth40_direct (p : Profile) (l : Policy) :
    (if l = .shared then 2^92 else 2^78) ≤ work p l 3 .direct 2 := by
  cases p <;> cases l <;> decide +kernel

theorem depth40_coherent (p : Profile) (l : Policy) :
    (if l = .shared then 2^91 else 2^77) ≤ work p l 3 .coherent 2 := by
  cases p <;> cases l <;> decide +kernel

theorem curve_depth40_half_direct (p : Profile) (l : Policy) {n P q : ℕ} (hn : 0 < n)
    (hu : n ≤ 2^40) (hq : q ≤ 2^40) (hw : P * q ≤ if l = .shared then 2^92 else 2^78) :
    curve p n (cap p n l) P q ≤ 2⁻¹ :=
  curve_work_half p l 3 .direct 2 hn (hu.trans_eq users_three.symm)
    (hq.trans_eq depth_two.symm) (hw.trans (depth40_direct p l))

theorem curve_depth40_half_coherent (p : Profile) (l : Policy) {n P q : ℕ} (hn : 0 < n)
    (hu : n ≤ 2^40) (hq : q ≤ 2^40) (hw : P * q ≤ if l = .shared then 2^91 else 2^77) :
    curve p n (cap p n l) (2 * P) q ≤ 2⁻¹ :=
  curve_work_half p l 3 .coherent 2 hn (hu.trans_eq users_three.symm)
    (hq.trans_eq depth_two.symm) (hw.trans (depth40_coherent p l))

end leanSphincs.QuantumGame.Multi.Qrpm
