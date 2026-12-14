module

public import Proof.Qrpm.Multi.Tables.Boundary

@[expose] public section

/-!
# Half-success work thresholds

At depth at most `Multi.tableDepth i`, total work `P q ≤ work p l k mode i` keeps the certified
curve at `1/2` for every population `0 < n ≤ users k` at its policy cap. At depth `2^40` and up to
`2^40` users this covers `2^depth40Exp p l mode` queries: `2^108` direct / `2^107` coherent for a
shared cap, `2^92` / `2^91` (standard) and `2^95` / `2^94` (automated) for per-user caps.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

theorem curve_work_half (p : Profile) (l : Policy) (k : Fin 4) (mode : Mode) (i : Fin 7)
    {n P q : ℕ} (hn : 0 < n) (hu : n ≤ users k) (hq : q ≤ Multi.tableDepth i)
    (hw : P * q ≤ work p l k mode i) :
    curve p n (cap p n l) (Parallel.Qrpm.slots mode P) q ≤ 2⁻¹ :=
  (Tables.curve_le_row p l k _ _ hn hu).trans ((Tables.row_mono p l k (slots_mul_le mode hw)
    hq).trans (Tables.row_half p l k mode i))

/-- The binary logarithm of the certified work at depth `2^40` and `2^40` users, rounded down. -/
def depth40Exp : Profile → Policy → Mode → ℕ
  | _, .shared, .direct => 108
  | _, .shared, .coherent => 107
  | .standard, .perUser, .direct => 92
  | .standard, .perUser, .coherent => 91
  | .automated, .perUser, .direct => 95
  | .automated, .perUser, .coherent => 94

theorem users_three : users 3 = 2^40 := rfl

theorem depth_two : Multi.tableDepth 2 = 2^40 := rfl

theorem depth40_work (p : Profile) (l : Policy) (mode : Mode) :
    2^depth40Exp p l mode ≤ work p l 3 mode 2 := by
  cases p <;> cases l <;> cases mode <;> decide +kernel

theorem curve_depth40_half_direct (p : Profile) (l : Policy) {n P q : ℕ} (hn : 0 < n)
    (hu : n ≤ 2^40) (hq : q ≤ 2^40) (hw : P * q ≤ 2^depth40Exp p l .direct) :
    curve p n (cap p n l) P q ≤ 2⁻¹ :=
  curve_work_half p l 3 .direct 2 hn (hu.trans_eq users_three.symm)
    (hq.trans_eq depth_two.symm) (hw.trans (depth40_work p l .direct))

theorem curve_depth40_half_coherent (p : Profile) (l : Policy) {n P q : ℕ} (hn : 0 < n)
    (hu : n ≤ 2^40) (hq : q ≤ 2^40) (hw : P * q ≤ 2^depth40Exp p l .coherent) :
    curve p n (cap p n l) (2 * P) q ≤ 2⁻¹ :=
  curve_work_half p l 3 .coherent 2 hn (hu.trans_eq users_three.symm)
    (hq.trans_eq depth_two.symm) (hw.trans (depth40_work p l .coherent))

end leanSphincs.QuantumGame.Multi.Qrpm
