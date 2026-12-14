module

public import Proof.Qrom.Multi.Tables.Boundary
public import Proof.Qrom.Multi.Tables.Polynomial

@[expose] public section

/-!
# Half-success work thresholds

At depth at most `depth i`, total work `P q ≤ work p l k i` keeps the certified curve at `1/2` for
every population `0 < n ≤ users k` at its policy cap; at depth `2^40` and up to `2^40` users this
covers `2^97` logical queries for a shared cap and `2^83` for per-user caps.
-/

namespace leanSphincs.QuantumGame.Multi

open Spec Stopped Curves
open scoped ENNReal

theorem curve_work_half (p : Profile) (l : Policy) (k : Fin 4) (i : Fin 6) {n P q : ℕ}
    (hn : 0 < n) (hu : n ≤ users k) (hq : q ≤ Parallel.depth i) (hw : P*q ≤ work p l k i) :
    curve p n (cap p n l) P q ≤ 2⁻¹ :=
  min_le_of_right_le ((Tables.raw_le_row p l k hn hu).trans
    ((Tables.rowRaw_mono p l k hw hq).trans (Tables.row_boundary p l k i).1))

theorem curve_depth40_half (p : Profile) (l : Policy) {n P q : ℕ} (hn : 0 < n) (hu : n ≤ 2^40)
    (hq : q ≤ 2^40) (hw : P*q ≤ if l = .shared then 2^97 else 2^83) :
    curve p n (cap p n l) P q ≤ 2⁻¹ :=
  curve_work_half p l 3 2 hn hu hq (hw.trans (by cases p <;> cases l <;> decide +kernel))

end leanSphincs.QuantumGame.Multi
