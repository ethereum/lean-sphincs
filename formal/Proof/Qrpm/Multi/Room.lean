module

public import Proof.Qrpm.Multi.Arithmetic
public import Proof.Qrpm.Parallel.ShortRate

@[expose] public section

/-!
# Database room of the joint run

Scalar arithmetic only. The global room of §5.2 at `k` remaining layers of `m` slots and `r`
remaining signing attempts:

* `attemptReads p = 3 (L + 3 J)`: the physical reads of one attempt, rejected trials included;
* `RoomAt p pages g m k r`: `pages + r L ≤ 2^76` saved digest triples and
  `g + 6 m k + r · attemptReads p ≤ 2^139` for the live grade `g`.

Laws: `RoomAt.mono`; `RoomAt.layer` (a direct layer raises the grade by at most `6 m` and consumes
one layer); `RoomAt.attempt` (an attempt saves at most `L` pages, raises the grade by at most
`attemptReads p` and consumes one attempt; a repeat may raise nothing); `RoomAt.within` (every
intermediate state of the next layer stays below `2^139`); `width_le` (only on a direct branch,
`k ≥ 1`, `m ≤ 2^135`).

Ceilings:

* `room_start`: at `0 < n ≤ 2^40` and `m q ≤ 2^135`, the setup with projected trial entry grade
  `g ≤ 3 N = 3 n 2^47`, no pages, all `q` layers and `t = attempts p n B` attempts has room
  (`3 N + 6 · 2^135 + Kp + 1 < 2^139`).
* `fixed_le`, `fixedRows_le`: the left-biased forest grade `n 2^79` and `3 (R + N)` stay below
  `2^119`.
* `union_le`, `union_succ_le`: on each of `H, K, K'` the union table, live grade `≤ 2^139`,
  structural installs `3 R`, fixed rows `≤ 2^119`, the `3 · 829` judge reads and two spare updates
  stay below `T = 2^140 - 1`; `capFrac_union_le`, `mul_capFrac_union_le`: hence the port fraction
  `c(T) ≤ 2^-216` and `192 c(T) ≤ 2^-160`.
* `exclusions_le`: twice the live ceiling, the fixed rows, the saved history and a window fit
  `2^141`; `guard_fits`: `2^141 · 4 · 2^368 ≤ 2^512`, the guard miss allowance.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped
open scoped ENNReal

set_option exponentiation.threshold 600

/-- `3 (L + 3 J)`: the physical reads of one signing attempt. -/
def attemptReads (p : Profile) : ℕ := 3 * (limit p + 3 * 2 ^ 18)

/-- **The joint room** at `k` remaining layers of `m` slots and `r` remaining attempts. -/
structure RoomAt (p : Profile) (pages g m k r : ℕ) : Prop where
  pages_le : pages + r * limit p ≤ 2 ^ 76
  grade_le : g + 6 * m * k + r * attemptReads p ≤ 2 ^ 139

namespace RoomAt

variable {p : Profile} {pages g m k r : ℕ}

theorem mono (h : RoomAt p pages g m k r) {pages' g' k' r' : ℕ} (hp : pages' ≤ pages)
    (hg : g' ≤ g) (hk : k' ≤ k) (hr : r' ≤ r) : RoomAt p pages' g' m k' r' where
  pages_le := le_trans (by gcongr) h.pages_le
  grade_le := le_trans (by gcongr) h.grade_le

/-- **A direct layer** raises the grade by at most `6 m`. -/
theorem layer (h : RoomAt p pages g m (k + 1) r) {g' : ℕ} (hg : g' ≤ g + 6 * m) :
    RoomAt p pages g' m k r where
  pages_le := h.pages_le
  grade_le := by
    have := h.grade_le
    rw [Nat.mul_succ] at this
    omega

/-- **One signing attempt** saves at most `L` pages and raises the grade by at most
`attemptReads p`. -/
theorem attempt (h : RoomAt p pages g m k (r + 1)) {pages' g' : ℕ}
    (hp : pages' ≤ pages + limit p) (hg : g' ≤ g + attemptReads p) :
    RoomAt p pages' g' m k r where
  pages_le := by
    have := h.pages_le
    rw [add_mul, one_mul] at this
    omega
  grade_le := by
    have := h.grade_le
    rw [add_mul, one_mul] at this
    omega

theorem grade_le' (h : RoomAt p pages g m k r) : g ≤ 2 ^ 139 :=
  le_trans (by omega) h.grade_le

theorem pages_le' (h : RoomAt p pages g m k r) : pages ≤ 2 ^ 76 :=
  le_trans (by omega) h.pages_le

/-- Every intermediate state of the next layer, raising the grade by at most `6 m`, stays below
the live ceiling. -/
theorem within (h : RoomAt p pages g m (k + 1) r) {g' : ℕ} (hg : g' ≤ g + 6 * m) :
    g' ≤ 2 ^ 139 :=
  (h.layer hg).grade_le'

/-- Every intermediate state of the next attempt stays below the live ceiling. -/
theorem within_attempt (h : RoomAt p pages g m k (r + 1)) {g' : ℕ}
    (hg : g' ≤ g + attemptReads p) : g' ≤ 2 ^ 139 :=
  (h.attempt (pages' := pages) (by omega) hg).grade_le'

end RoomAt

/-- **The width rule on a direct branch**: `1 ≤ k` remaining layers and `m k ≤ 2^135`. -/
theorem width_le {m k : ℕ} (hk : 1 ≤ k) (hw : m * k ≤ 2 ^ 135) : m ≤ 2 ^ 135 :=
  le_trans (Nat.le_mul_of_pos_right m hk) hw

theorem attempts_mul_attemptReads_le (p : Profile) (n B : ℕ) :
    attempts p n B * attemptReads p ≤ reads p n B := by
  unfold reads readCount attemptReads
  calc attempts p n B * (3 * (limit p + 3 * 2 ^ 18)) =
        3 * (attempts p n B * (limit p + 3 * 2 ^ 18)) := by ring
    _ ≤ _ := by omega

/-- **Room at the start of the joint run**: no saved page, grade at most `3 N`, all `q` layers
and all `t` attempts. -/
theorem room_start (p : Profile) {n B m q g : ℕ} (h0 : 0 < n) (hn : n ≤ 2 ^ 40)
    (hw : m * q ≤ 2 ^ 135) (hg : g ≤ 3 * (n * 2 ^ 47)) :
    RoomAt p 0 g m q (attempts p n B) where
  pages_le := by
    have h1 := attempts_mul_limit_le p n B
    have h2 : n * 2 ^ 36 ≤ 2 ^ 76 := by
      calc n * 2 ^ 36 ≤ 2 ^ 40 * 2 ^ 36 := by gcongr
        _ = 2 ^ 76 := by norm_num
    omega
  grade_le := by
    have h1 := (attempts_mul_attemptReads_le p n B).trans (reads_le p B h0)
    have h2 : n * 2 ^ 47 ≤ 2 ^ 87 := by
      calc n * 2 ^ 47 ≤ 2 ^ 40 * 2 ^ 47 := by gcongr
        _ = 2 ^ 87 := by norm_num
    have h3 : 6 * m * q = 6 * (m * q) := by ring
    omega

/-! ## Fixed rows and the union tables -/

/-- The left-biased forest grade `∑ dbGrade F_i ≤ n 2^79` stays below `2^119`. -/
theorem fixed_le {n : ℕ} (hn : n ≤ 2 ^ 40) : n * 2 ^ 79 ≤ 2 ^ 119 :=
  calc n * 2 ^ 79 ≤ 2 ^ 40 * 2 ^ 79 := by gcongr
    _ = 2 ^ 119 := by norm_num

/-- The fixed rows `3 (R + N)` stay below `2^119`. -/
theorem fixedRows_le {n R N : ℕ} (hR : R ≤ n * 2 ^ 60) (hN : N ≤ n * 2 ^ 47) (hn : n ≤ 2 ^ 40) :
    3 * (R + N) ≤ 2 ^ 119 := by
  have h1 : n * 2 ^ 60 ≤ 2 ^ 100 := by
    calc n * 2 ^ 60 ≤ 2 ^ 40 * 2 ^ 60 := by gcongr
      _ = 2 ^ 100 := by norm_num
  have h2 : n * 2 ^ 47 ≤ 2 ^ 87 := by
    calc n * 2 ^ 47 ≤ 2 ^ 40 * 2 ^ 47 := by gcongr
      _ = 2 ^ 87 := by norm_num
  omega

/-- **The union ceiling** `T = 2^140 - 1`: live grade `g ≤ 2^139`, structural installs `3 R`,
fixed rows `f ≤ 2^119`, the `3 · 829` judge reads and two spare updates. -/
theorem union_le {n R g f : ℕ} (hR : R ≤ n * 2 ^ 60) (hn : n ≤ 2 ^ 40) (hg : g ≤ 2 ^ 139)
    (hf : f ≤ 2 ^ 119) : g + 3 * R + f + 3 * 829 + 2 ≤ 2 ^ 140 - 1 := by
  have h1 : n * 2 ^ 60 ≤ 2 ^ 100 := by
    calc n * 2 ^ 60 ≤ 2 ^ 40 * 2 ^ 60 := by gcongr
      _ = 2 ^ 100 := by norm_num
  omega

/-- `union_le` in the form of the port fraction hypothesis `T + 1 ≤ 2^140`. -/
theorem union_succ_le {n R g f : ℕ} (hR : R ≤ n * 2 ^ 60) (hn : n ≤ 2 ^ 40) (hg : g ≤ 2 ^ 139)
    (hf : f ≤ 2 ^ 119) : g + 3 * R + f + 3 * 829 + 2 + 1 ≤ 2 ^ 140 := by
  have := union_le hR hn hg hf
  omega

/-- **The sharp port fraction** of the whole forest: `c(T) ≤ 2^-216` for every union table of
at most `T ≤ g + 3 R + f + 3 · 829 + 2` rows. -/
theorem capFrac_union_le {n R g f T : ℕ} (hR : R ≤ n * 2 ^ 60) (hn : n ≤ 2 ^ 40)
    (hg : g ≤ 2 ^ 139) (hf : f ≤ 2 ^ 119) (hT : T ≤ g + 3 * R + f + 3 * 829 + 2) :
    _root_.Quantum.Sponge.Short.capFrac T ≤ ((2 : ℝ≥0∞) ^ 216)⁻¹ :=
  _root_.Quantum.Sponge.Short.capFrac_le (by have := union_succ_le hR hn hg hf; omega)

/-- `192 c(T) ≤ 2^-160` on the same union tables. -/
theorem mul_capFrac_union_le {n R g f T : ℕ} (hR : R ≤ n * 2 ^ 60) (hn : n ≤ 2 ^ 40)
    (hg : g ≤ 2 ^ 139) (hf : f ≤ 2 ^ 119) (hT : T ≤ g + 3 * R + f + 3 * 829 + 2) :
    192 * _root_.Quantum.Sponge.Short.capFrac T ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ :=
  _root_.Quantum.Sponge.Short.mul_capFrac_le (by have := union_succ_le hR hn hg hf; omega)

/-! ## The guards' exclusions -/

/-- **Each exclusion set fits `2^141`**: up to twice the live ceiling, the fixed rows, the saved
history and the current window with terminal slack. -/
theorem exclusions_le {g f h w : ℕ} (hg : g ≤ 2 * 2 ^ 139) (hf : f ≤ 2 ^ 119) (hh : h ≤ 2 ^ 76)
    (hw : w ≤ 2 ^ 120) : g + f + h + w ≤ 2 ^ 141 := by
  omega

/-- **The guard miss allowance** `4 · 2^141 / 2^512 ≤ 2^-368`, in the integer form of the guard
lemmas. -/
theorem guard_fits {G : ℕ} (hG : G ≤ 2 ^ 141) : G * 4 * 2 ^ 368 ≤ 2 ^ 512 :=
  calc G * 4 * 2 ^ 368 ≤ 2 ^ 141 * 4 * 2 ^ 368 := by gcongr
    _ ≤ 2 ^ 512 := by norm_num

/-- The guard miss fraction in `ℝ≥0∞`. -/
theorem guard_frac_le {G : ℕ} (hG : G ≤ 2 ^ 141) :
    4 * (G : ℝ≥0∞) / 2 ^ 512 ≤ ((2 : ℝ≥0∞) ^ 368)⁻¹ := by
  have h : (G : ℝ≥0∞) ≤ 2 ^ 141 := by exact_mod_cast hG
  calc 4 * (G : ℝ≥0∞) / 2 ^ 512 ≤ 4 * 2 ^ 141 / 2 ^ 512 := by gcongr
    _ ≤ _ := by ennreal_num

end leanSphincs.QuantumGame.Multi.Qrpm
