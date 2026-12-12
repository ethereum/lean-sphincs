module

public import Proof.Rom.LoadLaw.Defs
public import Proof.Rom.LoadLaw.LawKernel
import Proof.Rom.LoadLaw.Round

@[expose] public section

/-!
# The kernel-tuned form of the interval checks, equal to the readable one

The interval checks `intervalsOk` (`Proof/Rom/LoadLaw/Defs.lean`) evaluate, on every interval and for every cell, the
bounds `phiUp` and `dphiUp`, each built from a few exponentials `expNegDn`/`expNegUp`. This file has the same
computation written for the kernel's evaluator (`decide +kernel`), with each function proved equal to its readable
counterpart by a general theorem:

- **The exponential** (`expDnR`, `expUpR`, for `x ≤ 2^136`): the number of halvings `halvings x` is found by a fixed
  tree of comparisons with powers of two (`Nat.ble` and `cond`), the halving is `Nat.shiftRight`, the squarings are
  unrolled (`sq8DnR ∘ sq4DnR ∘ sq2DnR ∘ sqDnR`), and the Taylor sum (`taylorDnR`, `taylorUpR`) divides each term once,
  by `2^128 (i + 1)`, with `Nat.rec` for the recursion. `expNegDnR` and `expNegUpR` equal `expNegDn` and `expNegUp`
  for every `x`.
- **`κ` and `m` in `ℕ`** (`kappaR`, `mFxR`): `κ⁺` as a truncated subtraction, which is `0` exactly when `κ ≤ 0`.
- **The cells**: the parts of `φ_ε` and of its slope that do not depend on the cell, `P(u) = (1 − u)e^{−(1+ε)u}`
  rounded down (`pDnR`) and `−P′(u₀)` rounded up (`negPR`), are computed once per interval and passed to every cell
  (`phiUpR`, `dphiUpR`); the sums over the cells (`fSumR`, `dSumR`) are accumulated, each partial sum evaluated
  (`fz`) before the next cell.

`intervalOkR_eq`, `intervalsWalkR_eq` and `ivsFrameOkR_eq` read the kernel-tuned checks as the readable ones.
`intervalsOk_eq_frame` splits `intervalsOk` into its conditions on the endpoints and cells (`ivsFrameOk`) and the walk
over the intervals; `intervalsWalk_ivsJoin` splits the walk over blocks of endpoints that share their end points
(`ivsJoin`), so that each block is a separate kernel check.
-/

namespace leanSphincs.Rom.LoadLaw

/-! ## Conditionals, `min` and `max` -/

theorem cond_ble_eq {α : Sort _} {x L : ℕ} {a b r : α} (ha : x ≤ L → a = r) (hb : ¬x ≤ L → b = r) :
    cond (Nat.ble x L) a b = r := by
  rw [cond_ble]
  split_ifs with h
  · exact ha h
  · exact hb h

/-- `min a b`, kernel-tuned. -/
def minR (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

theorem minR_eq (a b : ℕ) : minR a b = min a b := by
  rw [minR, cond_ble]
  split_ifs with h <;> omega

/-- `max a b`, kernel-tuned. -/
def maxR (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

theorem maxR_eq (a b : ℕ) : maxR a b = max a b := by
  rw [maxR, cond_ble]
  split_ifs with h <;> omega

/-! ## Fixed-point products -/

/-- `mulDn`, kernel-tuned. -/
def mulDnR (a b : ℕ) : ℕ := Nat.div (Nat.mul a b) Fx

theorem mulDnR_eq (a b : ℕ) : mulDnR a b = mulDn a b := rfl

/-- `mulUp`, kernel-tuned. -/
def mulUpR (a b : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul a b) 340282366920938463463374607431768211455) 340282366920938463463374607431768211456

theorem mulUpR_eq (a b : ℕ) : mulUpR a b = mulUp a b := by
  rw [mulUp_eq_lit]
  rfl

/-! ## The exponential -/

/-- `halvings x` is `0` for `x ≤ 2^122`. -/
theorem halvings_eq_zero (x : ℕ) (h : x ≤ 2 ^ 122) : halvings x = 0 := by
  unfold halvings
  rcases Nat.eq_zero_or_pos (x - 1) with h0 | h0
  · rw [h0, Nat.log2_zero]
  · have := (Nat.log2_lt (Nat.pos_iff_ne_zero.1 h0) (k := 122)).2 (by omega)
    omega

/-- `halvings x` is `k` for `2^(121+k) < x ≤ 2^(122+k)` (the exponents given as `e₁`, `e₂`). -/
theorem halvings_eq (k x e1 e2 : ℕ) (he1 : e1 = 121 + k) (he2 : e2 = 122 + k) (h1 : 2 ^ e1 < x)
    (h2 : x ≤ 2 ^ e2) : halvings x = k := by
  subst he1 he2
  unfold halvings
  have h0 : x - 1 ≠ 0 := by
    have := Nat.one_le_two_pow (n := 121 + k)
    omega
  have hlo := (Nat.le_log2 h0 (k := 121 + k)).2 (by omega)
  have hhi := (Nat.log2_lt h0 (k := 122 + k)).2 (by omega)
  omega

/-- One squaring at scale `2^128`, rounded down: `mulDn v v`. -/
def sqDnR (v : ℕ) : ℕ := Nat.div (Nat.mul v v) Fx

/-- Two squarings, rounded down. -/
def sq2DnR (v : ℕ) : ℕ := sqDnR (sqDnR v)

/-- Four squarings, rounded down. -/
def sq4DnR (v : ℕ) : ℕ := sq2DnR (sq2DnR v)

/-- Eight squarings, rounded down. -/
def sq8DnR (v : ℕ) : ℕ := sq4DnR (sq4DnR v)

/-- One squaring at scale `2^128`, rounded up: `mulUp v v`. -/
def sqUpR (v : ℕ) : ℕ := mulUpR v v

/-- Two squarings, rounded up. -/
def sq2UpR (v : ℕ) : ℕ := sqUpR (sqUpR v)

/-- Four squarings, rounded up. -/
def sq4UpR (v : ℕ) : ℕ := sq2UpR (sq2UpR v)

/-- Eight squarings, rounded up. -/
def sq8UpR (v : ℕ) : ℕ := sq4UpR (sq4UpR v)

theorem squareDn_zero (v : ℕ) : squareDn 0 v = v := rfl

theorem squareUp_zero (v : ℕ) : squareUp 0 v = v := rfl

theorem squareDn_succ (k v : ℕ) : squareDn (k + 1) v = squareDn k (mulDn v v) := squareDn.eq_2 v k

theorem squareDn_squareDn (a : ℕ) : ∀ b v, squareDn a (squareDn b v) = squareDn (a + b) v
  | 0, _ => by rw [squareDn_zero, Nat.add_zero]
  | b + 1, v => by
    rw [squareDn_succ, squareDn_squareDn a b, ← Nat.add_assoc, squareDn_succ]

theorem squareUp_squareUp (a : ℕ) : ∀ b v, squareUp a (squareUp b v) = squareUp (a + b) v
  | 0, _ => by rw [squareUp_zero, Nat.add_zero]
  | b + 1, v => by
    rw [leanSphincs.Rom.squareUp_succ, squareUp_squareUp a b, ← Nat.add_assoc, leanSphincs.Rom.squareUp_succ]

theorem sqDnR_eq (v : ℕ) : sqDnR v = squareDn 1 v := by
  rw [squareDn_succ, squareDn_zero]
  rfl

theorem sq2DnR_eq (v : ℕ) : sq2DnR v = squareDn 2 v := by
  rw [sq2DnR, sqDnR_eq, sqDnR_eq, squareDn_squareDn]

theorem sq4DnR_eq (v : ℕ) : sq4DnR v = squareDn 4 v := by
  rw [sq4DnR, sq2DnR_eq, sq2DnR_eq, squareDn_squareDn]

theorem sq8DnR_eq (v : ℕ) : sq8DnR v = squareDn 8 v := by
  rw [sq8DnR, sq4DnR_eq, sq4DnR_eq, squareDn_squareDn]

theorem sqUpR_eq (v : ℕ) : sqUpR v = squareUp 1 v := by
  rw [leanSphincs.Rom.squareUp_succ, squareUp_zero, sqUpR, mulUpR_eq]

theorem sq2UpR_eq (v : ℕ) : sq2UpR v = squareUp 2 v := by
  rw [sq2UpR, sqUpR_eq, sqUpR_eq, squareUp_squareUp]

theorem sq4UpR_eq (v : ℕ) : sq4UpR v = squareUp 4 v := by
  rw [sq4UpR, sq2UpR_eq, sq2UpR_eq, squareUp_squareUp]

theorem sq8UpR_eq (v : ℕ) : sq8UpR v = squareUp 8 v := by
  rw [sq8UpR, sq4UpR_eq, sq4UpR_eq, squareUp_squareUp]

/-- `taylorDn`, kernel-tuned: `n` steps of `(t, acc) ↦ (⌊t y / (2^128 k)⌋, acc + t)`, with `k` counting up from
the given divisor; `taylorDnR y 20 1 2^128 0 = taylorDn 20 y 2^128 0` (`taylorDnR_eq`). -/
noncomputable def taylorDnR (y n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ ih k t acc => ih (Nat.add k 1) (Nat.div (Nat.mul t y) (Nat.mul Fx k)) (Nat.add acc t)) n

theorem taylorDnR_eq (y : ℕ) : ∀ n k t acc, k + n = 21 → taylorDnR y n k t acc = taylorDn n y t acc
  | 0, _, _, _, _ => rfl
  | n + 1, k, t, acc, h => by
    have hk : k = 20 - n := by omega
    show taylorDnR y n (k + 1) (t * y / (Fx * k)) (acc + t) = taylorDn n y (mulDn t y / (20 - n)) (acc + t)
    rw [taylorDnR_eq y n _ _ _ (by omega), mulDn, Nat.div_div_eq_div_mul, hk]

/-- `⌈⌈a / F⌉ / k⌉ = ⌈a / (F k)⌉`. -/
theorem ceil_div_ceil_div (a F k : ℕ) (hF : 0 < F) (hk : 0 < k) :
    ((a + F - 1) / F + k - 1) / k = (a + (F * k - 1)) / (F * k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : (a + F - 1) / F + (j + 1) - 1 = (a + F - 1 + j * F) / F := by
    rw [Nat.add_mul_div_right _ _ hF]
    generalize (a + F - 1) / F = d
    omega
  rw [h1, Nat.div_div_eq_div_mul]
  congr 1
  rw [Nat.mul_succ, Nat.mul_comm F j]
  omega

/-- `taylorUp`, kernel-tuned: `n` steps of `(t, acc) ↦ (⌈t y / (2^128 k)⌉, acc + t)`, with `k` counting up from the
given divisor, then `acc + 2t`; `taylorUpR y 20 1 2^128 0 = taylorUp 20 y 2^128 0` (`taylorUpR_eq`). -/
noncomputable def taylorUpR (y n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ t acc => Nat.add acc (Nat.mul 2 t))
    (fun _ ih k t acc => ih (Nat.add k 1)
      (Nat.div (Nat.add (Nat.mul t y) (Nat.sub (Nat.mul Fx k) 1)) (Nat.mul Fx k)) (Nat.add acc t)) n

theorem taylorUpR_eq (y : ℕ) :
    ∀ n k t acc, 0 < k → k + n = 21 → taylorUpR y n k t acc = taylorUp n y t acc
  | 0, _, _, _, _, _ => rfl
  | n + 1, k, t, acc, hk0, h => by
    have hk : k = 20 - n := by omega
    show taylorUpR y n (k + 1) ((t * y + (Fx * k - 1)) / (Fx * k)) (acc + t) =
      taylorUp n y ((mulUp t y + (20 - n) - 1) / (20 - n)) (acc + t)
    rw [taylorUpR_eq y n _ _ _ (by omega) (by omega), mulUp, ← hk,
      ceil_div_ceil_div _ _ _ (by rw [Fx]; exact Nat.two_pow_pos 128) hk0]

/-- The leaf of `expDnR` with `k` halvings: the Taylor sum at `⌊x / 2^k⌋`, before the squarings. -/
noncomputable def leafDnR (x k : ℕ) : ℕ := taylorDnR (Nat.shiftRight x k) 20 1 Fx 0

/-- The leaf of `expUpR` with `k` halvings: the Taylor sum at `⌈x / 2^k⌉`, before the squarings. -/
noncomputable def leafUpR (x k : ℕ) : ℕ := taylorUpR (Nat.shiftRight (Nat.add x (2 ^ k - 1)) k) 20 1 Fx 0

theorem expDn_eq_leaf (x k : ℕ) (h : halvings x = k) (v : ℕ) (hv : v = squareDn k (leafDnR x k)) :
    v = expDn x := by
  rw [hv]
  show _ = squareDn (halvings x) (taylorDn 20 (x / 2 ^ halvings x) Fx 0)
  rw [h, leafDnR, taylorDnR_eq _ 20 1 _ _ rfl, show Nat.shiftRight x k = x >>> k from rfl,
    Nat.shiftRight_eq_div_pow]

theorem expUp_eq_leaf (x k : ℕ) (h : halvings x = k) (v : ℕ) (hv : v = squareUp k (leafUpR x k)) :
    v = expUp x := by
  have hx : x + 2 ^ k - 1 = x + (2 ^ k - 1) := by
    have := Nat.one_le_two_pow (n := k)
    omega
  rw [hv]
  show _ = squareUp (halvings x) (taylorUp 20 ((x + 2 ^ halvings x - 1) / 2 ^ halvings x) Fx 0)
  rw [h, leafUpR, taylorUpR_eq _ 20 1 _ _ Nat.one_pos rfl, hx,
    show Nat.shiftRight (Nat.add x (2 ^ k - 1)) k = (x + (2 ^ k - 1)) >>> k from rfl, Nat.shiftRight_eq_div_pow]

/-- `e^x` rounded down, kernel-tuned (`expDnR_eq`, for `x ≤ 2^136`): the leaf with `halvings x` halvings, found by
comparisons with `2^122, …, 2^135`, then the squarings. -/
noncomputable def expDnR (x : ℕ) : ℕ :=
  cond (Nat.ble x (2 ^ 129))
    (cond (Nat.ble x (2 ^ 125))
       (cond (Nat.ble x (2 ^ 123))
          (cond (Nat.ble x (2 ^ 122))
             (leafDnR x 0)
             (sqDnR <| leafDnR x 1))
          (cond (Nat.ble x (2 ^ 124))
             (sq2DnR <| leafDnR x 2)
             (sq2DnR <| sqDnR <| leafDnR x 3)))
       (cond (Nat.ble x (2 ^ 127))
          (cond (Nat.ble x (2 ^ 126))
             (sq4DnR <| leafDnR x 4)
             (sq4DnR <| sqDnR <| leafDnR x 5))
          (cond (Nat.ble x (2 ^ 128))
             (sq4DnR <| sq2DnR <| leafDnR x 6)
             (sq4DnR <| sq2DnR <| sqDnR <| leafDnR x 7))))
    (cond (Nat.ble x (2 ^ 133))
       (cond (Nat.ble x (2 ^ 131))
          (cond (Nat.ble x (2 ^ 130))
             (sq8DnR <| leafDnR x 8)
             (sq8DnR <| sqDnR <| leafDnR x 9))
          (cond (Nat.ble x (2 ^ 132))
             (sq8DnR <| sq2DnR <| leafDnR x 10)
             (sq8DnR <| sq2DnR <| sqDnR <| leafDnR x 11)))
       (cond (Nat.ble x (2 ^ 135))
          (cond (Nat.ble x (2 ^ 134))
             (sq8DnR <| sq4DnR <| leafDnR x 12)
             (sq8DnR <| sq4DnR <| sqDnR <| leafDnR x 13))
          (sq8DnR <| sq4DnR <| sq2DnR <| leafDnR x 14)))

/-- `e^x` rounded up, kernel-tuned (`expUpR_eq`, for `x ≤ 2^136`). -/
noncomputable def expUpR (x : ℕ) : ℕ :=
  cond (Nat.ble x (2 ^ 129))
    (cond (Nat.ble x (2 ^ 125))
       (cond (Nat.ble x (2 ^ 123))
          (cond (Nat.ble x (2 ^ 122))
             (leafUpR x 0)
             (sqUpR <| leafUpR x 1))
          (cond (Nat.ble x (2 ^ 124))
             (sq2UpR <| leafUpR x 2)
             (sq2UpR <| sqUpR <| leafUpR x 3)))
       (cond (Nat.ble x (2 ^ 127))
          (cond (Nat.ble x (2 ^ 126))
             (sq4UpR <| leafUpR x 4)
             (sq4UpR <| sqUpR <| leafUpR x 5))
          (cond (Nat.ble x (2 ^ 128))
             (sq4UpR <| sq2UpR <| leafUpR x 6)
             (sq4UpR <| sq2UpR <| sqUpR <| leafUpR x 7))))
    (cond (Nat.ble x (2 ^ 133))
       (cond (Nat.ble x (2 ^ 131))
          (cond (Nat.ble x (2 ^ 130))
             (sq8UpR <| leafUpR x 8)
             (sq8UpR <| sqUpR <| leafUpR x 9))
          (cond (Nat.ble x (2 ^ 132))
             (sq8UpR <| sq2UpR <| leafUpR x 10)
             (sq8UpR <| sq2UpR <| sqUpR <| leafUpR x 11)))
       (cond (Nat.ble x (2 ^ 135))
          (cond (Nat.ble x (2 ^ 134))
             (sq8UpR <| sq4UpR <| leafUpR x 12)
             (sq8UpR <| sq4UpR <| sqUpR <| leafUpR x 13))
          (sq8UpR <| sq4UpR <| sq2UpR <| leafUpR x 14)))

theorem expDnR_eq (x : ℕ) (hx : x ≤ 2 ^ 136) : expDnR x = expDn x := by
  unfold expDnR
  exact
    cond_ble_eq
      (fun h7 =>
        cond_ble_eq
          (fun h3 =>
            cond_ble_eq
              (fun h1 =>
                cond_ble_eq
                  (fun h0 =>
                    expDn_eq_leaf x 0 (halvings_eq_zero x h0) _ rfl)
                  (fun h0 =>
                    expDn_eq_leaf x 1 (halvings_eq 1 x 122 123 rfl rfl (Nat.lt_of_not_le h0) h1) _
                      (by rw [sqDnR_eq])))
              (fun h1 =>
                cond_ble_eq
                  (fun h2 =>
                    expDn_eq_leaf x 2 (halvings_eq 2 x 123 124 rfl rfl (Nat.lt_of_not_le h1) h2) _
                      (by rw [sq2DnR_eq]))
                  (fun h2 =>
                    expDn_eq_leaf x 3 (halvings_eq 3 x 124 125 rfl rfl (Nat.lt_of_not_le h2) h3) _
                      (by simp only [sq2DnR_eq, sqDnR_eq, squareDn_squareDn, Nat.reduceAdd]))))
          (fun h3 =>
            cond_ble_eq
              (fun h5 =>
                cond_ble_eq
                  (fun h4 =>
                    expDn_eq_leaf x 4 (halvings_eq 4 x 125 126 rfl rfl (Nat.lt_of_not_le h3) h4) _
                      (by rw [sq4DnR_eq]))
                  (fun h4 =>
                    expDn_eq_leaf x 5 (halvings_eq 5 x 126 127 rfl rfl (Nat.lt_of_not_le h4) h5) _
                      (by simp only [sq4DnR_eq, sqDnR_eq, squareDn_squareDn, Nat.reduceAdd])))
              (fun h5 =>
                cond_ble_eq
                  (fun h6 =>
                    expDn_eq_leaf x 6 (halvings_eq 6 x 127 128 rfl rfl (Nat.lt_of_not_le h5) h6) _
                      (by simp only [sq4DnR_eq, sq2DnR_eq, squareDn_squareDn, Nat.reduceAdd]))
                  (fun h6 =>
                    expDn_eq_leaf x 7 (halvings_eq 7 x 128 129 rfl rfl (Nat.lt_of_not_le h6) h7) _
                      (by simp only [sq4DnR_eq, sq2DnR_eq, sqDnR_eq, squareDn_squareDn, Nat.reduceAdd])))))
      (fun h7 =>
        cond_ble_eq
          (fun h11 =>
            cond_ble_eq
              (fun h9 =>
                cond_ble_eq
                  (fun h8 =>
                    expDn_eq_leaf x 8 (halvings_eq 8 x 129 130 rfl rfl (Nat.lt_of_not_le h7) h8) _
                      (by rw [sq8DnR_eq]))
                  (fun h8 =>
                    expDn_eq_leaf x 9 (halvings_eq 9 x 130 131 rfl rfl (Nat.lt_of_not_le h8) h9) _
                      (by simp only [sq8DnR_eq, sqDnR_eq, squareDn_squareDn, Nat.reduceAdd])))
              (fun h9 =>
                cond_ble_eq
                  (fun h10 =>
                    expDn_eq_leaf x 10 (halvings_eq 10 x 131 132 rfl rfl (Nat.lt_of_not_le h9) h10) _
                      (by simp only [sq8DnR_eq, sq2DnR_eq, squareDn_squareDn, Nat.reduceAdd]))
                  (fun h10 =>
                    expDn_eq_leaf x 11 (halvings_eq 11 x 132 133 rfl rfl (Nat.lt_of_not_le h10) h11) _
                      (by simp only [sq8DnR_eq, sq2DnR_eq, sqDnR_eq, squareDn_squareDn, Nat.reduceAdd]))))
          (fun h11 =>
            cond_ble_eq
              (fun h13 =>
                cond_ble_eq
                  (fun h12 =>
                    expDn_eq_leaf x 12 (halvings_eq 12 x 133 134 rfl rfl (Nat.lt_of_not_le h11) h12) _
                      (by simp only [sq8DnR_eq, sq4DnR_eq, squareDn_squareDn, Nat.reduceAdd]))
                  (fun h12 =>
                    expDn_eq_leaf x 13 (halvings_eq 13 x 134 135 rfl rfl (Nat.lt_of_not_le h12) h13) _
                      (by simp only [sq8DnR_eq, sq4DnR_eq, sqDnR_eq, squareDn_squareDn, Nat.reduceAdd])))
              (fun h13 =>
                expDn_eq_leaf x 14 (halvings_eq 14 x 135 136 rfl rfl (Nat.lt_of_not_le h13) hx) _
                  (by simp only [sq8DnR_eq, sq4DnR_eq, sq2DnR_eq, squareDn_squareDn, Nat.reduceAdd]))))

theorem expUpR_eq (x : ℕ) (hx : x ≤ 2 ^ 136) : expUpR x = expUp x := by
  unfold expUpR
  exact
    cond_ble_eq
      (fun h7 =>
        cond_ble_eq
          (fun h3 =>
            cond_ble_eq
              (fun h1 =>
                cond_ble_eq
                  (fun h0 =>
                    expUp_eq_leaf x 0 (halvings_eq_zero x h0) _ rfl)
                  (fun h0 =>
                    expUp_eq_leaf x 1 (halvings_eq 1 x 122 123 rfl rfl (Nat.lt_of_not_le h0) h1) _
                      (by rw [sqUpR_eq])))
              (fun h1 =>
                cond_ble_eq
                  (fun h2 =>
                    expUp_eq_leaf x 2 (halvings_eq 2 x 123 124 rfl rfl (Nat.lt_of_not_le h1) h2) _
                      (by rw [sq2UpR_eq]))
                  (fun h2 =>
                    expUp_eq_leaf x 3 (halvings_eq 3 x 124 125 rfl rfl (Nat.lt_of_not_le h2) h3) _
                      (by simp only [sq2UpR_eq, sqUpR_eq, squareUp_squareUp, Nat.reduceAdd]))))
          (fun h3 =>
            cond_ble_eq
              (fun h5 =>
                cond_ble_eq
                  (fun h4 =>
                    expUp_eq_leaf x 4 (halvings_eq 4 x 125 126 rfl rfl (Nat.lt_of_not_le h3) h4) _
                      (by rw [sq4UpR_eq]))
                  (fun h4 =>
                    expUp_eq_leaf x 5 (halvings_eq 5 x 126 127 rfl rfl (Nat.lt_of_not_le h4) h5) _
                      (by simp only [sq4UpR_eq, sqUpR_eq, squareUp_squareUp, Nat.reduceAdd])))
              (fun h5 =>
                cond_ble_eq
                  (fun h6 =>
                    expUp_eq_leaf x 6 (halvings_eq 6 x 127 128 rfl rfl (Nat.lt_of_not_le h5) h6) _
                      (by simp only [sq4UpR_eq, sq2UpR_eq, squareUp_squareUp, Nat.reduceAdd]))
                  (fun h6 =>
                    expUp_eq_leaf x 7 (halvings_eq 7 x 128 129 rfl rfl (Nat.lt_of_not_le h6) h7) _
                      (by simp only [sq4UpR_eq, sq2UpR_eq, sqUpR_eq, squareUp_squareUp, Nat.reduceAdd])))))
      (fun h7 =>
        cond_ble_eq
          (fun h11 =>
            cond_ble_eq
              (fun h9 =>
                cond_ble_eq
                  (fun h8 =>
                    expUp_eq_leaf x 8 (halvings_eq 8 x 129 130 rfl rfl (Nat.lt_of_not_le h7) h8) _
                      (by rw [sq8UpR_eq]))
                  (fun h8 =>
                    expUp_eq_leaf x 9 (halvings_eq 9 x 130 131 rfl rfl (Nat.lt_of_not_le h8) h9) _
                      (by simp only [sq8UpR_eq, sqUpR_eq, squareUp_squareUp, Nat.reduceAdd])))
              (fun h9 =>
                cond_ble_eq
                  (fun h10 =>
                    expUp_eq_leaf x 10 (halvings_eq 10 x 131 132 rfl rfl (Nat.lt_of_not_le h9) h10) _
                      (by simp only [sq8UpR_eq, sq2UpR_eq, squareUp_squareUp, Nat.reduceAdd]))
                  (fun h10 =>
                    expUp_eq_leaf x 11 (halvings_eq 11 x 132 133 rfl rfl (Nat.lt_of_not_le h10) h11) _
                      (by simp only [sq8UpR_eq, sq2UpR_eq, sqUpR_eq, squareUp_squareUp, Nat.reduceAdd]))))
          (fun h11 =>
            cond_ble_eq
              (fun h13 =>
                cond_ble_eq
                  (fun h12 =>
                    expUp_eq_leaf x 12 (halvings_eq 12 x 133 134 rfl rfl (Nat.lt_of_not_le h11) h12) _
                      (by simp only [sq8UpR_eq, sq4UpR_eq, squareUp_squareUp, Nat.reduceAdd]))
                  (fun h12 =>
                    expUp_eq_leaf x 13 (halvings_eq 13 x 134 135 rfl rfl (Nat.lt_of_not_le h12) h13) _
                      (by simp only [sq8UpR_eq, sq4UpR_eq, sqUpR_eq, squareUp_squareUp, Nat.reduceAdd])))
              (fun h13 =>
                expUp_eq_leaf x 14 (halvings_eq 14 x 135 136 rfl rfl (Nat.lt_of_not_le h13) hx) _
                  (by simp only [sq8UpR_eq, sq4UpR_eq, sq2UpR_eq, squareUp_squareUp, Nat.reduceAdd]))))

theorem two_pow_136 : (2 : ℕ) ^ 136 = 256 * Fx := by
  rw [Fx]

/-- `expNegDn`, kernel-tuned: `0` from `x ≥ 2^136` (that is `256` at scale `2^128`), else `2^256 / expUpR x`. -/
noncomputable def expNegDnR (x : ℕ) : ℕ := cond (Nat.ble (2 ^ 136) x) 0 (Nat.div (Nat.mul Fx Fx) (expUpR x))

theorem expNegDnR_eq (x : ℕ) : expNegDnR x = expNegDn x := by
  rw [expNegDnR, cond_ble, expNegDn, two_pow_136]
  split_ifs with h
  · rfl
  · rw [expUpR_eq x (by rw [two_pow_136]; omega)]
    rfl

/-- `⌈2^256 / e⌉`, the division of `expNegUp`. -/
def divUpFxR (e : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add (Nat.mul Fx Fx) e) 1) e

/-- `expNegUp`, kernel-tuned: `1` from `x ≥ 2^136`, else `⌈2^256 / expDnR x⌉`. -/
noncomputable def expNegUpR (x : ℕ) : ℕ := cond (Nat.ble (2 ^ 136) x) 1 (divUpFxR (expDnR x))

theorem expNegUpR_eq (x : ℕ) : expNegUpR x = expNegUp x := by
  rw [expNegUpR, cond_ble, expNegUp, two_pow_136]
  split_ifs with h
  · rfl
  · rw [expDnR_eq x (by rw [two_pow_136]; omega)]
    rfl

/-! ## `κ` and `m` -/

/-- `κ⁺ = max(κ, 0)` in `ℕ`, `κ = min(2 − c, ½) − ε` at scale `2^128`: a truncated subtraction (`kappaR_eq`), `0`
exactly when `κ ≤ 0` (`kappaFx_nonpos_iff`). -/
def kappaR (c : ℕ) : ℕ := Nat.sub (minR (Nat.sub (2 * Fx) c) (Fx / 2)) 256

theorem kappaR_eq (c : ℕ) : (kappaFx c).toNat = kappaR c := by
  have he : ((epsFx : ℕ) : ℤ) = 256 := by
    rw [epsFx]
    norm_num
  unfold kappaFx kappaR
  rw [minR_eq, he, Nat.sub_eq, Nat.sub_eq]
  generalize Fx = F
  omega

/-- An integer is `≤ 0` exactly when its `toNat` is `0` (by cases, without `Classical.choice`). -/
theorem int_nonpos_iff_toNat_eq_zero (k : ℤ) : k ≤ 0 ↔ k.toNat = 0 := by
  cases k with
  | ofNat n => exact Int.ofNat_le.trans Nat.le_zero
  | negSucc n => exact iff_of_true (Int.le_of_lt (Int.negSucc_lt_zero n)) rfl

theorem kappaFx_nonpos_iff (c : ℕ) : kappaFx c ≤ 0 ↔ kappaR c = 0 := by
  rw [← kappaR_eq]
  exact int_nonpos_iff_toNat_eq_zero _

/-- `mFx`, with `κ` in `ℕ` (`kappaR`). -/
def mFxR (up : Bool) (c : ℕ) : ℕ :=
  let k := kappaR c
  if k = 0 then 0 else
    let branch := if c = 0 then Fx
      else if up then divUp (2 * Fx - c - epsFx) (17 * c) else divDn (2 * Fx - c - epsFx) (17 * c)
    min (if up then (Fx + 1260) / 1261 else Fx / 1261)
      (min branch (if up then (k + 34) / 35 else k / 35))

theorem mFxR_eq (up : Bool) (c : ℕ) : mFxR up c = mFx up c := by
  unfold mFxR mFx
  simp only [kappaFx_nonpos_iff, kappaR_eq]

/-- `mPos`, kernel-tuned. -/
noncomputable def mPosR (c : ℕ) : Bool := Nat.beq (kappaR c) 0 || Nat.blt 0 (mFxR false c)

theorem mPosR_eq (c : ℕ) : mPosR c = mPos c := by
  simp only [mPosR, mPos, nat_beq_eq_decide, nat_blt_eq_decide, mFxR_eq, kappaFx_nonpos_iff]

/-! ## `φ_ε` and its slope at one cell -/

/-- `P(u) = (1 − u)e^{−(1+ε)u}` rounded down: the part of `S⁻` that does not depend on the cell. -/
noncomputable def pDnR (u : ℕ) : ℕ := mulDnR (Nat.sub Fx u) (expNegDnR (mulUpR (Fx + epsFx) u))

/-- `hDn` from `m = mFx false c` and `κ⁺`, kernel-tuned. -/
noncomputable def hDnGoR (m k u : ℕ) : ℕ :=
  cond (Nat.beq m 0) 0 (mulDnR m (Nat.sub Fx (expNegUpR (divDn (mulDnR k u) m))))

theorem hDnGoR_eq (c u : ℕ) : hDnGoR (mFxR false c) (kappaR c) u = hDn c u := by
  rw [hDnGoR, cond_beq, hDn, mFxR_eq, ← kappaR_eq, expNegUpR_eq]
  rfl

/-- `phiUp c u` from `P = pDnR u` (`phiUpR_eq`), kernel-tuned. -/
noncomputable def phiUpR (P c u : ℕ) : ℕ :=
  Nat.sub Fx (mulDnR (minR P (expNegDnR (ccuUp c u))) (Nat.add Fx (hDnGoR (mFxR false c) (kappaR c) u)))

theorem phiUpR_eq (c u : ℕ) : phiUpR (pDnR u) c u = phiUp c u := by
  rw [phiUpR, hDnGoR_eq, minR_eq, expNegDnR_eq, pDnR, expNegDnR_eq, mulUpR_eq]
  rfl

/-- `−P′(u₀) = (2 + ε − (1+ε)u₀)e^{−(1+ε)u₀}` rounded up: the part of `dphiUp` that does not depend on the cell. -/
noncomputable def negPR (u0 : ℕ) : ℕ :=
  mulUpR (Nat.sub (2 * Fx + epsFx) (mulDnR (Fx + epsFx) u0)) (expNegUpR (mulDnR (Fx + epsFx) u0))

/-- `hUp` from `m = mFx true c` and `κ⁺`, kernel-tuned. -/
noncomputable def hUpGoR (m k u : ℕ) : ℕ :=
  cond (Nat.beq m 0) 0 (mulUpR m (Nat.sub Fx (expNegDnR (divUp (mulUpR k u) m))))

theorem hUpGoR_eq (c u : ℕ) : hUpGoR (mFxR true c) (kappaR c) u = hUp c u := by
  rw [hUpGoR, cond_beq, hUp, mFxR_eq, ← kappaR_eq, expNegDnR_eq, mulUpR_eq, mulUpR_eq]
  rfl

/-- The gain term of `dphiUp`, `S⁻(u₁) κ e^{−κu₁/m}` rounded down (`0` if `m = 0`), from `P₁ = pDnR u₁`. -/
noncomputable def gainR (m k P1 c u1 : ℕ) : ℕ :=
  cond (Nat.beq m 0) 0
    (mulDnR (mulDnR (minR P1 (expNegDnR (ccuUp c u1))) k) (expNegDnR (divUp (mulUpR k u1) m)))

/-- `dphiUp c u₀ u₁` from `negP = negPR u₀` and `P₁ = pDnR u₁` (`dphiUpR_eq`), kernel-tuned. -/
noncomputable def dphiUpR (negP P1 c u0 u1 : ℕ) : ℕ :=
  Nat.sub
    (mulUpR (maxR negP (mulUpR ((c * (2 ^ 248 + c) + 2 ^ 248 - 1) / 2 ^ 248) (expNegUpR (ccuDn c u0))))
      (Nat.add Fx (hUpGoR (mFxR true c) (kappaR c) u1)))
    (gainR (mFxR false c) (kappaR c) P1 c u1)

theorem dphiUpR_eq (c u0 u1 : ℕ) : dphiUpR (negPR u0) (pDnR u1) c u0 u1 = dphiUp c u0 u1 := by
  rw [dphiUpR, hUpGoR_eq, gainR, cond_beq, maxR_eq, negPR, pDnR, dphiUp]
  simp only [mulUpR_eq, mulDnR_eq, minR_eq, expNegUpR_eq, expNegDnR_eq, mFxR_eq, ← kappaR_eq, sminusDn]
  rfl

/-! ## The sums over the cells -/

/-- `acc + Σ_k Q_k φ_ε(top_k·sh, u)` rounded up as in `FUp`, from `P = pDnR u`; each partial sum is evaluated before
the next cell. -/
noncomputable def fSumR (sh P u : ℕ) (cells : List (ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun c _ ih acc => fz (Nat.add acc (mulUpR c.2 (phiUpR P (Nat.mul c.1 sh) u))) ih) cells

theorem fSumR_eq (sh u : ℕ) : ∀ cells acc,
    fSumR sh (pDnR u) u cells acc = acc + (cells.map fun c => mulUp c.2 (phiUp (c.1 * sh) u)).sum
  | [], acc => by simp [fSumR]
  | c :: cs, acc => by
    show fz _ (fun a => fSumR sh (pDnR u) u cs a) = _
    rw [fz_eq, fSumR_eq sh u cs, List.map_cons, List.sum_cons]
    show acc + mulUpR c.2 (phiUpR (pDnR u) (c.1 * sh) u) + _ = _
    rw [mulUpR_eq, phiUpR_eq]
    omega

/-- `acc + Σ_k Q_k dphiUp(top_k·sh, u₀, u₁)` rounded up as in `DUp`, from `negP = negPR u₀` and `P₁ = pDnR u₁`. -/
noncomputable def dSumR (sh negP P1 u0 u1 : ℕ) (cells : List (ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun c _ ih acc => fz (Nat.add acc (mulUpR c.2 (dphiUpR negP P1 (Nat.mul c.1 sh) u0 u1))) ih) cells

theorem dSumR_eq (sh u0 u1 : ℕ) : ∀ cells acc,
    dSumR sh (negPR u0) (pDnR u1) u0 u1 cells acc =
      acc + (cells.map fun c => mulUp c.2 (dphiUp (c.1 * sh) u0 u1)).sum
  | [], acc => by simp [dSumR]
  | c :: cs, acc => by
    show fz _ (fun a => dSumR sh (negPR u0) (pDnR u1) u0 u1 cs a) = _
    rw [fz_eq, dSumR_eq sh u0 u1 cs, List.map_cons, List.sum_cons]
    show acc + mulUpR c.2 (dphiUpR (negPR u0) (pDnR u1) (c.1 * sh) u0 u1) + _ = _
    rw [mulUpR_eq, dphiUpR_eq]
    omega

/-- `FUp`, kernel-tuned. -/
noncomputable def FUpR (G : ℕ) (cells : List (ℕ × ℕ)) (T1 u : ℕ) : ℕ :=
  Nat.add (fSumR (2 ^ (128 - G)) (pDnR u) u cells 0) (mulUpR u T1)

theorem FUpR_eq (G : ℕ) (cells : List (ℕ × ℕ)) (T1 u : ℕ) : FUpR G cells T1 u = FUp G cells T1 u := by
  show fSumR _ _ _ _ _ + mulUpR u T1 = _
  rw [fSumR_eq, mulUpR_eq, FUp, Nat.zero_add]

/-- `DUp`, kernel-tuned. -/
noncomputable def DUpR (G : ℕ) (cells : List (ℕ × ℕ)) (T1 u0 u1 : ℕ) : ℕ :=
  Nat.add (dSumR (2 ^ (128 - G)) (negPR u0) (pDnR u1) u0 u1 cells 0) T1

theorem DUpR_eq (G : ℕ) (cells : List (ℕ × ℕ)) (T1 u0 u1 : ℕ) : DUpR G cells T1 u0 u1 = DUp G cells T1 u0 u1 := by
  show dSumR _ _ _ _ _ _ _ + T1 = _
  rw [dSumR_eq, DUp, Nat.zero_add]

/-! ## The interval checks -/

/-- `intervalOk`, kernel-tuned. -/
noncomputable def intervalOkR (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 u0 u1 : ℕ) : Bool :=
  let A0 := FUpR G cells T1 u0 - mulDn tau (phi0Lo u0)
  decide (A0 ≤ targetDn tau u0) && decide (A0 + mulUp (u1 - u0) (DUpR G cells T1 u0 u1) ≤ targetDn tau u1) &&
    decide (0 < targetDn tau u1)

theorem intervalOkR_eq (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 u0 u1 : ℕ) :
    intervalOkR G cells tau T1 u0 u1 = intervalOk G cells tau T1 u0 u1 := by
  rw [intervalOkR, intervalOk, FUpR_eq, DUpR_eq]

/-- `intervalsWalk`, kernel-tuned. -/
noncomputable def intervalsWalkR (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 : ℕ) : List ℕ → Bool
  | e0 :: e1 :: rest =>
      decide (e0 < e1) && intervalOkR G cells tau T1 (e0 * 2 ^ 88) (e1 * 2 ^ 88) &&
        intervalsWalkR G cells tau T1 (e1 :: rest)
  | _ => true

theorem intervalsWalkR_eq (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 : ℕ) :
    ∀ ivs, intervalsWalkR G cells tau T1 ivs = intervalsWalk G cells tau T1 ivs
  | [] => rfl
  | [_] => rfl
  | e0 :: e1 :: rest => by
    rw [intervalsWalkR, intervalsWalk, intervalOkR_eq, intervalsWalkR_eq G cells tau T1 (e1 :: rest)]

/-! ## Splitting the interval checks -/

/-- The conditions of `intervalsOk` other than the walk: the first endpoint `≤ 812ν`, the last `≥ ½`, all `≤ 1`,
and `mPos` at every cell top. -/
def ivsFrameOk (G : ℕ) (cells : List (ℕ × ℕ)) (ivs : List ℕ) : Bool :=
  match ivs.head?, ivs.getLast? with
  | some e0, some el =>
      decide (e0 * 2 ^ 144 ≤ 812 * 2 ^ 40) && decide (2 ^ 39 ≤ el) && ivs.all (fun e => decide (e ≤ 2 ^ 40)) &&
        cells.all (fun c => mPos (c.1 * 2 ^ (128 - G)))
  | _, _ => false

theorem intervalsOk_eq_frame (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 : ℕ) (ivs : List ℕ) :
    intervalsOk G cells tau T1 ivs = (ivsFrameOk G cells ivs && intervalsWalk G cells tau T1 ivs) := by
  unfold intervalsOk ivsFrameOk
  generalize ivs.head? = a, ivs.getLast? = b
  cases a <;> cases b <;> simp

/-- `ivsFrameOk`, kernel-tuned (`mPosR`). -/
noncomputable def ivsFrameOkR (G : ℕ) (cells : List (ℕ × ℕ)) (ivs : List ℕ) : Bool :=
  match ivs.head?, ivs.getLast? with
  | some e0, some el =>
      decide (e0 * 2 ^ 144 ≤ 812 * 2 ^ 40) && decide (2 ^ 39 ≤ el) && ivs.all (fun e => decide (e ≤ 2 ^ 40)) &&
        cells.all (fun c => mPosR (c.1 * 2 ^ (128 - G)))
  | _, _ => false

theorem ivsFrameOkR_eq (G : ℕ) (cells : List (ℕ × ℕ)) (ivs : List ℕ) :
    ivsFrameOkR G cells ivs = ivsFrameOk G cells ivs := by
  unfold ivsFrameOkR ivsFrameOk
  simp only [mPosR_eq]

/-- Blocks of endpoints joined at shared end points: every block but the last loses its last endpoint, which is the
first endpoint of the next block (`ivsChained`). -/
def ivsJoin : List (List ℕ) → List ℕ
  | [] => []
  | [b] => b
  | b :: c :: bs => b.dropLast ++ ivsJoin (c :: bs)

/-- Every block is nonempty and ends at the first endpoint of the next. -/
def ivsChained : List (List ℕ) → Bool
  | [] => true
  | [b] => !b.isEmpty
  | b :: c :: bs => !b.isEmpty && b.getLast? == c.head? && ivsChained (c :: bs)

/-- The walk over `a ++ e :: r` is the walk over `a ++ [e]` and the walk over `e :: r`. -/
theorem intervalsWalk_append (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 e : ℕ) (r : List ℕ) :
    ∀ a, intervalsWalk G cells tau T1 (a ++ e :: r) =
      (intervalsWalk G cells tau T1 (a ++ [e]) && intervalsWalk G cells tau T1 (e :: r))
  | [] => by simp [intervalsWalk]
  | [x] => by simp [intervalsWalk, Bool.and_assoc]
  | x :: y :: a => by
    have ih := intervalsWalk_append G cells tau T1 e r (y :: a)
    simp only [List.cons_append] at ih ⊢
    rw [intervalsWalk, intervalsWalk, ih]
    simp only [Bool.and_assoc]

theorem ivsChained_cons_cons {b c : List ℕ} {bs : List (List ℕ)} (h : ivsChained (b :: c :: bs) = true) :
    b ≠ [] ∧ b.getLast? = c.head? ∧ ivsChained (c :: bs) = true := by
  simp [ivsChained] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The joined blocks start where the first block starts. -/
theorem ivsJoin_head? : ∀ (bs : List (List ℕ)) (b : List ℕ), ivsChained (b :: bs) = true →
    (ivsJoin (b :: bs)).head? = b.head?
  | [], _, _ => rfl
  | c :: bs, b, h => by
    obtain ⟨hb, hbc, h'⟩ := ivsChained_cons_cons h
    rw [ivsJoin]
    match b, hb with
    | [x], _ => simp [← hbc, ivsJoin_head? bs c h']
    | x :: y :: ys, _ => simp

/-- **The walk over joined blocks** is the walk over each block. -/
theorem intervalsWalk_ivsJoin (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 : ℕ) :
    ∀ bs, ivsChained bs = true →
      intervalsWalk G cells tau T1 (ivsJoin bs) = bs.all (intervalsWalk G cells tau T1)
  | [], _ => rfl
  | [b], _ => by simp [ivsJoin]
  | b :: c :: bs, h => by
    obtain ⟨hb, hbc, h'⟩ := ivsChained_cons_cons h
    have he : b.getLast? = some (b.getLast hb) := List.getLast?_eq_some_getLast hb
    generalize hE : b.getLast hb = e at he
    have hj : (ivsJoin (c :: bs)).head? = some e := by rw [ivsJoin_head? bs c h', ← hbc, he]
    obtain ⟨r, hr⟩ : ∃ r, ivsJoin (c :: bs) = e :: r := by
      cases hh : ivsJoin (c :: bs) with
      | nil => simp [hh] at hj
      | cons e' r =>
        rw [hh, List.head?_cons, Option.some.injEq] at hj
        exact ⟨r, by rw [hj]⟩
    have hbe : b.dropLast ++ [e] = b := by
      rw [← hE]
      exact List.dropLast_concat_getLast hb
    rw [ivsJoin, hr, intervalsWalk_append, hbe, ← hr, intervalsWalk_ivsJoin G cells tau T1 (c :: bs) h']
    simp only [List.all_cons]

end leanSphincs.Rom.LoadLaw
