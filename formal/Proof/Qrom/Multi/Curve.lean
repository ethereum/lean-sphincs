module

public import Proof.Qrom.Parallel.Curve
public import Proof.Qrom.Multi.Price

@[expose] public section

/-!
# Multi-user QROM curve

Scalar arithmetic only. `rawAt p n B P q d` is the squared amplitude ledger for `n` keys, `B`
signing attempts in total, `P`-wide layers, depth `q` and a forecast price `d`; `rawAt_eq` regroups
it as `(q √P α + √(P q L x) + β)²`. Only the 256-bit seed search and the exceptional floors carry
the number of users. `raw` and `curve` evaluate it at the certified price `certPrice`;
`forecast_le_curve` compares with the exact forecast minimum `forecastPrice`.
-/

namespace leanSphincs.QuantumGame.Multi

open Spec Stopped Curves
open scoped ENNReal

/-- Signing allowances: one cap shared by all keys, or one per key. -/
inductive Policy where
  | shared
  | perUser
deriving DecidableEq

def cap (p : Profile) (n : ℕ) : Policy → ℕ
  | .shared => p.limit
  | .perUser => n * p.limit

/-- The four evaluated populations `2^10, 2^20, 2^30, 2^40`. -/
def users (k : Fin 4) : ℕ := 2 ^ (10 * (k.val + 1))

/-- Signing attempts that can actually be served: `t = min B (n s)`. -/
def attempts (p : Profile) (n B : ℕ) : ℕ := min B (n * p.limit)

/-- Unordered pairs of keys, `C = n choose 2`. -/
def pairCount (n : ℕ) : ℕ := n.choose 2

/-- Honest reads `r = t (L + 3 J) + 920`, `J = 2^19`, with one selected verifier. -/
def readCount (p : Profile) (n B : ℕ) : ℕ := attempts p n B * (limit p + 3 * 2^19) + 920

noncomputable section

/-- `f(d) = √(6 (x + d))`, `x = 2^-160`. -/
def freshAmp (d : ℝ≥0∞) : ℝ≥0∞ := (6 * ((2^160)⁻¹ + d)) ^ (2⁻¹ : ℝ)

def keyAmp (n P q : ℕ) : ℝ≥0∞ :=
  ((pairCount n : ℝ≥0∞) / 2^256) ^ (2⁻¹ : ℝ) +
    2 * q * ((P : ℝ≥0∞) * n) ^ (2⁻¹ : ℝ) / 2^128 +
    ((pairCount n : ℝ≥0∞) / 2^160) ^ (2⁻¹ : ℝ) + 2 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2^128

def hiddenAmp (p : Profile) (n B P q : ℕ) : ℝ≥0∞ :=
  2 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2^80 + ((readCount p n B : ℝ≥0∞) / 2^160) ^ (2⁻¹ : ℝ)

/-- `√(P q L x)`, the scan amplitude of the single-key curve. -/
abbrev scanAmp (p : Profile) (P q : ℕ) : ℝ≥0∞ := Parallel.scan p P q

def eventAmp (P q : ℕ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  (q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 4096) * freshAmp d + (2^44)⁻¹

/-- `√(n (c + W + D₀))`. -/
def staticAmp (p : Profile) (n : ℕ) : ℝ≥0∞ :=
  ((n : ℝ≥0∞) * (Parallel.commitment p + Parallel.truncation p)) ^ (2⁻¹ : ℝ)

def rawAt (p : Profile) (n B P q : ℕ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  (keyAmp n P q + hiddenAmp p n B P q + scanAmp p P q + eventAmp P q d + staticAmp p n) ^ 2

/-- Coefficient of `q √P`. -/
def alpha (n : ℕ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  freshAmp d + 2 / 2^80 + 2 * ((n : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 1) / 2^128

/-- Costs independent of width and depth. -/
def beta (p : Profile) (n B : ℕ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  4096 * freshAmp d + (2^44)⁻¹ + ((readCount p n B : ℝ≥0∞) / 2^160) ^ (2⁻¹ : ℝ) +
    staticAmp p n + ((pairCount n : ℝ≥0∞) / 2^256) ^ (2⁻¹ : ℝ) +
    ((pairCount n : ℝ≥0∞) / 2^160) ^ (2⁻¹ : ℝ)

theorem rawAt_def (p : Profile) (n B P q : ℕ) (d : ℝ≥0∞) :
    rawAt p n B P q d =
      (keyAmp n P q + hiddenAmp p n B P q + scanAmp p P q + eventAmp P q d + staticAmp p n) ^ 2 :=
  rfl

theorem rawAt_eq (p : Profile) (n B P q : ℕ) (d : ℝ≥0∞) :
    rawAt p n B P q d =
      (q * ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ) * alpha n d) + scanAmp p P q + beta p n B d) ^ 2 := by
  unfold rawAt keyAmp hiddenAmp eventAmp alpha beta
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  simp only [div_eq_mul_inv]
  ring

theorem rpow_inv_two_mono {a b : ℝ≥0∞} (h : a ≤ b) : a ^ (2⁻¹ : ℝ) ≤ b ^ (2⁻¹ : ℝ) :=
  ENNReal.rpow_le_rpow h (by norm_num)

theorem freshAmp_mono {d d' : ℝ≥0∞} (h : d ≤ d') : freshAmp d ≤ freshAmp d' := by
  unfold freshAmp
  exact rpow_inv_two_mono (by gcongr)

theorem alpha_mono {n n' : ℕ} {d d' : ℝ≥0∞} (hn : n ≤ n') (hd : d ≤ d') :
    alpha n d ≤ alpha n' d' := by
  unfold alpha
  have : (n : ℝ≥0∞) ≤ n' := by exact_mod_cast hn
  gcongr
  exact freshAmp_mono hd

theorem attempts_mono (p : Profile) {n n' B B' : ℕ} (hn : n ≤ n') (hB : B ≤ B') :
    attempts p n B ≤ attempts p n' B' :=
  min_le_min hB (Nat.mul_le_mul_right _ hn)

theorem readCount_mono (p : Profile) {n n' B B' : ℕ} (hn : n ≤ n') (hB : B ≤ B') :
    readCount p n B ≤ readCount p n' B' := by
  unfold readCount
  have := attempts_mono p hn hB
  gcongr

theorem pairCount_mono {n n' : ℕ} (hn : n ≤ n') : pairCount n ≤ pairCount n' :=
  Nat.choose_le_choose 2 hn

theorem beta_mono (p : Profile) {n n' B B' : ℕ} {d d' : ℝ≥0∞} (hn : n ≤ n') (hB : B ≤ B')
    (hd : d ≤ d') : beta p n B d ≤ beta p n' B' d' := by
  have hr : (readCount p n B : ℝ≥0∞) ≤ readCount p n' B' := by
    exact_mod_cast readCount_mono p hn hB
  have hc : (pairCount n : ℝ≥0∞) ≤ pairCount n' := by exact_mod_cast pairCount_mono hn
  have hm : (n : ℝ≥0∞) ≤ n' := by exact_mod_cast hn
  unfold beta staticAmp
  gcongr
  exact freshAmp_mono hd

/-- Work and depth monotonicity of `q √P`: `P q ≤ P' q'` and `q ≤ q'`. -/
theorem depth_root_mono {P q P' q' : ℕ} (hw : P*q ≤ P'*q') (hq : q ≤ q') :
    (q : ℝ≥0∞) * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ (q' : ℝ≥0∞) * (P' : ℝ≥0∞) ^ (2⁻¹ : ℝ) := by
  have hwq : (↑(P*q*q) : ℝ≥0∞) ≤ ↑(P'*q'*q') := by exact_mod_cast Nat.mul_le_mul hw hq
  have hsq (w k : ℕ) : (↑(w*k*k) : ℝ≥0∞) =
      ((k : ℝ≥0∞) * (w : ℝ≥0∞) ^ (2⁻¹ : ℝ))^2 := by
    rw [mul_pow, Grades.sq_rpow_inv_two, Nat.cast_mul, Nat.cast_mul]; ring
  rw [hsq, hsq] at hwq
  simpa only [Grades.rpow_inv_two_sq] using rpow_inv_two_mono hwq

theorem scanAmp_mono (p : Profile) {P q P' q' : ℕ} (hw : P*q ≤ P'*q') :
    scanAmp p P q ≤ scanAmp p P' q' := by
  have : (↑(P*q) : ℝ≥0∞) ≤ ↑(P'*q') := by exact_mod_cast hw
  unfold scanAmp Parallel.scan
  exact rpow_inv_two_mono (by gcongr)

/-- `rawAt` grows with the population, the total cap, work at no smaller depth, and the price. -/
theorem rawAt_mono (p : Profile) {n n' B B' P q P' q' : ℕ} {d d' : ℝ≥0∞} (hn : n ≤ n')
    (hB : B ≤ B') (hw : P*q ≤ P'*q') (hq : q ≤ q') (hd : d ≤ d') :
    rawAt p n B P q d ≤ rawAt p n' B' P' q' d' := by
  rw [rawAt_eq, rawAt_eq, ← mul_assoc, ← mul_assoc (q' : ℝ≥0∞)]
  gcongr (?_ * ?_ + ?_ + ?_) ^ 2
  · exact depth_root_mono hw hq
  · exact alpha_mono hn hd
  · exact scanAmp_mono p hw
  · exact beta_mono p hn hB hd

theorem rawAt_mono_price (p : Profile) (n B P q : ℕ) {d d' : ℝ≥0∞} (hd : d ≤ d') :
    rawAt p n B P q d ≤ rawAt p n B P q d' :=
  rawAt_mono p le_rfl le_rfl le_rfl le_rfl hd

/-- The multi-user curve before the trivial cap, at the certified price. -/
def raw (p : Profile) (n B P q : ℕ) : ℝ≥0∞ := rawAt p n B P q (certPrice p n B)

def curve (p : Profile) (n B P q : ℕ) : ℝ≥0∞ := min 1 (raw p n B P q)

theorem raw_mono (p : Profile) (n B : ℕ) {P q P' q' : ℕ} (hw : P*q ≤ P'*q') (hq : q ≤ q') :
    raw p n B P q ≤ raw p n B P' q' :=
  rawAt_mono p le_rfl le_rfl hw hq le_rfl

theorem curve_mono (p : Profile) (n B : ℕ) {P q P' q' : ℕ} (hw : P*q ≤ P'*q') (hq : q ≤ q') :
    curve p n B P q ≤ curve p n B P' q' :=
  min_le_min le_rfl (raw_mono p n B hw hq)

/-- Any price below the certified price gives a bound below the curve. -/
theorem le_curve_of_price (p : Profile) (n B P q : ℕ) {d : ℝ≥0∞} (hd : d ≤ certPrice p n B) :
    min 1 (rawAt p n B P q d) ≤ curve p n B P q :=
  min_le_min le_rfl (rawAt_mono_price p n B P q hd)

/-- The refined curve at the exact forecast minimum `d★` lies below the certified curve. -/
theorem forecast_le_curve (p : Profile) (n B P q : ℕ) :
    min 1 (rawAt p n B P q (forecastPrice p n B)) ≤ curve p n B P q :=
  le_curve_of_price p n B P q (forecastPrice_le_certPrice p n B)

end
end leanSphincs.QuantumGame.Multi
