module

public import Statements.QuantumBounds.Common

@[expose] public section

/-!
# The parallel QROM and QRPM curves

Definitions only. For width `P` and depth `q`, `Parallel.curve p P q` (QROM) and
`Parallel.Qrpm.curve p P q` (QRPM) cap `raw p P q` at one by `min 1`. `Parallel.Qrpm.slots m P` is
the number of logical slots of a width-`P` round in port mode `m`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open Spec StaticWave Stopped Curves

noncomputable section

def freshRate (p : Profile) : ℝ≥0∞ :=
  (6 * ((2 ^ 144)⁻¹ + priceBound p)) ^ (2⁻¹ : ℝ)

def reads (p : Profile) : ℕ := p.limit * (limit p + 3 * 2^18) + 829

def keys : Profile → ℕ
  | .standard => 2^20 + 2^15 + 2^10
  | .automated => 2^28 + 2^23 + 2^18

def commitment (p : Profile) : ℝ≥0∞ :=
  Wots.qromWotsLoss p + keys p * ((2^18 : ℝ≥0∞)^2 * (2^144)⁻¹)

def truncation (p : Profile) : ℝ≥0∞ := Wots.qromWotsLoss p + windowLoss p

def scan (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  ((↑(P * q) : ℝ≥0∞) * limit p / 2^144) ^ (2⁻¹ : ℝ)

/-- Coefficient of the square root of work times depth. -/
def alpha (p : Profile) : ℝ≥0∞ := freshRate p + 2 / 2^72 + 4 / 2^128

/-- Costs independent of both the width and depth, including one final verifier. -/
def floorAmp (p : Profile) : ℝ≥0∞ :=
  4096 * freshRate p + (2^44)⁻¹ + ((reads p : ℝ≥0∞) / 2^144) ^ (2⁻¹ : ℝ) +
    (commitment p + truncation p) ^ (2⁻¹ : ℝ)

def raw (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  (q * ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ) * alpha p) + scan p P q + floorAmp p)^2

def curve (p : Profile) (P q : ℕ) : ℝ≥0∞ := min 1 (raw p P q)

end

namespace Qrpm

inductive Mode where
  | direct
  | coherent
  deriving DecidableEq

def slots : Mode → ℕ → ℕ
  | .direct, P => P
  | .coherent, P => 2 * P

def coeff : Profile → ℕ
  | .standard => 31
  | .automated => 35

def floorExp : Profile → ℕ
  | .standard => 26
  | .automated => 23

noncomputable section

/-- Depth-amplified search, work-dependent contact and window costs, and the fixed floor. -/
def raw (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) * ((P : ℝ≥0∞) * (coeff p : ℝ≥0∞)^2 / 2^144) ^ (2⁻¹ : ℝ) +
    (((P*q*limit p*17^2 : ℕ) : ℝ≥0∞) / 2^144) ^ (2⁻¹ : ℝ) + (2^floorExp p)⁻¹)^2

def curve (p : Profile) (P q : ℕ) : ℝ≥0∞ := min 1 (raw p P q)

end

end Qrpm

end leanSphincs.QuantumGame.Parallel
