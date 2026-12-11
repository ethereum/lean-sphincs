module

public import Proof.CoverPotential.Price
public import Proof.LazyRun.Saturation
public import Proof.LazyRun.RichProgram
public import Proof.ScanSigner.LoopWalk

@[expose] public section

/-! The step `R ↦ R + 1` of the scan signer's randomizer as a permutation (`nextRand`): fewer than
`2^digestBits` steps never return to the start (`nextRand_pow_ne`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.GraphView

variable [Params]

open leanSphincs.Base
open Concrete HiddenCost HiddenDebt HiddenGraph leanSphincs.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

def nextRand : Equiv.Perm Randomness := Equiv.addRight 1

theorem nextRand_apply (ρ : Randomness) : nextRand ρ = ρ + 1 := rfl

theorem nextRand_pow (j : ℕ) (ρ : Randomness) :
    (nextRand ^ j) ρ = ρ + (j : Randomness) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, nextRand_apply, Nat.cast_succ]
      ring

theorem nextRand_pow_ne (ρ : Randomness) (j : ℕ) (h0 : 0 < j) (hj : j < 2 ^ digestBits) :
    (nextRand ^ j) ρ ≠ ρ := by
  rw [nextRand_pow]
  exact walk_add_ne ρ j h0 hj

end leanSphincs.Security.GraphView
