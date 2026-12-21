module

public import LeanSphincsFv.Body.Level

/-!
# A climb of several levels

- From a node and its index, the levels of a tree climb one height each, and halve the index.
- A climb is proved once, from the proof of each of its levels at its position.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

/-- The index after `n` levels: `t` halved `n` times. -/
def shrN : Nat → U256 → U256
  | 0, t => t
  | n + 1, t => bitwiseShr 1#256 (shrN n t)

/-- The node `n` levels above `h`, the first sibling at `off` and the next ones after it. -/
def nodeW (data : ByteArray) (P base : U256) (off : Nat) (t h : U256) : Nat → U256
  | 0 => h
  | n + 1 => levelW data P base (n + 1) (off + 20 * n) (shrN n t) (nodeW data P base off t h n)

/-- The gas of `n` levels. -/
def climbGas (t : U256) : Nat → Nat
  | 0 => 0
  | n + 1 => climbGas t n + levelGas (shrN n t)

/-- The gas of `n` levels is at most 124 each. -/
theorem climbGas_le (t : U256) : ∀ n, climbGas t n ≤ 124 * n
  | 0 => le_rfl
  | n + 1 => by
    have := climbGas_le t n
    have := levelGas_le (shrN n t)
    simp only [climbGas]
    omega

/-- The gas of `n` levels is at least 121 each. -/
theorem climbGas_ge (t : U256) : ∀ n, 121 * n ≤ climbGas t n
  | 0 => le_rfl
  | n + 1 => by
    have := climbGas_ge t n
    have := levelGas_ge (shrN n t)
    simp only [climbGas]
    omega

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- **A climb.** Levels at positions 40 bytes apart, each proved at its position, climb `n`
levels from the node `h` at the index `t`. -/
theorem climb {pc : Nat → Nat} {N off : Nat} {P base : U256} {S : List U256}
    {F : List (Nat × ByteArray)} {size : Nat}
    (hpc : ∀ z, pc (z + 1) = pc z + 40)
    (step : ∀ z, z < N → ∀ (h t : U256) (gas : Nat), 124 ≤ gas →
      Hoare fork (Known CODE message (pc z) (h :: t :: base :: S) size ((0, P10 P) :: F) gas state
          substate returnData)
        (Known CODE message (pc z + 40)
          (levelW message.calldata P base (z + 1) (off + 20 * z) t h :: bitwiseShr 1#256 t ::
            base :: S) size ((0, P10 P) :: F) (gas - levelGas t) state substate returnData))
    (h t : U256) : ∀ n, n ≤ N → ∀ gas, 124 * n ≤ gas →
      Hoare fork (Known CODE message (pc 0) (h :: t :: base :: S) size ((0, P10 P) :: F) gas state
          substate returnData)
        (Known CODE message (pc n)
          (nodeW message.calldata P base off t h n :: shrN n t :: base :: S) size
          ((0, P10 P) :: F) (gas - climbGas t n) state substate returnData)
  | 0, _, _, _ => Triple.of_imp fun _ h => h
  | n + 1, hn, gas, hg => by
    have ih := climb hpc step h t n (by omega) gas (by omega)
    have hc := climbGas_le t n
    refine Triple.seq ih ?_
    rw [hpc n]
    refine (step n (by omega) _ _ _ (by omega)).consequence (fun _ h => h) fun _ hk => ?_
    exact Known.gas_eq (by simp only [climbGas]; omega) hk

end LeanSphincsFv
