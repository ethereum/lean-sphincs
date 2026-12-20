module

public import LeanSphincsFv.Body.Level

/-!
# The levels of the path of layer 0

`tools/generate-levels.py` writes this file.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

set_option maxHeartbeats 40000000 in
/-- The levels of heights 1 to 4 of the path of layer 0. -/
theorem pathLevels0 (hfork : .shapella ≤ fork) {z : Nat} (hz : z < 4) {h t base P : U256}
    {S : List U256} {F : List (Nat × ByteArray)} {size gas : Nat} (hsize : 0x60 ≤ size)
    (hS : S.length ≤ 16) (hF : ∀ f ∈ F, Apart 10 84 f = true) (hgas : 124 ≤ gas) :
    Hoare fork (Known CODE message (Layout.pathStart 0 + 40 * z) (h :: t :: base :: S) size
        ((0, P10 P) :: F) gas state substate returnData)
      (Known CODE message (Layout.pathStart 0 + 40 * z + 40)
        (levelW message.calldata P base (z + 1) (0x1318 + 20 * z) t h ::
          bitwiseShr 1#256 t :: base :: S) size ((0, P10 P) :: F) (gas - levelGas t) state
        substate returnData) := by
  rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) with
    rfl | rfl | rfl | rfl <;>
  · sp_layout
    level_steps

end LeanSphincsFv
