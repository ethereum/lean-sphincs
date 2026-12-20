module

public import LeanSphincsFv.Body.Level

/-!
# The levels of the path of layer 2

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
/-- The levels of heights 1 to 19 of the path of layer 2. -/
theorem pathLevels2 (hfork : .shapella ≤ fork) {z : Nat} (hz : z < 19) {h t base P : U256}
    {S : List U256} {F : List (Nat × ByteArray)} {size gas : Nat} (hsize : 0x60 ≤ size)
    (hS : S.length ≤ 16) (hF : ∀ f ∈ F, Apart 10 84 f = true) (hgas : 124 ≤ gas) :
    Hoare fork (Known CODE message (Layout.pathStart 2 + 40 * z) (h :: t :: base :: S) size
        ((0, P10 P) :: F) gas state substate returnData)
      (Known CODE message (Layout.pathStart 2 + 40 * z + 40)
        (levelW message.calldata P base (z + 1) (0x1a28 + 20 * z) t h ::
          bitwiseShr 1#256 t :: base :: S) size ((0, P10 P) :: F) (gas - levelGas t) state
        substate returnData) := by
  rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 ∨ z = 14 ∨ z = 15 ∨ z = 16 ∨ z = 17 ∨ z = 18) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · sp_layout
    level_steps

end LeanSphincsFv
