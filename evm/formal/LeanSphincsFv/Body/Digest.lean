module

public import LeanSphincsFv.Words

/-!
# The digest

- From `verify`, the code hashes `R`, `P`, the root, the frame and the message.
- It takes the tree and the leaf of the bottom layer from the digest, and builds the addresses of
  the FORS key and of the FORS trees.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray} {gas : Nat}

/-- The stack of the FORS trees: the base address, the digest, the key pair, the address of the
layer, the leaf, the tree and the last 10 bytes of `P`. -/
abbrev forsStack (message : Message fork) : List U256 :=
  [forsBaseW message, hmsgW message, kp0W message, lay0W message, leaf0W message, treeW message,
    tailW message]

/-- The gas of the digest, from `verify`. -/
def DIGEST_GAS : Nat := 277

set_option maxHeartbeats 2000000 in
/-- From `verify`, the code hashes the digest and builds the addresses of FORS. -/
theorem digest (hfork : .shapella ≤ fork) (hgas : DIGEST_GAS ≤ gas) :
    Hoare fork (Known CODE message Layout.verify [] 0 [] gas state substate returnData)
      (Known CODE message (Layout.forsTree 0) (forsStack message) 0xa0
        [(0x6a, wordBytes (rootsAdrsW message)), (0x60, P10 (pRaw message)),
          (0, wordBytes (pRaw message))]
        (gas - DIGEST_GAS) state substate returnData) := by
  unfold DIGEST_GAS at hgas ⊢
  sp_layout
  iterate 36 sp_stepK
  iterate 36 sp_stepK
  exact Triple.of_imp fun _ h => h.mono fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> evm_fact

end LeanSphincsFv
