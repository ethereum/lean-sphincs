module

public import LeanSphincsFv.Body.Gas

/-!
# The body of the verifier

- From `verify`, the code returns 0 as soon as the digits of a one-time key do not sum to 375,
  and otherwise the comparison of the root of layer 2 with the root of the key.
- It uses at most 80,784 gas: the digest, the 17 FORS trees, the three one-time keys whose chains
  hash 225 times each, and the 30 levels of the three paths.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

variable {fork : Fork}

/-- The root of layer 0 of a call, from the one-time key of layer 0. -/
abbrev root0W (message : Message fork) : U256 :=
  pathRootW message.calldata (pRaw message) (bitwiseOr TYPE_TREE (lay0W message)) 5 0x1318
    (leaf0W message) (keyW message.calldata (pRaw message) (kp0W message) (forsPkW message) 0xff4#256)

/-- The root of layer 1 of a call, from the root of layer 0. -/
abbrev root1W (message : Message fork) : U256 :=
  pathRootW message.calldata (pRaw message)
    (bitwiseOr TYPE_TREE (lay1W (treeW message) (tailW message))) 5 0x16a0
    (leaf1W (treeW message)) (keyW message.calldata (pRaw message)
      (kp1W (treeW message) (tailW message)) (root0W message) 0x137c#256)

/-- The root of layer 2 of a call, from the root of layer 1. -/
abbrev root2W (message : Message fork) : U256 :=
  pathRootW message.calldata (pRaw message) (bitwiseOr TYPE_TREE (lay2W (tailW message))) 20 0x1a28
    (tree1W (treeW message)) (keyW message.calldata (pRaw message)
      (kp2W (tree1W (treeW message)) (tailW message)) (root1W message) 0x1704#256)

/-- The digits of the one-time key of layer 0, 1 and 2 of a call. -/
abbrev dig0W (message : Message fork) : U256 :=
  digW message.calldata (pRaw message) (kp0W message) (forsPkW message) 0xff4#256

abbrev dig1W (message : Message fork) : U256 :=
  digW message.calldata (pRaw message) (kp1W (treeW message) (tailW message)) (root0W message)
    0x137c#256

abbrev dig2W (message : Message fork) : U256 :=
  digW message.calldata (pRaw message) (kp2W (tree1W (treeW message)) (tailW message))
    (root1W message) 0x1704#256

/-- The word that the body returns. -/
def verdictW (message : Message fork) : U256 :=
  if equal 375#256 (sumW (dig0W message)) = 0 then 0
  else if equal 375#256 (sumW (dig1W message)) = 0 then 0
  else if equal 375#256 (sumW (dig2W message)) = 0 then 0
  else rootWord message.calldata (root2W message)

/-- The gas of the body: 80,784. -/
def BODY_GAS : Nat := 80784

variable {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- A key of a later layer, whose digits sum to 375, costs at most 17,903 gas. -/
theorem wotsGasLater_le {d : U256} (h : equal 375#256 (sumW d) ≠ 0) : wotsGasLater d ≤ 17903 := by
  have := chainsGas_le h
  unfold wotsGasLater
  omega

/-- The first key, whose digits sum to 375, costs at most 18,029 gas. -/
theorem wotsGasFirst_le {d : U256} (h : equal 375#256 (sumW d) ≠ 0) : wotsGasFirst d ≤ 18029 := by
  have := chainsGas_le h
  unfold wotsGasFirst
  omega

set_option maxHeartbeats 4000000 in
/-- **The body.** From `verify`, the code returns the verdict word, keeps the state and the
substate, and uses at most 80,784 gas. -/
theorem body (hfork : .shapella ≤ fork) {gas low : Nat} (hgas : low + BODY_GAS ≤ gas) :
    Spec fork (Known CODE message Layout.verify [] 0 [] gas state substate returnData)
      (Answers state substate (some (verdictW message)) low) := by
  unfold BODY_GAS at hgas
  have hF := forsGasSum_le message 17
  rw [forsMaxSum_17] at hF
  refine Spec.seq (stageA hfork (by unfold DIGEST_GAS; omega)) ?_
  refine wotsFirst hfork (by simp) (valid_dest (by decide)) (by unfold DIGEST_GAS; omega)
    (fun h0 => by unfold verdictW; rw [ite_eq_left h0]) fun h0 => ?_
  have hw0 := wotsGasFirst_le h0
  refine ⟨by unfold DIGEST_GAS at *; omega, ?_⟩
  rw [show (BitVec.ofNat 256 Layout.l0_after_wots : U256).toNat = Layout.l0_after_wots from rfl]
  have hp0 := pathGas_le (leaf0W message) 5
  refine Spec.seq (stageB hfork (by unfold DIGEST_GAS at *; omega)) ?_
  refine wotsLater hfork (by simp) (valid_dest (by decide)) (by unfold DIGEST_GAS at *; omega)
    (fun h1 => by unfold verdictW; rw [ite_eq_right h0, ite_eq_left h1]) fun h1 => ?_
  have hw1 := wotsGasLater_le h1
  refine ⟨by unfold DIGEST_GAS at *; omega, ?_⟩
  rw [show (BitVec.ofNat 256 Layout.l1_after_wots : U256).toNat = Layout.l1_after_wots from rfl]
  have hp1 := pathGas_le (leaf1W (treeW message)) 5
  refine Spec.seq (stageC hfork (by unfold DIGEST_GAS at *; omega)) ?_
  refine wotsLater hfork (by simp) (valid_dest (by decide)) (by unfold DIGEST_GAS at *; omega)
    (fun h2 => by unfold verdictW; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2])
    fun h2 => ?_
  have hw2 := wotsGasLater_le h2
  refine ⟨by unfold DIGEST_GAS at *; omega, ?_⟩
  rw [show (BitVec.ofNat 256 Layout.l2_after_wots : U256).toNat = Layout.l2_after_wots from rfl]
  have hp2 := pathGas_le (tree1W (treeW message)) 20
  have hv : verdictW message = rootWord message.calldata (root2W message) := by
    unfold verdictW; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
  rw [hv]
  exact stageD hfork (by unfold DIGEST_GAS at *; omega)

end LeanSphincsFv
