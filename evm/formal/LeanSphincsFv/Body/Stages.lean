module

public import LeanSphincsFv.Body.Layers

/-!
# The stages of the body

- Stage A: from `verify`, the digest, the FORS trees and the call of the first one-time key.
- Stages B, C and D: from the return of the key of layer `l`, its path, then the call of the next
  key, or for layer 2 the comparison of the root.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

/-- The root of a path of height `H`, from the node `h` at the leaf `t`, siblings from `off`. -/
def pathRootW (data : ByteArray) (P base : U256) (H off : Nat) (t h : U256) : U256 :=
  lastW data P (bitwiseOr (BitVec.ofNat 256 (H * 2 ^ 32)) base) (off + 20 * (H - 1))
    (shrN (H - 1) t) (nodeW data P base off t h (H - 1))

/-- The gas of a path of height `H` from the leaf `t`. -/
def pathGas (t : U256) (H : Nat) : Nat := climbGas t (H - 1) + lastGas (shrN (H - 1) t)

/-- The gas of a path of height `H` is at most 124 a level and 111 for the last. -/
theorem pathGas_le (t : U256) (H : Nat) : pathGas t H ≤ 124 * (H - 1) + 111 := by
  have := climbGas_le t (H - 1)
  have : lastGas (shrN (H - 1) t) ≤ 111 := by unfold lastGas; split <;> omega
  unfold pathGas
  omega

/-- The gas of the last level of a path is at least 108 and at most 111. -/
theorem lastGas_bounds (t : U256) : 108 ≤ lastGas t ∧ lastGas t ≤ 111 := by
  unfold lastGas; split <;> omega

/-- The facts of the paths and of the later keys. -/
abbrev keyFacts (P : U256) : List (Nat × ByteArray) :=
  (0, P10 P) :: (0x60, P10 P) :: [(0x6e0, zeroArr 32)]

theorem apart_keyFacts (P : U256) :
    ∀ f ∈ (0x60, P10 P) :: [(0x6e0, zeroArr 32)], Apart 10 84 f = true := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> simp [Apart]

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- **Stage A.** From `verify`, the code calls the one-time key of layer 0 on the FORS key. -/
theorem stageA (hfork : .shapella ≤ fork) {gas : Nat}
    (hgas : DIGEST_GAS + forsGasSum message 17 + 132 ≤ gas) :
    Hoare fork (Known CODE message Layout.verify [] 0 [] gas state substate returnData)
      (Known CODE message Layout.wots (0xff4#256 :: kp0W message :: forsPkW message ::
          BitVec.ofNat 256 Layout.l0_after_wots :: lay0W message :: leaf0W message ::
          treeW message :: tailW message :: []) 0x200
        ((0, P10 (pRaw message)) :: (0x60, P10 (pRaw message)) :: [])
        (gas - (DIGEST_GAS + forsGasSum message 17 + 132)) state substate returnData) := by
  refine Triple.seq (digest hfork (by omega)) ?_
  refine Triple.seq (Triple.of_imp fun _ h => forsStart h) ?_
  refine Triple.seq (forsTrees hfork 17 le_rfl _ (by omega)) ?_
  exact (forsCall hfork (by omega)).consequence (fun _ h => h)
    fun _ h => Known.gas_eq (by omega) h

/-- The climb of the path of layer `l`, from its first level. -/
theorem pathClimb (hfork : .shapella ≤ fork) {l : Nat} (hl : l < 3) {h t base P : U256}
    {S : List U256} {gas : Nat} (hS : S.length ≤ 16)
    (hgas : 124 * ([4, 4, 19].getD l 0) ≤ gas) :
    Hoare fork (Known CODE message (Layout.pathStart l) (h :: t :: base :: S) 0x700
        (keyFacts P) gas state substate returnData)
      (Known CODE message (Layout.pathStart l + 40 * ([4, 4, 19].getD l 0))
        (nodeW message.calldata P base ([0x1318, 0x16a0, 0x1a28].getD l 0) t h
          ([4, 4, 19].getD l 0) :: shrN ([4, 4, 19].getD l 0) t :: base :: S) 0x700
        (keyFacts P) (gas - climbGas t ([4, 4, 19].getD l 0)) state substate returnData) := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
  · simp only [List.getD_cons_zero, List.getD_cons_succ] at hgas ⊢
    exact (climb (pc := fun z => Layout.pathStart _ + 40 * z) (fun z => by omega)
      (fun z hz h t g hg => by
        first
        | exact pathLevels0 hfork hz (by omega) hS (apart_keyFacts P) hg
        | exact pathLevels1 hfork hz (by omega) hS (apart_keyFacts P) hg
        | exact pathLevels2 hfork hz (by omega) hS (apart_keyFacts P) hg)
      h t _ le_rfl gas hgas).consequence (fun _ h => by simpa using h) fun _ h => h

/-- **Stage B.** From the return of the key of layer 0, the code climbs its path and calls the key
of layer 1 on its root. -/
theorem stageB (hfork : .shapella ≤ fork) {w0 lay0 leaf0 tree tail P : U256} {gas : Nat}
    (hgas : 16 + pathGas leaf0 5 + 80 ≤ gas) :
    Hoare fork (Known CODE message Layout.l0_after_wots [w0, lay0, leaf0, tree, tail] 0x700
        (keyFacts P) gas state substate returnData)
      (Known CODE message Layout.wots [0x137c#256, kp1W tree tail,
          pathRootW message.calldata P (bitwiseOr TYPE_TREE lay0) 5 0x1318 leaf0 w0,
          BitVec.ofNat 256 Layout.l1_after_wots, leaf1W tree, tree1W tree, lay1W tree tail, tail]
        0x700 (keyFacts P) (gas - (16 + pathGas leaf0 5 + 80)) state substate returnData) := by
  have hc := climbGas_le leaf0 4
  have hc' := climbGas_ge leaf0 4
  have hl := lastGas_bounds (shrN 4 leaf0)
  simp only [pathGas, Nat.reduceSub] at hgas ⊢
  refine Triple.seq (after0 hfork (by omega)) ?_
  refine Triple.seq (pathClimb hfork (l := 0) (by decide) (by simp) (by simp; omega)) ?_
  refine Triple.seq (pathLast hfork (l := 0) (by decide) (by omega) (by simp)
    (apart_keyFacts P) (by simp; omega)) ?_
  refine (setup1 (gas := gas - 16 - climbGas leaf0 4 - lastGas (shrN 4 leaf0)) hfork
    (by omega)).consequence (fun _ h => ?_) fun _ h => Known.gas_eq (by omega) h
  simp only [List.getD_cons_zero, Nat.reduceMul, Nat.reduceAdd,
    Nat.add_assoc] at h
  exact h

/-- **Stage C.** From the return of the key of layer 1, the code climbs its path and calls the key
of layer 2 on its root. -/
theorem stageC (hfork : .shapella ≤ fork) {w1 leaf1 tree1 lay1 tail P : U256} {gas : Nat}
    (hgas : 16 + pathGas leaf1 5 + 47 ≤ gas) :
    Hoare fork (Known CODE message Layout.l1_after_wots [w1, leaf1, tree1, lay1, tail] 0x700
        (keyFacts P) gas state substate returnData)
      (Known CODE message Layout.wots [0x1704#256, kp2W tree1 tail,
          pathRootW message.calldata P (bitwiseOr TYPE_TREE lay1) 5 0x16a0 leaf1 w1,
          BitVec.ofNat 256 Layout.l2_after_wots, tree1, lay2W tail]
        0x700 (keyFacts P) (gas - (16 + pathGas leaf1 5 + 47)) state substate returnData) := by
  have hc := climbGas_le leaf1 4
  have hc' := climbGas_ge leaf1 4
  have hl := lastGas_bounds (shrN 4 leaf1)
  simp only [pathGas, Nat.reduceSub] at hgas ⊢
  refine Triple.seq (after1 hfork (by omega)) ?_
  refine Triple.seq (pathClimb hfork (l := 1) (by decide) (by simp) (by simp; omega)) ?_
  refine Triple.seq (pathLast hfork (l := 1) (by decide) (by omega) (by simp)
    (apart_keyFacts P) (by simp; omega)) ?_
  refine (setup2 (gas := gas - 16 - climbGas leaf1 4 - lastGas (shrN 4 leaf1)) hfork
    (by omega)).consequence (fun _ h => ?_) fun _ h => Known.gas_eq (by omega) h
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reduceMul, Nat.reduceAdd,
    Nat.add_assoc] at h
  exact h

/-- **Stage D.** From the return of the key of layer 2, the code climbs its path, compares the root
with the root of the key and returns the verdict. -/
theorem stageD (hfork : .shapella ≤ fork) {w2 leaf2 lay2 P : U256} {gas low : Nat}
    (hgas : low + (13 + pathGas leaf2 20 + 28) ≤ gas) :
    Spec fork (Known CODE message Layout.l2_after_wots [w2, leaf2, lay2] 0x700 (keyFacts P) gas
        state substate returnData)
      (Answers state substate (some (rootWord message.calldata
        (pathRootW message.calldata P (bitwiseOr TYPE_TREE lay2) 20 0x1a28 leaf2 w2))) low) := by
  have hc := climbGas_le leaf2 19
  have hc' := climbGas_ge leaf2 19
  have hl := lastGas_bounds (shrN 19 leaf2)
  simp only [pathGas, Nat.reduceSub] at hgas
  refine Spec.seq (after2 hfork (by omega)) ?_
  refine Spec.seq (pathClimb hfork (l := 2) (by decide) (by simp) (by simp; omega)) ?_
  refine Spec.seq (pathLast hfork (l := 2) (by decide) (by omega) (by simp)
    (apart_keyFacts P) (by simp; omega)) ?_
  have hfin := finish (message := message) (state := state) (substate := substate)
    (returnData := returnData) (low := low) (F := keyFacts P) (size := 0x700)
    (nd := pathRootW message.calldata P (bitwiseOr TYPE_TREE lay2) 20 0x1a28 leaf2 w2)
    (gas := gas - 13 - climbGas leaf2 19 - lastGas (shrN 19 leaf2)) hfork (by omega) (by omega)
  refine Spec.seq (Triple.of_imp fun _ h => ?_) hfin
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reduceMul, Nat.reduceAdd,
    Nat.add_assoc] at h
  exact h

end LeanSphincsFv
