module

public import LeanSphincsFv.Body.WotsAll
public import LeanSphincsFv.Body.ForsAll
public import LeanSphincsFv.Body.Levels.Path0
public import LeanSphincsFv.Body.Levels.Path1
public import LeanSphincsFv.Body.Levels.Path2

/-!
# The three layers of the hypertree

- After the FORS trees, the code hashes the FORS key and calls the one-time key of layer 0 on it.
- Each layer climbs the path of its tree from its one-time key; the root of layer 0 is the message
  of layer 1, and the root of layer 1 that of layer 2.
- The code then compares the root of layer 2 with the root of the key and returns the verdict.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

/-- The address type of the trees of the hypertree, 2, in its byte of the address word. -/
abbrev TYPE_TREE : U256 := 158456325028528675187087900672#256

/-- The FORS key of a call: `P`, its address and the 17 roots. -/
abbrev forsPkW {fork : Fork} (message : Message fork) : U256 :=
  keccak (P10 (pRaw message) ++ (wordBytes (rootsAdrsW message) ++ forsRoots message 17))

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- A jump to `wots` from a position of the code, over any stack. -/
theorem jumpWots (_hfork : .shapella ≤ fork) {pc : Nat} (hpc : pc ∈ [0x1d80, 0x1e8f, 0x1f90])
    {S : List U256} {F : List (Nat × ByteArray)} {size gas : Nat} (hgas : 8 ≤ gas) :
    Hoare fork (Known CODE message pc (BitVec.ofNat 256 Layout.wots :: S) size F gas state substate
        returnData)
      (Known CODE message Layout.wots S size F (gas - 8) state substate returnData) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl <;>
  · sp_layout
    sp_stepK
    exact Triple.of_imp fun _ h => h

/-- The read of the input of the FORS key: `P`, its address, then the 17 roots. -/
theorem readFacts_forsPk :
    readFacts ((0, P10 (pRaw message)) :: forsFacts message (forsRoots message 17)) 0x60 382 =
      some (P10 (pRaw message) ++ (wordBytes (rootsAdrsW message) ++ forsRoots message 17)) := by
  sp_readA [size_forsRoots, size_P10, Nat.reduceMul]

set_option maxHeartbeats 10000000 in
/-- After the trees, the code hashes the FORS key and calls the one-time key of layer 0. -/
theorem forsCall (hfork : .shapella ≤ fork) {gas : Nat} (hgas : 132 ≤ gas) :
    Hoare fork (Known CODE message (Layout.forsTree 17) (forsStack message) (forsSize 17)
        ((0, P10 (pRaw message)) :: forsFacts message (forsRoots message 17)) gas state substate
        returnData)
      (Known CODE message Layout.wots (0xff4#256 :: kp0W message :: forsPkW message ::
          BitVec.ofNat 256 Layout.l0_after_wots :: lay0W message :: leaf0W message ::
          treeW message :: tailW message :: []) 0x200
        ((0, P10 (pRaw message)) :: (0x60, P10 (pRaw message)) :: []) (gas - 132) state
        substate returnData) := by
  sp_layout [forsSize]
  iterate 4 sp_stepK
  refine Triple.seq (keccak256_known_read (by sp_code) (by sp_code) readFacts_forsPk
    (by evm_mem; omega)) ?_
  evm_tidyK
  refine Triple.seq (Triple.of_imp fun _ h => h.mono (fewer :=
    (0, P10 (pRaw message)) :: (0x60, P10 (pRaw message)) :: []) fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | rfl | hf
      iterate 2 evm_fact
      simp at hf) ?_
  iterate 4 sp_stepK
  exact Triple.seq (jumpWots hfork (by simp) (by omega))
    (Triple.of_imp fun _ h => Known.gas_eq (by omega) h)

/-- After the one-time key of layer 0, the code builds the address of its tree. -/
theorem after0 (_hfork : .shapella ≤ fork) {w a b c d : U256} {F : List (Nat × ByteArray)}
    {size gas : Nat} (hgas : 16 ≤ gas) :
    Hoare fork (Known CODE message Layout.l0_after_wots [w, a, b, c, d] size F gas state substate
        returnData)
      (Known CODE message (Layout.pathStart 0) [w, b, bitwiseOr TYPE_TREE a, c, d] size F
        (gas - 16) state substate returnData) := by
  sp_layout
  iterate 6 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- After the one-time key of layer 1, the code builds the address of its tree. -/
theorem after1 (_hfork : .shapella ≤ fork) {w a b c d : U256} {F : List (Nat × ByteArray)}
    {size gas : Nat} (hgas : 16 ≤ gas) :
    Hoare fork (Known CODE message Layout.l1_after_wots [w, a, b, c, d] size F gas state substate
        returnData)
      (Known CODE message (Layout.pathStart 1) [w, a, bitwiseOr TYPE_TREE c, b, d] size F
        (gas - 16) state substate returnData) := by
  sp_layout
  iterate 6 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- After the one-time key of layer 2, the code builds the address of its tree. -/
theorem after2 (_hfork : .shapella ≤ fork) {w a b : U256} {F : List (Nat × ByteArray)}
    {size gas : Nat} (hgas : 13 ≤ gas) :
    Hoare fork (Known CODE message Layout.l2_after_wots [w, a, b] size F gas state substate
        returnData)
      (Known CODE message (Layout.pathStart 2) [w, a, bitwiseOr TYPE_TREE b] size F
        (gas - 13) state substate returnData) := by
  sp_layout
  iterate 5 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The gas of the last level of a path. -/
def lastGas (t : U256) : Nat := if bitwiseAnd t 1#256 = 0 then 111 else 108

set_option maxHeartbeats 10000000 in
/-- The last level of the path of layer `l`, of height `H`, whose address has no index. -/
theorem pathLast (hfork : .shapella ≤ fork) {l : Nat} (hl : l < 3) {h t base P : U256}
    {S : List U256} {F : List (Nat × ByteArray)} {size gas : Nat} (hsize : 0x60 ≤ size)
    (hS : S.length ≤ 16) (hF : ∀ f ∈ F, Apart 10 84 f = true) (hgas : lastGas t ≤ gas) :
    Hoare fork (Known CODE message (Layout.pathStart l + 40 * ([4, 4, 19].getD l 0))
        (h :: t :: base :: S) size ((0, P10 P) :: F) gas state substate returnData)
      (Known CODE message (Layout.pathStart l + 40 * ([4, 4, 19].getD l 0) + 35)
        (lastW message.calldata P
          (bitwiseOr (BitVec.ofNat 256 (([4, 4, 19].getD l 0 + 1) * 2 ^ 32)) base)
          ([0x1368, 0x16f0, 0x1ba4].getD l 0) t h :: S) size ((0, P10 P) :: F)
        (gas - lastGas t) state substate returnData) := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
  · simp only [List.getD_cons_zero, List.getD_cons_succ]
    by_cases hb : bitwiseAnd t 1#256 = 0
    · rw [lastW_of_zero hb, show lastGas t = 111 by rw [lastGas, ite_eq_left hb]] at *
      sp_layout
      iterate 21 sp_stepK
      rw [flatMap_level hF]
      exact Triple.of_imp fun _ h => h.mono mem_cons3
    · rw [lastW_of_ne hb, show lastGas t = 108 by rw [lastGas, ite_eq_right hb]] at *
      sp_layout
      iterate 20 sp_stepK
      rw [flatMap_level hF]
      exact Triple.of_imp fun _ h => h.mono mem_cons3

/-- The tree and the leaf of layer 1, and its address. -/
abbrev tree1W (tree : U256) : U256 := bitwiseShr 5#256 tree
abbrev leaf1W (tree : U256) : U256 := bitwiseAnd 31#256 tree
abbrev lay1W (tree tail : U256) : U256 :=
  bitwiseOr 374144419156711147060143317175368453031918731001856#256
    (bitwiseOr tail (bitwiseShl 104#256 (tree1W tree)))
abbrev kp1W (tree tail : U256) : U256 := bitwiseOr (lay1W tree tail) (bitwiseShl 64#256 (leaf1W tree))

set_option maxHeartbeats 10000000 in
/-- After the path of layer 0, the code takes the tree and the leaf of layer 1 and calls its
one-time key on the root of layer 0. -/
theorem setup1 (hfork : .shapella ≤ fork) {msg tree tail : U256} {F : List (Nat × ByteArray)}
    {size gas : Nat} (hgas : 80 ≤ gas) :
    Hoare fork (Known CODE message (Layout.pathStart 0 + 195) [msg, tree, tail] size F gas state
        substate returnData)
      (Known CODE message Layout.wots [0x137c#256, kp1W tree tail, msg,
          BitVec.ofNat 256 Layout.l1_after_wots, leaf1W tree, tree1W tree, lay1W tree tail, tail]
        size F (gas - 80) state substate returnData) := by
  sp_layout
  iterate 24 sp_stepK
  exact Triple.seq (jumpWots hfork (by simp) (by omega))
    (Triple.of_imp fun _ h => Known.gas_eq (by omega) h)

/-- The address of layer 2: its tree is 0. -/
abbrev lay2W (tail : U256) : U256 :=
  bitwiseOr 748288838313422294120286634350736906063837462003712#256 tail
abbrev kp2W (leaf tail : U256) : U256 := bitwiseOr (lay2W tail) (bitwiseShl 64#256 leaf)

set_option maxHeartbeats 10000000 in
/-- After the path of layer 1, the code calls the one-time key of layer 2 on the root of layer 1. -/
theorem setup2 (hfork : .shapella ≤ fork) {msg leaf tail : U256} {F : List (Nat × ByteArray)}
    {size gas : Nat} (hgas : 47 ≤ gas) :
    Hoare fork (Known CODE message (Layout.pathStart 1 + 195) [msg, leaf, tail] size F gas state
        substate returnData)
      (Known CODE message Layout.wots [0x1704#256, kp2W leaf tail, msg,
          BitVec.ofNat 256 Layout.l2_after_wots, leaf, lay2W tail]
        size F (gas - 47) state substate returnData) := by
  sp_layout
  iterate 13 sp_stepK
  exact Triple.seq (jumpWots hfork (by simp) (by omega))
    (Triple.of_imp fun _ h => Known.gas_eq (by omega) h)

/-- The word that the code returns: 1 when the 20 high bytes of the root and of the key agree. -/
abbrev rootWord (data : ByteArray) (nd : U256) : U256 :=
  isZero (bitwiseShr 96#256 (bitwiseXor (loadWord data 0x98 32) nd))

/-- After the path of layer 2, the code compares the root with the root of the key and returns. -/
theorem finish (hfork : .shapella ≤ fork) {nd : U256} {size gas low : Nat}
    {F : List (Nat × ByteArray)} (hsize : 32 ≤ size) (hgas : low + 28 ≤ gas) :
    Spec fork (Known CODE message (Layout.pathStart 2 + 795) [nd] size F gas state substate
        returnData)
      (Answers state substate (some (rootWord message.calldata nd)) low) := by
  sp_layout
  iterate 6 sp_stepK
  exact returnBoolAt hfork (k := 0) (by decide) hsize (by simp) (by omega)

end LeanSphincsFv
