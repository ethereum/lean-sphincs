module

public import LeanSphincsFv.Bridge.Climb

/-!
# The paths of the code climb the trees of the hypertree

- The path of a layer of the code, from its one-time key, is the scheme's climb of the tree of the
  layer, with the last level at index 0.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open leanSphincs

set_option maxHeartbeats 1000000 in
/-- **A path.** The 20 high bytes of the root of a path of height `H` of the code, from the key
`w` at the leaf `s`, are the scheme's climb of the tree of layer `L` and tree `T`. -/
theorem top20_pathRootW {data : ByteArray} {P base t w : U256} {L T H off s : Nat}
    (hbase : base.toNat = adrsNum (tailN P) L T 2 0 0 0)
    (hfit : ∀ z i, z ≤ H → i < 2 ^ 32 → AdrsFits (tailN P) L T 2 0 z i)
    (hH : 0 < H) (hH32 : H < 2 ^ 32) (ht : t.toNat = s) (hs : s < 2 ^ H) (hs33 : s < 2 ^ 33) :
    (top20 (pathRootW data P base H off t w)).data.toList =
      Spec.run (Spec.climb (Spec.treeNode ((wordBytes P).data.toList.take 20) L T)
        (top20 w).data.toList s ((List.range H).map fun z => bufferRead data (off + 20 * z) 20)) := by
  have ht' : t.toNat = 0 * 2 ^ H + s := by rw [ht]; simp
  have hnode : ∀ z i x, z < H →
      Spec.treeNode ((wordBytes P).data.toList.take 20) L T (z + 1) i x =
        Spec.th ((wordBytes P).data.toList.take 20) (Spec.adrs L T 2 0 (z + 1) (0 * 2 ^ (H - (z + 1)) + i)) x := by
    intro z i x _
    simp only [Spec.treeNode, Spec.TREE, Nat.zero_mul, Nat.zero_add]
  have hN := top20_nodeW (data := data) (off := off) (h := w)
    (Spec.treeNode ((wordBytes P).data.toList.take 20) L T) hbase
    (fun z i hz hi => hfit (z + 1) i (by omega) hi) ht' hs (by omega) hnode (H - 1) (by omega)
  obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hN ⊢
  rw [run_climb, List.range_succ, List.map_append, List.zipIdx_append, List.foldl_append, ← hN]
  simp only [List.map_cons, List.map_nil, List.length_map, List.length_range, List.zipIdx_cons,
    List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add]
  have hw := toNat_or_words (z := H' + 1) (w := 0) hbase hH32 (by decide)
  simp only [Nat.add_zero] at hw
  rw [pathRootW, Nat.add_sub_cancel, lastW,
    top20_keccak_th (hfit (H' + 1) 0 le_rfl (by decide)) hw, Spec.treeNode, Spec.TREE,
    Nat.div_eq_of_lt hs]
  have hb := and_one_shrN (n := H') ht' (by omega)
  by_cases hbit : s / 2 ^ H' % 2 = 0
  · rw [ite_eq_left (hb.mpr hbit), ite_eq_left hbit]
    simp only [ByteArray.data_append, Array.toList_append, toList_sibBytes]
  · rw [ite_eq_right fun h => hbit (hb.mp h), ite_eq_right hbit]
    simp only [ByteArray.data_append, Array.toList_append, toList_sibBytes]

end LeanSphincsFv
