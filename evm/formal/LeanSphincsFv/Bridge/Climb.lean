module

public import LeanSphincsFv.Bridge.Words

/-!
# The levels of the code climb the scheme's trees

- One level of the code is the scheme's tweakable hash of the two children, at the address of
  the parent.
- So `n` levels of the code are the first `n` steps of the scheme's climb.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open leanSphincs

/-- Running a fold of computations runs each one in turn. -/
theorem run_foldlM {α β : Type} (f : β → α → Spec.Perm β) :
    ∀ (L : List α) (v : β), Spec.run (L.foldlM f v) = L.foldl (fun v a => Spec.run (f v a)) v
  | [], v => run_pure v
  | a :: L, v => by
    rw [List.foldlM_cons, run_bind, run_foldlM f L, List.foldl_cons]

/-- The scheme's climb, run, as a fold over the siblings and their heights. -/
theorem run_climb (node : Nat → Nat → List UInt8 → Spec.Perm (List UInt8)) (value : List UInt8)
    (index : Nat) (path : List (List UInt8)) :
    Spec.run (Spec.climb node value index path) =
      path.zipIdx.foldl (fun v p => Spec.run (node (p.2 + 1) (index / 2 ^ (p.2 + 1))
        (if index / 2 ^ p.2 % 2 = 0 then v ++ p.1 else p.1 ++ v))) value := by
  rw [Spec.climb, run_foldlM]

/-- The index after `n` halvings. -/
theorem toNat_shrN (t : U256) : ∀ n, (shrN n t).toNat = t.toNat / 2 ^ n
  | 0 => by simp [shrN]
  | n + 1 => by
    rw [shrN, toNat_bitwiseShr, toNat_shrN t n, show (1#256 : U256).toNat = 1 from rfl,
      Nat.div_div_eq_div_mul, ← Nat.pow_succ]

/-- The 20 bytes of a sibling are those of the calldata. -/
theorem toList_sibBytes (data : ByteArray) (off : Nat) :
    (sibBytes data off).data.toList = bufferRead data off 20 := by
  rw [toList_memoryReadBytes, List.drop_zero, wordBytes_loadWord_toList, take_bufferRead _ _ (by omega)]

/-- The low bit of an index `c * 2 ^ H + s`, halved `n < H` times, is that of `s`. -/
theorem and_one_shrN {t : U256} {c s H n : Nat} (ht : t.toNat = c * 2 ^ H + s) (hn : n < H) :
    bitwiseAnd (shrN n t) 1#256 = 0 ↔ s / 2 ^ n % 2 = 0 := by
  rw [← BitVec.toNat_inj, toNat_bitwiseAnd, toNat_shrN, show (1#256 : U256).toNat = 1 from rfl,
    show (0 : U256).toNat = 0 from rfl, Nat.and_one_is_mod, ht]
  have hp : 2 ^ H = 2 ^ (H - n - 1) * 2 * 2 ^ n := by
    rw [← Nat.pow_succ, ← Nat.pow_add, show H - n - 1 + 1 + n = H by omega]
  have : c * 2 ^ H = (c * 2 ^ (H - n - 1) * 2) * 2 ^ n := by
    rw [hp, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]

/-- **One level.** The 20 high bytes of a level of the code are the scheme's tweakable hash of
the ordered children at the address of the parent. -/
theorem top20_levelW {data : ByteArray} {P base t h : U256} {L T ty k z off : Nat}
    (hbase : base.toNat = adrsNum (tailN P) L T ty k 0 0)
    (hf : AdrsFits (tailN P) L T ty k z (t.toNat / 2)) :
    (top20 (levelW data P base z off t h)).data.toList =
      Spec.run (Spec.th ((wordBytes P).data.toList.take 20) (Spec.adrs L T ty k z (t.toNat / 2))
        (if bitwiseAnd t 1#256 = 0 then (top20 h).data.toList ++ bufferRead data off 20
          else bufferRead data off 20 ++ (top20 h).data.toList)) := by
  rw [levelW, top20_keccak_th hf (toNat_levelAdrs hbase hf.w2 hf.w3)]
  split <;> simp only [ByteArray.data_append, Array.toList_append, toList_sibBytes]

set_option maxHeartbeats 2000000 in
/-- **A climb.** `n` levels of the code from the node `h` at the index `c * 2 ^ H + s` are the
first `n` steps of the scheme's climb from the leaf `s`, at the addresses of `adrs`. -/
theorem top20_nodeW {data : ByteArray} {P base t h : U256} {L T ty k off c s H : Nat}
    (node : Nat → Nat → List UInt8 → Spec.Perm (List UInt8))
    (hbase : base.toNat = adrsNum (tailN P) L T ty k 0 0)
    (hfit : ∀ z i, z < H → i < 2 ^ 32 → AdrsFits (tailN P) L T ty k (z + 1) i)
    (ht : t.toNat = c * 2 ^ H + s) (hs : s < 2 ^ H) (hc : c * 2 ^ H + s < 2 ^ 33)
    (hnode : ∀ z i x, z < H → node (z + 1) i x =
      Spec.th ((wordBytes P).data.toList.take 20) (Spec.adrs L T ty k (z + 1) (c * 2 ^ (H - (z + 1)) + i)) x) :
    ∀ n, n ≤ H →
      (top20 (nodeW data P base off t h n)).data.toList =
        (((List.range n).map fun z => bufferRead data (off + 20 * z) 20).zipIdx).foldl
          (fun v p => Spec.run (node (p.2 + 1) (s / 2 ^ (p.2 + 1))
            (if s / 2 ^ p.2 % 2 = 0 then v ++ p.1 else p.1 ++ v))) (top20 h).data.toList
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := top20_nodeW (data := data) (off := off) (h := h) node hbase hfit ht hs hc hnode n
      (by omega)
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.foldl_append, ← ih]
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_range,
      List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    have hp : 2 ^ H = 2 ^ (H - (n + 1)) * 2 ^ (n + 1) := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hn]
    have hw3 : (shrN n t).toNat / 2 = c * 2 ^ (H - (n + 1)) + s / 2 ^ (n + 1) := by
      rw [toNat_shrN, Nat.div_div_eq_div_mul, ← Nat.pow_succ, ht, hp, ← Nat.mul_assoc,
        Nat.add_comm _ s, Nat.add_mul_div_right s _ (Nat.two_pow_pos _), Nat.add_comm]
    have hlt : c * 2 ^ (H - (n + 1)) + s / 2 ^ (n + 1) < 2 ^ 32 := by
      rw [← hw3, toNat_shrN, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      calc t.toNat / 2 ^ (n + 1) ≤ t.toNat / 2 := Nat.div_le_div_left (by
            have := Nat.one_lt_two_pow_iff.mpr (show n + 1 ≠ 0 by omega); omega) (by decide)
        _ < 2 ^ 32 := by omega
    rw [nodeW, top20_levelW (L := L) (T := T) (ty := ty) (k := k) hbase (by
      rw [hw3]; exact hfit n _ (by omega) hlt), hw3, hnode n _ _ (by omega)]
    by_cases hb : s / 2 ^ n % 2 = 0
    · rw [ite_eq_left ((and_one_shrN ht (by omega)).mpr hb), ite_eq_left hb]
    · rw [ite_eq_right fun h => hb ((and_one_shrN ht (by omega)).mp h), ite_eq_right hb]

end LeanSphincsFv
