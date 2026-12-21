module

public import LeanSphincsFv.Bridge.Climb

/-!
# The FORS key of the code is the FORS key of the scheme

- Each root of the code is the scheme's climb of its tree, from the hash of its opened secret.
- The FORS key of the code is the scheme's hash of the 17 roots.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open leanSphincs

/-- OR of a low word into a base whose two last words are 0: the last word. -/
theorem toNat_or_low {t B : U256} {T L tr ty k : Nat} (hB : B.toNat = adrsNum T L tr ty k 0 0)
    (ht : t.toNat < 2 ^ 32) : (bitwiseOr t B).toNat = adrsNum T L tr ty k 0 t.toNat := by
  rw [toNat_bitwiseOr, hB, or_eq_add' (k := 64) (by omega) (adrsNum_mod64 T L tr ty k)]
  unfold adrsNum
  ring

/-- The scheme's FORS key from a signature, run: the hash of the 17 roots of the climbs. -/
theorem run_forsPkFromSig (P : List UInt8) (tree leaf : Nat) (idx : Nat → Nat)
    (sig : List UInt8) (hsig : sig.length = 17 * 220) :
    Spec.run (Spec.forsPkFromSig P tree leaf ((List.range 17).map idx) sig) =
      Spec.run (Spec.th P (Spec.adrs 0 tree Spec.FORS_ROOTS leaf)
        ((List.range 17).map fun c => Spec.run (do
          let l ← Spec.forsNode P tree leaf c 0 (idx c) (((sig.drop (c * 220)).take 220).take 20)
          Spec.climb (Spec.forsNode P tree leaf c) l (idx c)
            (Spec.chunks (((sig.drop (c * 220)).take 220).drop 20) 20))).flatten) := by
  rw [Spec.forsPkFromSig, run_bind, show (Spec.A + 1) * Spec.N = 220 from rfl, Spec.chunks,
    toChunks_mul 220 (by decide) 17 sig hsig, List.zip_map', zipIdx_map_range, run_mapM,
    List.map_map]
  rfl

variable {fork : Fork}

/-- The fields of the FORS addresses of a call fit their bytes. -/
theorem forsFits (message : Message fork) {ty w2 w3 : Nat} (hty : ty < 2 ^ 8) (hw2 : w2 < 2 ^ 32)
    (hw3 : w3 < 2 ^ 32) :
    AdrsFits (tailN (pRaw message)) 0 (treeW message).toNat ty (leaf0W message).toNat w2 w3 :=
  ⟨Nat.mod_lt _ (by decide), by decide, by have := toNat_treeW_lt message; omega, hty,
    by have := toNat_leaf0W_lt message; omega, hw2, hw3⟩

/-- The index of FORS tree `c` of a call. -/
abbrev forsIdx (message : Message fork) (c : Nat) : Nat :=
  (hmsgW message).toNat / 2 ^ (246 - 10 * c) % 2 ^ 10

/-- The 20 bytes of `P` of a call. -/
abbrev pBytes (message : Message fork) : List UInt8 := (wordBytes (pRaw message)).data.toList.take 20

/-- The opened secret of tree `c`, hashed: the scheme's FORS leaf. -/
theorem top20_forsLeafW (message : Message fork) {c : Nat} (hc : c < 17) :
    (top20 (forsLeafW message.calldata (pRaw message) (forsBaseW message) (hmsgW message) c)).data.toList =
      Spec.run (Spec.forsNode (pBytes message) (treeW message).toNat (leaf0W message).toNat c 0
        (forsIdx message c) (bufferRead message.calldata (0x158 + 220 * c) 20)) := by
  have ht := toNat_forsT (hmsgW message) hc
  have hlt : (forsT (hmsgW message) c).toNat < 2 ^ 32 := by
    rw [ht]; have := Nat.mod_lt ((hmsgW message).toNat / 2 ^ (256 - 10 * (c + 1))) (show 0 < 2 ^ 10 by decide); omega
  rw [forsLeafW, top20_keccak_th (forsFits message (by decide) (by decide) hlt)
    (toNat_or_low (toNat_forsBaseW message) hlt), Spec.forsNode, toList_sibBytes, ht]
  simp only [Spec.FORS_TREE, show Spec.A = 10 from rfl, Nat.sub_zero, pBytes,
    forsIdx, show 256 - 10 * (c + 1) = 246 - 10 * c by omega, show (2 : Nat) ^ 10 = 1024 from rfl]

set_option maxHeartbeats 1000000 in
/-- **The root of tree `c`.** The 20 high bytes of the root of the code are the scheme's climb of
tree `c`, from the hash of its opened secret. -/
theorem top20_forsRootW (message : Message fork) {c : Nat} (hc : c < 17) :
    (top20 (forsRootW message c)).data.toList =
      Spec.run (do
        let l ← Spec.forsNode (pBytes message) (treeW message).toNat (leaf0W message).toNat c 0
          (forsIdx message c) (bufferRead message.calldata (0x158 + 220 * c) 20)
        Spec.climb (Spec.forsNode (pBytes message) (treeW message).toNat (leaf0W message).toNat c) l
          (forsIdx message c)
          ((List.range 10).map fun z => bufferRead message.calldata (0x16c + 220 * c + 20 * z) 20)) := by
  have ht := toNat_forsT (hmsgW message) hc
  have hs : forsIdx message c < 2 ^ 10 := Nat.mod_lt _ (by decide)
  have ht' : (forsT (hmsgW message) c).toNat = c * 2 ^ 10 + forsIdx message c := by
    rw [ht, show 256 - 10 * (c + 1) = 246 - 10 * c by omega]
    simp only [forsIdx, show (2 : Nat) ^ 10 = 1024 from rfl]
  have hnode : ∀ z i x, z < 10 →
      Spec.forsNode (pBytes message) (treeW message).toNat (leaf0W message).toNat c (z + 1) i x =
        Spec.th ((wordBytes (pRaw message)).data.toList.take 20)
          (Spec.adrs 0 (treeW message).toNat 3 (leaf0W message).toNat (z + 1)
            (c * 2 ^ (10 - (z + 1)) + i)) x := by
    intro z i x _
    rfl
  have h9 := top20_nodeW (data := message.calldata) (off := 0x16c + 220 * c)
    (h := forsLeafW message.calldata (pRaw message) (forsBaseW message) (hmsgW message) c)
    (Spec.forsNode (pBytes message) (treeW message).toNat (leaf0W message).toNat c)
    (toNat_forsBaseW message) (fun z i _ hi => forsFits message (by decide) (by omega) hi) ht' hs
    (by omega) hnode 9 (by omega)
  rw [run_bind, run_climb, ← top20_forsLeafW message hc, List.range_succ, List.map_append,
    List.zipIdx_append, List.foldl_append, ← h9]
  simp only [List.map_cons, List.map_nil, List.length_map, List.length_range, List.zipIdx_cons,
    List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add]
  have hw : (bitwiseOr (BitVec.ofNat 256 (10 * 2 ^ 32 + c)) (forsBaseW message)).toNat =
      adrsNum (tailN (pRaw message)) 0 (treeW message).toNat 3 (leaf0W message).toNat 10 c :=
    toNat_or_words (toNat_forsBaseW message) (by decide) (by omega)
  rw [forsRootW, lastW, top20_keccak_th (forsFits message (by decide) (by decide) (by omega)) hw,
    hnode 9 _ _ (by omega), show c * 2 ^ (10 - (9 + 1)) + forsIdx message c / 2 ^ (9 + 1) = c by
      rw [Nat.div_eq_of_lt hs]; simp]
  by_cases hb : forsIdx message c / 2 ^ 9 % 2 = 0
  · rw [ite_eq_left ((and_one_shrN ht' (by omega)).mpr hb), ite_eq_left hb]
    simp only [ByteArray.data_append, Array.toList_append, toList_sibBytes]
  · rw [ite_eq_right fun h => hb ((and_one_shrN ht' (by omega)).mp h), ite_eq_right hb]
    simp only [ByteArray.data_append, Array.toList_append, toList_sibBytes]

/-- The bytes of the roots of the first `n` trees. -/
theorem toList_forsRoots (message : Message fork) : ∀ n,
    (forsRoots message n).data.toList =
      ((List.range n).map fun c => (top20 (forsRootW message c)).data.toList).flatten
  | 0 => rfl
  | n + 1 => by
    rw [forsRoots, ByteArray.data_append, Array.toList_append, toList_forsRoots message n,
      List.range_succ, List.map_append, List.flatten_append]
    simp

/-- **The FORS key.** The 20 high bytes of the FORS key of the code are the scheme's FORS key from
the signature, at the tree and the leaf of the bottom layer and the 17 indices of the digest. -/
theorem top20_forsPkW (message : Message fork) :
    (top20 (forsPkW message)).data.toList =
      Spec.run (Spec.forsPkFromSig (pBytes message) (treeW message).toNat (leaf0W message).toNat
        ((List.range 17).map (forsIdx message)) (bufferRead message.calldata 0x158 3740)) := by
  rw [run_forsPkFromSig _ _ _ _ _ (bufferRead_length _ _ _), forsPkW,
    top20_keccak_th (forsFits message (by decide) (by decide) (by decide))
      (toNat_rootsAdrsW message), toList_forsRoots]
  refine congrArg (fun L => Spec.run (Spec.th _ _ (List.flatten L)))
    (List.map_congr_left fun c hc => ?_)
  rw [List.mem_range] at hc
  rw [top20_forsRootW message hc, drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega),
    take_bufferRead _ _ (by omega), drop_bufferRead _ _ (by omega),
    show (220 : Nat) - 20 = 20 * 10 from rfl, chunks_bufferRead,
    show 0x158 + c * 220 + 20 = 0x16c + 220 * c by omega, show 0x158 + c * 220 = 0x158 + 220 * c by omega]

end LeanSphincsFv
