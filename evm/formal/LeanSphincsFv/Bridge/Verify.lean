module

public import LeanSphincsFv.Bridge.Fors
public import LeanSphincsFv.Bridge.Path


/-!
# The verdict of the code is the verdict of the scheme

- The scheme's verifier, run, in the order of the code: the digest, the FORS key, then the three
  layers, each a one-time key and a climb.
- On calldata that decodes, the word that the body returns is 1 exactly when the scheme accepts.
-/

@[expose] public section

namespace LeanSphincsFv

open leanSphincs
open EthLib.Base (Fork U256)
open EthLib.Execution.Evm

/-! ## The digest -/

/-- The digest, run, from its hash word: the index of the hypertree leaf and 17 FORS indices. -/
theorem run_digest {R P root m : List UInt8} {dw : U256}
    (h : Spec.run (Spec.keccak256 (R ++ P ++ root ++ Spec.FRAME ++ m)) = (wordBytes dw).data.toList) :
    Spec.run (Spec.digest R P root m) =
      (dw.toNat / 2 ^ 48 % 2 ^ 25 * 2 ^ 5 + dw.toNat / 2 ^ 40 % 2 ^ 5,
        (List.range 17).map fun c => dw.toNat / 2 ^ (246 - 10 * c) % 2 ^ 10) := by
  rw [Spec.digest, run_bind, h, run_pure, wordBytes_toList]
  have hD := dw.isLt
  have e1 : Spec.be 32 dw.toNat = Spec.be 22 (dw.toNat / 2 ^ 80) ++
      (Spec.be 4 (dw.toNat / 2 ^ 48) ++ Spec.be 6 dw.toNat) := by
    rw [show 32 = 22 + 10 from rfl, be_add, show 10 = 4 + 6 from rfl, be_add]
    rfl
  have l22 : (Spec.be 22 (dw.toNat / 2 ^ 80)).length = 22 := length_be _ _
  have l4 : (Spec.be 4 (dw.toNat / 2 ^ 48)).length = 4 := length_be _ _
  rw [e1, List.take_left' l22, List.drop_left' l22, List.take_left' l4, toNat_be, toNat_be]
  have hget : ((Spec.be 22 (dw.toNat / 2 ^ 80) ++ (Spec.be 4 (dw.toNat / 2 ^ 48) ++
      Spec.be 6 dw.toNat)).getD 26 0).toNat = dw.toNat / 2 ^ 40 % 256 := by
    rw [show 6 = 1 + 5 from rfl, be_add]
    simp [List.getD_eq_getElem?_getD, Spec.be,
      UInt8.toNat_ofNat']
  rw [hget]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 25 ∣ 256 ^ 4),
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 5 ∣ 256)]
  · dsimp only
    rw [show Spec.K = 17 from rfl, show Spec.A = 10 from rfl]
    refine List.map_congr_left fun c hc => ?_
    rw [List.mem_range] at hc
    rw [Nat.mod_eq_of_lt (show dw.toNat / 2 ^ 80 < 256 ^ 22 by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num; omega), Nat.div_div_eq_div_mul,
      ← Nat.pow_add, show 80 + (176 - 10 * (c + 1)) = 246 - 10 * c by omega]

/-- One layer of the verifier, run: the one-time key, then the climb of the tree from it. -/
theorem run_verifyLayer (P M s : List UInt8) (index layer : Nat) :
    Spec.run (Spec.verifyLayer P index layer M s) =
      (Spec.run (Spec.wotsPkFromSig P layer (Spec.position index layer).1
        (Spec.position index layer).2 M (s.take 804))).map fun k =>
          Spec.run (Spec.climb (Spec.treeNode P layer (Spec.position index layer).1) k
            (Spec.position index layer).2 (Spec.chunks (s.drop 804) 20)) := by
  rw [Spec.verifyLayer, show 4 + Spec.V * Spec.N = 804 from rfl]
  dsimp only
  rw [run_bind]
  cases Spec.run (Spec.wotsPkFromSig P layer (Spec.position index layer).1
    (Spec.position index layer).2 M (s.take 804)) with
  | none => exact run_pure _
  | some k => exact run_map _ _

section Verify

variable {P root m sig : List UInt8} {index : Nat} {indices : List Nat} {M0 : List UInt8}

/-- The verifier, run, on keys and messages of the right lengths, up to the bottom layer. -/
theorem run_verify (hP : P.length = 20) (hroot : root.length = 20) (hm : m.length = 40)
    (hsig : sig.length = 6772)
    (hd : Spec.run (Spec.digest (sig.take 20) P root m) = (index, indices))
    (hK : Spec.run (Spec.forsPkFromSig P (Spec.position index 0).1 (Spec.position index 0).2 indices
      ((sig.drop 20).take 3740)) = M0) :
    Spec.run (Spec.verify (P ++ root) m sig) =
      match Spec.run (Spec.verifyLayer P index 0 M0 ((sig.drop 3760).take 904)) with
      | none => false
      | some M1 =>
        match Spec.run (Spec.verifyLayer P index 1 M1 ((sig.drop 4664).take 904)) with
        | none => false
        | some M2 =>
          match Spec.run (Spec.verifyLayer P index 2 M2 (sig.drop 5568)) with
          | none => false
          | some M3 => decide (M3 = root) := by
  have hSIG : Spec.SIG = 6772 := by decide
  have hlen : ¬((P ++ root).length ≠ 2 * Spec.N ∨ m.length ≠ Spec.MSG_LEN ∨
      sig.length ≠ Spec.SIG) := by
    simp [hP, hroot, hm, hsig, hSIG, Spec.N, Spec.MSG_LEN]
  rw [Spec.verify, ite_eq_right hlen]
  simp only [show Spec.N = 20 from rfl, show Spec.K * (Spec.A + 1) * 20 = 3740 from rfl,
    show 4 + Spec.V * 20 + 5 * 20 = 904 from rfl, List.take_left' hP, List.drop_left' hP,
    List.drop_drop, Nat.reduceAdd]
  rw [run_bind, hd]
  dsimp only
  rw [run_bind, hK, run_bind]
  cases Spec.run (Spec.verifyLayer P index 0 M0 (List.take 904 (List.drop 3760 sig))) with
  | none => exact run_pure _
  | some M1 =>
    dsimp only
    rw [run_bind]
    cases Spec.run (Spec.verifyLayer P index 1 M1 (List.take 904 (List.drop 4664 sig))) with
    | none => exact run_pure _
    | some M2 =>
      dsimp only
      rw [run_bind]
      cases Spec.run (Spec.verifyLayer P index 2 M2 (List.drop 5568 sig)) with
      | none => exact run_pure _
      | some M3 => exact run_pure _

end Verify

/-! ## The words of a call, as the scheme reads them -/

/-- The statement of the bridge of the one-time key, `run_wotsPkFromSig`. -/
def WotsBridge : Prop :=
  ∀ {data : ByteArray} {P kp msg so : U256} {layer tree leaf : Nat},
    AdrsFits (tailN P) layer tree 0 leaf 0 0 →
    kp.toNat = adrsNum (tailN P) layer tree 0 leaf 0 0 → so.toNat < 2 ^ 32 →
    Spec.run (Spec.wotsPkFromSig ((wordBytes P).data.toList.take 20) layer tree leaf
        (top20 msg).data.toList (bufferRead data so.toNat 804)) =
      if equal 375#256 (sumW (digW data P kp msg so)) = 0 then none
      else some (top20 (keyW data P kp msg so)).data.toList

variable {fork : Fork}

/-- The 20 bytes of `P` are those of the calldata. -/
theorem pBytes_eq (message : Message fork) : pBytes message = bufferRead message.calldata 0x84 20 := by
  rw [pBytes, wordBytes_loadWord_toList, take_bufferRead _ _ (by omega)]

/-- `P` has 20 bytes. -/
theorem length_pBytes (message : Message fork) : (pBytes message).length = 20 := by
  rw [pBytes_eq, bufferRead_length]

/-- The 20 high bytes of a word loaded from the calldata are its 20 bytes. -/
theorem top20_loadWord (data : ByteArray) (o : Nat) :
    (top20 (loadWord data o 32)).data.toList = bufferRead data o 20 := by
  rw [toList_top20, wordBytes_loadWord_toList, take_bufferRead _ _ (by omega)]

/-- The 20 bytes that the code writes from 0x3c: the frame of the context. -/
theorem frame_bytes : (memoryReadBytes (wordBytes FRAMEW) 0 20).data.toList = Spec.FRAME := by
  decide +kernel

/-- The input of the digest: `R`, `P`, the root, the frame and the message. -/
theorem preimage_toList (message : Message fork) :
    (preimage (rRaw message) (pRaw message) (rootRaw message) (m0Word message)
        (m1Raw message)).data.toList =
      bufferRead message.calldata 0x144 20 ++ bufferRead message.calldata 0x84 20 ++
        bufferRead message.calldata 0x98 20 ++ Spec.FRAME ++ bufferRead message.calldata 0xe4 40 := by
  rw [← frame_bytes]
  simp only [preimage, ByteArray.data_append, Array.toList_append, toList_memoryReadBytes,
    List.drop_zero, wordBytes_loadWord_toList, List.append_assoc]
  rw [take_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega),
    take_bufferRead _ _ (by omega), show bufferRead message.calldata 0xe4 40 =
      bufferRead message.calldata 0xe4 32 ++ bufferRead message.calldata 0x104 8 from
      bufferRead_add _ _ 32 8]

/-- The index of the hypertree leaf: the tree of the bottom layer, then its leaf. -/
abbrev indexN (message : Message fork) : Nat := (treeW message).toNat * 2 ^ 5 + (leaf0W message).toNat

/-- **The digest.** The scheme's digest of a call, run, is the tree and the leaf of the code and
its 17 FORS indices. -/
theorem run_digest_call (message : Message fork) :
    Spec.run (Spec.digest (bufferRead message.calldata 0x144 20) (bufferRead message.calldata 0x84 20)
        (bufferRead message.calldata 0x98 20) (bufferRead message.calldata 0xe4 40)) =
      (indexN message, (List.range 17).map (forsIdx message)) := by
  rw [run_digest (dw := hmsgW message) (by rw [wordBytes_keccak, preimage_toList])]
  have ht : (treeW message).toNat = (hmsgW message).toNat / 2 ^ 48 % 2 ^ 25 := by
    rw [toNat_bitwiseAnd, toNat_bitwiseShr, show (48#256 : U256).toNat = 48 from rfl,
      show (33554431#256 : U256).toNat = 2 ^ 25 - 1 from rfl, Nat.land_comm,
      Nat.and_two_pow_sub_one_eq_mod]
  have hl : (leaf0W message).toNat = (hmsgW message).toNat / 2 ^ 40 % 2 ^ 5 := by
    rw [toNat_bitwiseAnd, toNat_bitwiseShr, show (40#256 : U256).toNat = 40 from rfl,
      show (31#256 : U256).toNat = 2 ^ 5 - 1 from rfl, Nat.land_comm,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [indexN, ht, hl]

/-- The tree and the leaf of layer 0. -/
theorem position0 (message : Message fork) :
    Spec.position (indexN message) 0 = ((treeW message).toNat, (leaf0W message).toNat) := by
  have := toNat_leaf0W_lt message
  simp only [Spec.position, Spec.LAYERS, List.take_zero, List.sum_nil, Nat.pow_zero, Nat.div_one,
    List.getD_cons_zero, indexN]
  refine Prod.ext ?_ ?_
  · dsimp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt this,
      Nat.zero_add]
  · dsimp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt this]

/-- The tree and the leaf of layer 1. -/
theorem position1 (message : Message fork) :
    Spec.position (indexN message) 1 =
      ((tree1W (treeW message)).toNat, (leaf1W (treeW message)).toNat) := by
  have := toNat_leaf0W_lt message
  have e : indexN message / 2 ^ 5 = (treeW message).toNat := by
    simp only [indexN]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt this, Nat.zero_add]
  have h1 : (leaf1W (treeW message)).toNat = (treeW message).toNat % 2 ^ 5 := by
    rw [leaf1W, toNat_bitwiseAnd 31#256 (treeW message),
      show (31#256 : U256).toNat = 2 ^ 5 - 1 from rfl, Nat.land_comm, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (tree1W (treeW message)).toNat = (treeW message).toNat / 2 ^ 5 := by
    rw [tree1W, toNat_bitwiseShr 5#256 (treeW message), show (5#256 : U256).toNat = 5 from rfl]
  simp only [Spec.position, Spec.LAYERS, List.take_add_one, List.take_zero, List.getElem?_cons_zero,
    Option.toList_some, List.nil_append, List.sum_cons, List.sum_nil, Nat.add_zero,
    List.getD_cons_succ, List.getD_cons_zero, e]
  rw [h1, h2]

/-- The tree and the leaf of layer 2: the tree is 0. -/
theorem position2 (message : Message fork) :
    Spec.position (indexN message) 2 = (0, (tree1W (treeW message)).toNat) := by
  have := toNat_leaf0W_lt message
  have htr := toNat_treeW_lt message
  have e : indexN message / 2 ^ 10 = (treeW message).toNat / 2 ^ 5 := by
    simp only [indexN]
    rw [show (2 : Nat) ^ 10 = 2 ^ 5 * 2 ^ 5 from rfl, ← Nat.div_div_eq_div_mul, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt this, Nat.zero_add]
  simp only [Spec.position, Spec.LAYERS, List.take_add_one, List.take_zero, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.toList_some, List.nil_append, List.sum_cons, List.sum_nil,
    Nat.add_zero, List.getD_cons_succ, List.getD_cons_zero, List.singleton_append,
    Nat.reduceAdd, e]
  have h2 : (tree1W (treeW message)).toNat = (treeW message).toNat / 2 ^ 5 := by
    rw [tree1W, toNat_bitwiseShr 5#256 (treeW message), show (5#256 : U256).toNat = 5 from rfl]
  rw [h2]
  refine Prod.ext ?_ ?_
  · dsimp only; exact Nat.div_eq_of_lt (by omega)
  · dsimp only; exact Nat.mod_eq_of_lt (by omega)

/-- **A layer.** With the bridge of the one-time key, the scheme's layer is none when the code's
digit sum fails, and otherwise the 20 high bytes of the root of the code's path. -/
theorem run_layer (hW : WotsBridge) {data : ByteArray} {P kp msg so base t : U256}
    {layer tree leaf H : Nat} {idx : Nat} {sig : List UInt8}
    (hpos : Spec.position idx layer = (tree, leaf))
    (hf : AdrsFits (tailN P) layer tree 0 leaf 0 0)
    (hkp : kp.toNat = adrsNum (tailN P) layer tree 0 leaf 0 0) (hso : so.toNat < 2 ^ 32)
    (hbase : base.toNat = adrsNum (tailN P) layer tree 2 0 0 0)
    (hfit : ∀ z i, z ≤ H → i < 2 ^ 32 → AdrsFits (tailN P) layer tree 2 0 z i)
    (hH : 0 < H) (hH32 : H < 2 ^ 32) (ht : t.toNat = leaf) (hleaf : leaf < 2 ^ H)
    (hleaf33 : leaf < 2 ^ 33)
    (hsig1 : sig.take 804 = bufferRead data so.toNat 804)
    (hsig2 : sig.drop 804 = bufferRead data (so.toNat + 804) (20 * H)) :
    Spec.run (Spec.verifyLayer ((wordBytes P).data.toList.take 20) idx layer
        (top20 msg).data.toList sig) =
      if equal 375#256 (sumW (digW data P kp msg so)) = 0 then none
      else some (top20 (pathRootW data P base H (so.toNat + 804) t (keyW data P kp msg so))).data.toList := by
  rw [run_verifyLayer, hpos, hsig1, hW hf hkp hso, hsig2]
  dsimp only
  split
  · rfl
  · rw [Option.map_some, chunks_bufferRead,
      top20_pathRootW hbase hfit hH hH32 ht hleaf hleaf33]

/-- XOR of two numbers is 0 exactly when they are equal. -/
theorem xor_eq_zero_iff {a b : Nat} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have : (a ^^^ b) ^^^ b = 0 ^^^ b := by rw [h]
    rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
  · rintro rfl
    exact Nat.xor_self a

/-- The word that the code returns at the end: 1 exactly when the 20 high bytes of the root are
the root of the key. -/
theorem rootWord_eq (data : ByteArray) (r : U256) :
    rootWord data r = if (top20 r).data.toList = bufferRead data 0x98 20 then 1 else 0 := by
  have e1 : (top20 r).data.toList = Spec.be 20 (r.toNat / 2 ^ 96) := by
    rw [toList_top20, wordBytes_toList, take_be _ (by omega)]; rfl
  have e2 : bufferRead data 0x98 20 = Spec.be 20 ((loadWord data 0x98 32).toNat / 2 ^ 96) := by
    rw [← top20_loadWord, toList_top20, wordBytes_toList, take_be _ (by omega)]; rfl
  have hr := r.isLt
  have hl := (loadWord data 0x98 32).isLt
  have hx : ((loadWord data 0x98 32).toNat ^^^ r.toNat) / 2 ^ 96 =
      (loadWord data 0x98 32).toNat / 2 ^ 96 ^^^ r.toNat / 2 ^ 96 := by
    simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
  have hr' : r.toNat / 2 ^ 96 < 256 ^ 20 := by
    rw [show (256 : Nat) ^ 20 = 2 ^ 160 from rfl, Nat.div_lt_iff_lt_mul (by positivity)]
    simpa using hr
  have hl' : (loadWord data 0x98 32).toNat / 2 ^ 96 < 256 ^ 20 := by
    rw [show (256 : Nat) ^ 20 = 2 ^ 160 from rfl, Nat.div_lt_iff_lt_mul (by positivity)]
    simpa using hl
  have hiff : (top20 r).data.toList = bufferRead data 0x98 20 ↔
      bitwiseShr 96#256 (bitwiseXor (loadWord data 0x98 32) r) = 0 := by
    rw [e1, e2, be_inj, Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt hl', ← BitVec.toNat_inj,
      toNat_bitwiseShr, toNat_bitwiseXor, show (96#256 : U256).toNat = 96 from rfl,
      show (0 : U256).toNat = 0 from rfl, hx, xor_eq_zero_iff]
    exact eq_comm
  unfold rootWord isZero
  by_cases h : (top20 r).data.toList = bufferRead data 0x98 20
  · rw [ite_eq_left (hiff.mp h), ite_eq_left h]
  · rw [ite_eq_right (fun h0 => h (hiff.mpr h0)), ite_eq_right h]

/-- The fields of the addresses of a layer fit their bytes. -/
theorem layerFits {P : U256} {layer tree ty kp w2 w3 : Nat} (hl : layer < 2 ^ 8) (ht : tree < 2 ^ 64)
    (hty : ty < 2 ^ 8) (hkp : kp < 2 ^ 32) (h2 : w2 < 2 ^ 32) (h3 : w3 < 2 ^ 32) :
    AdrsFits (tailN P) layer tree ty kp w2 w3 :=
  ⟨Nat.mod_lt _ (by decide), hl, ht, hty, hkp, h2, h3⟩

set_option maxHeartbeats 4000000 in
/-- The scheme's verdict on the arguments of a call, given the bridge of the one-time key: the
checks of the three digit sums of the code, then the comparison of the root of layer 2. -/
theorem run_verify_call (hW : WotsBridge) (message : Message fork) :
    Spec.run (Spec.verify (args message).pk (args message).message (args message).sig) =
      if equal 375#256 (sumW (dig0W message)) = 0 then false
      else if equal 375#256 (sumW (dig1W message)) = 0 then false
      else if equal 375#256 (sumW (dig2W message)) = 0 then false
      else decide ((top20 (root2W message)).data.toList = bufferRead message.calldata 0x98 20) := by
  have htr := toNat_treeW_lt message
  have hl0 := toNat_leaf0W_lt message
  have hl1 := toNat_leaf1W_lt message
  have ht1 := toNat_tree1W_lt message
  have hpk : bufferRead message.calldata 0x84 40 =
      pBytes message ++ bufferRead message.calldata 0x98 20 := by
    rw [pBytes_eq]; exact bufferRead_add _ _ 20 20
  have hd : Spec.run (Spec.digest ((bufferRead message.calldata 0x144 6772).take 20) (pBytes message)
      (bufferRead message.calldata 0x98 20) (bufferRead message.calldata 0xe4 40)) =
      (indexN message, (List.range 17).map (forsIdx message)) := by
    rw [take_bufferRead _ _ (by omega), pBytes_eq]; exact run_digest_call message
  have hK : Spec.run (Spec.forsPkFromSig (pBytes message) (Spec.position (indexN message) 0).1
      (Spec.position (indexN message) 0).2 ((List.range 17).map (forsIdx message))
      (((bufferRead message.calldata 0x144 6772).drop 20).take 3740)) =
      (top20 (forsPkW message)).data.toList := by
    rw [position0, drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega)]
    exact (top20_forsPkW message).symm
  show Spec.run (Spec.verify (bufferRead message.calldata 0x84 40)
    (bufferRead message.calldata 0xe4 40) (bufferRead message.calldata 0x144 6772)) = _
  rw [hpk, run_verify (length_pBytes message) (bufferRead_length _ _ _) (bufferRead_length _ _ _)
    (bufferRead_length _ _ _) hd hK]
  -- Layer 0.
  rw [run_layer hW (data := message.calldata) (P := pRaw message) (kp := kp0W message)
    (so := 0xff4#256) (base := bitwiseOr TYPE_TREE (lay0W message)) (t := leaf0W message) (H := 5)
    (position0 message) (layerFits (by decide) (by omega) (by decide) (by omega) (by decide)
      (by decide)) (toNat_kp0W message) (by decide) (toNat_treeBase (toNat_lay0W message))
    (fun z i _ hi => layerFits (by decide) (by omega) (by decide) (by decide) (by omega) hi)
    (by decide) (by decide) rfl (by omega) (by omega)
    (by rw [drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega),
      take_bufferRead _ _ (by omega)]; rfl)
    (by rw [drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega),
      drop_bufferRead _ _ (by omega)]; rfl)]
  rw [show (4084#256 : U256).toNat + 804 = 0x1318 from rfl]
  by_cases c0 : equal 375#256 (sumW (dig0W message)) = 0
  · rw [ite_eq_left c0, ite_eq_left c0]
  rw [ite_eq_right c0, ite_eq_right c0]
  dsimp only
  -- Layer 1.
  rw [run_layer hW (data := message.calldata) (P := pRaw message)
    (kp := kp1W (treeW message) (tailW message)) (msg := root0W message)
    (so := 0x137c#256) (base := bitwiseOr TYPE_TREE (lay1W (treeW message) (tailW message)))
    (t := leaf1W (treeW message)) (H := 5)
    (position1 message) (layerFits (by decide) (by omega) (by decide) (by omega) (by decide)
      (by decide)) (toNat_kp1W message) (by decide) (toNat_treeBase (toNat_lay1W message))
    (fun z i _ hi => layerFits (by decide) (by omega) (by decide) (by decide) (by omega) hi)
    (by decide) (by decide) rfl (by omega) (by omega)
    (by rw [drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega),
      take_bufferRead _ _ (by omega)]; rfl)
    (by rw [drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega),
      drop_bufferRead _ _ (by omega)]; rfl)]
  rw [show (4988#256 : U256).toNat + 804 = 0x16a0 from rfl]
  by_cases c1 : equal 375#256 (sumW (dig1W message)) = 0
  · rw [ite_eq_left c1, ite_eq_left c1]
  rw [ite_eq_right c1, ite_eq_right c1]
  dsimp only
  -- Layer 2.
  rw [run_layer hW (data := message.calldata) (P := pRaw message)
    (kp := kp2W (tree1W (treeW message)) (tailW message)) (msg := root1W message)
    (so := 0x1704#256) (base := bitwiseOr TYPE_TREE (lay2W (tailW message)))
    (t := tree1W (treeW message)) (H := 20)
    (position2 message) (layerFits (by decide) (by decide) (by decide) (by omega) (by decide)
      (by decide)) (toNat_kp2W message) (by decide) (toNat_treeBase (toNat_lay2W message))
    (fun z i _ hi => layerFits (by decide) (by decide) (by decide) (by decide) (by omega) hi)
    (by decide) (by decide) rfl (by omega) (by omega)
    (by rw [drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega)]; rfl)
    (by rw [drop_bufferRead _ _ (by omega), drop_bufferRead _ _ (by omega)]; rfl)]
  rw [show (5892#256 : U256).toNat + 804 = 0x1a28 from rfl]
  by_cases c2 : equal 375#256 (sumW (dig2W message)) = 0
  · rw [ite_eq_left c2, ite_eq_left c2]
  rw [ite_eq_right c2, ite_eq_right c2]

/-- **The verdict of the code is the verdict of the scheme**, given the bridge of the one-time
key: the body returns 1 exactly when leanSPHINCS accepts the key, the message and the signature
that the calldata holds where the canonical encoding puts them. -/
theorem verdictW_eq_of (hW : WotsBridge) (message : Message fork) :
    verdictW message = if accepts (args message) then 1 else 0 := by
  have hv := run_verify_call hW message
  unfold accepts
  rw [hv]
  unfold verdictW
  by_cases c0 : equal 375#256 (sumW (dig0W message)) = 0
  · simp only [c0, ↓reduceIte]; rfl
  by_cases c1 : equal 375#256 (sumW (dig1W message)) = 0
  · simp only [c0, c1, ↓reduceIte]; rfl
  by_cases c2 : equal 375#256 (sumW (dig2W message)) = 0
  · simp only [c0, c1, c2, ↓reduceIte]; rfl
  simp only [c0, c1, c2, ↓reduceIte, rootWord_eq, decide_eq_true_eq]

end LeanSphincsFv
