import Evm.Proof.Encode
import Proof.Spec.Twin
import Proof.Spec.BridgeKeygen

/-!
# `cverify` is the specification's `verify`

The specification with its hashes as functions (`Spec.Gen` over `Id`), the contract's Keccak the same
function.
-/

namespace leanSphincs.Evm

open Spec

/-! ### Lists -/

theorem chunks_eq (X : Bytes) (n : ℕ) (hX : X.length = n * 18) :
    chunks X 18 = (List.range n).map fun z ↦ (X.drop (18 * z)).take 18 := by
  rw [chunks, toChunks_mul 18 (by decide) n X hX]
  simp [Nat.mul_comm]

theorem chunks_eq' (X : Bytes) (n s : ℕ) (hs : 0 < s) (hX : X.length = n * s) :
    chunks X s = (List.range n).map fun z ↦ (X.drop (s * z)).take s := by
  rw [chunks, toChunks_mul s hs n X hX]
  simp [Nat.mul_comm]

theorem zip_map_range {α β : Type} (f : ℕ → α) (g : ℕ → β) (n : ℕ) :
    ((List.range n).map f).zip ((List.range n).map g) = (List.range n).map fun z ↦ (f z, g z) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem zipIdx_map_range {α : Type} (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).zipIdx = (List.range n).map fun z ↦ (f z, z) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem take_window (Y : Bytes) (a d m : ℕ) (h : a + d + 18 ≤ m) :
    ((((Y.take m).drop a).drop d).take 18) = (Y.drop (a + d)).take 18 := by
  rw [List.drop_drop, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-! ### Calldata -/

/-- The signature lies in the calldata at `off`. -/
structure SigAt (c : Ctx) (off : Word) (sig : Bytes) : Prop where
  fits : off.toNat + sig.length < 2 ^ 256
  at_ : ∀ i, i < sig.length → c.calldata.getD (off.toNat + i) 0 = sig.getD i 0

theorem cd_sig {c : Ctx} {off : Word} {sig : Bytes} (h : SigAt c off sig) (k n : ℕ)
    (hk : k + n ≤ sig.length) :
    c.cd ((off + BitVec.ofNat 256 k).toNat) n = (sig.drop k).take n := by
  have h1 : (off + BitVec.ofNat 256 k).toNat = off.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 256 by have := h.fits; omega),
      Nat.mod_eq_of_lt (by have := h.fits; omega)]
  rw [h1]
  apply List.ext_getElem (by simp [Ctx.cd]; omega)
  intro i h1 h2
  simp only [Ctx.cd, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  rw [Nat.add_assoc, h.at_ _ (by simp [Ctx.cd] at h1; omega), List.getD_eq_getElem]

/-! ### Climbing a tree -/

theorem climb_foldl (node : ℕ → ℕ → Bytes → Id Bytes) (v : Bytes) (index : ℕ)
    (X : Bytes) (n : ℕ) (hX : X.length = n * 18) :
    Id.run (Gen.climb node v index (chunks X 18)) = (List.range n).foldl (fun (v : Bytes) z ↦
      Id.run (node (z + 1) (index / 2 ^ (z + 1)) (if index / 2 ^ z % 2 = 0 then v ++ (X.drop (18 * z)).take 18
        else (X.drop (18 * z)).take 18 ++ v))) v := by
  rw [Gen.climb, chunks_eq X n hX, zipIdx_map_range, List.foldlM_map, List.idRun_foldlM]

/-- A level of a hypertree tree, as the contract computes it, is the specification's tree node. -/
theorem climbStep_tree (H : Hashes Id) (c : Ctx) (hc : c.keccak = H.keccak256) (P : Bytes)
    (hP : P.length = 18) (L : ℕ) (hL : L < 2 ^ 8) (tree leaf : Word) (ht : tree.toNat < 2 ^ 64)
    (hl : leaf.toNat < 2 ^ 32) (off : Word) (sig : Bytes) (hs : SigAt c off sig) (k n : ℕ)
    (hk : k + 18 * n ≤ sig.length) (v : Bytes) (z : ℕ) (hz : z < n) (hz' : z + 1 < 2 ^ 32) :
    climbStep c ((wordOf P).bytes.take 8) leaf (layW P L tree ||| BitVec.ofNat 256 (2 * 2 ^ 96))
        (off + BitVec.ofNat 256 k) 0 v z =
      Id.run (Gen.treeNode H P L tree.toNat (z + 1) (leaf.toNat / 2 ^ (z + 1))
        (if leaf.toNat / 2 ^ z % 2 = 0 then v ++ (((sig.drop k).take (18 * n)).drop (18 * z)).take 18
          else (((sig.drop k).take (18 * n)).drop (18 * z)).take 18 ++ v)) := by
  have hcd : c.cd ((off + BitVec.ofNat 256 k + BitVec.ofNat 256 (18 * (z + 0))).toNat) 18 =
      (((sig.drop k).take (18 * n)).drop (18 * z)).take 18 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, cd_sig hs _ _ (by nlinarith)]
    simp only [Nat.add_zero, List.drop_drop, List.take_take, List.drop_take]
    congr 1; omega
  rw [climbStep, addr_tree P hP L hL tree leaf ht hl z hz', hcd, hc, pair,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [Gen.treeNode, Gen.th, List.append_assoc]
  split_ifs <;> rfl

theorem layer_climb (H : Hashes Id) (c : Ctx) (hc : c.keccak = H.keccak256) (P : Bytes)
    (hP : P.length = 18) (L : ℕ) (hL : L < 2 ^ 8) (tree leaf : Word) (ht : tree.toNat < 2 ^ 64)
    (hl : leaf.toNat < 2 ^ 32) (off : Word) (sig : Bytes) (hs : SigAt c off sig) (k n : ℕ)
    (hk : k + 18 * n ≤ sig.length) (hn : n < 2 ^ 31) (v : Bytes) :
    (List.range n).foldl (climbStep c ((wordOf P).bytes.take 8) leaf
        (layW P L tree ||| BitVec.ofNat 256 (2 * 2 ^ 96)) (off + BitVec.ofNat 256 k) 0) v =
      Id.run (Gen.climb (Gen.treeNode H P L tree.toNat) v leaf.toNat
        (chunks ((sig.drop k).take (18 * n)) 18)) := by
  rw [climb_foldl _ _ _ _ n (by simp; omega)]
  apply List.foldl_ext
  intro v z hz
  rw [List.mem_range] at hz
  exact climbStep_tree H c hc P hP L hL tree leaf ht hl off sig hs k n hk v z hz (by omega)

/-! ### Chains -/

theorem chain_eq (H : Hashes Id) (c : Ctx) (hc : c.keccak = H.keccak256) (P : Bytes)
    (hP : P.length = 18) (L : ℕ) (hL : L < 2 ^ 8) (tree leaf : Word) (ht : tree.toNat < 2 ^ 64)
    (hl : leaf.toNat < 2 ^ 32) (i : ℕ) (hi : i < 256) (x : Bytes) (k : ℕ) :
    chainVal c.keccak ((wordOf P).bytes.take 8 ++ (layW P L tree ||| leaf <<< 64).bytes.take 27 ++
        [i.toUInt8, 0, 0, 0]) x k =
      Id.run (Gen.chain H P L tree.toNat leaf.toNat i x k (W - 1)) := by
  rw [chainVal, Gen.chain, List.idRun_foldlM]
  apply List.foldl_ext
  intro v j hj
  rw [List.mem_range'] at hj
  rw [addr_chain P hP L hL tree leaf ht hl i j hi (by omega), hc]
  rfl

/-! ### One-time keys -/

instance (c : Ctx) (P8 : Bytes) (off : Word) (m : Bytes) (leaf lay : Word) (offW : ℕ) :
    Decidable (layerOk c P8 off m leaf lay offW) := inferInstanceAs (Decidable (_ = _))

theorem idRun_bind {α β : Type} (A : Id α) (B : α → Id β) : (A >>= B).run = (B A.run).run := rfl
theorem idRun_map {α β : Type} (f : α → β) (A : Id α) : (f <$> A).run = f A.run := rfl

theorem ofBytes_toNat (b : Bytes) (hb : b.length = 32) : (ofBytes b).toNat = Spec.toNat b := by
  have := toNat_lt b
  rw [hb] at this
  rw [ofBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by norm_num at this ⊢; omega)]

theorem sum_range_list (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The digits the specification computes are the contract's. -/
theorem digits_eq (H : Hashes Id) (c : Ctx) (hc : c.keccak = H.keccak256)
    (h32 : ∀ d, (c.keccak d).length = 32) (P : Bytes) (hP : P.length = 18) (L : ℕ) (hL : L < 2 ^ 8)
    (tree leaf : Word) (ht : tree.toNat < 2 ^ 64) (hl : leaf.toNat < 2 ^ 32) (off : Word) (sig : Bytes)
    (hs : SigAt c off sig) (k : ℕ) (hk : k + 4 ≤ sig.length) (m : Bytes) :
    Id.run (Gen.digits H P L tree.toNat leaf.toNat m ((sig.drop k).take 4)) =
      (List.range 36).map fun i ↦ (digitsOf c ((wordOf P).bytes.take 8) m (off + BitVec.ofNat 256 k)
        (layW P L tree ||| leaf <<< 64)).toNat / 2 ^ (252 - 4 * i) % 16 := by
  rw [digitsOf, ofBytes_toNat _ (h32 _), cd_sig hs k 4 hk,
    addr_key P hP L hL tree leaf ht hl 7 (by decide), hc]
  simp only [Gen.digits, Spec.V, Spec.ENCODING, List.append_assoc]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [show 256 - 4 * (i + 1) = 252 - 4 * i by omega]
  rfl

theorem wots_eq (H : Hashes Id) (c : Ctx) (hc : c.keccak = H.keccak256)
    (h32 : ∀ d, (c.keccak d).length = 32) (P : Bytes) (hP : P.length = 18) (L : ℕ) (hL : L < 2 ^ 8)
    (tree leaf : Word) (ht : tree.toNat < 2 ^ 64) (hl : leaf.toNat < 2 ^ 32) (off : Word) (sig : Bytes)
    (hs : SigAt c off sig) (k : ℕ) (hk : k + 652 ≤ sig.length) (m : Bytes) :
    let P8 := (wordOf P).bytes.take 8
    let bw := layW P L tree ||| leaf <<< 64
    let D := digitsOf c P8 m (off + BitVec.ofNat 256 k) bw
    Id.run (Gen.wotsPkFromSig H P L tree.toNat leaf.toNat m ((sig.drop k).take 652)) =
      if layerOk c P8 off m leaf (layW P L tree) k then
        some ((c.keccak (P8 ++ (bw ||| BitVec.ofNat 256 (1 * 2 ^ 96)).bytes ++
          (List.range 36).flatMap (endVal c (P8 ++ bw.bytes.take 27) (off + BitVec.ofNat 256 k) D))).take 18)
      else none := by
  intro P8 bw D
  have hd := digits_eq H c hc h32 P hP L hL tree leaf ht hl off sig hs k (by omega) m
  simp only [Gen.wotsPkFromSig, List.take_take, Nat.min_eq_left (show 4 ≤ 652 by omega)]
  rw [idRun_bind, hd, sum_range_list]
  by_cases hok : layerOk c P8 off m leaf (layW P L tree) k
  · have hs' : (∑ i ∈ Finset.range 36, D.toNat / 2 ^ (252 - 4 * i) % 16) = T := hok
    rw [ite_eq_right (fun h ↦ h hs'), ite_eq_left hok]
    have hX : (List.drop 4 (List.take 652 (List.drop k sig))).length = 36 * 18 := by simp; omega
    rw [show N = 18 from rfl, chunks_eq _ 36 hX, zipIdx_map_range, idRun_bind, List.idRun_mapM, List.map_map,
      idRun_map]
    simp only [Gen.th, P8, bw, addr_key P hP L hL tree leaf ht hl 1 (by decide), hc, List.map_map]
    rw [idRun_map, List.flatMap_def, List.map_congr_left (l := List.range 36)
      (g := endVal c (List.take 8 (wordOf P).bytes ++ List.take 27 (layW P L tree ||| leaf <<< 64).bytes)
        (off + BitVec.ofNat 256 k) D)]
    · rfl
    intro z hz
    rw [List.mem_range] at hz
    simp only [Function.comp, endVal, D, P8, bw]
    have g1 : ∀ f : ℕ → ℕ, ((List.range 36).map f).getD z 0 = f z := fun f ↦ by
      simp [List.getD_eq_getElem?_getD, hz]
    have g2 : c.cd (BitVec.toNat (off + BitVec.ofNat 256 k + BitVec.ofNat 256 (4 + 18 * z))) 18 =
        List.take 18 (List.drop (18 * z) (List.drop 4 (List.take 652 (List.drop k sig)))) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, cd_sig hs _ _ (by omega), take_window _ 4 (18 * z) 652 (by omega),
        List.drop_drop]
    rw [g1, g2, chain_eq H c hc P hP L hL tree leaf ht hl z (by omega)]
  · rw [ite_eq_left (show (∑ i ∈ Finset.range 36, D.toNat / 2 ^ (252 - 4 * i) % 16) ≠ T from hok), ite_eq_right hok]
    rfl

/-! ### A layer -/

theorem verifyLayer_eq (H : Hashes Id) (c : Ctx) (hc : c.keccak = H.keccak256)
    (h32 : ∀ d, (c.keccak d).length = 32) (P : Bytes) (hP : P.length = 18) (index L : ℕ) (hL : L < 2 ^ 8)
    (tree leaf : Word) (ht : tree.toNat < 2 ^ 64) (hl : leaf.toNat < 2 ^ 32)
    (hpos : position index L = (tree.toNat, leaf.toNat)) (off : Word) (sig : Bytes)
    (hs : SigAt c off sig) (k n : ℕ) (hk : k + 652 + 18 * n ≤ sig.length) (hn : n < 2 ^ 31) (m : Bytes) :
    Id.run (Gen.verifyLayer H P index L m ((sig.drop k).take (652 + 18 * n))) =
      if layerOk c ((wordOf P).bytes.take 8) off m leaf (layW P L tree) k then
        some (layerVal c ((wordOf P).bytes.take 8) off m leaf (layW P L tree) k (k + 652) n)
      else none := by
  have hw := wots_eq H c hc h32 P hP L hL tree leaf ht hl off sig hs k (by omega) m
  simp only [] at hw
  simp only [Gen.verifyLayer, hpos]
  rw [idRun_bind, show 4 + V * N = 652 from rfl, List.take_take, Nat.min_eq_left (by omega), hw]
  split_ifs with hok
  · rw [idRun_map, layerVal]
    rw [layer_climb H c hc P hP L hL tree leaf ht hl off sig hs (k + 652) n (by omega) hn]
    have hX : List.drop 652 (List.take (652 + 18 * n) (List.drop k sig)) = List.take (18 * n) (List.drop (k + 652) sig) := by
      rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
    rw [hX]
    rfl
  · rfl

/-! ### FORS -/

theorem fors_w3 (c s z : ℕ) (hz : z ≤ 10) :
    (c * 2 ^ 10 + s) / 2 ^ z = c * 2 ^ (10 - z) + s / 2 ^ z := by
  rw [show c * 2 ^ 10 = c * 2 ^ (10 - z) * 2 ^ z by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hz],
    Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]

theorem fors_bit (c s z : ℕ) (hz : z < 10) : (c * 2 ^ 10 + s) / 2 ^ z % 2 = s / 2 ^ z % 2 := by
  rw [fors_w3 c s z hz.le, show 10 - z = (10 - z - 1) + 1 by omega, pow_succ, ← mul_assoc,
    Nat.add_comm, Nat.add_mul_mod_self_right]

/-- The FORS base word of the contract. -/
def forsBase (P : Bytes) (tree leaf : Word) : Word :=
  layW P 0 tree ||| (BitVec.ofNat 256 (3 * 2 ^ 96) ||| leaf <<< 64)

theorem climbStep_fors (H : Hashes Id) (c : Ctx) (hc : c.keccak = H.keccak256) (P : Bytes)
    (hP : P.length = 18) (tree leaf d0 : Word) (ht : tree.toNat < 2 ^ 64) (hl : leaf.toNat < 2 ^ 32)
    (off : Word) (sig : Bytes) (hs : SigAt c off sig) (ci : ℕ) (hci : ci < 16)
    (hk : 18 + 198 * ci + 198 ≤ sig.length) (v : Bytes) (z : ℕ) (hz : z < 10) :
    let s := d0.toNat / 2 ^ (246 - 10 * ci) % 2 ^ 10
    let opening := (sig.drop (18 + 198 * ci)).take 198
    climbStep c ((wordOf P).bytes.take 8) (forsIndex d0 ci) (forsBase P tree leaf)
        (off + BitVec.ofNat 256 (18 + 198 * ci)) 1 v z =
      Id.run (Gen.forsNode H P tree.toNat leaf.toNat ci (z + 1) (s / 2 ^ (z + 1))
        (if s / 2 ^ z % 2 = 0 then v ++ ((opening.drop 18).drop (18 * z)).take 18
          else ((opening.drop 18).drop (18 * z)).take 18 ++ v)) := by
  intro s opening
  have hi := forsIndex_toNat d0 ci hci
  have hcd : c.cd ((off + BitVec.ofNat 256 (18 + 198 * ci) + BitVec.ofNat 256 (18 * (z + 1))).toNat) 18 =
      ((opening.drop 18).drop (18 * z)).take 18 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, cd_sig hs _ _ (by omega), take_window _ 18 (18 * z) 198 (by omega),
      List.drop_drop]
    congr 2; ring
  have hw : (wordOf P).bytes.take 8 ++ ((forsBase P tree leaf ||| BitVec.ofNat 256 ((z + 1) * 2 ^ 32)) |||
      forsIndex d0 ci >>> (z + 1)).bytes = P ++ adrs 0 tree.toNat FORS_TREE leaf.toNat (z + 1)
        (ci * 2 ^ (A - (z + 1)) + s / 2 ^ (z + 1)) := by
    rw [forsBase, BitVec.or_assoc]
    apply addr_fors P hP tree leaf _ ht hl 3 (z + 1) _ (by decide) (by omega)
      (by have : s < 2 ^ 10 := Nat.mod_lt _ (by positivity)
          have := Nat.div_le_self s (2 ^ (z + 1))
          have hp : 2 ^ (10 - (z + 1)) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.mul_le_mul (show ci ≤ 15 by omega) hp
          simp only [A]; omega)
    rw [BitVec.toNat_or, ofNat_shl _ _ (by omega), BitVec.toNat_ushiftRight, hi, Nat.shiftRight_eq_div_pow,
      fors_w3 _ _ _ (by omega)]
    rfl
  rw [climbStep, hw, hcd, hc, pair, BitVec.toNat_ushiftRight, hi, Nat.shiftRight_eq_div_pow, fors_bit _ _ _ hz]
  simp only [Gen.forsNode, Gen.th, List.append_assoc]
  split_ifs <;> rfl

theorem forsRoot_eq (H : Hashes Id) (c : Ctx) (hc : c.keccak = H.keccak256) (P : Bytes)
    (hP : P.length = 18) (tree leaf d0 : Word) (ht : tree.toNat < 2 ^ 64) (hl : leaf.toNat < 2 ^ 32)
    (off : Word) (sig : Bytes) (hs : SigAt c off sig) (ci : ℕ) (hci : ci < 16)
    (hk : 18 + 198 * ci + 198 ≤ sig.length) :
    let s := d0.toNat / 2 ^ (246 - 10 * ci) % 2 ^ 10
    let opening := (sig.drop (18 + 198 * ci)).take 198
    Id.run (do
      let leafHash ← Gen.forsNode H P tree.toNat leaf.toNat ci 0 s (opening.take 18)
      Gen.climb (Gen.forsNode H P tree.toNat leaf.toNat ci) leafHash s (chunks (opening.drop 18) 18)) =
      forsRoot c ((wordOf P).bytes.take 8) d0 (forsBase P tree leaf) off ci := by
  intro s opening
  have hi := forsIndex_toNat d0 ci hci
  have hleaf : (c.keccak ((wordOf P).bytes.take 8 ++ (forsBase P tree leaf ||| forsIndex d0 ci).bytes ++
      c.cd (off + BitVec.ofNat 256 (18 + 198 * ci)).toNat 18)).take 18 =
      Id.run (Gen.forsNode H P tree.toNat leaf.toNat ci 0 s (opening.take 18)) := by
    have hs10 : s < 2 ^ 10 := Nat.mod_lt _ (by positivity)
    rw [forsBase, addr_fors P hP tree leaf _ ht hl 3 0 (ci * 2 ^ 10 + s) (by decide) (by decide) (by omega)
      (by rw [hi]; simp [s]), cd_sig hs _ _ (by omega), hc]
    simp only [Gen.forsNode, Gen.th, List.append_assoc, opening, List.take_take]
    rw [Nat.min_eq_left (by omega)]
    rfl
  have hlen : (opening.drop 18).length = 10 * 18 := by
    simp only [opening, List.length_drop, List.length_take]; omega
  rw [idRun_bind, climb_foldl _ _ _ _ 10 hlen, forsRoot, ← hleaf]
  apply List.foldl_ext
  intro v z hz
  rw [List.mem_range] at hz
  exact (climbStep_fors H c hc P hP tree leaf d0 ht hl off sig hs ci hci hk v z hz).symm

/-! ### The digest -/

/-- `b` bytes from byte `a` of a byte string are a slice of its number. -/
theorem toNat_window (d : Bytes) (a b r : ℕ) (h : d.length = a + (b + r)) :
    Spec.toNat ((d.drop a).take b) = Spec.toNat d / 256 ^ r % 256 ^ b := by
  conv_lhs => rw [← be_toNat d, h, be_add, be_add]
  rw [List.drop_left' (length_be _ _), List.take_left' (length_be _ _), toNat_be]

theorem getD_toNat (d : Bytes) (a r : ℕ) (h : d.length = a + (1 + r)) :
    (d.getD a 0).toNat = Spec.toNat d / 256 ^ r % 256 := by
  have hw := toNat_window d a 1 r h
  rw [pow_one] at hw
  rw [← hw]
  have : a < d.length := by omega
  rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem this]
  simp [Spec.toNat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]

theorem FRAME_eq : (Word.bytes (BitVec.ofNat 256 FRAME1)).take 10 ++ Word.bytes (BitVec.ofNat 256 FRAME2) =
    Spec.FRAME := by decide +kernel

theorem wordOf_take (b : Bytes) (hb : b.length ≤ 32) (k : ℕ) (hk : b.length = k) :
    (wordOf b).bytes.take k = b := by
  rw [wordOf_bytes b hb, ← hk, List.take_left']; rfl

theorem wordOf_full (b : Bytes) (hb : b.length = 32) : (wordOf b).bytes = b := by
  rw [wordOf_bytes b (by omega), hb]; simp

/-- The contract hashes exactly the digest input of the specification. -/
theorem digestInput_eq (c : Ctx) (sig : Bytes) (off : Word) (hs : SigAt c off sig) (hsl : 18 ≤ sig.length)
    (P root m : Bytes) (hP : P.length = 18) (hr : root.length = 18) (hm : m.length = 36) :
    digestInput c (wordOf P) (wordOf root) (wordOf (m.take 32)) (wordOf (m.drop 32)) off.toNat =
      sig.take 18 ++ P ++ root ++ Spec.FRAME ++ m := by
  have h0 : c.cd off.toNat 18 = sig.take 18 := by
    have := cd_sig hs 0 18 (by omega)
    simpa using this
  rw [digestInput, h0, wordOf_take P (by omega) 18 hP, wordOf_take root (by omega) 18 hr, ← FRAME_eq,
    wordOf_full (m.take 32) (by simp; omega), wordOf_take (m.drop 32) (by simp; omega) 4 (by simp; omega)]
  conv_rhs => rw [← List.take_append_drop 32 m]
  simp only [List.append_assoc]

/-- The digest: the index and the FORS indices are slices of the hash's number. -/
theorem digest_eq (H : Hashes Id) (R P root m d : Bytes) (hd : H.keccak256 (R ++ P ++ root ++ Spec.FRAME ++ m) = d)
    (h32 : d.length = 32) :
    Id.run (Gen.digest H R P root m) =
      (Spec.toNat d / 2 ^ 72 % 2 ^ 23 * 2 ^ 5 + Spec.toNat d / 2 ^ 64 % 2 ^ 5,
        (List.range 16).map fun c ↦ Spec.toNat d / 2 ^ (246 - 10 * c) % 2 ^ 10) := by
  simp only [Gen.digest, Spec.K, Spec.A]
  rw [idRun_bind, hd]
  show (_, _) = _
  change (Spec.toNat ((d.drop 20).take 3) % 2 ^ 23 * 2 ^ 5 + (d.getD 23 0).toNat % 2 ^ 5,
      List.map (fun c => Spec.toNat (d.take 20) / 2 ^ (160 - 10 * (c + 1)) % 2 ^ 10) (List.range 16)) = _
  have hD : Spec.toNat d < 2 ^ 256 := by
    have := toNat_lt d; rw [h32] at this; simpa using this
  have hb : Spec.toNat (d.take 20) = Spec.toNat d / 2 ^ 96 := by
    have := toNat_window d 0 20 12 (by rw [h32])
    rw [List.drop_zero] at this
    rw [this, Nat.mod_eq_of_lt]
    · norm_num
    · rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num at hD ⊢; omega
  have hi : Spec.toNat ((d.drop 20).take 3) % 2 ^ 23 = Spec.toNat d / 2 ^ 72 % 2 ^ 23 := by
    rw [toNat_window d 20 3 9 (by rw [h32]), Nat.mod_mod_of_dvd _ (by norm_num)]; norm_num
  have hl : (d.getD 23 0).toNat % 2 ^ 5 = Spec.toNat d / 2 ^ 64 % 2 ^ 5 := by
    rw [getD_toNat d 23 8 (by rw [h32]), Nat.mod_mod_of_dvd _ (by norm_num)]; norm_num
  rw [hb, hi, hl]
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [List.mem_range] at hc
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; omega

/-- The FORS public key. -/
theorem forsPk_eq (H : Hashes Id) (c : Ctx) (hc : c.keccak = H.keccak256) (P : Bytes)
    (hP : P.length = 18) (tree leaf d0 : Word) (ht : tree.toNat < 2 ^ 64) (hl : leaf.toNat < 2 ^ 32)
    (off : Word) (sig : Bytes) (hs : SigAt c off sig) (hk : 18 + 16 * 198 ≤ sig.length) :
    Id.run (Gen.forsPkFromSig H P tree.toNat leaf.toNat
        ((List.range 16).map fun ci ↦ d0.toNat / 2 ^ (246 - 10 * ci) % 2 ^ 10) ((sig.drop 18).take (16 * 198))) =
      (c.keccak ((wordOf P).bytes.take 8 ++ (layW P 0 tree ||| (BitVec.ofNat 256 (4 * 2 ^ 96) ||| leaf <<< 64)).bytes ++
        (List.range 16).flatMap (forsRoot c ((wordOf P).bytes.take 8) d0 (forsBase P tree leaf) off))).take 18 := by
  have hX : ((sig.drop 18).take (16 * 198)).length = 16 * 198 := by simp; omega
  have ha : layW P 0 tree ||| (BitVec.ofNat 256 (4 * 2 ^ 96) ||| leaf <<< 64) =
      (layW P 0 tree ||| leaf <<< 64) ||| BitVec.ofNat 256 (4 * 2 ^ 96) := by
    rw [BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 256 _), ← BitVec.or_assoc]
  simp only [Gen.forsPkFromSig, Spec.A, Spec.N]
  rw [chunks_eq' _ 16 198 (by decide) hX, zip_map_range, zipIdx_map_range, idRun_bind, List.idRun_mapM,
    List.map_map, ha, addr_key P hP 0 (by decide) tree leaf ht hl 4 (by decide), hc, List.flatMap_def]
  simp only [Gen.th]
  rw [List.map_congr_left (l := List.range 16)
    (g := forsRoot c ((wordOf P).bytes.take 8) d0 (forsBase P tree leaf) off)]
  · rfl
  intro ci hci
  rw [List.mem_range] at hci
  have hop : (((sig.drop 18).take (16 * 198)).drop (198 * ci)).take 198 = (sig.drop (18 + 198 * ci)).take 198 := by
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
  rw [← forsRoot_eq H c hc P hP tree leaf d0 ht hl off sig hs ci hci (by omega), Function.comp, hop]

/-! ### Positions -/

theorem and_mask (x : Word) (k : ℕ) (hk : k ≤ 256) :
    (x &&& BitVec.ofNat 256 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk; omega),
    Nat.and_two_pow_sub_one_eq_mod]

theorem shr_toNat (x : Word) (k : ℕ) : (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The three positions of an index, as the contract computes them. -/
theorem positions (t l : ℕ) (ht : t < 2 ^ 23) (hl : l < 2 ^ 5) :
    position (t * 2 ^ 5 + l) 0 = (t, l) ∧ position (t * 2 ^ 5 + l) 1 = (t / 2 ^ 5, t % 2 ^ 5) ∧
      position (t * 2 ^ 5 + l) 2 = (t / 2 ^ 5 / 2 ^ 18, t / 2 ^ 5 % 2 ^ 18) := by
  have h0 : (t * 2 ^ 5 + l) / 2 ^ 5 = t := by omega
  have h1 : (t * 2 ^ 5 + l) / 2 ^ 10 = t / 2 ^ 5 := by omega
  refine ⟨?_, ?_, ?_⟩ <;> simp only [position, Spec.LAYERS] <;> norm_num <;> omega

/-! ### The end of `verify` -/

theorem foldl_len18 (f : Bytes → ℕ → Bytes) (hf : ∀ v z, (f v z).length = 18) (n : ℕ) (v : Bytes) :
    ((List.range (n + 1)).foldl f v).length = 18 := by
  rw [List.range_succ, List.foldl_append]; exact hf _ _

theorem layerVal_len (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (P8 : Bytes) (off : Word) (m : Bytes)
    (leaf lay : Word) (offW offP n : ℕ) : (layerVal c P8 off m leaf lay offW offP (n + 1)).length = 18 := by
  rw [layerVal]
  exact foldl_len18 _ (fun v z ↦ by rw [climbStep, List.length_take, h32]; rfl) n _

theorem wordOf_inj (a b : Bytes) (ha : a.length = 18) (hb : b.length = 18) : wordOf a = wordOf b ↔ a = b := by
  constructor
  · intro h
    have := congrArg Word.bytes h
    rw [wordOf_bytes a (by omega), wordOf_bytes b (by omega), ha, hb] at this
    exact List.append_cancel_right this
  · rintro rfl; rfl

theorem root_eq (h root : Bytes) (hh : h.length = 18) (hr : root.length = 18) :
    ofBytes (h ++ List.replicate 14 0) = wordOf root ↔ h = root := by
  rw [← wordOf_inj h root hh hr]
  conv_rhs => rw [wordOf, hh]

theorem shl_zero (x : Word) (k j : ℕ) (hx : x.toNat = j * 2 ^ (256 - k)) (hk : k ≤ 256) : x <<< k = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, hx, Nat.shiftLeft_eq, mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  simp

theorem padding (P m1 : Bytes) (hP : P.length = 18) (hm : m1.length = 4) :
    (wordOf P <<< 144 ||| wordOf m1 <<< 32) = 0 := by
  rw [shl_zero _ 144 (Spec.toNat P) (by rw [wordOf_toNat P (by omega), hP]) (by norm_num),
    shl_zero _ 32 (Spec.toNat m1) (by rw [wordOf_toNat m1 (by omega), hm]) (by norm_num)]
  rfl

end leanSphincs.Evm
