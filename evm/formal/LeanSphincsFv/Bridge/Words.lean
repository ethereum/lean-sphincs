module

public import LeanSphincsFv.Bridge.Base

/-!
# The address words of the code, as numbers

- The code builds each address word by OR of fields that do not overlap: the last 10 bytes of
  `P`, the layer, the tree, the type, the key pair and the two last words.
- So each word is the number `adrsNum` of its fields.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm

/-- A field `x` OR-ed into the gap between a high part `H` and a low part `L` adds up. -/
theorem or_gap {H x L a b : Nat} (hH : H % 2 ^ b = 0) (hx : x % 2 ^ a = 0) (hxb : x < 2 ^ b)
    (hL : L < 2 ^ a) (hab : a ≤ b) : x ||| (H + L) = H + (x + L) := by
  have hpa : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
  have hHL : H ||| L = H + L := or_eq_add (k := b) hH (by omega)
  have hxL : x + L < 2 ^ b := by
    obtain ⟨q, rfl⟩ : 2 ^ a ∣ x := Nat.dvd_of_mod_eq_zero hx
    have hb' : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hb'] at hxb ⊢
    have hq : q < 2 ^ (b - a) := Nat.lt_of_mul_lt_mul_left hxb
    calc 2 ^ a * q + L < 2 ^ a * q + 2 ^ a := by omega
      _ = 2 ^ a * (q + 1) := by ring
      _ ≤ 2 ^ a * 2 ^ (b - a) := Nat.mul_le_mul_left _ hq
  rw [← hHL, ← Nat.lor_assoc, Nat.lor_comm x H, Nat.lor_assoc, or_eq_add hx hL,
    or_eq_add hH hxL]

/-- An address number is a multiple of `2 ^ 32` when its last word is 0. -/
theorem adrsNum_mod32 (tail layer tree typ kp w2 : Nat) :
    adrsNum tail layer tree typ kp w2 0 % 2 ^ 32 = 0 := by
  unfold adrsNum
  rw [Nat.add_zero, show tail * 2 ^ 176 + layer * 2 ^ 168 + tree * 2 ^ 104 + typ * 2 ^ 96 +
    kp * 2 ^ 64 + w2 * 2 ^ 32 = 2 ^ 32 * (tail * 2 ^ 144 + layer * 2 ^ 136 + tree * 2 ^ 72 +
    typ * 2 ^ 64 + kp * 2 ^ 32 + w2) by ring]
  exact Nat.mul_mod_right _ _

/-- An address number is a multiple of `2 ^ 64` when its two last words are 0. -/
theorem adrsNum_mod64 (tail layer tree typ kp : Nat) :
    adrsNum tail layer tree typ kp 0 0 % 2 ^ 64 = 0 := by
  unfold adrsNum
  rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero, show tail * 2 ^ 176 + layer * 2 ^ 168 +
    tree * 2 ^ 104 + typ * 2 ^ 96 + kp * 2 ^ 64 = 2 ^ 64 * (tail * 2 ^ 112 + layer * 2 ^ 104 +
    tree * 2 ^ 40 + typ * 2 ^ 32 + kp) by ring]
  exact Nat.mul_mod_right _ _

/-- An address number below `2 ^ 256`. -/
theorem adrsNum_lt {tail layer tree typ kp w2 w3 : Nat} (hf : AdrsFits tail layer tree typ kp w2 w3) :
    adrsNum tail layer tree typ kp w2 w3 < 2 ^ 256 := by
  have := hf.tail; have := hf.layer; have := hf.tree; have := hf.typ; have := hf.kp
  have := hf.w2; have := hf.w3
  unfold adrsNum
  set_option maxRecDepth 8192 in omega

/-- **A level.** The address of a level: the base, the height `z` and the index halved. -/
theorem toNat_levelAdrs {B t : U256} {T L tr ty k z : Nat} (hB : B.toNat = adrsNum T L tr ty k 0 0)
    (hz : z < 2 ^ 32) (ht : t.toNat / 2 < 2 ^ 32) :
    (levelAdrs B z t).toNat = adrsNum T L tr ty k z (t.toNat / 2) := by
  have hz' : z * 2 ^ 32 < 2 ^ 64 := by omega
  rw [toNat_bitwiseOr, toNat_bitwiseOr, toNat_bitwiseShr,
    toNat_ofNat_lt (show z * 2 ^ 32 < 2 ^ 256 by omega), hB]
  simp only [show (1#256 : U256).toNat = 1 from rfl, Nat.pow_one]
  rw [or_eq_add' hz' (adrsNum_mod64 T L tr ty k)]
  have hm : (adrsNum T L tr ty k 0 0 + z * 2 ^ 32) % 2 ^ 32 = 0 := by
    rw [Nat.add_mod, show adrsNum T L tr ty k 0 0 % 2 ^ 32 = 0 by
      have := adrsNum_mod64 T L tr ty k; omega, Nat.mul_mod_left]
    rfl
  rw [or_eq_add' ht hm]
  unfold adrsNum
  ring

/-- **The last words.** OR of the two last words into a base whose last words are 0. -/
theorem toNat_or_words {B : U256} {T L tr ty k z w : Nat} (hB : B.toNat = adrsNum T L tr ty k 0 0)
    (hz : z < 2 ^ 32) (hw : w < 2 ^ 32) :
    (bitwiseOr (BitVec.ofNat 256 (z * 2 ^ 32 + w)) B).toNat = adrsNum T L tr ty k z w := by
  rw [toNat_bitwiseOr, toNat_ofNat_lt (by omega), hB,
    or_eq_add' (by omega) (adrsNum_mod64 T L tr ty k)]
  unfold adrsNum
  ring

/-- **The type.** OR of a type into an address of type 0 with no last words. -/
theorem toNat_or_typ {K c : U256} {T L tr k ty : Nat} (hK : K.toNat = adrsNum T L tr 0 k 0 0)
    (hc : c.toNat = ty * 2 ^ 96) (hty : ty < 2 ^ 8) (hk : k < 2 ^ 32) :
    (bitwiseOr c K).toNat = adrsNum T L tr ty k 0 0 := by
  rw [toNat_bitwiseOr, hK, hc]
  have e : adrsNum T L tr 0 k 0 0 = (T * 2 ^ 176 + L * 2 ^ 168 + tr * 2 ^ 104) + k * 2 ^ 64 := by
    unfold adrsNum; ring
  rw [e, or_gap (a := 96) (b := 104) (by
      rw [show T * 2 ^ 176 + L * 2 ^ 168 + tr * 2 ^ 104 = 2 ^ 104 * (T * 2 ^ 72 + L * 2 ^ 64 + tr)
        by ring]; exact Nat.mul_mod_right _ _) (Nat.mul_mod_left _ _) (by omega) (by omega)
      (by omega)]
  unfold adrsNum
  ring

/-- **The key pair.** OR of a key pair into an address of type 0 with no key pair. -/
theorem toNat_or_kp {Y x : U256} {T L tr : Nat} (hY : Y.toNat = adrsNum T L tr 0 0 0 0)
    (hx : x.toNat < 2 ^ 32) :
    (bitwiseOr Y (bitwiseShl 64#256 x)).toNat = adrsNum T L tr 0 x.toNat 0 0 := by
  rw [toNat_bitwiseOr, toNat_bitwiseShl, show (64#256 : U256).toNat = 64 from rfl,
    Nat.mod_eq_of_lt (by omega), hY]
  have e : adrsNum T L tr 0 0 0 0 = 2 ^ 104 * (T * 2 ^ 72 + L * 2 ^ 64 + tr) := by
    unfold adrsNum; ring
  rw [e, or_eq_add (k := 104) (Nat.mul_mod_right _ _) (by omega)]
  unfold adrsNum
  ring

/-- **The tree.** OR of a tree under the last 10 bytes of `P`. -/
theorem toNat_or_tree {Tw x : U256} {T : Nat} (hT : Tw.toNat = T * 2 ^ 176) (hx : x.toNat < 2 ^ 64) :
    (bitwiseOr Tw (bitwiseShl 104#256 x)).toNat = adrsNum T 0 x.toNat 0 0 0 0 := by
  rw [toNat_bitwiseOr, toNat_bitwiseShl, show (104#256 : U256).toNat = 104 from rfl,
    Nat.mod_eq_of_lt (by omega), hT, or_eq_add (k := 176) (Nat.mul_mod_left _ _) (by omega)]
  unfold adrsNum
  ring

/-- **The layer.** OR of a layer into an address of layer 0, type 0 and no key pair. -/
theorem toNat_or_layer {Y c : U256} {T tr L : Nat} (hY : Y.toNat = adrsNum T 0 tr 0 0 0 0)
    (hc : c.toNat = L * 2 ^ 168) (hL : L < 2 ^ 8) (htr : tr < 2 ^ 64) :
    (bitwiseOr c Y).toNat = adrsNum T L tr 0 0 0 0 := by
  rw [toNat_bitwiseOr, hY, hc]
  have e : adrsNum T 0 tr 0 0 0 0 = T * 2 ^ 176 + tr * 2 ^ 104 := by unfold adrsNum; ring
  rw [e, or_gap (a := 168) (b := 176) (Nat.mul_mod_left _ _) (Nat.mul_mod_left _ _) (by omega)
    (by omega) (by omega)]
  unfold adrsNum
  ring

/-! ## The words of `P` -/

variable {fork : Fork}

/-- The word of the last 10 bytes of `P`, in its 10 high bytes. -/
theorem toNat_tailW (message : Message fork) :
    (tailW message).toNat = tailN (pRaw message) * 2 ^ 176 := by
  rw [toNat_bitwiseShl, toNat_bitwiseShr, show (96#256 : U256).toNat = 96 from rfl,
    show (176#256 : U256).toNat = 176 from rfl,
    show (2 : Nat) ^ 256 = 2 ^ 80 * 2 ^ 176 from rfl, Nat.mul_mod_mul_right]

/-- The tree of the bottom layer is below `2 ^ 25`. -/
theorem toNat_treeW_lt (message : Message fork) : (treeW message).toNat < 2 ^ 25 := by
  rw [toNat_bitwiseAnd, show (33554431#256 : U256).toNat = 2 ^ 25 - 1 from rfl]
  exact Nat.lt_of_le_of_lt Nat.and_le_left (by decide)

/-- The leaf of the bottom layer is below `2 ^ 5`. -/
theorem toNat_leaf0W_lt (message : Message fork) : (leaf0W message).toNat < 2 ^ 5 := by
  rw [toNat_bitwiseAnd, show (31#256 : U256).toNat = 2 ^ 5 - 1 from rfl]
  exact Nat.lt_of_le_of_lt Nat.and_le_left (by decide)

/-- The address word of layer 0 at its tree. -/
theorem toNat_lay0W (message : Message fork) :
    (lay0W message).toNat = adrsNum (tailN (pRaw message)) 0 (treeW message).toNat 0 0 0 0 :=
  toNat_or_tree (toNat_tailW message) (by have := toNat_treeW_lt message; omega)

/-- The address word of the key pair of layer 0. -/
theorem toNat_kp0W (message : Message fork) :
    (kp0W message).toNat =
      adrsNum (tailN (pRaw message)) 0 (treeW message).toNat 0 (leaf0W message).toNat 0 0 :=
  toNat_or_kp (toNat_lay0W message) (by have := toNat_leaf0W_lt message; omega)

/-- The address word of the FORS key. -/
theorem toNat_rootsAdrsW (message : Message fork) :
    (rootsAdrsW message).toNat =
      adrsNum (tailN (pRaw message)) 0 (treeW message).toNat 4 (leaf0W message).toNat 0 0 :=
  toNat_or_typ (toNat_kp0W message) rfl (by decide) (by have := toNat_leaf0W_lt message; omega)

/-- The base address word of the FORS trees. -/
theorem toNat_forsBaseW (message : Message fork) :
    (forsBaseW message).toNat =
      adrsNum (tailN (pRaw message)) 0 (treeW message).toNat 3 (leaf0W message).toNat 0 0 :=
  toNat_or_typ (toNat_kp0W message) rfl (by decide) (by have := toNat_leaf0W_lt message; omega)

/-- The index of FORS tree `c`: `c`, then its 10 bits of the digest. -/
theorem toNat_forsT (hm : U256) {c : Nat} (hc : c < 17) :
    (forsT hm c).toNat = c * 1024 + hm.toNat / 2 ^ (256 - 10 * (c + 1)) % 2 ^ 10 := by
  rw [toNat_bitwiseOr, toNat_bitwiseAnd, toNat_bitwiseShr,
    toNat_ofNat_lt (show c * 1024 < 2 ^ 256 by omega),
    toNat_ofNat_lt (show 256 - 10 * (c + 1) < 2 ^ 256 by omega)]
  simp only [show (1023#256 : U256).toNat = 2 ^ 10 - 1 from rfl]
  rw [Nat.land_comm, Nat.and_two_pow_sub_one_eq_mod,
    or_eq_add (k := 10) (by rw [show (2 : Nat) ^ 10 = 1024 from rfl, Nat.mul_mod_left])
      (Nat.mod_lt _ (by decide))]

/-- The tree, the leaf and the address words of layer 1. -/
theorem toNat_lay1W (message : Message fork) :
    (lay1W (treeW message) (tailW message)).toNat =
      adrsNum (tailN (pRaw message)) 1 (tree1W (treeW message)).toNat 0 0 0 0 := by
  have ht : (tree1W (treeW message)).toNat < 2 ^ 20 := by
    rw [toNat_bitwiseShr, show (5#256 : U256).toNat = 5 from rfl]
    have := toNat_treeW_lt message
    omega
  exact toNat_or_layer (toNat_or_tree (toNat_tailW message) (by omega)) rfl (by decide)
    (by omega)

theorem toNat_leaf1W_lt (message : Message fork) : (leaf1W (treeW message)).toNat < 2 ^ 5 := by
  rw [toNat_bitwiseAnd, show (31#256 : U256).toNat = 2 ^ 5 - 1 from rfl]
  exact Nat.lt_of_le_of_lt Nat.and_le_left (by decide)

theorem toNat_tree1W_lt (message : Message fork) : (tree1W (treeW message)).toNat < 2 ^ 20 := by
  rw [toNat_bitwiseShr, show (5#256 : U256).toNat = 5 from rfl]
  have := toNat_treeW_lt message
  omega

theorem toNat_kp1W (message : Message fork) :
    (kp1W (treeW message) (tailW message)).toNat =
      adrsNum (tailN (pRaw message)) 1 (tree1W (treeW message)).toNat 0
        (leaf1W (treeW message)).toNat 0 0 :=
  toNat_or_kp (toNat_lay1W message) (by have := toNat_leaf1W_lt message; omega)

/-- The address words of layer 2: its tree is 0. -/
theorem toNat_lay2W (message : Message fork) :
    (lay2W (tailW message)).toNat = adrsNum (tailN (pRaw message)) 2 0 0 0 0 0 := by
  have h0 : (tailW message).toNat = adrsNum (tailN (pRaw message)) 0 0 0 0 0 0 := by
    rw [toNat_tailW]; unfold adrsNum; ring
  exact toNat_or_layer h0 rfl (by decide) (by decide)

theorem toNat_kp2W (message : Message fork) :
    (kp2W (tree1W (treeW message)) (tailW message)).toNat =
      adrsNum (tailN (pRaw message)) 2 0 0 (tree1W (treeW message)).toNat 0 0 :=
  toNat_or_kp (toNat_lay2W message) (by have := toNat_tree1W_lt message; omega)

/-- The base of the levels of a tree of the hypertree: type 2. -/
theorem toNat_treeBase {Y : U256} {T L tr : Nat} (hY : Y.toNat = adrsNum T L tr 0 0 0 0) :
    (bitwiseOr TYPE_TREE Y).toNat = adrsNum T L tr 2 0 0 0 :=
  toNat_or_typ hY rfl (by decide) (by decide)

/-- The address of the message of a one-time key: type 7. -/
theorem toNat_encAdrs {kp : U256} {T L tr lf : Nat} (hkp : kp.toNat = adrsNum T L tr 0 lf 0 0)
    (hlf : lf < 2 ^ 32) : (encAdrs kp).toNat = adrsNum T L tr 7 lf 0 0 :=
  toNat_or_typ hkp rfl (by decide) hlf

/-- The address of a one-time key: type 1. -/
theorem toNat_pkAdrs {kp : U256} {T L tr lf : Nat} (hkp : kp.toNat = adrsNum T L tr 0 lf 0 0)
    (hlf : lf < 2 ^ 32) : (pkAdrs kp).toNat = adrsNum T L tr 1 lf 0 0 :=
  toNat_or_typ hkp rfl (by decide) hlf

end LeanSphincsFv
