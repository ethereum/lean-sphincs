module

public import Proof.Evm.Fields
public import Proof.Evm.Bytes
public import Proof.Evm.Packed
import Proof.Spec.BridgeSign

@[expose] public section

/-! The WOTS+C block of the verifier: the encoding check and the 40 chains compute
`Gen.wotsPkFromSig`. -/

namespace leanSphincs.Evm
open Spec

theorem be_four (i : ℕ) (hi : i < 256) : be 4 i = [0, 0, 0, UInt8.ofNat i] := by
  have h1 : i / 256 = 0 := by omega
  have h2 : i / 65536 = 0 := by omega
  have h3 : i / 16777216 = 0 := by omega
  simp [be, List.range_succ, h1, h2, h3]

/-- The 41 bytes before a chain step's hash index complete the address with the index. -/
theorem chain_header (p : Wd) (l tree leaf i j : ℕ) (hi : i < 256) (hj : j < 256) :
    (ad p l tree 0 leaf 0 0).take 37 ++ [UInt8.ofNat i, 0, 0, 0] ++ [UInt8.ofNat j] =
      high p ++ adrs l tree CHAIN leaf i j := by
  have h0 : be 4 0 = [0, 0, 0, 0] := be_four 0 (by norm_num)
  simp only [ad, adrs, CHAIN, be_four i hi, be_four j hj, h0]
  rw [List.take_append, length_high, List.take_of_length_le (by simp [length_high])]
  simp [be, List.range_succ]

/-- The hash steps of one chain, after `high`. -/
theorem high_links_foldl (H : Hashes Id) (hhash : ∀ bs, high (hash H bs) = (H.keccak256 bs).take 20)
    (hdr P : Bytes) (f : ℕ → Bytes) :
    ∀ (js : List ℕ) (v : Wd), (∀ j ∈ js, hdr ++ [UInt8.ofNat j] = P ++ f j) →
      high (js.foldl (fun w j => hash H (hdr ++ [UInt8.ofNat j] ++ high w)) v) =
        js.foldl (fun value j => (H.keccak256 (P ++ f j ++ value)).take 20) (high v)
  | [], _, _ => rfl
  | j :: js, v, h => by
    simp only [List.foldl_cons]
    rw [high_links_foldl H hhash hdr P f js _ (fun k hk => h k (List.mem_cons_of_mem _ hk)), hhash,
      h j List.mem_cons_self]

/-- The WOTS+C block: the encoding check and the chains compute the public key from the
signature's 804 bytes at `off`. -/
theorem wots_eq (H : Hashes Id) (hH : Sized H) (sig : Bytes) (p a b t v : Wd) (off l tree leaf : ℕ)
    (ha : LayerAddr p a b t l tree leaf) (hs : off + 804 ≤ sig.length) :
    (let d := encoding H sig p a v off
     if packed d = 375 then some (high (chains H sig p a d off)) else none) =
      Gen.wotsPkFromSig H (high p) l tree leaf (high v) ((sig.drop off).take 804) := by
  have hhash := high_hash H hH
  have hA : header p a = ad p l tree 0 leaf 0 0 := by
    have := ha.key_eq 0 (by norm_num)
    simpa using this
  have hE : header p (a ||| 7 <<< 96) = high p ++ adrs l tree ENCODING leaf := ha.key_eq 7 (by norm_num)
  have hK : header p (a ||| 1 <<< 96) = high p ++ adrs l tree WOTS_PK leaf := ha.key_eq 1 (by norm_num)
  have hctr : ((sig.drop off).take 804).take 4 = (sig.drop off).take 4 := by
    rw [List.take_take]; rfl
  simp only [Gen.wotsPkFromSig, Gen.digits, Gen.th, Gen.chain, sign_mapM_id, sign_foldlM_id, hctr]
  simp only [encoding, hE]
  generalize hX : high p ++ adrs l tree ENCODING leaf ++ high v ++ List.take 4 (List.drop off sig) = X
  have hdn : (word (H.keccak256 X)).toNat = toNat (H.keccak256 X) := by
    rw [word, BitVec.toNat_ofNat, ← be_toNat (H.keccak256 X), hH X, toNat_be]
    exact Nat.mod_mod_of_dvd _ (by norm_num)
  have hdig : (List.range V).map (fun i => toNat (H.keccak256 X) / 2 ^ (256 - 4 * (i + 1)) % 16) =
      (List.range 40).map (nibble (word (H.keccak256 X))) := by
    apply List.map_congr_left
    intro i hi
    rw [nibble_eq _ i (List.mem_range.mp hi), hdn]
  simp only [sign_bind_id, sign_map_id, sign_pure_id, hdig]
  rw [show hash H X = word (H.keccak256 X) from rfl]
  generalize word (H.keccak256 X) = d
  have hT : T = 375 := rfl
  rw [hT]
  by_cases hp : packed d = 375
  swap
  · have hsum : ¬ (List.map (nibble d) (List.range 40)).sum = 375 := fun h => hp ((packed_eq d).mpr h)
    simpa [hsum] using hp
  have hsum := (packed_eq d).mp hp
  simp only [hp, hsum, ite_true, ne_eq, not_true_eq_false, ite_false, Option.some.injEq]
  rw [chains, hhash, hK, show N = 20 from rfl]
  refine congrArg (fun x => List.take 20 (H.keccak256 (high p ++ adrs l tree WOTS_PK leaf ++ x))) ?_
  have hlen : (List.drop 4 (List.take 804 (List.drop off sig))).length = 40 * 20 := by
    simp only [List.length_drop, List.length_take]
    omega
  rw [chunks, sign_toChunks_eq 20 (by norm_num) 40 _ hlen, sign_zipIdx_map_range,
    List.map_map, List.flatMap_def]
  refine congrArg List.flatten ?_
  apply List.map_congr_left
  intro i hi
  have hi : i < 40 := List.mem_range.mp hi
  have hf : ∀ j ∈ List.range' (nibble d i) (15 - nibble d i),
      (header p a).take 37 ++ [UInt8.ofNat i, 0, 0, 0] ++ [UInt8.ofNat j] =
        high p ++ adrs l tree CHAIN leaf i j := by
    intro j hj
    rw [List.mem_range'_1] at hj
    rw [hA, chain_header p l tree leaf i j (by omega) (by omega)]
  simp only [Function.comp, links]
  rw [high_links_foldl H hhash _ (high p) (fun j => adrs l tree CHAIN leaf i j) _ _ hf,
    high_load sig _ (by omega), show (List.map (nibble d) (List.range 40)).getD i 0 = nibble d i by
      simp [List.getD_eq_getElem?_getD, hi], show W - 1 = 15 from rfl,
    List.drop_drop, List.drop_take, List.drop_drop, List.take_take,
    show min 20 (804 - (4 + 20 * i)) = 20 by omega, Nat.add_assoc]

end leanSphincs.Evm
