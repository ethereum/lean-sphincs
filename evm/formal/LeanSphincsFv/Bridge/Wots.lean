module

public import LeanSphincsFv.Bridge.Words

/-!
# The one-time key of the code is the one-time key of the scheme

- The digits of the code are the digits of the scheme, and the code's sum check is the scheme's.
- Each chain of the code ends where the scheme's chain ends, and the key is the scheme's key.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open leanSphincs

/-! ## The chains -/

/-- A number below 256 on 4 bytes: three zeros, then its byte. -/
theorem be4_of_lt {i : Nat} (hi : i < 256) : Spec.be 4 i = [0, 0, 0, UInt8.ofNat i] := by
  simp [Spec.be, List.range_succ, Nat.div_eq_of_lt (show i < 16777216 by omega),
    Nat.div_eq_of_lt (show i < 65536 by omega), Nat.div_eq_of_lt hi]

/-- What a step of chain `i` hashes: `P`, the address of the chain with step `j`, and the value. -/
theorem stepIn_toList {P kp : U256} {R : ByteArray} {layer tree leaf i j : Nat}
    (hf : AdrsFits (tailN P) layer tree 0 leaf 0 0)
    (hkp : kp.toNat = adrsNum (tailN P) layer tree 0 leaf 0 0) (hi : i < 256) (hj : j < 256) :
    (P10 P ++ (chainAdrs kp i ++ (⟨#[UInt8.ofNat j]⟩ ++ R))).data.toList =
      (wordBytes P).data.toList.take 20 ++ Spec.adrs layer tree Spec.CHAIN leaf i j ++
        R.data.toList := by
  rw [← P10_append_tail]
  simp only [chainAdrs, ByteArray.data_append, Array.toList_append, toList_memoryReadBytes,
    wordBytes_adrs hf hkp, Spec.adrs, Spec.CHAIN, be4_of_lt hi, be4_of_lt hj,
    be4_of_lt (show 0 < 256 by decide)]
  have h10 := length_be 10 (tailN P)
  have h1 := length_be 1 layer
  have h8 := length_be 8 tree
  have h0 := length_be 1 0
  have h4 := length_be 4 leaf
  generalize Spec.be 10 (tailN P) = a at h10 ⊢
  generalize Spec.be 1 layer = b at h1 ⊢
  generalize Spec.be 8 tree = c at h8 ⊢
  generalize Spec.be 1 0 = e at h0 ⊢
  generalize Spec.be 4 leaf = f at h4 ⊢
  simp [List.take_append, List.drop_append, h10, h1, h8, h0, h4, List.take_of_length_le,
    List.drop_of_length_le]

/-- The 20 high bytes of a step of chain `i` are the scheme's hash at step `j` of the chain. -/
theorem top20_stepW {P kp : U256} {layer tree leaf i j : Nat}
    (hf : AdrsFits (tailN P) layer tree 0 leaf 0 0)
    (hkp : kp.toNat = adrsNum (tailN P) layer tree 0 leaf 0 0) (hi : i < 256) (hj : j < 256)
    (v : U256) :
    (top20 (stepW P (chainAdrs kp i) j v)).data.toList =
      Spec.run (Spec.th ((wordBytes P).data.toList.take 20)
        (Spec.adrs layer tree Spec.CHAIN leaf i j) (top20 v).data.toList) := by
  rw [toList_top20, stepW]
  exact (run_th_keccak (stepIn_toList hf hkp hi hj)).symm

/-- The 20 high bytes of `n` steps of chain `i` from step `x` are the scheme's chain. -/
theorem top20_steps {P kp : U256} {layer tree leaf i : Nat}
    (hf : AdrsFits (tailN P) layer tree 0 leaf 0 0)
    (hkp : kp.toNat = adrsNum (tailN P) layer tree 0 leaf 0 0) (hi : i < 256) :
    ∀ (n x : Nat) (v : U256), x + n ≤ 15 →
      (top20 ((List.range' x n).foldl (fun v k => stepW P (chainAdrs kp i) k v) v)).data.toList =
        Spec.run ((List.range' x n).foldlM
          (fun value j => Spec.th ((wordBytes P).data.toList.take 20)
            (Spec.adrs layer tree Spec.CHAIN leaf i j) value) (top20 v).data.toList)
  | 0, x, v, _ => by simp [run_pure]
  | n + 1, x, v, h => by
    rw [List.range'_succ, List.foldl_cons, List.foldlM_cons, run_bind,
      ← top20_stepW hf hkp hi (by omega) v]
    exact top20_steps hf hkp hi n (x + 1) _ (by omega)

/-- The 20 high bytes of the end of chain `i` from digit `x` are the end of the scheme's chain. -/
theorem top20_ladderW {P kp : U256} {layer tree leaf i : Nat}
    (hf : AdrsFits (tailN P) layer tree 0 leaf 0 0)
    (hkp : kp.toNat = adrsNum (tailN P) layer tree 0 leaf 0 0) (hi : i < 256) {x : Nat}
    (hx : x ≤ 15) (v : U256) :
    (top20 (ladderW P (chainAdrs kp i) x v)).data.toList =
      Spec.run (Spec.chain ((wordBytes P).data.toList.take 20) layer tree leaf i
        (top20 v).data.toList x (Spec.W - 1)) := by
  rw [ladderW, Spec.chain]
  exact top20_steps hf hkp hi (15 - x) x v (by omega)

/-- The 20 high bytes of the start of chain `i < 39`: its 20 bytes of the signature. -/
theorem top20_startW (data : ByteArray) (off i : Nat) :
    (top20 (startW data off i)).data.toList = bufferRead data (off + 20 * i) 20 := by
  rw [toList_top20, startW, wordBytes_loadWord_toList,
    bufferRead_of_le (by rw [bufferRead_length]), List.drop_zero,
    List.take_of_length_le (l := bufferRead data (off + 20 * i) 32) (by rw [bufferRead_length]),
    take_bufferRead _ _ (by omega)]

/-- The 20 high bytes of the start of chain 39: the last 20 bytes of the signature. -/
theorem top20_start39 (data : ByteArray) (off : Nat) :
    (top20 (start39 data off)).data.toList = bufferRead data (off + 780) 20 := by
  have hs :
      (⟨(bufferRead data (off + 780) 20).toArray⟩ ++ zeroArr 12 : ByteArray).size = 32 := by
    rw [ByteArray.size_append, size_zeroArr]
    simp [ByteArray.size, bufferRead_length]
  rw [toList_top20, start39, wordBytes_loadWord_toList, ← hs, bufferRead_zero_size,
    ByteArray.data_append, Array.toList_append, List.take_left' (bufferRead_length _ _ _)]

/-- The ends of the first `n` chains, chain by chain. -/
theorem toList_endsW (data : ByteArray) (P kp lo hi : U256) (off : Nat) : ∀ n,
    (endsW data P kp lo hi off n).data.toList =
      ((List.range n).map fun i =>
        (top20 (endW P kp lo hi i (startW data off i))).data.toList).flatten
  | 0 => rfl
  | n + 1 => by
    rw [endsW, ByteArray.data_append, Array.toList_append, toList_endsW data P kp lo hi off n,
      List.range_succ, List.map_append, List.flatten_append]
    simp

/-! ## The digits -/

/-- The digit of chain `i` is at most 15. -/
theorem digitOf_le (d : U256) {i : Nat} (hi : i < 40) : digitOf d i ≤ 15 := by
  rw [digitOf_eq d hi]
  have := Swar.lane_lt 4 (39 - i) d.toNat
  omega

/-- Element `i` of a list of `n` values of `f`, `i < n`. -/
theorem getD_map_range {f : Nat → Nat} {n i : Nat} (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The sum of the 40 digits is the sum that the code computes. -/
theorem sum_digitOf_eq (d : U256) : ((List.range 40).map (digitOf d)).sum = (sumW d).toNat := by
  rw [toNat_sumW]
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, List.nil_append]
  simp (disch := omega) only [digitOf_eq, Nat.reduceSub]
  omega

/-- The code's check of the sum fails exactly when the sum is not 375. -/
theorem equal_sumW_eq_zero (d : U256) : equal 375#256 (sumW d) = 0 ↔ (sumW d).toNat ≠ 375 := by
  unfold equal
  split
  · next h => rw [← h]; decide
  · next h =>
    simp only [true_iff]
    intro h'
    exact h (BitVec.eq_of_toNat_eq (by rw [h']; rfl))

/-- The scheme's digits of a one-time key are the digits of the code. -/
theorem run_digits {data : ByteArray} {P kp msg so : U256} {layer tree leaf : Nat}
    (hf : AdrsFits (tailN P) layer tree 0 leaf 0 0)
    (hkp : kp.toNat = adrsNum (tailN P) layer tree 0 leaf 0 0) :
    Spec.run (Spec.digits ((wordBytes P).data.toList.take 20) layer tree leaf
        (top20 msg).data.toList (bufferRead data so.toNat 4)) =
      (List.range 40).map (digitOf (digW data P kp msg so)) := by
  have hf7 : AdrsFits (tailN P) layer tree 7 leaf 0 0 :=
    ⟨hf.tail, hf.layer, hf.tree, by decide, hf.kp, hf.w2, hf.w3⟩
  have hin := hashIn_toList
    (R := top20 msg ++ memoryReadBytes (wordBytes (loadWord data so.toNat 32)) 0 4) hf7
    (toNat_encAdrs hkp hf.kp)
  have hR : (top20 msg ++ memoryReadBytes (wordBytes (loadWord data so.toNat 32)) 0 4).data.toList =
      (top20 msg).data.toList ++ bufferRead data so.toNat 4 := by
    rw [ByteArray.data_append, Array.toList_append,
      toList_memoryReadBytes (wordBytes (loadWord data so.toNat 32)) 0 4,
      wordBytes_loadWord_toList, List.drop_zero, take_bufferRead _ _ (show 4 ≤ 32 by omega)]
  rw [hR, ← List.append_assoc] at hin
  have hh : Spec.toNat (Spec.run (Spec.keccak256
      ((wordBytes P).data.toList.take 20 ++ Spec.adrs layer tree Spec.ENCODING leaf ++
        (top20 msg).data.toList ++ bufferRead data so.toNat 4))) =
      (encW data P kp msg so).toNat := by
    rw [show Spec.ENCODING = 7 from rfl, ← hin, ← wordBytes_keccak, specToNat_eq_ofBE,
      ofBE_wordBytes]
  rw [Spec.digits, run_bind, run_map, hh, run_pure, show Spec.V = 40 from rfl]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [digitOf_eq _ hi, Swar.lane, digW, toNat_bitwiseShr, show (96#256 : U256).toNat = 96 from rfl,
    Nat.div_div_eq_div_mul, ← Nat.pow_add, show 96 + 4 * (39 - i) = 256 - 4 * (i + 1) by omega]
  rfl

/-! ## The key -/

/-- The scheme's ends of the 40 chains from the 800 bytes at `q` are the ends that the code
hashes. -/
theorem run_chains {data : ByteArray} {P kp d : U256} {layer tree leaf q : Nat}
    (hf : AdrsFits (tailN P) layer tree 0 leaf 0 0)
    (hkp : kp.toNat = adrsNum (tailN P) layer tree 0 leaf 0 0)
    {f : Spec.Bytes × Nat → Spec.Perm Spec.Bytes}
    (hfe : ∀ value i, f (value, i) = Spec.chain ((wordBytes P).data.toList.take 20) layer tree
      leaf i value (((List.range 40).map (digitOf d)).getD i 0) (Spec.W - 1)) :
    (Spec.run ((Spec.chunks (bufferRead data q 800) Spec.N).zipIdx.mapM f)).flatten =
      (ends40 data P kp (loW d) (hiW d) q).data.toList := by
  rw [show (800 : Nat) = 20 * 40 from rfl, show Spec.N = 20 from rfl, chunks_bufferRead,
    zipIdx_map_range, run_mapM, List.map_map, ends40, ByteArray.data_append, Array.toList_append,
    toList_endsW, show List.range 40 = List.range 39 ++ [39] from List.range_succ, List.map_append,
    List.flatten_append]
  refine congrArg₂ (· ++ ·) (congrArg List.flatten (List.map_congr_left fun i hi => ?_)) ?_
  · rw [List.mem_range] at hi
    rw [Function.comp_apply, hfe, getD_map_range (by omega), ← top20_startW data q i,
      ← top20_ladderW hf hkp (by omega) (digitOf_le d (by omega))]
  · rw [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      Function.comp_apply, hfe, getD_map_range (by omega), show q + 20 * 39 = q + 780 from rfl,
      ← top20_start39 data q, ← top20_ladderW hf hkp (by omega) (digitOf_le d (by omega))]

/-- **The one-time key.** The scheme's key from a signature, run over Keccak-f[1600], is none when
the code's digit sum fails, and otherwise the 20 high bytes of the key that the code returns.

`P` is the word that the code loads at `P`, `kp` the address word of the key pair, `msg` the word
whose 20 high bytes the key signs, and `so` the offset of the 804 bytes of its signature. -/
theorem run_wotsPkFromSig {data : ByteArray} {P kp msg so : U256} {layer tree leaf : Nat}
    (hf : AdrsFits (tailN P) layer tree 0 leaf 0 0)
    (hkp : kp.toNat = adrsNum (tailN P) layer tree 0 leaf 0 0) (hso : so.toNat < 2 ^ 32) :
    Spec.run (Spec.wotsPkFromSig ((wordBytes P).data.toList.take 20) layer tree leaf
        (top20 msg).data.toList (bufferRead data so.toNat 804)) =
      if equal 375#256 (sumW (digW data P kp msg so)) = 0 then none
      else some (top20 (keyW data P kp msg so)).data.toList := by
  have hf1 : AdrsFits (tailN P) layer tree 1 leaf 0 0 :=
    ⟨hf.tail, hf.layer, hf.tree, by decide, hf.kp, hf.w2, hf.w3⟩
  have hoff : (add 4#256 so).toNat = so.toNat + 4 := by
    rw [add, BitVec.toNat_add, show (4#256 : U256).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega),
      Nat.add_comm]
  have hdrop : (bufferRead data so.toNat 804).drop 4 = bufferRead data (so.toNat + 4) 800 :=
    drop_bufferRead _ _ (by omega)
  rw [Spec.wotsPkFromSig, run_bind, take_bufferRead _ _ (show 4 ≤ 804 by omega),
    run_digits hf hkp, sum_digitOf_eq, hdrop, keyW, wotsPkW, hoff,
    top20_keccak_th hf1 (toNat_pkAdrs hkp hf.kp)]
  generalize digW data P kp msg so = d
  by_cases h : equal 375#256 (sumW d) = 0
  · rw [ite_eq_left h,
      ite_eq_left (show (sumW d).toNat ≠ Spec.T from (equal_sumW_eq_zero d).mp h), run_pure]
  · rw [ite_eq_right h, ite_eq_right (show ¬(sumW d).toNat ≠ Spec.T from
        fun h' => h ((equal_sumW_eq_zero d).mpr h')), run_bind, run_map, run_chains hf hkp]
    · rfl
    · intro value i
      rfl

end LeanSphincsFv
