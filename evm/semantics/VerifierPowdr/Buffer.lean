module

public import VerifierPowdr.Helpers
public import Comparison.EthBuffer

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics (MachineState)
open EvmSemantics.Data.Bytes (natToBytesPadded)

theorem readPadded_eq (b : ByteArray) (i n : Nat) :
    (MachineState.readPadded b i n).data.toList = slice b.data.toList i n := by
  unfold MachineState.readPadded slice
  simp only [ByteArray.data_append, Array.toList_append, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, Array.toList_replicate,
    Array.length_toList, ByteArray.size_data]
  have hm : ∀ x y : Nat, x.min y = min x y := fun _ _ => rfl
  simp only [hm]
  by_cases h : i ≤ b.size
  · rw [Nat.min_eq_left h, Nat.add_sub_cancel_left]
    congr 1
    · rw [List.take_eq_take_iff]
      simp only [List.length_drop, Array.length_toList, ByteArray.size_data]
      omega
    · congr 1
      omega
  · rw [Nat.min_eq_right (by omega), List.drop_eq_nil_of_le (by simp),
      List.drop_eq_nil_of_le (by simp; omega)]
    simp only [List.take_nil, List.nil_append]
    congr 1
    omega

theorem size_readPadded (b : ByteArray) (i n : Nat) : (MachineState.readPadded b i n).size = n := by
  rw [← ByteArray.size_data, ← Array.length_toList, readPadded_eq]
  exact Eth.length_slice _ _ _

theorem Reads.readPadded {m : Mem} {b : ByteArray} (h : Reads m b) (i n : Nat) :
    (MachineState.readPadded b i n).data.toList = m i n := by
  rw [readPadded_eq, h i n]

theorem getD_toList (b : ByteArray) (j : Nat) : b.data.toList.getD j 0 = b[j]?.getD 0 := by
  simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList]
  by_cases hj : j < b.size
  · rw [getElem?_pos b j hj, Array.getElem?_eq_getElem (by simpa using hj)]
    rfl
  · rw [getElem?_neg b j hj, Array.getElem?_eq_none (by simpa using hj)]

theorem Reads.writeBytes {m : Mem} {b v : ByteArray} {a : Nat} {d : Bytes} (h : Reads m b)
    (hv : v.data.toList = d) : Reads (write m a v.size d) (MachineState.writeBytes b v a) := by
  have hm : m = fun i k => slice b.data.toList i k := funext fun i => funext fun k => h i k
  subst hm hv
  intro i k
  apply Eth.write_slice (by simp)
  intro j
  rw [getD_toList, getD_toList, getD_toList, MachineState.writeBytes_getElem?_getD]

theorem foldl_digits {α : Type} (l : List α) (k : Nat) (arr : Array UInt8) :
    (l.foldl (fun b _ => (b.1 / 256, b.2.push (UInt8.ofNat (b.1 % 256)))) (k, arr)) =
      (k / 256 ^ l.length,
        arr ++ ((List.range l.length).map fun i => UInt8.ofNat (k / 256 ^ i % 256)).toArray) := by
  induction l generalizing k arr with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_cons, Nat.div_div_eq_div_mul, ← Nat.pow_succ', Prod.mk.injEq, true_and]
    apply Array.toList_inj.mp
    simp only [Array.toList_append, Array.toList_push, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.append_assoc, List.singleton_append, Nat.pow_zero, Nat.div_one]
    rfl

theorem foldl_push {α : Type} (l : List α) (g : α → UInt8) (arr : Array UInt8) :
    (l.foldl (fun b a => b.push (g a)) arr).toList = arr.toList ++ l.map g := by
  induction l generalizing arr with
  | nil => simp
  | cons x xs ih => simp

theorem natToBytesPadded_eq (n w : Nat) : (natToBytesPadded n w).data.toList = be w n := by
  unfold natToBytesPadded
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, foldl_digits, List.length_range']
  simp only [Array.mkEmpty_eq, Array.empty_append, foldl_push, List.nil_append]
  apply List.ext_getElem (by simp [length_be])
  intro j h₁ h₂
  simp only [List.length_map, List.length_range'] at h₁
  rw [getElem_be, List.getElem_map, List.getElem_range', getElem!_pos _ _ (by simp; omega)]
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, Nat.zero_add, Nat.one_mul]
  apply UInt8.toNat_inj.mp
  simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_mod]


theorem size_natToBytesPadded (n w : Nat) : (natToBytesPadded n w).size = w := by
  rw [← ByteArray.size_data, ← Array.length_toList, natToBytesPadded_eq, length_be]

theorem Reads.mstore {m : Mem} {b : ByteArray} {a : Nat} {v : Wd} (h : Reads m b) :
    Reads (store m a v) (MachineState.writeBytes b (natToBytesPadded (liftW v).toNat 32) a) := by
  have := Reads.writeBytes h (a := a) (natToBytesPadded_eq (liftW v).toNat 32)
  rwa [size_natToBytesPadded] at this

theorem Reads.mstore8 {m : Mem} {b : ByteArray} {a : Nat} {v : Wd} (h : Reads m b) :
    Reads (Geas.store8 m a v)
      (MachineState.writeBytes b ⟨#[UInt8.ofNat ((liftW v).toNat % 256)]⟩ a) := by
  have low : UInt8.ofNat ((liftW v).toNat % 256) = UInt8.ofNat v.toNat := by
    apply UInt8.toNat_inj.mp
    simp only [lift_nat, UInt8.toNat_ofNat', Nat.mod_mod]
  rw [low]
  exact Reads.writeBytes h (v := ⟨#[UInt8.ofNat v.toNat]⟩) rfl

theorem Reads.readWord {m : Mem} {b : ByteArray} (h : Reads m b) (i : Nat) :
    MachineState.readWord b i = liftW (word (m i 32)) := by
  rw [MachineState.readWord, bigEndian, Reads.readPadded h]
  rfl

end Comparison.Pw
