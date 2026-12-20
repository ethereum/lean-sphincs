module

public import LeanSphincsFv.Body.Chains

/-!
# Chains 10 to 14 of a one-time key

`tools/generate-chains.py` writes this file.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

set_option maxHeartbeats 40000000 in
/-- Chain 10: its digit is byte 5 of the high nibbles. -/
theorem chainSite10 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 200) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt hi 5 < 16)
    (hgas : siteGas 10 (digitAt hi 5) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 10) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 11) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 10)
          (digitAt hi 5) (loadWord ⟨(bufferRead message.calldata (off + 200) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 10 (digitAt hi 5)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (17#256) hi = BitVec.ofNat 256 (digitAt hi 5) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 10) (apart_chainFacts hG)
    (by omega) (by simp; omega) (valid_dest (by decide)) (by omega)) ?_
  simp only [BitVec.reduceToNat]
  iterate 3 sp_stepK [hE]
  simp only [Nat.reduceAdd, Nat.reduceLeDiff, decide_true, ↓reduceIte, List.cons_append,
    List.nil_append]
  rw [flatMap_high hG (by omega)]
  refine Triple.of_imp fun _ h => (Known.append_top20 (s := 0x8a) h (by rw [hE]; evm_fact)
    (by evm_fact)).mono fun f hf => ?_
  simp only [List.mem_cons] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hf
  iterate 7 evm_fact
  iterate 10 apply List.mem_cons_of_mem
  exact hf

set_option maxHeartbeats 40000000 in
/-- Chain 11: its digit is byte 5 of the low nibbles. -/
theorem chainSite11 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 220) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt lo 5 < 16)
    (hgas : siteGas 11 (digitAt lo 5) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 11) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 12) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 11)
          (digitAt lo 5) (loadWord ⟨(bufferRead message.calldata (off + 220) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 11 (digitAt lo 5)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (17#256) lo = BitVec.ofNat 256 (digitAt lo 5) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 11) (apart_chainFacts hG)
    (by omega) (by simp; omega) (valid_dest (by decide)) (by omega)) ?_
  simp only [BitVec.reduceToNat]
  iterate 3 sp_stepK [hE]
  simp only [Nat.reduceAdd, Nat.reduceLeDiff, decide_true, ↓reduceIte, List.cons_append,
    List.nil_append]
  rw [flatMap_high hG (by omega)]
  refine Triple.of_imp fun _ h => (Known.append_top20 (s := 0x8a) h (by rw [hE]; evm_fact)
    (by evm_fact)).mono fun f hf => ?_
  simp only [List.mem_cons] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hf
  iterate 7 evm_fact
  iterate 10 apply List.mem_cons_of_mem
  exact hf

set_option maxHeartbeats 40000000 in
/-- Chain 12: its digit is byte 6 of the high nibbles. -/
theorem chainSite12 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 240) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt hi 6 < 16)
    (hgas : siteGas 12 (digitAt hi 6) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 12) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 13) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 12)
          (digitAt hi 6) (loadWord ⟨(bufferRead message.calldata (off + 240) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 12 (digitAt hi 6)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (18#256) hi = BitVec.ofNat 256 (digitAt hi 6) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 12) (apart_chainFacts hG)
    (by omega) (by simp; omega) (valid_dest (by decide)) (by omega)) ?_
  simp only [BitVec.reduceToNat]
  iterate 3 sp_stepK [hE]
  simp only [Nat.reduceAdd, Nat.reduceLeDiff, decide_true, ↓reduceIte, List.cons_append,
    List.nil_append]
  rw [flatMap_high hG (by omega)]
  refine Triple.of_imp fun _ h => (Known.append_top20 (s := 0x8a) h (by rw [hE]; evm_fact)
    (by evm_fact)).mono fun f hf => ?_
  simp only [List.mem_cons] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hf
  iterate 7 evm_fact
  iterate 10 apply List.mem_cons_of_mem
  exact hf

set_option maxHeartbeats 40000000 in
/-- Chain 13: its digit is byte 6 of the low nibbles. -/
theorem chainSite13 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 260) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt lo 6 < 16)
    (hgas : siteGas 13 (digitAt lo 6) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 13) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 14) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 13)
          (digitAt lo 6) (loadWord ⟨(bufferRead message.calldata (off + 260) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 13 (digitAt lo 6)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (18#256) lo = BitVec.ofNat 256 (digitAt lo 6) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 13) (apart_chainFacts hG)
    (by omega) (by simp; omega) (valid_dest (by decide)) (by omega)) ?_
  simp only [BitVec.reduceToNat]
  iterate 3 sp_stepK [hE]
  simp only [Nat.reduceAdd, Nat.reduceLeDiff, decide_true, ↓reduceIte, List.cons_append,
    List.nil_append]
  rw [flatMap_high hG (by omega)]
  refine Triple.of_imp fun _ h => (Known.append_top20 (s := 0x8a) h (by rw [hE]; evm_fact)
    (by evm_fact)).mono fun f hf => ?_
  simp only [List.mem_cons] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hf
  iterate 7 evm_fact
  iterate 10 apply List.mem_cons_of_mem
  exact hf

set_option maxHeartbeats 40000000 in
/-- Chain 14: its digit is byte 7 of the high nibbles. -/
theorem chainSite14 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 280) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt hi 7 < 16)
    (hgas : siteGas 14 (digitAt hi 7) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 14) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 15) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 14)
          (digitAt hi 7) (loadWord ⟨(bufferRead message.calldata (off + 280) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 14 (digitAt hi 7)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (19#256) hi = BitVec.ofNat 256 (digitAt hi 7) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 14) (apart_chainFacts hG)
    (by omega) (by simp; omega) (valid_dest (by decide)) (by omega)) ?_
  simp only [BitVec.reduceToNat]
  iterate 3 sp_stepK [hE]
  simp only [Nat.reduceAdd, Nat.reduceLeDiff, decide_true, ↓reduceIte, List.cons_append,
    List.nil_append]
  rw [flatMap_high hG (by omega)]
  refine Triple.of_imp fun _ h => (Known.append_top20 (s := 0x8a) h (by rw [hE]; evm_fact)
    (by evm_fact)).mono fun f hf => ?_
  simp only [List.mem_cons] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hf
  iterate 7 evm_fact
  iterate 10 apply List.mem_cons_of_mem
  exact hf

end LeanSphincsFv
