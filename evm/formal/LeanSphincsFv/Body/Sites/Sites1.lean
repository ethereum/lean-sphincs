module

public import LeanSphincsFv.Body.Chains

/-!
# Chains 5 to 9 of a one-time key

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
/-- Chain 5: its digit is byte 2 of the low nibbles. -/
theorem chainSite5 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 100) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt lo 2 < 16)
    (hgas : siteGas 5 (digitAt lo 2) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 5) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 6) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 5)
          (digitAt lo 2) (loadWord ⟨(bufferRead message.calldata (off + 100) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 5 (digitAt lo 2)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (14#256) lo = BitVec.ofNat 256 (digitAt lo 2) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 5) (apart_chainFacts hG)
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
/-- Chain 6: its digit is byte 3 of the high nibbles. -/
theorem chainSite6 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 120) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt hi 3 < 16)
    (hgas : siteGas 6 (digitAt hi 3) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 6) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 7) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 6)
          (digitAt hi 3) (loadWord ⟨(bufferRead message.calldata (off + 120) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 6 (digitAt hi 3)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (15#256) hi = BitVec.ofNat 256 (digitAt hi 3) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 6) (apart_chainFacts hG)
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
/-- Chain 7: its digit is byte 3 of the low nibbles. -/
theorem chainSite7 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 140) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt lo 3 < 16)
    (hgas : siteGas 7 (digitAt lo 3) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 7) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 8) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 7)
          (digitAt lo 3) (loadWord ⟨(bufferRead message.calldata (off + 140) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 7 (digitAt lo 3)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (15#256) lo = BitVec.ofNat 256 (digitAt lo 3) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 7) (apart_chainFacts hG)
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
/-- Chain 8: its digit is byte 4 of the high nibbles. -/
theorem chainSite8 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 160) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt hi 4 < 16)
    (hgas : siteGas 8 (digitAt hi 4) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 8) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 9) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 8)
          (digitAt hi 4) (loadWord ⟨(bufferRead message.calldata (off + 160) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 8 (digitAt hi 4)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (16#256) hi = BitVec.ofNat 256 (digitAt hi 4) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 8) (apart_chainFacts hG)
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
/-- Chain 9: its digit is byte 4 of the low nibbles. -/
theorem chainSite9 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 180) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt lo 4 < 16)
    (hgas : siteGas 9 (digitAt lo 4) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 9) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 10) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 9)
          (digitAt lo 4) (loadWord ⟨(bufferRead message.calldata (off + 180) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 9 (digitAt lo 4)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (16#256) lo = BitVec.ofNat 256 (digitAt lo 4) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 9) (apart_chainFacts hG)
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
