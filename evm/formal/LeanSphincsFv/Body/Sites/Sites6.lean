module

public import LeanSphincsFv.Body.Chains

/-!
# Chains 30 to 34 of a one-time key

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
/-- Chain 30: its digit is byte 15 of the high nibbles. -/
theorem chainSite30 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 600) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt hi 15 < 16)
    (hgas : siteGas 30 (digitAt hi 15) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 30) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 31) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 30)
          (digitAt hi 15) (loadWord ⟨(bufferRead message.calldata (off + 600) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 30 (digitAt hi 15)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (27#256) hi = BitVec.ofNat 256 (digitAt hi 15) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 30) (apart_chainFacts hG)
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
/-- Chain 31: its digit is byte 15 of the low nibbles. -/
theorem chainSite31 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 620) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt lo 15 < 16)
    (hgas : siteGas 31 (digitAt lo 15) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 31) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 32) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 31)
          (digitAt lo 15) (loadWord ⟨(bufferRead message.calldata (off + 620) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 31 (digitAt lo 15)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (27#256) lo = BitVec.ofNat 256 (digitAt lo 15) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 31) (apart_chainFacts hG)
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
/-- Chain 32: its digit is byte 16 of the high nibbles. -/
theorem chainSite32 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 640) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt hi 16 < 16)
    (hgas : siteGas 32 (digitAt hi 16) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 32) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 33) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 32)
          (digitAt hi 16) (loadWord ⟨(bufferRead message.calldata (off + 640) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 32 (digitAt hi 16)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (28#256) hi = BitVec.ofNat 256 (digitAt hi 16) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 32) (apart_chainFacts hG)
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
/-- Chain 33: its digit is byte 16 of the low nibbles. -/
theorem chainSite33 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 660) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt lo 16 < 16)
    (hgas : siteGas 33 (digitAt lo 16) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 33) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 34) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 33)
          (digitAt lo 16) (loadWord ⟨(bufferRead message.calldata (off + 660) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 33 (digitAt lo 16)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (28#256) lo = BitVec.ofNat 256 (digitAt lo 16) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 33) (apart_chainFacts hG)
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
/-- Chain 34: its digit is byte 17 of the high nibbles. -/
theorem chainSite34 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 680) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt hi 17 < 16)
    (hgas : siteGas 34 (digitAt hi 17) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 34) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 35) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 34)
          (digitAt hi 17) (loadWord ⟨(bufferRead message.calldata (off + 680) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 34 (digitAt hi 17)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (29#256) hi = BitVec.ofNat 256 (digitAt hi 17) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 34) (apart_chainFacts hG)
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
