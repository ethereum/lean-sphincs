module

public import LeanSphincsFv.Body.Chains

/-!
# Chains 15 to 19 of a one-time key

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
/-- Chain 15: its digit is byte 7 of the low nibbles. -/
theorem chainSite15 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 300) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt lo 7 < 16)
    (hgas : siteGas 15 (digitAt lo 7) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 15) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 16) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 15)
          (digitAt lo 7) (loadWord ⟨(bufferRead message.calldata (off + 300) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 15 (digitAt lo 7)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (19#256) lo = BitVec.ofNat 256 (digitAt lo 7) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 15) (apart_chainFacts hG)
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
/-- Chain 16: its digit is byte 8 of the high nibbles. -/
theorem chainSite16 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 320) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt hi 8 < 16)
    (hgas : siteGas 16 (digitAt hi 8) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 16) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 17) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 16)
          (digitAt hi 8) (loadWord ⟨(bufferRead message.calldata (off + 320) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 16 (digitAt hi 8)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (20#256) hi = BitVec.ofNat 256 (digitAt hi 8) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 16) (apart_chainFacts hG)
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
/-- Chain 17: its digit is byte 8 of the low nibbles. -/
theorem chainSite17 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 340) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt lo 8 < 16)
    (hgas : siteGas 17 (digitAt lo 8) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 17) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 18) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 17)
          (digitAt lo 8) (loadWord ⟨(bufferRead message.calldata (off + 340) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 17 (digitAt lo 8)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (20#256) lo = BitVec.ofNat 256 (digitAt lo 8) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 17) (apart_chainFacts hG)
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
/-- Chain 18: its digit is byte 9 of the high nibbles. -/
theorem chainSite18 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 360) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt hi 9 < 16)
    (hgas : siteGas 18 (digitAt hi 9) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 18) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 19) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 18)
          (digitAt hi 9) (loadWord ⟨(bufferRead message.calldata (off + 360) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 18 (digitAt hi 9)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (21#256) hi = BitVec.ofNat 256 (digitAt hi 9) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 18) (apart_chainFacts hG)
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
/-- Chain 19: its digit is byte 9 of the low nibbles. -/
theorem chainSite19 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 380) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt lo 9 < 16)
    (hgas : siteGas 19 (digitAt lo 9) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 19) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite 20) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 19)
          (digitAt lo 9) (loadWord ⟨(bufferRead message.calldata (off + 380) 32).toArray⟩ 0 32))) G)
        (gas - siteGas 19 (digitAt lo 9)) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte (21#256) lo = BitVec.ofNat 256 (digitAt lo 9) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 19) (apart_chainFacts hG)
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
