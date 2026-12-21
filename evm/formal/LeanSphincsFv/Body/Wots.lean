module

public import LeanSphincsFv.Body.Chains
public import LeanSphincsFv.Body.Grow

/-!
# The one-time key subroutine

- From `wots`, the code hashes the message of the key with its counter, and splits the 40 digits of
  the hash into the high and the low nibbles of its 20 bytes.
- It returns 0 unless the digits sum to 375; otherwise it copies the 800 bytes of chain starts,
  runs the 40 chains, hashes their ends with the address of the key, and returns the key.
- The first call grows memory from 0x200 to 0x700; the later calls find it grown, with zeros from
  0x6e0.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

/-- The address word of the hash of the message of a one-time key: type 7. -/
abbrev encAdrs (kp : U256) : U256 := bitwiseOr 554597137599850363154807652352#256 kp

/-- The address word of a one-time key: type 1. -/
abbrev pkAdrs (kp : U256) : U256 := bitwiseOr 79228162514264337593543950336#256 kp

/-- The hash of the message of a one-time key and of its counter. -/
abbrev encW (data : ByteArray) (P kp msg so : U256) : U256 :=
  keccak (P10 P ++ (wordBytes (encAdrs kp) ++
    (top20 msg ++ memoryReadBytes (wordBytes (loadWord data so.toNat 32)) 0 4)))

/-- The mask of the low nibble of each of 20 bytes. -/
abbrev MASKN : U256 := 85970684548876642247275578395075471744466620175#256

/-- The low nibbles of the 20 bytes of the digits: the odd digits. -/
abbrev loW (d : U256) : U256 := bitwiseAnd MASKN d

/-- The high nibbles of the 20 bytes of the digits: the even digits. -/
abbrev hiW (d : U256) : U256 := bitwiseAnd MASKN (bitwiseShr 4#256 d)

/-- The sum of the 40 digits, as the code computes it. -/
abbrev sumW (d : U256) : U256 :=
  bitwiseAnd 65535#256 (bitwiseShr 144#256 (mul 22301085486089920167905467806764065303363585#256
    (add (bitwiseAnd 5686776798952929642815894290724836652357714175#256
        (bitwiseShr 8#256 (add (hiW d) (loW d))))
      (bitwiseAnd 5686776798952929642815894290724836652357714175#256 (add (hiW d) (loW d))))))

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

set_option maxHeartbeats 10000000 in
/-- From `wots`, the code hashes the message and the counter, writes the address of the key and
the address of the chains, and shifts the digits down. -/
theorem wotsEncode (hfork : .shapella ≤ fork) {so kp msg ret P : U256} {S : List U256}
    {G : List (Nat × ByteArray)} {size gas : Nat} (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hsize : 0xa0 ≤ size) (hS : S.length ≤ 16) (hgas : 120 ≤ gas) :
    Hoare fork (Known CODE message Layout.wots (so :: kp :: msg :: ret :: S) size
        ((0, P10 P) :: (0x60, P10 P) :: G) gas state substate returnData)
      (Known CODE message (Layout.wots + 0x3b)
        (bitwiseShr 96#256 (encW message.calldata P kp msg so) :: so :: ret :: S) size
        ((0x0a, wordBytes kp) :: (0x6a, wordBytes (pkAdrs kp)) :: (0, P10 P) :: (0x60, P10 P) :: G)
        (gas - 120) state substate returnData) := by
  sp_layout
  iterate 26 sp_stepK
  rw [flatMap_high hG (by omega), flatMap_high hG (by omega), flatMap_high hG (by omega),
    flatMap_high hG (by omega), flatMap_high hG (by omega)]
  refine Triple.of_imp fun _ h => h.mono fun f hf => ?_
  simp only [List.mem_cons] at hf
  rcases hf with rfl | rfl | rfl | rfl | hf
  iterate 4 evm_fact
  iterate 6 apply List.mem_cons_of_mem
  exact hf

set_option maxHeartbeats 10000000 in
/-- The code splits the digits into nibbles, sums them, and compares the sum with 375. -/
theorem wotsSum (_hfork : .shapella ≤ fork) {d so ret : U256} {S : List U256}
    {F : List (Nat × ByteArray)} {size gas : Nat} (hS : S.length ≤ 16) (hgas : 89 ≤ gas) :
    Hoare fork (Known CODE message (Layout.wots + 0x3b) (d :: so :: ret :: S) size F gas state substate
        returnData)
      (Known CODE message Layout.sumJump (BitVec.ofNat 256 Layout.wots_copy ::
        equal 375#256 (sumW d) :: hiW d :: loW d :: so :: ret :: S) size F (gas - 89) state
        substate returnData) := by
  sp_layout
  iterate 29 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- On digits of another sum, the code returns the word 0. -/
theorem wotsBad (hfork : .shapella ≤ fork) {c hi lo so ret : U256} {S : List U256}
    {F : List (Nat × ByteArray)} {size gas low : Nat} (hc : c = 0) (hsize : 32 ≤ size)
    (hS : S.length ≤ 12) (hgas : low + 22 ≤ gas) :
    Spec fork (Known CODE message Layout.sumJump (BitVec.ofNat 256 Layout.wots_copy ::
        c :: hi :: lo :: so :: ret :: S) size F gas state substate returnData)
      (Answers state substate (some 0) low) := by
  subst hc
  sp_layout
  iterate 2 sp_stepK
  exact returnBoolAt hfork (k := 1) (by decide) hsize (by simp; omega) (by omega)

/-- The facts of the chains, before any chain, from the facts after the copy. -/
theorem Known.toChains {pc size gas : Nat} {stack : List U256} {P kp : U256} {off : Nat}
    {G : List (Nat × ByteArray)} {evm : Evm fork Nat} (hsize : 0x8a ≤ size)
    (h : Known CODE message pc stack size ((0x3c0, ⟨(bufferRead message.calldata off 800).toArray⟩) ::
      (0x0a, wordBytes kp) :: (0x6a, wordBytes (pkAdrs kp)) :: (0, P10 P) :: (0x60, P10 P) :: G)
      gas state substate returnData evm) :
    Known CODE message pc stack size
      (chainFacts message.calldata P kp (pkAdrs kp) off .empty G) gas state substate returnData
      evm := by
  have h1 := h.read (start := 0x0a) (offset := 0) (length := 27) (by evm_fact)
    (by rw [size_wordBytes]; omega)
  have h2 := h1.read (start := 0x0a) (offset := 28) (length := 3) (bytes := wordBytes kp)
    (by evm_fact) (by rw [size_wordBytes]; omega)
  simp only [Nat.reduceAdd] at h2
  have h3 := known_addEmpty (s := 0x8a) h2 hsize
  refine h3.mono fun f hf => ?_
  simp only [List.mem_cons] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hf
  iterate 7 evm_fact
  iterate 8 apply List.mem_cons_of_mem
  exact hf

set_option maxHeartbeats 10000000 in
/-- On digits that sum to 375, the first call copies the 800 bytes of chain starts, growing memory
from 0x200 to 0x6e0. -/
theorem wotsCopyGrow (_hfork : .shapella ≤ fork) {c hi lo so ret kp P : U256} {S : List U256}
    {gas : Nat} (hc : c ≠ 0) (hS : S.length ≤ 16) (hgas : 229 ≤ gas) :
    Hoare fork (Known CODE message Layout.sumJump (BitVec.ofNat 256 Layout.wots_copy ::
        c :: hi :: lo :: so :: ret :: S) 0x200
        ((0x0a, wordBytes kp) :: (0x6a, wordBytes (pkAdrs kp)) :: (0, P10 P) :: (0x60, P10 P) :: [])
        gas state substate returnData)
      (Known CODE message (Layout.chainSite 0) (lo :: hi :: ret :: S) 0x6e0
        (chainFacts message.calldata P kp (pkAdrs kp) (add 4#256 so).toNat .empty [])
        (gas - 229) state substate returnData) := by
  sp_layout
  iterate 9 sp_stepK
  exact Triple.of_imp fun _ h => Known.toChains (by omega) h

set_option maxHeartbeats 10000000 in
/-- On digits that sum to 375, a later call copies the 800 bytes of chain starts, in memory that
has grown to 0x700. -/
theorem wotsCopy (_hfork : .shapella ≤ fork) {c hi lo so ret kp P : U256} {S : List U256}
    {gas : Nat} (hc : c ≠ 0) (hS : S.length ≤ 16) (hgas : 107 ≤ gas) :
    Hoare fork (Known CODE message Layout.sumJump (BitVec.ofNat 256 Layout.wots_copy ::
        c :: hi :: lo :: so :: ret :: S) 0x700
        ((0x0a, wordBytes kp) :: (0x6a, wordBytes (pkAdrs kp)) :: (0, P10 P) :: (0x60, P10 P) ::
          [(0x6e0, zeroArr 32)])
        gas state substate returnData)
      (Known CODE message (Layout.chainSite 0) (lo :: hi :: ret :: S) 0x700
        (chainFacts message.calldata P kp (pkAdrs kp) (add 4#256 so).toNat .empty
          [(0x6e0, zeroArr 32)])
        (gas - 107) state substate returnData) := by
  sp_layout
  iterate 9 sp_stepK [size_zeroArr]
  exact Triple.of_imp fun _ h => Known.toChains (by omega) h

/-- The start of chain 39: the last 20 bytes of the copy, then the zeros past it. -/
abbrev start39 (data : ByteArray) (off : Nat) : U256 :=
  loadWord (⟨(bufferRead data (off + 780) 20).toArray⟩ ++ zeroArr 12) 0 32

/-- The first 12 of 32 zero bytes are 12 zero bytes. -/
theorem read_zeroArr : memoryReadBytes (zeroArr 32) 0 12 = zeroArr 12 := by
  decide

/-- The first call grows memory to 0x700 at the load of the start of chain 39. -/
theorem growth39 : (extendMemory 0x6e0 [(1740#256, 32#256)]) = ⟨4, 32⟩ := by
  decide

set_option maxHeartbeats 40000000 in
/-- Chain 39 of a later call, in memory grown to 0x700 with zeros from 0x6e0. -/
theorem chainSite39 (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {gas : Nat} (hE : E.size = 780) (hS : S.length ≤ 16)
    (hd : digitAt lo 19 < 16) (hgas : siteGas 39 (digitAt lo 19) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 39) (lo :: hi :: ret :: S) 0x700
        (chainFacts message.calldata P kp pkA off E [(0x6e0, zeroArr 32)]) gas state substate
        returnData)
      (Known CODE message (Layout.chainSite 40) (lo :: hi :: ret :: S) 0x700
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 39)
          (digitAt lo 19) (start39 message.calldata off))) [(0x6e0, zeroArr 32)])
        (gas - siteGas 39 (digitAt lo 19)) state substate returnData) := by
  have hG : ∀ f ∈ [(0x6e0, zeroArr 32)], 0x6e0 ≤ f.1 := by simp
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 5 sp_stepK [hE, size_zeroArr]
  refine Triple.seq (mload_known_read (by sp_code) (by sp_code)
    (by sp_readA [hE, size_zeroArr]) (by omega)) ?_
  evm_tidyK
  rw [read_zeroArr]
  iterate 5 sp_stepK [hE, size_zeroArr]
  have hg : getByte (31#256) lo = BitVec.ofNat 256 (digitAt lo 19) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 39) (apart_chainFacts hG)
    (by omega) (by simp; omega) (valid_dest (by decide)) (by omega)) ?_
  simp only [BitVec.reduceToNat]
  iterate 3 sp_stepK [hE, size_zeroArr]
  simp only [Nat.reduceAdd, Nat.reduceLeDiff, decide_true, ↓reduceIte, List.cons_append,
    List.nil_append]
  refine Triple.of_imp fun _ h => (Known.append_top20 (s := 0x8a) h (by rw [hE]; evm_fact)
    (by evm_fact)).mono fun f hf => ?_
  simp only [List.mem_cons] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hf
  iterate 8 evm_fact
  simp at hf

set_option maxHeartbeats 40000000 in
/-- Chain 39 of the first call: its load grows memory from 0x6e0 to 0x700, with zeros. -/
theorem chainSite39Grow (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {gas : Nat} (hE : E.size = 780) (hS : S.length ≤ 16)
    (hd : digitAt lo 19 < 16) (hgas : siteGas 39 (digitAt lo 19) + 4 ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 39) (lo :: hi :: ret :: S) 0x6e0
        (chainFacts message.calldata P kp pkA off E []) gas state substate returnData)
      (Known CODE message (Layout.chainSite 40) (lo :: hi :: ret :: S) 0x700
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp 39)
          (digitAt lo 19) (start39 message.calldata off))) [(0x6e0, zeroArr 32)])
        (gas - (siteGas 39 (digitAt lo 19) + 4)) state substate returnData) := by
  have hG : ∀ f ∈ [(0x6e0, zeroArr 32)], 0x6e0 ≤ f.1 := by simp
  unfold siteGas at hgas ⊢
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
  sp_layout
  iterate 5 sp_stepK [hE]
  refine Triple.seq (mload_known_grow (by sp_code) (by sp_code) (by sp_readA [hE])
    (by decide) (by decide) (by evm_mem; omega)) ?_
  evm_tidyK
  iterate 5 sp_stepK [hE, size_zeroArr]
  have hg : getByte (31#256) lo = BitVec.ofNat 256 (digitAt lo 19) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs (i := 39) (h.mono (fewer :=
    (37, ⟨#[UInt8.ofNat 39]⟩) :: (0, P10 P) :: (10, memoryReadBytes (wordBytes kp) 0 27) ::
      (38, memoryReadBytes (wordBytes kp) 28 3) ::
      (960, ⟨(bufferRead message.calldata off 800).toArray⟩) :: (96, P10 P) ::
      (106, wordBytes pkA) :: (138, E) :: [(1760, zeroArr 32)]) fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hf
    iterate 9 evm_fact
    simp at hf)) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp 39) (apart_chainFacts hG)
    (by omega) (by simp; omega) (valid_dest (by decide)) (by omega)) ?_
  simp only [BitVec.reduceToNat]
  iterate 3 sp_stepK [hE, size_zeroArr]
  simp only [Nat.reduceAdd, Nat.reduceLeDiff, decide_true, ↓reduceIte, List.cons_append,
    List.nil_append]
  refine Triple.of_imp fun _ h => Known.gas_eq (by omega)
    ((Known.append_top20 (s := 0x8a) h (by rw [hE]; evm_fact) (by evm_fact)).mono fun f hf => ?_)
  simp only [List.mem_cons] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hf
  iterate 8 evm_fact
  simp at hf

end LeanSphincsFv
