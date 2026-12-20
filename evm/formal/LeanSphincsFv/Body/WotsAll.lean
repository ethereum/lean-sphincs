module

public import LeanSphincsFv.Body.Sites.Sites0
public import LeanSphincsFv.Body.Sites.Sites1
public import LeanSphincsFv.Body.Sites.Sites2
public import LeanSphincsFv.Body.Sites.Sites3
public import LeanSphincsFv.Body.Sites.Sites4
public import LeanSphincsFv.Body.Sites.Sites5
public import LeanSphincsFv.Body.Sites.Sites6
public import LeanSphincsFv.Body.Sites.Sites7
public import LeanSphincsFv.Body.Wots

/-!
# The 40 chains and the one-time key

- Chains 0 to 38, one after the other, from their proofs at their positions.
- The hash of the ends with the address of the key, and the return of the key.
- The whole subroutine, in its first call and in a later one.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

/-- The nibbles of chain `i`: the high ones for an even chain, the low ones for an odd one. -/
abbrev nib (lo hi : U256) (i : Nat) : U256 := if i % 2 = 0 then hi else lo

/-- The start of chain `i < 39`: the word at its 20 bytes of the copy. -/
abbrev startW (data : ByteArray) (off i : Nat) : U256 :=
  loadWord ⟨(bufferRead data (off + 20 * i) 32).toArray⟩ 0 32

/-- The end of chain `i`, from its start `v`. -/
abbrev endW (P kp lo hi : U256) (i : Nat) (v : U256) : U256 :=
  ladderW P (chainAdrs kp i) (digitAt (nib lo hi i) (i / 2)) v

/-- The ends of the first `n` chains, `n ≤ 39`, 20 bytes each. -/
def endsW (data : ByteArray) (P kp lo hi : U256) (off : Nat) : Nat → ByteArray
  | 0 => .empty
  | n + 1 => endsW data P kp lo hi off n ++ top20 (endW P kp lo hi n (startW data off n))

/-- The ends of the first `n` chains have 20 bytes each. -/
theorem size_endsW (data : ByteArray) (P kp lo hi : U256) (off : Nat) :
    ∀ n, (endsW data P kp lo hi off n).size = 20 * n
  | 0 => rfl
  | n + 1 => by
    rw [endsW, ByteArray.size_append, size_endsW data P kp lo hi off n,
      size_memoryReadBytes (by rw [size_wordBytes]; omega)]
    omega

/-- The gas of the first `n` chains. -/
def sitesGas (lo hi : U256) : Nat → Nat
  | 0 => 0
  | n + 1 => sitesGas lo hi n + siteGas n (digitAt (nib lo hi n) (n / 2))

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- Chain `i`, for any of chains 0 to 38. -/
theorem chainSite_of_lt (hfork : .shapella ≤ fork) {i : Nat} (hi : i < 39)
    {lo hi' ret P kp pkA : U256} {S : List U256} {E : ByteArray} {off : Nat}
    {G : List (Nat × ByteArray)} {size gas : Nat} (hE : E.size = 20 * i) (hsize : 0x6e0 ≤ size)
    (hG : ∀ f ∈ G, 0x6e0 ≤ f.1) (hS : S.length ≤ 16)
    (hd : digitAt (nib lo hi' i) (i / 2) < 16)
    (hgas : siteGas i (digitAt (nib lo hi' i) (i / 2)) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite i) (lo :: hi' :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite (i + 1)) (lo :: hi' :: ret :: S) size
        (chainFacts message.calldata P kp pkA off
          (E ++ top20 (endW P kp lo hi' i (startW message.calldata off i))) G)
        (gas - siteGas i (digitAt (nib lo hi' i) (i / 2))) state substate returnData) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite0 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite1 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite2 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite3 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite4 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite5 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite6 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite7 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite8 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite9 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite10 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite11 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite12 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite13 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite14 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite15 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite16 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite17 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite18 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite19 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite20 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite21 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite22 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite23 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite24 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite25 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite26 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite27 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite28 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite29 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite30 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite31 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite32 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite33 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite34 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite35 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite36 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite37 hfork hE hsize hG hS hd hgas
  · simp only [nib, endW, startW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.add_zero,
      Nat.reduceEqDiff, ↓reduceIte] at hE hd hgas ⊢
    exact chainSite38 hfork hE hsize hG hS hd hgas

/-- **Chains 0 to `n - 1`.** -/
theorem chainSites (hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {off : Nat} {G : List (Nat × ByteArray)} {size : Nat} (hsize : 0x6e0 ≤ size)
    (hG : ∀ f ∈ G, 0x6e0 ≤ f.1) (hS : S.length ≤ 16)
    (hd : ∀ i < 39, digitAt (nib lo hi i) (i / 2) < 16) :
    ∀ n, n ≤ 39 → ∀ gas, sitesGas lo hi n ≤ gas →
      Hoare fork (Known CODE message (Layout.chainSite 0) (lo :: hi :: ret :: S) size
          (chainFacts message.calldata P kp pkA off .empty G) gas state substate returnData)
        (Known CODE message (Layout.chainSite n) (lo :: hi :: ret :: S) size
          (chainFacts message.calldata P kp pkA off (endsW message.calldata P kp lo hi off n) G)
          (gas - sitesGas lo hi n) state substate returnData)
  | 0, _, _, _ => Triple.of_imp fun _ h => h
  | n + 1, hn, gas, hg => by
    have ih := chainSites hfork (ret := ret) (P := P) (kp := kp) (pkA := pkA) (off := off)
      hsize hG hS hd n (by omega) gas (by simp only [sitesGas] at hg; omega)
    refine Triple.seq ih ?_
    refine (chainSite_of_lt hfork (i := n) (by omega) (size_endsW _ _ _ _ _ _ n) hsize hG hS
      (hd n (by omega)) (by simp only [sitesGas] at hg; omega)).consequence (fun _ h => h)
      fun _ h => ?_
    exact Known.gas_eq (by simp only [sitesGas]; omega) h

/-- The one-time key: `P`, its address and the 40 ends. -/
abbrev wotsPkW (P pkA : U256) (E : ByteArray) : U256 := keccak (P10 P ++ (wordBytes pkA ++ E))

/-- The read of the input of the one-time key: `P`, its address, then the ends. -/
theorem readFacts_wotsPk {data : ByteArray} {P kp pkA : U256} {off : Nat} {E : ByteArray}
    {G : List (Nat × ByteArray)} (hE : E.size = 800) :
    readFacts (chainFacts data P kp pkA off E G) 0x60 842 = some (P10 P ++ (wordBytes pkA ++ E)) := by
  sp_readA [hE, size_P10]

set_option maxHeartbeats 10000000 in
/-- After the chains, the code hashes the one-time key and returns it. -/
theorem wotsTail (_hfork : .shapella ≤ fork) {lo hi ret P kp pkA : U256} {S : List U256}
    {E : ByteArray} {off : Nat} {G : List (Nat × ByteArray)} {size gas : Nat}
    (hE : E.size = 800) (hsize : 0x3aa ≤ size) (hS : S.length ≤ 16)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true) (hgas : 213 ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite 40) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message ret.toNat (wotsPkW P pkA E :: S) size
        (chainFacts message.calldata P kp pkA off E G) (gas - 213) state substate returnData) := by
  sp_layout
  iterate 4 sp_stepK
  refine Triple.seq (keccak256_known_read (by sp_code) (by sp_code) (readFacts_wotsPk hE)
    (by evm_mem; have := hsize; omega)) ?_
  evm_tidyK
  iterate 2 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The digits of a one-time key, shifted down to the 20 low bytes. -/
abbrev digW (data : ByteArray) (P kp msg so : U256) : U256 :=
  bitwiseShr 96#256 (encW data P kp msg so)

/-- The ends of the 40 chains of a one-time key, from the copy at `off`. -/
abbrev ends40 (data : ByteArray) (P kp lo hi : U256) (off : Nat) : ByteArray :=
  endsW data P kp lo hi off 39 ++ top20 (endW P kp lo hi 39 (start39 data off))

/-- The ends of the 40 chains have 800 bytes. -/
theorem size_ends40 (data : ByteArray) (P kp lo hi : U256) (off : Nat) :
    (ends40 data P kp lo hi off).size = 800 := by
  rw [ends40, ByteArray.size_append, size_endsW, size_memoryReadBytes (by rw [size_wordBytes]; omega)]

/-- The one-time key of a call: the hash of the 40 ends with its address. -/
abbrev keyW (data : ByteArray) (P kp msg so : U256) : U256 :=
  wotsPkW P (pkAdrs kp) (ends40 data P kp (loW (digW data P kp msg so))
    (hiW (digW data P kp msg so)) (add 4#256 so).toNat)

/-- The gas of the 40 chains. -/
abbrev chainsGas (d : U256) : Nat := sitesGas (loW d) (hiW d) 39 + siteGas 39 (digitAt (loW d) 19)

/-- The gas of the first call when the digits sum to 375: the first call grows memory. -/
abbrev wotsGasFirst (d : U256) : Nat := 120 + 89 + 229 + chainsGas d + 4 + 213

/-- The gas of a later call when the digits sum to 375. -/
abbrev wotsGasLater (d : U256) : Nat := 120 + 89 + 107 + chainsGas d + 213

/-- The digits of every chain are below 16. -/
theorem digits_lt (d : U256) : ∀ i < 39, digitAt (nib (loW d) (hiW d) i) (i / 2) < 16 := by
  intro i hi
  unfold nib
  split
  · exact digitAt_lt _ (by omega)
  · exact digitAt_lt _ (by omega)

/-- The facts after the key, but the zeros past the copy. -/
theorem Known.ofChains {pc size gas : Nat} {stack : List U256} {P kp pkA : U256} {off : Nat}
    {E : ByteArray} {evm : Evm fork Nat}
    (h : Known CODE message pc stack size
      (chainFacts message.calldata P kp pkA off E [(0x6e0, zeroArr 32)]) gas state substate
      returnData evm) :
    Known CODE message pc stack size ((0, P10 P) :: (0x60, P10 P) :: [(0x6e0, zeroArr 32)]) gas
      state substate returnData evm :=
  h.mono fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | hf
    iterate 3 evm_fact
    simp at hf

set_option maxHeartbeats 4000000 in
/-- **The first one-time key.** From `wots`, with memory of 0x200 bytes, the code returns 0 unless
the digits sum to 375, and otherwise returns the one-time key to `ret`, with memory grown to 0x700
and zeros from 0x6e0. -/
theorem wotsFirst (hfork : .shapella ≤ fork) {so kp msg ret P : U256} {S : List U256}
    {gas low : Nat} {ans : Option U256} (hS : S.length ≤ 12)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hlow : low + 231 ≤ gas)
    (hbad : equal 375#256 (sumW (digW message.calldata P kp msg so)) = 0 → ans = some 0)
    (hgood : equal 375#256 (sumW (digW message.calldata P kp msg so)) ≠ 0 →
      wotsGasFirst (digW message.calldata P kp msg so) ≤ gas ∧
      Spec fork (Known CODE message ret.toNat (keyW message.calldata P kp msg so :: S) 0x700
          ((0, P10 P) :: (0x60, P10 P) :: [(0x6e0, zeroArr 32)])
          (gas - wotsGasFirst (digW message.calldata P kp msg so)) state substate returnData)
        (Answers state substate ans low)) :
    Spec fork (Known CODE message Layout.wots (so :: kp :: msg :: ret :: S) 0x200
        ((0, P10 P) :: (0x60, P10 P) :: []) gas state substate returnData)
      (Answers state substate ans low) := by
  set d := digW message.calldata P kp msg so with hd
  refine Spec.seq (wotsEncode hfork (by simp) (by omega) (by omega) (by omega)) ?_
  refine Spec.seq (wotsSum hfork (by omega) (by omega)) ?_
  by_cases hc : equal 375#256 (sumW d) = 0
  · rw [hbad hc]
    exact wotsBad hfork hc (by omega) hS (by omega)
  obtain ⟨hg, hk⟩ := hgood hc
  have hg' := hg
  simp only [wotsGasFirst, chainsGas] at hg'
  have hs39 : siteGas 39 (digitAt (loW d) 19) ≤ chainsGas d := by unfold chainsGas; omega
  have hs : sitesGas (loW d) (hiW d) 39 ≤ chainsGas d := by unfold chainsGas; omega
  refine Spec.seq (wotsCopyGrow hfork hc (by omega) (by omega)) ?_
  refine Spec.seq (chainSites hfork (by omega) (by simp) (by omega) (digits_lt d) 39 le_rfl
    _ (by omega)) ?_
  refine Spec.seq (chainSite39Grow hfork (size_endsW _ _ _ _ _ _ 39) (by omega)
    (digitAt_lt _ (by omega)) (by omega)) ?_
  refine Spec.seq (wotsTail hfork (size_ends40 _ _ _ _ _ _) (by omega) (by omega) hret
    (by omega)) ?_
  refine Spec.seq (Triple.of_imp fun _ h => Known.gas_eq (by simp only [wotsGasFirst, chainsGas]; omega)
    (Known.ofChains h)) hk

set_option maxHeartbeats 4000000 in
/-- **A later one-time key.** From `wots`, with memory grown to 0x700 and zeros from 0x6e0, the code
returns 0 unless the digits sum to 375, and otherwise returns the one-time key to `ret`. -/
theorem wotsLater (hfork : .shapella ≤ fork) {so kp msg ret P : U256} {S : List U256}
    {gas low : Nat} {ans : Option U256} (hS : S.length ≤ 12)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hlow : low + 231 ≤ gas)
    (hbad : equal 375#256 (sumW (digW message.calldata P kp msg so)) = 0 → ans = some 0)
    (hgood : equal 375#256 (sumW (digW message.calldata P kp msg so)) ≠ 0 →
      wotsGasLater (digW message.calldata P kp msg so) ≤ gas ∧
      Spec fork (Known CODE message ret.toNat (keyW message.calldata P kp msg so :: S) 0x700
          ((0, P10 P) :: (0x60, P10 P) :: [(0x6e0, zeroArr 32)])
          (gas - wotsGasLater (digW message.calldata P kp msg so)) state substate returnData)
        (Answers state substate ans low)) :
    Spec fork (Known CODE message Layout.wots (so :: kp :: msg :: ret :: S) 0x700
        ((0, P10 P) :: (0x60, P10 P) :: [(0x6e0, zeroArr 32)]) gas state substate returnData)
      (Answers state substate ans low) := by
  set d := digW message.calldata P kp msg so with hd
  have hG : ∀ f ∈ [(0x6e0, zeroArr 32)], 0x6e0 ≤ f.1 := by simp
  refine Spec.seq (wotsEncode hfork hG (by omega) (by omega) (by omega)) ?_
  refine Spec.seq (wotsSum hfork (by omega) (by omega)) ?_
  by_cases hc : equal 375#256 (sumW d) = 0
  · rw [hbad hc]
    exact wotsBad hfork hc (by omega) hS (by omega)
  obtain ⟨hg, hk⟩ := hgood hc
  have hg' := hg
  simp only [wotsGasLater, chainsGas] at hg'
  have hs39 : siteGas 39 (digitAt (loW d) 19) ≤ chainsGas d := by unfold chainsGas; omega
  have hs : sitesGas (loW d) (hiW d) 39 ≤ chainsGas d := by unfold chainsGas; omega
  refine Spec.seq (wotsCopy hfork hc (by omega) (by omega)) ?_
  refine Spec.seq (chainSites hfork (by omega) hG (by omega) (digits_lt d) 39 le_rfl
    _ (by omega)) ?_
  refine Spec.seq (chainSite39 hfork (size_endsW _ _ _ _ _ _ 39) (by omega)
    (digitAt_lt _ (by omega)) (by omega)) ?_
  refine Spec.seq (wotsTail hfork (size_ends40 _ _ _ _ _ _) (by omega) (by omega) hret
    (by omega)) ?_
  refine Spec.seq (Triple.of_imp fun _ h => Known.gas_eq (by simp only [wotsGasLater, chainsGas]; omega)
    (Known.ofChains h)) hk

end LeanSphincsFv
