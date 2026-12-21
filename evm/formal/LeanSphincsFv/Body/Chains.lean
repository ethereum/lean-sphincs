module

public import LeanSphincsFv.Body.Ladder
public import LeanSphincsFv.Swar

/-!
# The chains of a one-time key

- Chain `i` writes its index in the address, loads its start from the copy of the signature,
  takes its digit from the digest, runs the ladder, and stores its end after the ends before it.
- Through the chains, memory holds `P` at 0 and at 0x60, the address of the key pair from 0x0a
  (but its two last words), the copy of the signature from 0x3c0, the address of the one-time key
  at 0x6a, and the ends so far from 0x8a.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

/-- The facts of the chains. -/
abbrev chainFacts (data : ByteArray) (P kp pkA : U256) (off : Nat) (E : ByteArray)
    (G : List (Nat × ByteArray)) : List (Nat × ByteArray) :=
  (0, P10 P) :: (0x0a, memoryReadBytes (wordBytes kp) 0 27) ::
    (0x26, memoryReadBytes (wordBytes kp) 28 3) :: (0x3c0, ⟨(bufferRead data off 800).toArray⟩) ::
    (0x60, P10 P) :: (0x6a, wordBytes pkA) :: (0x8a, E) :: G

/-- The 31 bytes of the address of chain `i`, from 0x0a: the key pair, then the index. -/
abbrev chainAdrs (kp : U256) (i : Nat) : ByteArray :=
  memoryReadBytes (wordBytes kp) 0 27 ++ ⟨#[UInt8.ofNat i]⟩ ++ memoryReadBytes (wordBytes kp) 28 3

/-- The address of a chain has 31 bytes. -/
theorem size_chainAdrs (kp : U256) (i : Nat) : (chainAdrs kp i).size = 31 := by
  simp only [chainAdrs, ByteArray.size_append, size_byte]
  rw [size_memoryReadBytes (by rw [size_wordBytes]; omega),
    size_memoryReadBytes (by rw [size_wordBytes]; omega)]

/-- Digit `k` of a word of nibbles, as BYTE reads it from byte `12 + k`. -/
abbrev digitAt (x : U256) (k : Nat) : Nat := (getByte (BitVec.ofNat 256 (12 + k)) x).toNat

/-- A fact at or above 0x6e0 is apart from any range below it. -/
theorem apart_of_high {s l : Nat} {f : Nat × ByteArray} (h : 0x6e0 ≤ f.1) (hl : s + l ≤ 0x6e0) :
    Apart s l f = true := by
  simp only [Apart, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- Facts at or above 0x6e0 are kept by a write below it. -/
theorem flatMap_high {G : List (Nat × ByteArray)} (hG : ∀ f ∈ G, 0x6e0 ≤ f.1) {s l : Nat}
    (hl : s + l ≤ 0x6e0) : List.flatMap (outside s l) G = G :=
  flatMap_outside fun f hf => apart_of_high (hG f hf) hl

/-- A byte of a word of nibbles is a digit, below 16. -/
theorem digitAt_lt (y : U256) {k : Nat} (hk : k < 20) :
    digitAt (bitwiseAnd 85970684548876642247275578395075471744466620175#256 y) k < 16 := by
  have h12 : (BitVec.ofNat 256 (12 + k) : U256).toNat = 12 + k := by
    rw [BitVec.toNat_ofNat]; omega
  rw [digitAt, toNat_getByte _ _ (by rw [h12]; omega), h12, toNat_bitwiseAnd,
    show (85970684548876642247275578395075471744466620175#256 : U256).toNat = Swar.M4 from rfl,
    show (31 - (12 + k)) * 8 = 8 * (19 - k) by omega]
  exact Swar.lane_M4_and_lt (m := 19 - k) y.toNat (by omega)

/-- The gas of chain `i` of digit `d`: the call, the ladder and the store of its end. -/
def siteGas (i d : Nat) : Nat := (if i = 0 then 37 else 38) + ladderGas d + 7

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- The index written at 0x25 joins the bytes of the key pair around it into the address of the
chain. -/
theorem Known.chainAdrs {pc size gas : Nat} {stack : List U256} {P kp : U256} {i : Nat}
    {R : List (Nat × ByteArray)} {evm : Evm fork Nat}
    (h : Known CODE message pc stack size ((37, ⟨#[UInt8.ofNat i]⟩) :: (0, P10 P) ::
      (10, memoryReadBytes (wordBytes kp) 0 27) :: (38, memoryReadBytes (wordBytes kp) 28 3) :: R)
      gas state substate returnData evm) :
    Known CODE message pc stack size ((0, P10 P) :: (10, chainAdrs kp i) ::
      (10, memoryReadBytes (wordBytes kp) 0 27) :: (38, memoryReadBytes (wordBytes kp) 28 3) :: R)
      gas state substate returnData evm := by
  have h27 : (memoryReadBytes (wordBytes kp) 0 27).size = 27 :=
    size_memoryReadBytes (by rw [size_wordBytes]; omega)
  have h1 := h.join (start := 10) (first := memoryReadBytes (wordBytes kp) 0 27)
    (second := ⟨#[UInt8.ofNat i]⟩) (by evm_fact) (by rw [h27]; evm_fact)
  have h2 := h1.join (start := 10) (second := memoryReadBytes (wordBytes kp) 28 3)
    (by evm_fact) (by rw [ByteArray.size_append, h27, size_byte]; evm_fact)
  refine h2.mono fun f hf => ?_
  simp only [List.mem_cons] at hf
  rcases hf with rfl | rfl | rfl | rfl | hf
  · evm_fact
  · exact List.mem_cons_self
  · evm_fact
  · evm_fact
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)))))

/-- The facts of the chains but `P` and the address are apart from the writes of a rung. -/
theorem apart_chainFacts {data : ByteArray} {P kp pkA : U256} {off : Nat} {E : ByteArray}
    {G : List (Nat × ByteArray)} (hG : ∀ f ∈ G, 0x6e0 ≤ f.1) :
    ∀ f ∈ (10, memoryReadBytes (wordBytes kp) 0 27) :: (38, memoryReadBytes (wordBytes kp) 28 3) ::
      (0x3c0, ⟨(bufferRead data off 800).toArray⟩) :: (0x60, P10 P) :: (0x6a, wordBytes pkA) ::
      (0x8a, E) :: G, Apart 41 33 f = true := by
  intro f hf
  simp only [List.mem_cons] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | hf
  · simp [Apart, size_memoryReadBytes (show 0 + 27 ≤ (wordBytes kp).size by
      rw [size_wordBytes]; omega)]
  · simp [Apart, size_memoryReadBytes (show 28 + 3 ≤ (wordBytes kp).size by
      rw [size_wordBytes]; omega)]
  · simp [Apart]
  · simp [Apart]
  · simp [Apart]
  · simp [Apart]
  · exact apart_of_high (hG f hf) (by omega)

end LeanSphincsFv
