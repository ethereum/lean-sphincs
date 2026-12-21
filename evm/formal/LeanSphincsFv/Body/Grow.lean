module

public import LeanSphincsFv.Steps
import EthLib.Execution.Proofs.Evm.Machine.Memory
import EthLib.Execution.Proofs.Evm.Logic.Region

/-!
# A load that grows memory

- The last chain of the first one-time key loads 32 bytes from 0x6cc, past the end of memory at
  0x6e0: memory grows to 0x700, and the bytes past 0x6e0 read as zero.
- The rule here loads the known bytes up to the end of memory, then zeros, and knows the zeros
  that memory has grown by.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256 byteAtOrZero byteAtOrZero_of_size_le)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

/-- `n` zero bytes. -/
abbrev zeroArr (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- The size of `n` zero bytes. -/
theorem size_zeroArr (n : Nat) : (zeroArr n).size = n := by
  simp [zeroArr, ← ByteArray.size_data]

/-- Grown memory holds zeros from its old end. -/
theorem holds_zeros_extend {memory : ByteArray} {k n : Nat} (hk : k ≤ n) :
    Holds (memoryExtend memory n) memory.size (zeroArr k) := by
  refine Holds.of_byteAtOrZero (by rw [size_memoryExtend, size_zeroArr]; omega) fun i hi => ?_
  rw [byteAtOrZero_memoryExtend, byteAtOrZero_of_size_le (by omega)]
  rw [size_zeroArr] at hi
  simp [byteAtOrZero, zeroArr, ByteArray.getElem_eq_getElem_data, hi]

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc : Nat} {size : Nat}
  {facts : List (Nat × ByteArray)} {gas : Nat} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- MLOAD of a word that runs past the end of memory: the facts give the bytes up to the end,
and the rest read as zero.

Memory grows by the growth of the load, which reads as zero, and the frame pays 3 and the growth.
-/
theorem mload_known_grow {start : U256} {piece : ByteArray} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x51)
    (hread : readFacts facts start.toNat (size - start.toNat) = some piece)
    (hlo : start.toNat < size) (hhi : size ≤ start.toNat + 32)
    (hgas : 3 + (extendMemory size [(start, 32)]).cost ≤ gas) :
    Hoare fork (Known code message pc (start :: rest) size facts gas state substate returnData)
      (Known code message (pc + 1)
        (loadWord (piece ++ zeroArr (start.toNat + 32 - size)) 0 32 :: rest)
        (size + (extendMemory size [(start, 32)]).expandBy)
        ((size, zeroArr (extendMemory size [(start, 32)]).expandBy) :: facts)
        (gas - (3 + (extendMemory size [(start, 32)]).cost)) state substate returnData) := by
  rintro evm ⟨hat, hsize, hmod, hall⟩
  obtain ⟨hold, hlen⟩ := holds_readFacts hall hread
  rw [← hsize] at hgas
  obtain ⟨after, hreach, hat'⟩ := mload (fork := fork) hlt hbyte hgas evm hat
  rw [hsize] at hat'
  -- The grown memory reaches past the end of the word.
  have hgrown := size_memoryExtend_extendMemory (memory := evm.memory) (start := start)
    (length := 32) (by rw [hsize]; exact hmod) (by decide)
  rw [hsize, size_memoryExtend] at hgrown
  have hup := le_ceil32 (start.toNat + (32 : U256).toNat)
  have h32 : (32 : U256).toNat = 32 := rfl
  -- The word: the known bytes up to the end of memory, then zeros.
  have hz := holds_zeros_extend (memory := evm.memory)
    (n := (extendMemory size [(start, 32)]).expandBy) (k := start.toNat + 32 - size)
    (by omega)
  rw [hsize] at hz
  have hw := (hold.memoryExtend (extendMemory size [(start, 32)]).expandBy).append
    (more := zeroArr (start.toNat + 32 - size))
    (by rw [hlen, show start.toNat + (size - start.toNat) = size by omega]; exact hz)
  have hread32 := hw.2
  rw [ByteArray.size_append, hlen, size_zeroArr,
    show size - start.toNat + (start.toNat + 32 - size) = 32 by omega] at hread32
  rw [hread32] at hat'
  have hm := hat'.2.2.2.2.2.1
  refine ⟨after, hreach, by rw [hm]; exact hat', by rw [hm, size_memoryExtend, hsize], ?_, ?_⟩
  · have := size_memoryExtend_mod (memory := evm.memory) (by rw [hsize]; exact hmod)
      [(start, 32)]
    rwa [size_memoryExtend, hsize] at this
  · intro fact hf
    rw [hm]
    rcases List.mem_cons.mp hf with rfl | hf
    · have := holds_zeros_extend (memory := evm.memory)
        (n := (extendMemory size [(start, 32)]).expandBy) (Nat.le_refl _)
      rwa [hsize] at this
    · exact (hall fact hf).memoryExtend _

end LeanSphincsFv
