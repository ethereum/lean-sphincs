module

public import leanSphincs.Quantum.KeccakSponge
public import leanSphincs.Proof.GraphView.Position

@[expose] public section

/-!
# The slot parser: which hash call a sponge tail belongs to

Slice S1 of `quantum-security/qrpm-design.md` (the Keccak view at 144 bits), the scheme part.
Every hash call of leanSphincs is a sponge tail (`spongeTail`, `Quantum/SpongeAbsorb.lean`) of
the padded blocks `blocks first input` (`Quantum/KeccakSponge.lean`) of one of eight input
shapes, with the padding byte `first = padFirst = 0x01` for Keccak-256 and
`shakePadFirst = 0x1F` for SHAKE256 (`Scheme/Definitions.lean`):

| input | bytes | padding | blocks |
|---|---|---|---|
| `tweakableHashInput P domain payload`, chain step and FORS leaf | 68 | `0x01` | 1 |
| the same, WOTS+C encoding | 72 | `0x01` | 1 |
| the same, tree node and FORS node | 86 | `0x01` | 1 |
| the same, `T_k` of the FORS roots | 374 | `0x01` | 3 |
| the same, one-time leaf | 698 | `0x01` | 6 |
| `keygenHashInput P domain seed`, chain starts and FORS secrets | 82 | `0x1F` | 1 |
| the same with `keyTag` in place of `P`, the key derivation | 82 | `0x1F` | 1 |
| the same, a surrogate | 82 | `0x01` | 1 |
| `randomizerHashInput prf P M`, `PRF_msg` | 99 | `0x01` | 1 |
| `messageDigestInput P root M R`, `H_msg` | 103 | `0x01` | 1 |

A tail begins with its first block (the initial rate is zero), and that block holds the whole
input when the input is shorter than a block. This file reads the call off the tail:

* `blockBytes`: the 136 bytes of a block of rate bits, the inverse of `blockBits`;
  `padBlock_eq_append`: the padded last block is the input followed by `padTail`, the padding
  bytes; `PadShaped first inputLength bytes`: the block's bytes from position `inputLength` on
  are the padding of an `inputLength`-byte input with the byte `first` (`padShaped_padBlock`),
  and a block has at most one shape (`padShaped_unique`): both the length and the padding byte
  are read off the block.
* `Slot`: the hash calls, a tweakable hash at a `HashDomain`, a seed derivation at a
  `KeygenDomain`, the randomizer of a message and the digest of a randomness and a message.
* `domainOfFields`, `keygenDomainOfFields`: the inverses of `hashDomainFields` and
  `keygenDomainFields` on the address words (`domainOfFields_hashDomainFields` for domains
  `HashDomain.InRange`, the range of the classical proof;
  `keygenDomainOfFields_keygenDomainFields`).
* `slotOf pk tail`: the slot of a tail for the public key `pk`. A one-block tail is first read
  by its padding: shaped as a 103-byte input it is a digest call (`digestSlot`: `P` and the root
  must be the key's), as a 99-byte input a randomizer call (`randomizerSlot`: `P` the key's).
  Every other tail is read from its first block (`addressedSlot`): `P` (bytes 0 to 17) and the
  address words (bytes 18 to 49); the key derivation has `keyTag` in place of `P` and the type
  word 12, every other call `pk.parameter`.
* One lemma per honest call: `slotOf_tweakableHashInput`, `slotOf_keygenHashInput`,
  `slotOf_keygenHashInput_keys`, `slotOf_randomizerHashInput`, `slotOf_messageDigestInput`.
* Tails determine inputs: `blocks_injective` and `spongeTail_blocks_injective`, for any two
  nonzero padding bytes, so the tails of distinct honest calls, and of the two paddings, are
  distinct.

The parser over-approximates: a tail that no honest call produces may still parse to a slot
(any payload is accepted after the address, any framing in the randomizer and digest inputs). The
later slices only need that each honest call's tail parses to its slot, and that tails determine
inputs.

**Status.** This is a parser and its correctness on the honest inputs, nothing more: no security
theorem is proved at this stage.
-/

namespace leanSphincs.Quantum

open Finset
open LeanVM.Protocol.KeccakHash (rate padFirst padLast shakePadFirst padBlock)

/-! ## Bits of byte lists -/

theorem inputBit_append_left (bytes rest : List UInt8) (j : ℕ) (hj : j < 8 * bytes.length) :
    inputBit (bytes ++ rest) j = inputBit bytes j := by
  unfold inputBit
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega)]

theorem inputBit_take (bytes : List UInt8) (count j : ℕ) (hj : j < 8 * count) :
    inputBit (bytes.take count) j = inputBit bytes j := by
  unfold inputBit
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]

/-! ## The bytes of a block -/

/-- The byte of eight bits: bit `r` of the byte is bit `r`. -/
def byteOfBits (bits : Fin 8 → ZMod 2) : UInt8 := UInt8.ofBitVec (ofBits bits)

theorem byteOfBits_natBit (byte : UInt8) : byteOfBits (fun r ↦ natBit byte.toNat r) = byte := by
  have hbits : ofBits (fun r : Fin 8 ↦ natBit byte.toNat r) = byte.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_ofBits _ i hi]
    change decide (natBit byte.toNat i = 1) = byte.toNat.testBit i
    simp only [natBit_eq_one_iff, Bool.decide_eq_true]
  rw [byteOfBits, hbits, UInt8.ofBitVec_toBitVec]

/-- **The bytes of a block**: byte `q` is bits `8 q` to `8 q + 7`, the inverse of `blockBits`. -/
def blockBytes (block : RateBits) : List UInt8 :=
  List.ofFn fun q : Fin rate ↦ byteOfBits fun r ↦ block ⟨8 * q + r, by
    have := q.isLt; have := r.isLt; have hrate : rate = 136 := rfl
    have hbits : rateBits = 1088 := rfl; omega⟩

theorem length_blockBytes (block : RateBits) : (blockBytes block).length = rate := by
  simp [blockBytes]

theorem getElem_blockBytes_blockBits (bytes : List UInt8) (q : ℕ) (hq : q < rate) :
    (blockBytes (blockBits bytes))[q]'(by rw [length_blockBytes]; exact hq) = bytes.getD q 0 := by
  simp only [blockBytes, List.getElem_ofFn]
  conv_rhs => rw [← byteOfBits_natBit (bytes.getD q 0)]
  congr 1
  ext r
  rw [blockBits_apply, inputBit, Fin.val_mk, show (8 * q + r) / 8 = q by omega,
    show (8 * q + r) % 8 = r by omega]

/-- A block of 136 bytes is recovered from its bits. -/
theorem blockBytes_blockBits (bytes : List UInt8) (hlength : bytes.length = rate) :
    blockBytes (blockBits bytes) = bytes := by
  apply List.ext_getElem (by rw [length_blockBytes, hlength])
  intro q hq hq'
  rw [getElem_blockBytes_blockBits bytes q (by rwa [length_blockBytes] at hq),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq', Option.getD_some]

theorem blockBits_injective_of_length {bytes bytes' : List UInt8} (hlength : bytes.length = rate)
    (hlength' : bytes'.length = rate) (h : blockBits bytes = blockBits bytes') :
    bytes = bytes' := by
  rw [← blockBytes_blockBits bytes hlength, ← blockBytes_blockBits bytes' hlength', h]

/-! ## Padding -/

/-- Byte `q` of the padding of an `inputLength`-byte input with the byte `first`: `first` at
position `inputLength`, `0x80` at position 135 (both at once when `inputLength = 135`), `0`
elsewhere. -/
def padByte (first : UInt8) (inputLength q : ℕ) : UInt8 :=
  (if q = inputLength then first else 0) ^^^ (if q = rate - 1 then padLast else 0)

/-- The padding bytes of an `inputLength`-byte input, positions `inputLength` to 135. -/
def padTail (first : UInt8) (inputLength : ℕ) : List UInt8 :=
  List.ofFn fun i : Fin (rate - inputLength) ↦ padByte first inputLength (inputLength + i)

theorem length_padTail (first : UInt8) (inputLength : ℕ) :
    (padTail first inputLength).length = rate - inputLength := by
  simp [padTail]

/-- **The padded last block is the input followed by its padding.** -/
theorem padBlock_eq_append (first : UInt8) (input : List UInt8) (hlength : input.length < rate) :
    padBlock first input = input ++ padTail first input.length := by
  apply List.ext_getElem?
  intro q
  rw [padBlock, List.getElem?_modify, List.getElem?_modify]
  simp only [Option.map_eq_map]
  by_cases hq : q < input.length
  · rw [List.getElem?_append_left hq, List.getElem?_append_left hq, List.getElem?_eq_getElem hq,
      Option.map_some, Option.map_some]
    simp [show input.length ≠ q by omega, show rate - 1 ≠ q by omega]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_replicate]
    by_cases hrate : q < rate
    · rw [ite_eq_left (by omega), Option.map_some, Option.map_some, padTail, List.getElem?_ofFn,
        dite_eq_left (by omega), Option.some.injEq, padByte,
        show input.length + (q - input.length) = q by omega]
      by_cases h1 : input.length = q <;> by_cases h2 : rate - 1 = q <;>
        simp [h1, h2, eq_comm (a := q), UInt8.zero_xor, UInt8.xor_zero]
    · rw [ite_eq_right (by omega), Option.map_none, Option.map_none, padTail, List.getElem?_ofFn,
        dite_eq_right (by omega)]

theorem length_padBlock (first : UInt8) (input : List UInt8) (hlength : input.length < rate) :
    (padBlock first input).length = rate := by
  rw [padBlock_eq_append first input hlength, List.length_append, length_padTail]
  omega

/-- **A block's padding shape**: from position `inputLength` on, the bytes are the padding of an
`inputLength`-byte input with the byte `first`. -/
def PadShaped (first : UInt8) (inputLength : ℕ) (bytes : List UInt8) : Prop :=
  ∀ q, q < rate → inputLength ≤ q → bytes.getD q 0 = padByte first inputLength q

instance (first : UInt8) (inputLength : ℕ) (bytes : List UInt8) :
    Decidable (PadShaped first inputLength bytes) := by
  unfold PadShaped
  infer_instance

/-- The padded last block of an input has the input's shape. -/
theorem padShaped_padBlock (first : UInt8) (input : List UInt8) (hlength : input.length < rate) :
    PadShaped first input.length (padBlock first input) := by
  intro q hq hinput
  rw [padBlock_eq_append first input hlength, List.getD_eq_getElem?_getD,
    List.getElem?_append_right hinput, padTail, List.getElem?_ofFn, dite_eq_left (by omega),
    Option.getD_some, show input.length + (q - input.length) = q by omega]

theorem uint8_eq_of_natBit_eq {byte byte' : UInt8}
    (h : ∀ r, r < 8 → natBit byte.toNat r = natBit byte'.toNat r) : byte = byte' := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 8
  · exact bitOf_injective (h r hr)
  · rw [Nat.testBit_lt_two_pow (byte.toNat_lt.trans_le (Nat.pow_le_pow_right (by decide)
      (by omega))), Nat.testBit_lt_two_pow (byte'.toNat_lt.trans_le (Nat.pow_le_pow_right
      (by decide) (by omega)))]

theorem uint8_xor_eq_self_iff (byte mask : UInt8) : byte ^^^ mask = mask ↔ byte = 0 := by
  constructor
  · intro h
    have := congrArg (· ^^^ mask) h
    simpa [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero] using this
  · rintro rfl
    exact UInt8.zero_xor

/-- **A block has at most one padding shape** (for nonzero padding bytes): the shape names both
the input length and the padding byte. -/
theorem padShaped_unique {first first' : UInt8} {inputLength inputLength' : ℕ}
    {bytes : List UInt8} (hfirst : first ≠ 0) (hfirst' : first' ≠ 0)
    (hlength : inputLength < rate) (hlength' : inputLength' < rate)
    (h : PadShaped first inputLength bytes) (h' : PadShaped first' inputLength' bytes) :
    inputLength = inputLength' ∧ first = first' := by
  rcases lt_trichotomy inputLength inputLength' with hlt | heq | hgt
  · exfalso
    have hbyte := (h inputLength' hlength' hlt.le).symm.trans (h' inputLength' hlength' le_rfl)
    rw [padByte, padByte, ite_eq_right (show ¬ inputLength' = inputLength by omega),
      ite_eq_left (show inputLength' = inputLength' from rfl), UInt8.zero_xor, eq_comm,
      uint8_xor_eq_self_iff] at hbyte
    exact hfirst' hbyte
  · refine ⟨heq, ?_⟩
    subst heq
    have hbyte := (h inputLength hlength le_rfl).symm.trans (h' inputLength hlength le_rfl)
    rw [padByte, padByte, ite_eq_left (show inputLength = inputLength from rfl)] at hbyte
    have := congrArg (· ^^^ (if inputLength = rate - 1 then padLast else 0)) hbyte
    simpa [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero] using this
  · exfalso
    have hbyte := (h inputLength hlength le_rfl).symm.trans (h' inputLength hlength hgt.le)
    rw [padByte, padByte, ite_eq_left (show inputLength = inputLength from rfl),
      ite_eq_right (show ¬ inputLength = inputLength' by omega), UInt8.zero_xor,
      uint8_xor_eq_self_iff] at hbyte
    exact hfirst hbyte

/-- The padded block of an input is not shaped as an input of another length. -/
theorem not_padShaped_padBlock {first first' : UInt8} (input : List UInt8)
    (hfirst : first ≠ 0) (hfirst' : first' ≠ 0) (hlength : input.length < rate)
    {inputLength' : ℕ} (hlength' : inputLength' < rate) (hne : input.length ≠ inputLength') :
    ¬ PadShaped first' inputLength' (padBlock first input) :=
  fun hshaped ↦ hne (padShaped_unique hfirst hfirst' hlength hlength'
    (padShaped_padBlock first input hlength) hshaped).1

theorem padFirst_ne_zero : padFirst ≠ 0 := by decide

theorem shakePadFirst_ne_zero : shakePadFirst ≠ 0 := by decide

/-! ## Tails determine inputs -/

/-- The blocks of a short input: its padded block alone. -/
theorem blocks_of_lt (first : UInt8) (input : List UInt8) (hlength : input.length < rate) :
    blocks first input = [blockBits (padBlock first input)] := by
  rw [blocks, Nat.div_eq_of_lt hlength, paddedBlocks, List.map_cons, List.map_nil]

/-- The blocks of a long input: its first 136 bytes, then at least one more block. -/
theorem blocks_of_le (first : UInt8) (input : List UInt8) (hlength : rate ≤ input.length) :
    ∃ block rest, blocks first input = blockBits (input.take rate) :: block :: rest := by
  obtain ⟨count, hcount⟩ : ∃ count, input.length / rate = count + 1 :=
    ⟨input.length / rate - 1, by have := Nat.div_pos hlength (by decide); omega⟩
  rw [blocks, hcount, paddedBlocks, List.map_cons]
  obtain ⟨block, rest, hrest⟩ : ∃ block rest,
      (paddedBlocks first count (input.drop rate)).map blockBits = block :: rest := by
    match hmap : (paddedBlocks first count (input.drop rate)).map blockBits with
    | [] =>
      have := congrArg List.length hmap
      rw [List.length_map, length_paddedBlocks] at this
      exact absurd this (by simp)
    | block :: rest => exact ⟨block, rest, rfl⟩
  exact ⟨block, rest, by rw [hrest]⟩

theorem paddedBlocks_injective {first first' : UInt8} (hfirst : first ≠ 0) (hfirst' : first' ≠ 0) :
    ∀ (count : ℕ) {input input' : List UInt8}, input.length / rate = count →
      input'.length / rate = count →
      paddedBlocks first count input = paddedBlocks first' count input' →
      first = first' ∧ input = input'
  | 0, input, input', hcount, hcount', h => by
    have hrate : rate = 136 := rfl
    have hlength : input.length < rate := by rw [hrate] at hcount ⊢; omega
    have hlength' : input'.length < rate := by rw [hrate] at hcount' ⊢; omega
    simp only [paddedBlocks, List.cons.injEq, and_true] at h
    have hshaped := padShaped_padBlock first input hlength
    rw [h] at hshaped
    obtain ⟨hlen, hfirsts⟩ := padShaped_unique hfirst hfirst' hlength hlength' hshaped
      (padShaped_padBlock first' input' hlength')
    refine ⟨hfirsts, ?_⟩
    rw [padBlock_eq_append first input hlength, padBlock_eq_append first' input' hlength'] at h
    exact List.append_inj_left' h (by rw [length_padTail, length_padTail, hlen])
  | count + 1, input, input', hcount, hcount', h => by
    have hrate : rate = 136 := rfl
    simp only [paddedBlocks, List.cons.injEq] at h
    obtain ⟨hfirsts, hdrop⟩ := paddedBlocks_injective hfirst hfirst' count
      (by rw [List.length_drop]; rw [hrate] at hcount ⊢; omega)
      (by rw [List.length_drop]; rw [hrate] at hcount' ⊢; omega) h.2
    exact ⟨hfirsts, by rw [← List.take_append_drop rate input, ← List.take_append_drop rate input',
      h.1, hdrop]⟩

/-- Every padded block has 136 bytes. -/
theorem length_mem_paddedBlocks (first : UInt8) :
    ∀ (count : ℕ) (input : List UInt8), input.length / rate = count →
      ∀ block ∈ paddedBlocks first count input, block.length = rate
  | 0, input, hcount, block, hblock => by
    have hrate : rate = 136 := rfl
    simp only [paddedBlocks, List.mem_singleton] at hblock
    subst hblock
    exact length_padBlock first input (by rw [hrate] at hcount ⊢; omega)
  | count + 1, input, hcount, block, hblock => by
    have hrate : rate = 136 := rfl
    simp only [paddedBlocks, List.mem_cons] at hblock
    rcases hblock with rfl | hblock
    · rw [List.length_take]
      rw [hrate] at hcount ⊢
      omega
    · exact length_mem_paddedBlocks first count (input.drop rate)
        (by rw [List.length_drop]; rw [hrate] at hcount ⊢; omega) block hblock

/-- The bytes of the blocks are the padded blocks. -/
theorem map_blockBytes_blocks (first : UInt8) (input : List UInt8) :
    (blocks first input).map blockBytes = paddedBlocks first (input.length / rate) input := by
  rw [blocks, List.map_map]
  refine (List.map_congr_left (g := id) fun block hblock ↦ ?_).trans (List.map_id _)
  exact blockBytes_blockBits block (length_mem_paddedBlocks first _ input rfl block hblock)

/-- **The blocks determine the input and the padding byte** (for nonzero padding bytes). -/
theorem blocks_injective {first first' : UInt8} (hfirst : first ≠ 0) (hfirst' : first' ≠ 0)
    {input input' : List UInt8} (h : blocks first input = blocks first' input') :
    first = first' ∧ input = input' := by
  have hcount : input.length / rate = input'.length / rate := by
    have := congrArg List.length h
    rw [length_blocks, length_blocks] at this
    exact Nat.add_right_cancel this
  have hpadded := congrArg (List.map blockBytes) h
  rw [map_blockBytes_blocks, map_blockBytes_blocks, ← hcount] at hpadded
  exact paddedBlocks_injective hfirst hfirst' (input.length / rate) rfl hcount.symm hpadded

/-- **The tails determine the input and the padding byte.** -/
theorem spongeTail_blocks_injective (φ : Equiv.Perm SpongeState) {first first' : UInt8}
    (hfirst : first ≠ 0) (hfirst' : first' ≠ 0) {input input' : List UInt8}
    (h : spongeTail φ (blocks first input) = spongeTail φ (blocks first' input')) :
    first = first' ∧ input = input' :=
  blocks_injective hfirst hfirst' (spongeTail_injective h)

/-! ## Bit vectors off bytes -/

/-- `n` bytes as a little-endian bit vector, the inverse of `bytesLE`. -/
def ofBytesLE (n : ℕ) (bytes : List UInt8) : BitVec (8 * n) :=
  (bitsEquiv (8 * n)).symm fun j ↦ inputBit bytes j

theorem getLsbD_ofBytesLE (n : ℕ) (bytes : List UInt8) (j : ℕ) (hj : j < 8 * n) :
    (ofBytesLE n bytes).getLsbD j = decide (inputBit bytes j = 1) :=
  getLsbD_bitsEquiv_symm _ _ j hj

theorem inputBit_bytesLE (n : ℕ) (vector : BitVec (8 * n)) (j : ℕ) (hj : j < 8 * n) :
    inputBit (bytesLE n vector) j = bitOf (vector.getLsbD j) := by
  unfold inputBit bytesLE
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (show j / 8 < n by omega),
    Option.getD_some, natBit, UInt8.toNat_ofBitVec, Fin.val_mk, BitVec.testBit_toNat,
    BitVec.getLsbD_extractLsb', show 8 * (j / 8) + j % 8 = j by omega,
    decide_eq_true (show j % 8 < 8 by omega), Bool.true_and]

theorem ofBytesLE_bytesLE (n : ℕ) (vector : BitVec (8 * n)) :
    ofBytesLE n (bytesLE n vector) = vector := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_ofBytesLE n _ j hj, inputBit_bytesLE n vector j hj]
  simp only [bitOf_eq_one_iff, Bool.decide_eq_true]

/-- `n` bytes as a big-endian bit vector, the inverse of `bytesBE`. -/
def ofBytesBE (n : ℕ) (bytes : List UInt8) : BitVec (8 * n) := ofBytesLE n bytes.reverse

theorem ofBytesBE_bytesBE (n : ℕ) (vector : BitVec (8 * n)) :
    ofBytesBE n (bytesBE n vector) = vector := by
  rw [ofBytesBE, bytesBE, List.reverse_reverse, ofBytesLE_bytesLE]

/-! ## Slots -/

section Slots

variable [Params]

/-- **The hash calls of leanSphincs**: a tweakable hash at a verification address, a seed
derivation (the chain starts, the FORS secrets, a surrogate, the key derivation), the randomizer
`PRF_msg` of a message, and the digest `H_msg` of a randomness and a message. -/
inductive Slot where
  | hash (domain : HashDomain)
  | keygen (domain : KeygenDomain)
  | randomizer (message : Message)
  | digest (randomness : Randomness) (message : Message)
deriving DecidableEq

/-! ### The scheme's byte strings

`PublicParameter`, `Digest` and `Message` are bit vectors of `publicParameterBits`, `digestBits`
and `messageBits` bits, equal to `8 · hashBytes`, `8 · hashBytes` and `8 · 36` by unfolding; the
readers and the length lemmas are restated at these types so that rewriting finds them. -/

/-- 18 bytes as a public parameter. -/
def parameterOfBytes (bytes : List UInt8) : PublicParameter := ofBytesLE hashBytes bytes

/-- 18 bytes as a hash value. -/
def digestOfBytes (bytes : List UInt8) : Digest := ofBytesLE hashBytes bytes

/-- 36 bytes as a message. -/
def messageOfBytes (bytes : List UInt8) : Message := ofBytesLE 36 bytes

theorem parameterOfBytes_bytesLE (parameter : PublicParameter) :
    parameterOfBytes (bytesLE hashBytes parameter) = parameter :=
  ofBytesLE_bytesLE _ _

theorem digestOfBytes_bytesLE (digest : Digest) :
    digestOfBytes (bytesLE hashBytes digest) = digest :=
  ofBytesLE_bytesLE _ _

theorem messageOfBytes_bytesLE (message : Message) :
    messageOfBytes (bytesLE 36 message) = message :=
  ofBytesLE_bytesLE _ _

theorem length_bytesLE_parameter (parameter : PublicParameter) :
    (bytesLE hashBytes parameter).length = hashBytes :=
  bytesLE_length _ _

theorem length_bytesLE_digest (digest : Digest) : (bytesLE hashBytes digest).length = hashBytes :=
  bytesLE_length _ _

theorem length_bytesLE_message (message : Message) : (bytesLE 36 message).length = 36 :=
  bytesLE_length _ _

theorem length_bytesLE_output (output : HashOutput) : (bytesLE 32 output).length = 32 :=
  bytesLE_length _ _

theorem length_bytesLE_seed (seed : MasterSeed) : (bytesLE 32 seed).length = 32 :=
  bytesLE_length _ _

/-! ### The address words -/

theorem toNat_ofNat_of_lt {w n : ℕ} (h : n < 2 ^ w) : (BitVec.ofNat w n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A natural below `n` as an element of `Fin n`. -/
def finOfNat (n value : ℕ) : Option (Fin n) :=
  if h : value < n then some ⟨value, h⟩ else none

theorem finOfNat_val {n : ℕ} (i : Fin n) : finOfNat n i.val = some i := by
  rw [finOfNat, dite_eq_left i.isLt]

/-- The layer a layer word names: the layers are counted from the bottom on the wire
(`layerAddress`). -/
def layerOfWord (word : BitVec 32) : Option Layer :=
  if h : word.toNat < numLayers then some ⟨numLayers - 1 - word.toNat, by omega⟩ else none

theorem layerOfWord_ofNat (lay : Layer) :
    layerOfWord (BitVec.ofNat 32 (layerAddress lay)) = some lay := by
  have := lay.isLt
  simp only [layerOfWord, toNat_ofNat_of_lt (layerAddress_lt lay),
    dite_eq_left (show layerAddress lay < numLayers by unfold layerAddress; omega)]
  congr 1
  exact Fin.ext (by show numLayers - 1 - layerAddress lay = lay.val; unfold layerAddress; omega)

/-- The tree a tree word names. -/
def treeOfWord (word : BitVec 96) : Option TreeIndex :=
  if h : word.toNat < 2 ^ totalHeight then some ⟨word.toNat, h⟩ else none

theorem treeOfWord_ofNat (tree : TreeIndex) :
    treeOfWord (BitVec.ofNat 96 tree.val) = some tree := by
  simp only [treeOfWord, toNat_ofNat_of_lt (tree.isLt.trans_le
    (two_pow_totalHeight_le.trans (show 2 ^ 34 ≤ 2 ^ 96 by decide))), dite_eq_left tree.isLt]

/-- The key pair (leaf) a key-pair word names. -/
def leafOfWord (word : BitVec 32) : Option LeafIndex :=
  if h : word.toNat < 2 ^ maxLayerHeight then some ⟨word.toNat, h⟩ else none

theorem leafOfWord_ofNat (leaf : LeafIndex) :
    leafOfWord (BitVec.ofNat 32 leaf.val) = some leaf := by
  simp only [leafOfWord, toNat_ofNat_of_lt (leaf_lt_two_pow_32 leaf), dite_eq_left leaf.isLt]

/-- A word as an element of `Fin n`. -/
def finOfWord (n : ℕ) (word : BitVec 32) : Option (Fin n) := finOfNat n word.toNat

theorem finOfWord_ofNat {n : ℕ} (hn : n ≤ 2 ^ 32) (i : Fin n) :
    finOfWord n (BitVec.ofNat 32 i.val) = some i := by
  rw [finOfWord, toNat_ofNat_of_lt (i.isLt.trans_le hn), finOfNat_val]

/-- The instance a FORS address's layer, tree and key pair name: layer 0 (the bottom layer),
index `tree 2^h_bottom + keypair` (`instanceFields`). -/
def indexOfWords (layer : BitVec 32) (tree : BitVec 96) (keypair : BitVec 32) : Option Index :=
  if h : layer.toNat = 0 ∧ keypair.toNat < 2 ^ bottomHeight ∧
      tree.toNat * 2 ^ bottomHeight + keypair.toNat < 2 ^ totalHeight then
    some ⟨tree.toNat * 2 ^ bottomHeight + keypair.toNat, h.2.2⟩
  else none

theorem layerAddress_bottomLayer : layerAddress bottomLayer = 0 := by
  unfold layerAddress bottomLayer
  simp

theorem indexOfWords_instanceFields (index : Index) :
    indexOfWords (BitVec.ofNat 32 (layerAddress bottomLayer))
      (BitVec.ofNat 96 (instanceTree index).val) (BitVec.ofNat 32 (instanceKeypair index).val) =
      some index := by
  have htree : (BitVec.ofNat 96 (instanceTree index).val).toNat = index.val / 2 ^ bottomHeight :=
    toNat_ofNat_of_lt ((instanceTree index).isLt.trans_le
      (two_pow_totalHeight_le.trans (by decide)))
  have hkeypair : (BitVec.ofNat 32 (instanceKeypair index).val).toNat =
      index.val % 2 ^ bottomHeight :=
    toNat_ofNat_of_lt (leaf_lt_two_pow_32 _)
  have hzero : (BitVec.ofNat 32 0).toNat = 0 := rfl
  simp only [indexOfWords, layerAddress_bottomLayer, htree, hkeypair, hzero]
  rw [dite_eq_left
    ⟨trivial, Nat.mod_lt _ (Nat.two_pow_pos _), by rw [Nat.div_add_mod']; exact index.isLt⟩]
  congr 1
  exact Fin.ext (Nat.div_add_mod' _ _)

/-- The FORS leaf or node a `FORS_TREE` address's words name for the instance `index`: the
height `z` (`word2`) and the tree index `κ 2^(a - z) + j` (`word3`); a leaf at height 0, else the
node `j` of tree `κ` at level `z - 1` (`forsNode` counts levels from 0 below the height). -/
def forsOfWords (index : Index) (height treeIndex : ℕ) : Option HashDomain :=
  if hheight : height ≤ forsHeight then
    if hκ : treeIndex / 2 ^ (forsHeight - height) < forsTrees then
      if hzero : height = 0 then
        some (.forsLeaf index ⟨_, hκ⟩
          ⟨treeIndex % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
      else
        some (.forsNode index ⟨_, hκ⟩ ⟨height - 1, by omega⟩
          ⟨treeIndex % 2 ^ (forsHeight - height), (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
            (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩)
    else none
  else none

theorem forsOfWords_leaf (index : Index) (κ : FTree) (leaf : FLeaf) :
    forsOfWords index 0 (forsTreeIndex κ 0 leaf.val) = some (.forsLeaf index κ leaf) := by
  have hpos := Nat.two_pow_pos forsHeight
  have hdiv : (κ.val * 2 ^ forsHeight + leaf.val) / 2 ^ forsHeight = κ.val := by
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt leaf.isLt, Nat.add_zero]
  have hmod : (κ.val * 2 ^ forsHeight + leaf.val) % 2 ^ forsHeight = leaf.val := by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt leaf.isLt]
  simp [forsOfWords, forsTreeIndex, hdiv, hmod]

theorem forsOfWords_node (index : Index) (κ : FTree) (level : FLevel) (node : FLeaf)
    (hnode : node.val < 2 ^ (forsHeight - (level.val + 1))) :
    forsOfWords index (level.val + 1) (forsTreeIndex κ (level.val + 1) node.val) =
      some (.forsNode index κ level node) := by
  have hlevel := level.isLt
  have hpos := Nat.two_pow_pos (forsHeight - (level.val + 1))
  have hdiv : (κ.val * 2 ^ (forsHeight - (level.val + 1)) + node.val) /
      2 ^ (forsHeight - (level.val + 1)) = κ.val := by
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hnode, Nat.add_zero]
  have hmod : (κ.val * 2 ^ (forsHeight - (level.val + 1)) + node.val) %
      2 ^ (forsHeight - (level.val + 1)) = node.val := by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hnode]
  simp [forsOfWords, forsTreeIndex, hdiv, hmod, show level.val + 1 ≤ forsHeight by omega]

/-- The tree index of a FORS node in the range of its height fits a word. -/
theorem forsTreeIndex_lt (κ : FTree) (height node : ℕ) (hnode : node < 2 ^ (forsHeight - height)) :
    forsTreeIndex κ height node < 2 ^ 32 := by
  have hM : 2 ^ (forsHeight - height) ≤ 2 ^ 13 :=
    Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans Params.forsHeight_le)
  have := Nat.mul_le_mul (κ.isLt.trans_le forsTrees_le_96) hM
  rw [Nat.succ_mul] at this
  unfold forsTreeIndex
  omega

/-! ### The domains -/

/-- **The verification domain an address names**, the inverse of `hashDomainFields`: by the
type word, `WOTS_HASH = 0`, `WOTS_PK = 1`, `TREE = 2`, `FORS_TREE = 3`, `FORS_ROOTS = 4`,
`WOTS_ENC = 7`. -/
def domainOfFields (fields : TweakFields) : Option HashDomain :=
  if fields.type.toNat = 0 then
    (layerOfWord fields.layer).bind fun lay ↦ (treeOfWord fields.tree).bind fun tree ↦
      (leafOfWord fields.keypair).bind fun leaf ↦ (finOfWord numChains fields.word2).bind
        fun chainIdx ↦ (finOfWord (chainLength - 1) fields.word3).map
          fun step ↦ .chain lay tree leaf chainIdx step
  else if fields.type.toNat = 1 then
    (layerOfWord fields.layer).bind fun lay ↦ (treeOfWord fields.tree).bind fun tree ↦
      (leafOfWord fields.keypair).map fun leaf ↦ .leaf lay tree leaf
  else if fields.type.toNat = 2 then
    (layerOfWord fields.layer).bind fun lay ↦ (treeOfWord fields.tree).map
      fun tree ↦ .node lay tree fields.word2.toNat fields.word3.toNat
  else if fields.type.toNat = 7 then
    (layerOfWord fields.layer).bind fun lay ↦ (treeOfWord fields.tree).bind fun tree ↦
      (leafOfWord fields.keypair).map fun leaf ↦ .encoding lay tree leaf
  else if fields.type.toNat = 3 then
    (indexOfWords fields.layer fields.tree fields.keypair).bind
      fun index ↦ forsOfWords index fields.word2.toNat fields.word3.toNat
  else if fields.type.toNat = 4 then
    (indexOfWords fields.layer fields.tree fields.keypair).map .forsRoots
  else none

/-- **The derivation domain an address names**, the inverse of `keygenDomainFields`: by the
type word, `WOTS_PRF = 5`, `FORS_PRF = 6`, `SURROGATE = 11`, `KEYS = 12`. -/
def keygenDomainOfFields (fields : TweakFields) : Option KeygenDomain :=
  if fields.type.toNat = 5 then
    (layerOfWord fields.layer).bind fun lay ↦ (treeOfWord fields.tree).bind fun tree ↦
      (leafOfWord fields.keypair).bind fun leaf ↦
        (finOfNat (groupCount numChains) (fields.word2.toNat / secretsPerHash)).map
          fun group ↦ .ots lay tree leaf group
  else if fields.type.toNat = 6 then
    (indexOfWords fields.layer fields.tree fields.keypair).bind fun index ↦
      if hκ : fields.word3.toNat / 2 ^ forsHeight < forsTrees then
        (finOfNat (groupCount (2 ^ forsHeight))
          (fields.word3.toNat % 2 ^ forsHeight / secretsPerHash)).map
            fun group ↦ .fors index ⟨_, hκ⟩ group
      else none
  else if fields.type.toNat = 11 then (finOfNat maxLayerHeight fields.word2.toNat).map .surrogate
  else if fields.type.toNat = 12 then some .keys
  else none

theorem toNat_type_treeFields (type : ℕ) (htype : type < 2 ^ 32) (lay : Layer)
    (tree : TreeIndex) (keypair word2 word3 : ℕ) :
    (treeFields type lay tree keypair word2 word3).type.toNat = type :=
  toNat_ofNat_of_lt htype

theorem toNat_type_instanceFields (type : ℕ) (htype : type < 2 ^ 32) (index : Index)
    (word2 word3 : ℕ) : (instanceFields type index word2 word3).type.toNat = type :=
  toNat_ofNat_of_lt htype

theorem toNat_type_globalFields (type : ℕ) (htype : type < 2 ^ 32) (word2 word3 : ℕ) :
    (globalFields type word2 word3).type.toNat = type :=
  toNat_ofNat_of_lt htype

/-- The type word of a verification address is none of the derivation types. -/
theorem type_hashDomainFields_ne (domain : HashDomain) :
    (hashDomainFields domain).type.toNat ≠ 5 ∧ (hashDomainFields domain).type.toNat ≠ 6 ∧
      (hashDomainFields domain).type.toNat ≠ 11 ∧ (hashDomainFields domain).type.toNat ≠ 12 := by
  cases domain <;> simp [hashDomainFields, toNat_type_treeFields, toNat_type_instanceFields]

/-- The type word of a derivation address other than the key derivation is not `12`. -/
theorem type_keygenDomainFields_ne (domain : KeygenDomain) (hdomain : domain ≠ .keys) :
    (keygenDomainFields domain).type.toNat ≠ 12 := by
  cases domain <;> simp_all [keygenDomainFields, toNat_type_treeFields, toNat_type_instanceFields,
    toNat_type_globalFields]

theorem keygenDomainOfFields_eq_none {fields : TweakFields} (h5 : fields.type.toNat ≠ 5)
    (h6 : fields.type.toNat ≠ 6) (h11 : fields.type.toNat ≠ 11) (h12 : fields.type.toNat ≠ 12) :
    keygenDomainOfFields fields = none := by
  simp [keygenDomainOfFields, h5, h6, h11, h12]

/-- **The address of an in-range verification domain names it.** -/
theorem domainOfFields_hashDomainFields (domain : HashDomain) (hrange : domain.InRange) :
    domainOfFields (hashDomainFields domain) = some domain := by
  cases domain with
  | chain lay tree leaf chainIdx step =>
    simp [hashDomainFields, domainOfFields, treeFields, layerOfWord_ofNat,
      treeOfWord_ofNat, leafOfWord_ofNat, finOfWord_ofNat (numChains_le.trans (by decide)),
      finOfWord_ofNat ((Nat.sub_le _ _).trans (chainLength_le.trans (by decide)))]
  | leaf lay tree leaf =>
    simp [hashDomainFields, domainOfFields, treeFields, layerOfWord_ofNat,
      treeOfWord_ofNat, leafOfWord_ofNat]
  | node lay tree level nodeIdx =>
    simp [hashDomainFields, domainOfFields, treeFields, layerOfWord_ofNat,
      treeOfWord_ofNat, toNat_ofNat_of_lt hrange.1, toNat_ofNat_of_lt hrange.2]
  | encoding lay tree leaf =>
    simp [hashDomainFields, domainOfFields, treeFields, layerOfWord_ofNat,
      treeOfWord_ofNat, leafOfWord_ofNat]
  | forsLeaf index κ leaf =>
    simp [hashDomainFields, domainOfFields, instanceFields, treeFields,
      indexOfWords_instanceFields, toNat_ofNat_of_lt (forsTreeIndex_lt κ 0 leaf.val
        (by rw [Nat.sub_zero]; exact leaf.isLt)), forsOfWords_leaf]
  | forsNode index κ level node =>
    simp [hashDomainFields, domainOfFields, instanceFields, treeFields,
      indexOfWords_instanceFields, toNat_ofNat_of_lt (forsTreeIndex_lt κ _ node.val hrange),
      toNat_ofNat_of_lt (show level.val + 1 < 2 ^ 32 by
        have := level.isLt; have := Params.forsHeight_le; omega),
      forsOfWords_node index κ level node hrange]
  | forsRoots index =>
    simp [hashDomainFields, domainOfFields, instanceFields, treeFields,
      indexOfWords_instanceFields]

/-- **The address of a derivation domain names it.** -/
theorem keygenDomainOfFields_keygenDomainFields (domain : KeygenDomain) :
    keygenDomainOfFields (keygenDomainFields domain) = some domain := by
  have hs := secretsPerHash_pos
  cases domain with
  | ots lay tree leaf group =>
    have hgroup := group_first_lt group.isLt
    have := numChains_le
    simp [keygenDomainFields, keygenDomainOfFields, treeFields, layerOfWord_ofNat,
      treeOfWord_ofNat, leafOfWord_ofNat,
      toNat_ofNat_of_lt (show secretsPerHash * group.val < 2 ^ 32 by omega),
      Nat.mul_div_cancel_left _ hs, finOfNat_val]
  | fors index κ group =>
    have hgroup := group_first_lt group.isLt
    have hpos := Nat.two_pow_pos forsHeight
    have hdiv : (κ.val * 2 ^ forsHeight + secretsPerHash * group.val) / 2 ^ forsHeight = κ.val := by
      rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hgroup, Nat.add_zero]
    have hmod : (κ.val * 2 ^ forsHeight + secretsPerHash * group.val) % 2 ^ forsHeight =
        secretsPerHash * group.val := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hgroup]
    simp only [keygenDomainFields, keygenDomainOfFields, instanceFields, treeFields,
      indexOfWords_instanceFields, toNat_ofNat_of_lt (forsTreeIndex_lt κ 0 _
        (by rw [Nat.sub_zero]; exact hgroup))]
    simp [forsTreeIndex, hdiv, hmod, Nat.mul_div_cancel_left _ hs, finOfNat_val]
  | surrogate level =>
    simp [keygenDomainFields, keygenDomainOfFields, globalFields,
      toNat_ofNat_of_lt (level.isLt.trans_le
        (maxLayerHeight_le_32.trans (show 32 ≤ 2 ^ 32 by decide))), finOfNat_val]
  | keys =>
    simp [keygenDomainFields, keygenDomainOfFields, toNat_type_globalFields]

/-! ### The parser -/

/-- **The slot of an addressed input** for the key `pk`, from its public parameter `P` and
address: the key derivation (type 12) must carry `keyTag` in place of `P`; every other call must
carry `pk.parameter`, and is a derivation (`keygenDomainOfFields`) or a verification domain
(`domainOfFields`). -/
def addressedSlot (pk : PublicKey) (parameter : PublicParameter) (fields : TweakFields) :
    Option Slot :=
  if fields.type.toNat = 12 then if parameter = keyTag then some (.keygen .keys) else none
  else if parameter = pk.parameter then
    (keygenDomainOfFields fields).elim ((domainOfFields fields).map .hash)
      fun domain ↦ some (.keygen domain)
  else none

theorem addressedSlot_hashDomainFields (pk : PublicKey) (domain : HashDomain)
    (hrange : domain.InRange) :
    addressedSlot pk pk.parameter (hashDomainFields domain) = some (.hash domain) := by
  obtain ⟨h5, h6, h11, h12⟩ := type_hashDomainFields_ne domain
  rw [addressedSlot, ite_eq_right h12, ite_eq_left rfl, keygenDomainOfFields_eq_none h5 h6 h11 h12,
    Option.elim_none, domainOfFields_hashDomainFields domain hrange, Option.map_some]

theorem addressedSlot_keygenDomainFields (pk : PublicKey) (domain : KeygenDomain)
    (hdomain : domain ≠ .keys) :
    addressedSlot pk pk.parameter (keygenDomainFields domain) = some (.keygen domain) := by
  rw [addressedSlot, ite_eq_right (type_keygenDomainFields_ne domain hdomain), ite_eq_left rfl,
    keygenDomainOfFields_keygenDomainFields, Option.elim_some]

theorem addressedSlot_keys (pk : PublicKey) :
    addressedSlot pk keyTag (keygenDomainFields .keys) = some (.keygen .keys) := by
  rw [addressedSlot, keygenDomainFields, ite_eq_left (toNat_type_globalFields 12 (by decide) 0 0),
    ite_eq_left rfl]

/-- The address words of 32 bytes, the inverse of `fieldBytes`: the layer on 4 bytes, the tree
on 12, the type, key pair, `word2` and `word3` on 4 each, most significant byte first. -/
def fieldsOfBytes (bytes : List UInt8) : TweakFields :=
  let afterLayer := bytes.drop 4
  let afterTree := afterLayer.drop 12
  let afterType := afterTree.drop 4
  let afterKeypair := afterType.drop 4
  let afterWord2 := afterKeypair.drop 4
  ⟨ofBytesBE 4 (bytes.take 4), ofBytesBE 12 (afterLayer.take 12), ofBytesBE 4 (afterTree.take 4),
    ofBytesBE 4 (afterType.take 4), ofBytesBE 4 (afterKeypair.take 4),
    ofBytesBE 4 (afterWord2.take 4)⟩

theorem fieldsOfBytes_fieldBytes (fields : TweakFields) (rest : List UInt8) :
    fieldsOfBytes (fieldBytes fields ++ rest) = fields := by
  simp only [fieldsOfBytes, fieldBytes, List.append_assoc, List.drop_left', List.take_left',
    bytesBE_length, ofBytesBE_bytesBE]

/-- **The slot of a block read as an addressed input**: `P` is its first 18 bytes, the address
the 32 bytes after. -/
def slotOfBytes (pk : PublicKey) (bytes : List UInt8) : Option Slot :=
  addressedSlot pk (parameterOfBytes (bytes.take hashBytes)) (fieldsOfBytes (bytes.drop hashBytes))

theorem slotOfBytes_append (pk : PublicKey) (parameter : PublicParameter) (fields : TweakFields)
    (rest : List UInt8) :
    slotOfBytes pk (bytesLE hashBytes parameter ++ fieldBytes fields ++ rest) =
      addressedSlot pk parameter fields := by
  rw [slotOfBytes, List.append_assoc, List.take_left' (length_bytesLE_parameter parameter),
    List.drop_left' (length_bytesLE_parameter parameter), parameterOfBytes_bytesLE,
    fieldsOfBytes_fieldBytes]

/-- **The slot of a block shaped as a digest input** `R || P || root || M'` for the key `pk`:
`P` and the root must be the key's; the randomness is the first 18 bytes and the message the 36
bytes after the 13 framing bytes `0x00 || 0x0B || leanSPHINCS`. -/
def digestSlot (pk : PublicKey) (bytes : List UInt8) : Option Slot :=
  let afterRandomness := bytes.drop hashBytes
  let afterParameter := afterRandomness.drop hashBytes
  let afterRoot := afterParameter.drop hashBytes
  let afterFraming := (afterRoot.drop 2).drop 11
  if parameterOfBytes (afterRandomness.take hashBytes) = pk.parameter ∧
      digestOfBytes (afterParameter.take hashBytes) = pk.root then
    some (.digest (digestOfBytes (bytes.take hashBytes)) (messageOfBytes (afterFraming.take 36)))
  else none

/-- **The slot of a block shaped as a randomizer input** `SK.prf || P || M'` for the key `pk`:
`P` (bytes 32 to 49) must be the key's; the message is the 36 bytes after the framing. -/
def randomizerSlot (pk : PublicKey) (bytes : List UInt8) : Option Slot :=
  let afterPrf := bytes.drop 32
  let afterParameter := afterPrf.drop hashBytes
  let afterFraming := (afterParameter.drop 2).drop 11
  if parameterOfBytes (afterPrf.take hashBytes) = pk.parameter then
    some (.randomizer (messageOfBytes (afterFraming.take 36)))
  else none

/-- **The slot of a one-block tail**: shaped as a 103-byte Keccak-256 input, a digest call;
as a 99-byte one, a randomizer call; else the slot its first 50 bytes name. -/
def slotOfOneBlock (pk : PublicKey) (bytes : List UInt8) : Option Slot :=
  if PadShaped padFirst (3 * hashBytes + 49) bytes then digestSlot pk bytes
  else if PadShaped padFirst (32 + hashBytes + 49) bytes then randomizerSlot pk bytes
  else slotOfBytes pk bytes

/-- **The slot of a sponge tail** for the key `pk`: a one-block tail by `slotOfOneBlock`, a longer
tail by the 50 first bytes of its first block. -/
def slotOf (pk : PublicKey) : List RateBits → Option Slot
  | [] => none
  | [block] => slotOfOneBlock pk (blockBytes block)
  | block :: _ :: _ => slotOfBytes pk (blockBytes block)

/-- The tail of a short input is read from its padded block. -/
theorem slotOf_spongeTail_of_lt (φ : Equiv.Perm SpongeState) (pk : PublicKey) (first : UInt8)
    (input : List UInt8) (hlength : input.length < rate) :
    slotOf pk (spongeTail φ (blocks first input)) = slotOfOneBlock pk (padBlock first input) := by
  rw [blocks_of_lt first input hlength, spongeTail_cons, spongeTailFrom_nil, slotOf,
    blockBytes_blockBits _ (length_padBlock first input hlength)]

/-- The tail of a long input is read from its first 136 bytes. -/
theorem slotOf_spongeTail_of_le (φ : Equiv.Perm SpongeState) (pk : PublicKey) (first : UInt8)
    (input : List UInt8) (hlength : rate ≤ input.length) :
    slotOf pk (spongeTail φ (blocks first input)) = slotOfBytes pk (input.take rate) := by
  obtain ⟨block, rest, hblocks⟩ := blocks_of_le first input hlength
  rw [hblocks, spongeTail_cons, spongeTailFrom_cons, slotOf,
    blockBytes_blockBits _ (by rw [List.length_take]; omega)]

/-! ### The slot of each honest call -/

theorem length_tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (payload : List UInt8) :
    (tweakableHashInput parameter domain payload).length = hashBytes + 32 + payload.length := by
  simp [tweakableHashInput, tweakBytes, length_bytesLE_parameter, fieldBytes_length]
  omega

theorem length_keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) : (keygenHashInput parameter domain seed).length = hashBytes + 64 := by
  simp [keygenHashInput, length_bytesLE_parameter, fieldBytes_length, length_bytesLE_seed]

theorem length_framedMessage (message : Message) : (framedMessage message).length = 49 := by
  simp [framedMessage, seedTag, length_bytesLE_message]

theorem length_randomizerHashInput (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) :
    (randomizerHashInput prf parameter message).length = 32 + hashBytes + 49 := by
  simp [randomizerHashInput, length_bytesLE_output, length_bytesLE_parameter, length_framedMessage]
  omega

theorem length_messageDigestInput (parameter : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) :
    (messageDigestInput parameter root message randomness).length = 3 * hashBytes + 49 := by
  simp [messageDigestInput, length_bytesLE_digest, length_bytesLE_parameter, length_framedMessage]
  omega

/-- The slot of an addressed input that is not shaped as a randomizer or a digest input (its
payload has neither 49 nor 53 bytes; the honest payloads have 18, 22, 36, 324 or 648). -/
theorem slotOf_addressed (φ : Equiv.Perm SpongeState) (pk : PublicKey) {first : UInt8}
    (hfirst : first ≠ 0) (parameter : PublicParameter) (fields : TweakFields)
    (payload : List UInt8) (h49 : payload.length ≠ 49) (h53 : payload.length ≠ 53) :
    slotOf pk (spongeTail φ (blocks first (bytesLE hashBytes parameter ++ fieldBytes fields ++
      payload))) = addressedSlot pk parameter fields := by
  have hbytes := hashBytes_eq
  have hrate : rate = 136 := rfl
  have hlength : (bytesLE hashBytes parameter ++ fieldBytes fields ++ payload).length =
      hashBytes + 32 + payload.length := by
    simp [length_bytesLE_parameter, fieldBytes_length]
    omega
  by_cases hshort : (bytesLE hashBytes parameter ++ fieldBytes fields ++ payload).length < rate
  · rw [slotOf_spongeTail_of_lt φ pk first _ hshort, slotOfOneBlock,
      ite_eq_right (not_padShaped_padBlock _ hfirst padFirst_ne_zero hshort (by omega) (by omega)),
      ite_eq_right (not_padShaped_padBlock _ hfirst padFirst_ne_zero hshort (by omega) (by omega)),
      padBlock_eq_append _ _ hshort,
      List.append_assoc (bytesLE hashBytes parameter ++ fieldBytes fields), slotOfBytes_append]
  · rw [slotOf_spongeTail_of_le φ pk first _ (by omega), List.take_append,
      List.take_of_length_le (by simp [length_bytesLE_parameter, fieldBytes_length]; omega),
      slotOfBytes_append]

/-- **A tweakable hash call parses to its domain**, for an in-range domain and a payload of
neither 49 nor 53 bytes. -/
theorem slotOf_tweakableHashInput (φ : Equiv.Perm SpongeState) (pk : PublicKey)
    (domain : HashDomain) (hrange : domain.InRange) (payload : List UInt8)
    (h49 : payload.length ≠ 49) (h53 : payload.length ≠ 53) :
    slotOf pk (spongeTail φ (blocks padFirst (tweakableHashInput pk.parameter domain payload))) =
      some (.hash domain) := by
  rw [tweakableHashInput, tweakBytes, slotOf_addressed φ pk padFirst_ne_zero _ _ payload h49 h53,
    addressedSlot_hashDomainFields pk domain hrange]

/-- **A seed derivation parses to its domain**, under either padding (SHAKE256 for the chain
starts and the FORS secrets, Keccak-256 for a surrogate). -/
theorem slotOf_keygenHashInput (φ : Equiv.Perm SpongeState) (pk : PublicKey) {first : UInt8}
    (hfirst : first ≠ 0) (domain : KeygenDomain) (hdomain : domain ≠ .keys) (seed : MasterSeed) :
    slotOf pk (spongeTail φ (blocks first (keygenHashInput pk.parameter domain seed))) =
      some (.keygen domain) := by
  have hbytes := hashBytes_eq
  rw [keygenHashInput, slotOf_addressed φ pk hfirst _ _ _ (by rw [length_bytesLE_seed]; omega)
    (by rw [length_bytesLE_seed]; omega), addressedSlot_keygenDomainFields pk domain hdomain]

/-- **The key derivation parses to `.keys`**: `keyTag` in place of `P`. -/
theorem slotOf_keygenHashInput_keys (φ : Equiv.Perm SpongeState) (pk : PublicKey) {first : UInt8}
    (hfirst : first ≠ 0) (seed : MasterSeed) :
    slotOf pk (spongeTail φ (blocks first (keygenHashInput keyTag .keys seed))) =
      some (.keygen .keys) := by
  have hbytes := hashBytes_eq
  rw [keygenHashInput, slotOf_addressed φ pk hfirst _ _ _ (by rw [length_bytesLE_seed]; omega)
    (by rw [length_bytesLE_seed]; omega), addressedSlot_keys]

/-- **A randomizer call parses to its message.** -/
theorem slotOf_randomizerHashInput (φ : Equiv.Perm SpongeState) (pk : PublicKey)
    (prf : HashOutput) (message : Message) :
    slotOf pk (spongeTail φ (blocks padFirst (randomizerHashInput prf pk.parameter message))) =
      some (.randomizer message) := by
  have hbytes := hashBytes_eq
  have hrate : rate = 136 := rfl
  have hlength := length_randomizerHashInput prf pk.parameter message
  have hshort : (randomizerHashInput prf pk.parameter message).length < rate := by omega
  have hshaped : PadShaped padFirst (32 + hashBytes + 49)
      (padBlock padFirst (randomizerHashInput prf pk.parameter message)) := by
    have := padShaped_padBlock padFirst _ hshort
    rwa [hlength] at this
  rw [slotOf_spongeTail_of_lt φ pk padFirst _ hshort, slotOfOneBlock,
    ite_eq_right (not_padShaped_padBlock _ padFirst_ne_zero padFirst_ne_zero hshort (by omega)
      (by omega)), ite_eq_left hshaped, padBlock_eq_append _ _ hshort, randomizerSlot,
    randomizerHashInput, framedMessage]
  simp only [List.append_assoc, List.drop_left' (length_bytesLE_output prf),
    List.drop_left' (length_bytesLE_parameter pk.parameter),
    List.take_left' (length_bytesLE_parameter pk.parameter),
    List.drop_left' (show ([0, 11] : List UInt8).length = 2 from rfl),
    List.drop_left' (show seedTag.length = 11 from rfl),
    List.take_left' (length_bytesLE_message message), parameterOfBytes_bytesLE,
    messageOfBytes_bytesLE, ite_true]

/-- **A digest call parses to its randomness and message.** -/
theorem slotOf_messageDigestInput (φ : Equiv.Perm SpongeState) (pk : PublicKey)
    (message : Message) (randomness : Randomness) :
    slotOf pk (spongeTail φ (blocks padFirst
      (messageDigestInput pk.parameter pk.root message randomness))) =
      some (.digest randomness message) := by
  have hbytes := hashBytes_eq
  have hrate : rate = 136 := rfl
  have hlength := length_messageDigestInput pk.parameter pk.root message randomness
  have hshort : (messageDigestInput pk.parameter pk.root message randomness).length < rate := by
    omega
  have hshaped : PadShaped padFirst (3 * hashBytes + 49)
      (padBlock padFirst (messageDigestInput pk.parameter pk.root message randomness)) := by
    have := padShaped_padBlock padFirst _ hshort
    rwa [hlength] at this
  rw [slotOf_spongeTail_of_lt φ pk padFirst _ hshort, slotOfOneBlock, ite_eq_left hshaped,
    padBlock_eq_append _ _ hshort, digestSlot, messageDigestInput, framedMessage]
  simp only [List.append_assoc, List.drop_left' (length_bytesLE_digest randomness),
    List.take_left' (length_bytesLE_digest randomness),
    List.drop_left' (length_bytesLE_parameter pk.parameter),
    List.take_left' (length_bytesLE_parameter pk.parameter),
    List.drop_left' (length_bytesLE_digest pk.root),
    List.take_left' (length_bytesLE_digest pk.root),
    List.drop_left' (show ([0, 11] : List UInt8).length = 2 from rfl),
    List.drop_left' (show seedTag.length = 11 from rfl),
    List.take_left' (length_bytesLE_message message),
    parameterOfBytes_bytesLE, digestOfBytes_bytesLE, messageOfBytes_bytesLE, and_self,
    ite_true]

end Slots

end leanSphincs.Quantum
