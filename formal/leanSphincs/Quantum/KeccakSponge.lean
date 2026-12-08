module

public import leanSphincs.Quantum.SpongeAbsorb
public import leanSphincs.Quantum.SpongeState
public import leanSphincs.Scheme.OverPermutation
public import leanSphincs.Proof.Transfer.Lanes

@[expose] public section

/-!
# Keccak-256 and SHAKE256 over a permutation as the sponge on `SpongeState`

Slice S1 of `quantum-security/qrpm-design.md` (the Keccak view at 144 bits). The classical model
computes Keccak-256 and SHAKE256 over a permutation `π` of `KeccakState`, lane by lane
(`Model/Keccak.lean`, `Model/Shake.lean`: `absorbWith`, `keccak256With`, `shake256With`). The
quantum oracle permutes the sponge state `SpongeState = RateBits × CapacityBits` of
`Quantum/SpongeState.lean`, through `keccakStateEquiv`. This file reads the classical hashes as
the honest sponge of `Quantum/SpongeAbsorb.lean` on the sponge state:

* `blockBits block`: a block of bytes as rate bits, bit `j` being bit `j % 8` of byte `j / 8`
  (`inputBit`); `blocks first input`: the padded blocks of a hash input, `⌊|input| / 136⌋` whole
  blocks and the last one padded with `first … 0x80` (`padFirst = 0x01` for Keccak-256,
  `shakePadFirst = 0x1F` for SHAKE256), each as rate bits.
* `keccakStateEquiv_xorBlock`: XORing a block into the rate lanes is adding `blockBits block`
  into the rate bits; `keccakStateEquiv_absorbWith`: absorbing over `π` is `absorbFrom` over the
  transported permutation `spongeView π = keccakStateEquiv.permCongr π`.
* `rateOutput n _ rate`: the first `n` rate bits as a bit vector. The model reads a Keccak-256
  digest as the little-endian number of its 32 bytes (`Rpm.keccakReading`) and a SHAKE256 output
  as that of its 126 bytes (`Rpm.shakeReading`): `keccakReading_keccak256With` and
  `shakeReading_shake256With` say these are `rateOutput 256` and `rateOutput 1008` of the sponge
  output `spongeOutput (spongeView π) (blocks first input)`, in `Id`, in any lawful monad
  (`keccak256With_pure`) and under any simulation of the model's oracles answering forward
  queries with `π` (`simulateQ_keccak256OverPermutation`, `simulateQ_shake256OverPermutation`).
* `rateDigest rate`: the hash value of a rate, `truncateHash` of its hash output, the first
  `digestBits = 144` rate bits (`truncateHash_rateOutput`). The fibers: each bit vector of `n`
  bits has `2^(1088 - n)` rates (`card_fiber_rateOutput`), so each hash value has `2^944`
  (`card_fiber_rateDigest`), each hash output `2^832` and each SHAKE256 output `2^80`.

The slot parser of leanSphincs's hash inputs is `Quantum/KeccakSlots.lean`, and the capacity
bounds at these sizes `Quantum/KeccakBounds.lean`.
-/

namespace leanSphincs.Quantum

open Finset OracleComp OracleSpec
open LeanVM.Semantics (KeccakState)
open LeanVM.Semantics.Keccak (lane)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash (rate padFirst padLast shakePadFirst littleEndianLane
  absorbBlockWith padBlock absorbWith keccak256With shake256With squeeze126 wordBytes digestBytes)
open LeanVM.Rpm (wordBytes_getD wordBytes_leLane_getD lanesBytes getD_lanesBytes lane_eq_getElem)

/-! ## Bits -/

/-- A bit as an element of `ZMod 2`. -/
def bitOf (bit : Bool) : ZMod 2 := if bit then 1 else 0

@[simp]
theorem bitOf_false : bitOf false = 0 := rfl

@[simp]
theorem bitOf_true : bitOf true = 1 := rfl

theorem bitOf_xor (a b : Bool) : bitOf (a ^^ b) = bitOf a + bitOf b := by
  cases a <;> cases b <;> decide

@[simp]
theorem bitOf_eq_one_iff (bit : Bool) : bitOf bit = 1 ↔ bit = true := by
  cases bit <;> decide

theorem bitOf_injective : Function.Injective bitOf := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem bitOf_decide_eq_one (z : ZMod 2) : bitOf (decide (z = 1)) = z := by
  revert z
  decide

/-- Bit `k` of a natural number, as an element of `ZMod 2`. -/
def natBit (value k : ℕ) : ZMod 2 := bitOf (value.testBit k)

theorem natBit_xor (a b k : ℕ) : natBit (a ^^^ b) k = natBit a k + natBit b k := by
  rw [natBit, natBit, natBit, Nat.testBit_xor, bitOf_xor]

@[simp]
theorem natBit_zero (k : ℕ) : natBit 0 k = 0 := by
  simp [natBit]

theorem natBit_val (value k : ℕ) : (natBit value k).val = value / 2 ^ k % 2 := by
  rw [natBit, bitOf, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (value / 2 ^ k) with h | h <;> rw [h] <;> decide

@[simp]
theorem natBit_eq_one_iff (value k : ℕ) : natBit value k = 1 ↔ value.testBit k = true :=
  bitOf_eq_one_iff _

/-! ## Bit vectors -/

/-- The bit vector with the given bits, the least significant first. -/
def ofBits {n : ℕ} (bits : Fin n → ZMod 2) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn fun i ↦ decide (bits i = 1))).cast List.length_ofFn

theorem getLsbD_ofBits {n : ℕ} (bits : Fin n → ZMod 2) (i : ℕ) (hi : i < n) :
    (ofBits bits).getLsbD i = decide (bits ⟨i, hi⟩ = 1) := by
  rw [ofBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  simp [hi]

/-- The bits of a bit vector as elements of `ZMod 2`, the least significant first. -/
def bitsEquiv (n : ℕ) : BitVec n ≃ (Fin n → ZMod 2) where
  toFun vector i := bitOf (vector.getLsbD i)
  invFun := ofBits
  left_inv vector := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_ofBits _ i hi]
    simp
  right_inv bits := by
    funext i
    show bitOf ((ofBits bits).getLsbD i) = bits i
    rw [getLsbD_ofBits _ i i.isLt, bitOf_decide_eq_one]

theorem bitsEquiv_apply (n : ℕ) (vector : BitVec n) (i : Fin n) :
    bitsEquiv n vector i = natBit vector.toNat i :=
  rfl

theorem getLsbD_bitsEquiv_symm (n : ℕ) (bits : Fin n → ZMod 2) (i : ℕ) (hi : i < n) :
    ((bitsEquiv n).symm bits).getLsbD i = decide (bits ⟨i, hi⟩ = 1) :=
  getLsbD_ofBits bits i hi

/-- Bit `j` of a bit vector `cast` along an equality of widths. -/
theorem getLsbD_cast_congrArg {w w' : ℕ} (h : w = w') (vector : BitVec w) (j : ℕ) :
    (cast (congrArg BitVec h) vector).getLsbD j = vector.getLsbD j := by
  subst h
  rfl

/-! ## Lanes and the state -/

theorem laneEquivBits_val (lane : UInt64) (bit : Fin 64) :
    (laneEquivBits lane bit).val = lane.toNat / 2 ^ bit.val % 2 :=
  rfl

/-- Bit `bit` of a lane is bit `bit` of its value. -/
theorem laneEquivBits_apply (lane : UInt64) (bit : Fin 64) :
    laneEquivBits lane bit = natBit lane.toNat bit :=
  ZMod.val_injective 2 (by rw [laneEquivBits_val, natBit_val])

theorem keccakStateEquiv_fst_eq (state : KeccakState) (j : Fin rateBits) :
    (keccakStateEquiv state).1 j =
      laneEquivBits (state[(j : ℕ) / 64]'(by have hj : (j : ℕ) < 1088 := j.isLt; omega))
        ⟨(j : ℕ) % 64, Nat.mod_lt _ (by norm_num)⟩ :=
  rfl

theorem keccakStateEquiv_snd_eq (state : KeccakState) (j : Fin capacityBits) :
    (keccakStateEquiv state).2 j =
      laneEquivBits (state[(rateBits + (j : ℕ)) / 64]'(by
          have hj : (j : ℕ) < 512 := j.isLt
          have hrate : rateBits = 1088 := rfl
          omega))
        ⟨(rateBits + (j : ℕ)) % 64, Nat.mod_lt _ (by norm_num)⟩ :=
  rfl

/-- **Rate bit `j`** of a state is bit `j % 64` of its lane `j / 64`. -/
theorem keccakStateEquiv_fst (state : KeccakState) (j : Fin rateBits) :
    (keccakStateEquiv state).1 j = natBit (lane state ((j : ℕ) / 64)).toNat ((j : ℕ) % 64) := by
  have hj : (j : ℕ) < 1088 := j.isLt
  rw [keccakStateEquiv_fst_eq, laneEquivBits_apply, lane_eq_getElem _ _ (by omega)]

/-- **Capacity bit `j`** of a state is bit `j % 64` of its lane `17 + j / 64`. -/
theorem keccakStateEquiv_snd (state : KeccakState) (j : Fin capacityBits) :
    (keccakStateEquiv state).2 j =
      natBit (lane state (17 + (j : ℕ) / 64)).toNat ((j : ℕ) % 64) := by
  have hj : (j : ℕ) < 512 := j.isLt
  have hrate : rateBits = 1088 := rfl
  rw [keccakStateEquiv_snd_eq, laneEquivBits_apply, lane_eq_getElem _ _ (by omega)]
  simp only [show (rateBits + (j : ℕ)) / 64 = 17 + (j : ℕ) / 64 by omega,
    show (rateBits + (j : ℕ)) % 64 = (j : ℕ) % 64 by omega]

theorem laneEquivBits_zero : laneEquivBits 0 = 0 := by
  funext bit
  exact ZMod.val_injective 2 (by rw [laneEquivBits_val]; simp)

/-- The zero state is the zero sponge state. -/
theorem keccakStateEquiv_zero : keccakStateEquiv (Vector.replicate 25 0) = 0 := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · rw [keccakStateEquiv_fst_eq, Vector.getElem_replicate, laneEquivBits_zero]
    rfl
  · rw [keccakStateEquiv_snd_eq, Vector.getElem_replicate, laneEquivBits_zero]
    rfl

/-- **The classical permutation on the sponge state**: `π` conjugated by `keccakStateEquiv`. -/
abbrev spongeView (π : Equiv.Perm KeccakState) : Equiv.Perm SpongeState :=
  keccakStateEquiv.permCongr π

/-- The permutation the classical algorithms see for the oracle's `φ` on the sponge state
(`Quantum/Game.lean`: `e⁻¹ ∘ φ ∘ e`), viewed back on the sponge state, is `φ`. -/
theorem spongeView_permCongr_symm (φ : Equiv.Perm SpongeState) :
    spongeView (keccakStateEquiv.symm.permCongr φ) = φ :=
  Equiv.ext fun state ↦ by simp [Equiv.permCongr_apply]

/-! ## Blocks -/

/-- Bit `j` of a byte string: bit `j % 8` of its byte `j / 8`, zero past the end. -/
def inputBit (bytes : List UInt8) (j : ℕ) : ZMod 2 :=
  natBit (bytes.getD (j / 8) 0).toNat (j % 8)

/-- **A block of bytes as rate bits**: bit `j` is bit `j % 8` of byte `j / 8`. -/
def blockBits (block : List UInt8) : RateBits :=
  fun j ↦ inputBit block j

theorem blockBits_apply (block : List UInt8) (j : Fin rateBits) :
    blockBits block j = inputBit block j :=
  rfl

/-- Byte `k` of a word holds its bits `8 k` to `8 k + 7`. -/
theorem testBit_wordBytes_getD (word : UInt64) (k : ℕ) (hk : k < 8) (bit : ℕ) (hbit : bit < 8) :
    ((wordBytes word).getD k 0).toNat.testBit bit = word.toNat.testBit (8 * k + bit) := by
  have h8k : (8 * k).toUInt64.toNat % 64 = 8 * k := by
    rw [UInt64.toNat_ofNat']
    omega
  rw [wordBytes_getD _ _ hk, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, h8k,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hbit]

/-- Bit `bit` of the little-endian lane `lane` of a byte string is bit `bit % 8` of its byte
`8 lane + bit / 8`. -/
theorem testBit_littleEndianLane (bytes : List UInt8) (lane bit : ℕ) (hbit : bit < 64) :
    (littleEndianLane bytes lane).toNat.testBit bit =
      (bytes.getD (8 * lane + bit / 8) 0).toNat.testBit (bit % 8) := by
  rw [← wordBytes_leLane_getD bytes lane (bit / 8) (by omega),
    testBit_wordBytes_getD _ _ (by omega) _ (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod]

theorem natBit_littleEndianLane (block : List UInt8) (j : ℕ) :
    natBit (littleEndianLane block (j / 64)).toNat (j % 64) = inputBit block j := by
  rw [natBit, inputBit, natBit, testBit_littleEndianLane _ _ _ (Nat.mod_lt _ (by norm_num)),
    show 8 * (j / 64) + j % 64 / 8 = j / 8 by omega, show j % 64 % 8 = j % 8 by omega]

/-- **XORing a block into the rate lanes is adding its bits into the rate.** -/
theorem keccakStateEquiv_xorBlock (state : KeccakState) (block : List UInt8) :
    keccakStateEquiv (Vector.ofFn fun i : Fin 25 ↦
      if i.val < 17 then lane state i ^^^ littleEndianLane block i else lane state i) =
      ((keccakStateEquiv state).1 + blockBits block, (keccakStateEquiv state).2) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · have hj : (j : ℕ) < 1088 := j.isLt
    show _ = (keccakStateEquiv state).1 j + blockBits block j
    rw [keccakStateEquiv_fst_eq, keccakStateEquiv_fst_eq, Vector.getElem_ofFn,
      laneEquivBits_apply, laneEquivBits_apply, lane_eq_getElem _ _ (by omega), blockBits_apply]
    simp only [show (j : ℕ) / 64 < 17 by omega, ↓reduceIte, UInt64.toNat_xor, natBit_xor,
      natBit_littleEndianLane]
  · have hj : (j : ℕ) < 512 := j.isLt
    have hrate : rateBits = 1088 := rfl
    show _ = (keccakStateEquiv state).2 j
    rw [keccakStateEquiv_snd_eq, keccakStateEquiv_snd_eq, Vector.getElem_ofFn]
    simp only [show ¬ (rateBits + (j : ℕ)) / 64 < 17 by omega, ↓reduceIte,
      lane_eq_getElem _ _ (show (rateBits + (j : ℕ)) / 64 < 25 by omega)]

/-- The byte blocks `absorbWith first wholeBlockCount` absorbs: `wholeBlockCount` whole blocks of
136 bytes, then the rest padded with `first … 0x80`. -/
def paddedBlocks (first : UInt8) : ℕ → List UInt8 → List (List UInt8)
  | 0, data => [padBlock first data]
  | wholeBlockCount + 1, data =>
    data.take rate :: paddedBlocks first wholeBlockCount (data.drop rate)

/-- **The sponge blocks of a hash input** with the padding byte `first`: `⌊|input| / 136⌋` whole
blocks, then the last one padded with `first … 0x80`, each as rate bits. -/
def blocks (first : UInt8) (input : List UInt8) : List RateBits :=
  (paddedBlocks first (input.length / rate) input).map blockBits

theorem length_paddedBlocks (first : UInt8) (wholeBlockCount : ℕ) (data : List UInt8) :
    (paddedBlocks first wholeBlockCount data).length = wholeBlockCount + 1 := by
  induction wholeBlockCount generalizing data with
  | zero => rfl
  | succ n ih => simp [paddedBlocks, ih]

/-- A hash input of `n` bytes has `⌊n / 136⌋ + 1` blocks. -/
theorem length_blocks (first : UInt8) (input : List UInt8) :
    (blocks first input).length = input.length / 136 + 1 := by
  simp [blocks, length_paddedBlocks, rate]

/-! ## Absorbing -/

section absorb

variable (π : Equiv.Perm KeccakState)

/-- One absorbed block over `π` is one round of the sponge over `spongeView π`. -/
theorem keccakStateEquiv_absorbBlockWith (state : KeccakState) (block : List UInt8) :
    keccakStateEquiv (absorbBlockWith (m := Id) (fun s ↦ pure (π s)) state block) =
      absorbStep (spongeView π) (keccakStateEquiv state) (blockBits block) := by
  rw [absorbStep, spongeView, Equiv.permCongr_apply, ← keccakStateEquiv_xorBlock,
    Equiv.symm_apply_apply]
  rfl

/-- **Absorbing over `π` is the sponge over `spongeView π`** on the padded blocks. -/
theorem keccakStateEquiv_absorbWith (first : UInt8) :
    ∀ (wholeBlockCount : ℕ) (state : KeccakState) (data : List UInt8),
      keccakStateEquiv
          (absorbWith (m := Id) (fun s ↦ pure (π s)) first wholeBlockCount state data) =
        absorbFrom (spongeView π) (keccakStateEquiv state)
          ((paddedBlocks first wholeBlockCount data).map blockBits)
  | 0, state, data => keccakStateEquiv_absorbBlockWith π state (padBlock first data)
  | n + 1, state, data => by
    rw [paddedBlocks, List.map_cons, absorbFrom_cons, ← keccakStateEquiv_absorbBlockWith,
      ← keccakStateEquiv_absorbWith first n]
    rfl

/-- Absorbing with `pure ∘ π` in a lawful monad is absorbing in `Id`. -/
theorem absorbWith_pure {m : Type → Type} [Monad m] [LawfulMonad m] (first : UInt8) :
    ∀ (wholeBlockCount : ℕ) (state : KeccakState) (data : List UInt8),
      absorbWith (m := m) (fun s ↦ pure (π s)) first wholeBlockCount state data =
        pure (absorbWith (m := Id) (fun s ↦ pure (π s)) first wholeBlockCount state data)
  | 0, _, _ => rfl
  | n + 1, state, data => by
    simp only [absorbWith, absorbBlockWith, pure_bind]
    exact absorbWith_pure first n _ _

/-- The sponge state after absorbing a hash input over `π`, from the zero state. -/
theorem keccakStateEquiv_absorbWith_zero (first : UInt8) (input : List UInt8) :
    keccakStateEquiv (absorbWith (m := Id) (fun s ↦ pure (π s)) first (input.length / rate)
        (Vector.replicate 25 0) input) =
      absorbBlocks (spongeView π) (blocks first input) := by
  rw [keccakStateEquiv_absorbWith, keccakStateEquiv_zero]
  rfl

end absorb

/-! ## Reading the output -/

/-- **The first `n` rate bits** as a bit vector, the least significant first. -/
def rateOutput (n : ℕ) (hn : n ≤ rateBits) (rate : RateBits) : BitVec n :=
  (bitsEquiv n).symm fun j ↦ rate ⟨j, by omega⟩

theorem getLsbD_rateOutput (n : ℕ) (hn : n ≤ rateBits) (rate : RateBits) (j : ℕ) (hj : j < n) :
    (rateOutput n hn rate).getLsbD j = decide (rate ⟨j, by omega⟩ = 1) :=
  getLsbD_bitsEquiv_symm n _ j hj

theorem rateOutput_eq_iff (n : ℕ) (hn : n ≤ rateBits) (rate : RateBits) (vector : BitVec n) :
    rateOutput n hn rate = vector ↔ ∀ j : Fin n, rate ⟨j, by omega⟩ = bitsEquiv n vector j := by
  rw [rateOutput, (bitsEquiv n).symm_apply_eq, funext_iff]

/-- The little-endian number of a byte string has bit `j` at bit `j % 8` of byte `j / 8`. -/
theorem testBit_foldr_bytes (bytes : List UInt8) (j : ℕ) :
    (bytes.foldr (fun (byte : UInt8) acc ↦ byte.toNat + 256 * acc) 0).testBit j =
      (bytes.getD (j / 8) 0).toNat.testBit (j % 8) := by
  induction bytes generalizing j with
  | nil => simp
  | cons byte rest ih =>
    rw [List.foldr_cons, show byte.toNat +
        256 * rest.foldr (fun (byte : UInt8) acc ↦ byte.toNat + 256 * acc) 0 =
      2 ^ 8 * rest.foldr (fun (byte : UInt8) acc ↦ byte.toNat + 256 * acc) 0 + byte.toNat by ring,
      Nat.testBit_two_pow_mul_add _ byte.toNat_lt]
    split_ifs with h
    · rw [show j / 8 = 0 by omega, show j % 8 = j by omega, List.getD_cons_zero]
    · rw [ih, show j / 8 = (j - 8) / 8 + 1 by omega, show (j - 8) % 8 = j % 8 by omega,
        List.getD_cons_succ]

/-- The model's reading of a Keccak-256 digest: bit `j` is bit `j % 8` of byte `j / 8`. -/
theorem getLsbD_keccakReading (digest : Common.DigestBytes) (j : ℕ) (hj : j < hashOutputBits) :
    (Rpm.keccakReading digest).getLsbD j =
      (digest.toList.getD (j / 8) 0).toNat.testBit (j % 8) := by
  have h : Rpm.keccakReading digest = BitVec.ofNat hashOutputBits
      (digest.toList.foldr (fun (byte : UInt8) acc ↦ byte.toNat + 256 * acc) 0) :=
    Common.SufCma.digestBytesEquivBitVec_apply digest
  rw [h, BitVec.getLsbD_ofNat, testBit_foldr_bytes]
  simp [hj]

/-- The model's reading of `n` bytes: bit `j` is bit `j % 8` of byte `j / 8`. -/
theorem getLsbD_bytesEquivBitVec (n : ℕ) (bytes : Vector UInt8 n) (j : ℕ) :
    (Rpm.bytesEquivBitVec n bytes).getLsbD j =
      (bytes.toList.getD (j / 8) 0).toNat.testBit (j % 8) := by
  have hval : (Rpm.bytesEquivBitVec n bytes).toNat =
      ∑ i : Fin n, (bytes[(i : ℕ)]).toNat * 256 ^ (i : ℕ) := by
    change ((finFunctionFinEquiv (fun i : Fin n ↦ Common.uInt8EquivFin (bytes[(i : ℕ)])) :
      Fin (256 ^ n)) : ℕ) = _
    rw [finFunctionFinEquiv_apply]
    rfl
  have hsum : ∑ i : Fin n, (bytes[(i : ℕ)]).toNat * 256 ^ (i : ℕ) =
      ∑ i ∈ Finset.range bytes.toList.length, (bytes.toList.getD i 0).toNat * 256 ^ i := by
    rw [Vector.length_toList,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ (bytes.toList.getD i 0).toNat * 256 ^ i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [List.getD_eq_getElem?_getD]
  have hbits : (Rpm.bytesEquivBitVec n bytes).getLsbD j =
      (Rpm.bytesEquivBitVec n bytes).toNat.testBit j :=
    rfl
  rw [hbits, hval, hsum, ← Common.SufCma.foldr_bytes_eq_sum, testBit_foldr_bytes]

theorem getElem_digestLanes (state : KeccakState) (k : ℕ) (hk : k < 4) :
    [lane state 0, lane state 1, lane state 2, lane state 3][k]'(by
      simpa using hk) = lane state k := by
  interval_cases k <;> rfl

/-- **The Keccak-256 digest of a state, as the model reads it, is its first 256 rate bits.** -/
theorem keccakReading_digest (state : KeccakState) :
    Rpm.keccakReading (Digest256.toBytes #v[lane state 0, lane state 1,
      lane state 2, lane state 3]) =
      rateOutput hashOutputBits (by decide) (keccakStateEquiv state).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj' : j < hashOutputBits := hj
  rw [getLsbD_keccakReading _ _ hj', getLsbD_rateOutput _ _ _ _ hj']
  simp only [keccakStateEquiv_fst, natBit_eq_one_iff, Bool.decide_eq_true]
  have hlist : (Digest256.toBytes #v[lane state 0, lane state 1, lane state 2,
      lane state 3]).toList = lanesBytes [lane state 0, lane state 1,
        lane state 2, lane state 3] :=
    rfl
  have hj256 : j < 256 := hj'
  rw [hlist, getD_lanesBytes _ _ (by simp; omega), getElem_digestLanes _ _ (by omega),
    testBit_wordBytes_getD _ _ (by omega) _ (Nat.mod_lt _ (by norm_num)),
    show j / 8 / 8 = j / 64 by omega, show 8 * (j / 8 % 8) + j % 8 = j % 64 by omega]

/-- **The 126 bytes of a state, as the model reads them, are its first 1008 rate bits.** -/
theorem bytesEquivBitVec_squeeze126 (state : KeccakState) :
    Rpm.bytesEquivBitVec 126 (squeeze126 state) =
      rateOutput 1008 (by decide) (keccakStateEquiv state).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj' : j < 1008 := hj
  rw [getLsbD_bytesEquivBitVec, getLsbD_rateOutput _ _ _ _ hj']
  simp only [keccakStateEquiv_fst, natBit_eq_one_iff, Bool.decide_eq_true]
  have hbyte : (squeeze126 state).toList.getD (j / 8) 0 =
      (wordBytes (lane state (j / 8 / 8))).getD (j / 8 % 8) 0 := by
    rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, squeeze126]
    simp [show j / 8 < 126 by omega]
  rw [hbyte, testBit_wordBytes_getD _ _ (by omega) _ (Nat.mod_lt _ (by norm_num)),
    show j / 8 / 8 = j / 64 by omega, show 8 * (j / 8 % 8) + j % 8 = j % 64 by omega]

/-! ## The two hashes over a permutation -/

section hashes

variable (π : Equiv.Perm KeccakState)

/-- Keccak-256 with `pure ∘ π` in a lawful monad is Keccak-256 in `Id`. -/
theorem keccak256With_pure {m : Type → Type} [Monad m] [LawfulMonad m] (input : List UInt8) :
    keccak256With (m := m) (fun s ↦ pure (π s)) input =
      pure (Id.run (keccak256With (fun s ↦ pure (π s)) input)) := by
  simp only [keccak256With]
  rw [absorbWith_pure π padFirst, pure_bind]
  rfl

/-- SHAKE256 with `pure ∘ π` in a lawful monad is SHAKE256 in `Id`. -/
theorem shake256With_pure {m : Type → Type} [Monad m] [LawfulMonad m] (input : List UInt8) :
    shake256With (m := m) (fun s ↦ pure (π s)) input =
      pure (Id.run (shake256With (fun s ↦ pure (π s)) input)) := by
  simp only [shake256With]
  rw [absorbWith_pure π shakePadFirst, pure_bind]
  rfl

/-- **Keccak-256 over `π`, as the model reads it, is the first 256 bits of the sponge output**
over `spongeView π` on the blocks padded with `0x01`. -/
theorem keccakReading_keccak256With (input : List UInt8) :
    Rpm.keccakReading (Digest256.toBytes (Id.run (keccak256With (fun s ↦ pure (π s)) input))) =
      rateOutput hashOutputBits (by decide)
        (spongeOutput (spongeView π) (blocks padFirst input)) := by
  have h := keccakReading_digest (absorbWith (m := Id) (fun s ↦ pure (π s)) padFirst
    (input.length / rate) (Vector.replicate 25 0) input)
  rw [keccakStateEquiv_absorbWith_zero] at h
  exact h

/-- **SHAKE256 over `π`, as the model reads it, is the first 1008 bits of the sponge output**
over `spongeView π` on the blocks padded with `0x1F`. -/
theorem bytesEquivBitVec_shake256With (input : List UInt8) :
    Rpm.bytesEquivBitVec 126 (Id.run (shake256With (fun s ↦ pure (π s)) input)) =
      rateOutput 1008 (by decide) (spongeOutput (spongeView π) (blocks shakePadFirst input)) := by
  have h := bytesEquivBitVec_squeeze126 (absorbWith (m := Id) (fun s ↦ pure (π s)) shakePadFirst
    (input.length / rate) (Vector.replicate 25 0) input)
  rw [keccakStateEquiv_absorbWith_zero] at h
  exact h

/-- The same through the scheme's reading of a SHAKE256 output (`Rpm.shakeReading`). -/
theorem shakeReading_shake256With [Params] (hshake : shakeOutputBits = 8 * 126)
    (input : List UInt8) :
    Rpm.shakeReading hshake (Id.run (shake256With (fun s ↦ pure (π s)) input)) =
      Equiv.cast (congrArg BitVec hshake.symm)
        (rateOutput 1008 (by decide)
          (spongeOutput (spongeView π) (blocks shakePadFirst input))) := by
  rw [Rpm.shakeReading, Equiv.trans_apply, bytesEquivBitVec_shake256With]

/-- Bit `j` of a SHAKE256 output over `π`, as the scheme reads it: rate bit `j` of the sponge
output. -/
theorem getLsbD_shakeReading_shake256With [Params] (hshake : shakeOutputBits = 8 * 126)
    (input : List UInt8) (j : ℕ) (hj : j < 1008) :
    (Rpm.shakeReading hshake (Id.run (shake256With (fun s ↦ pure (π s)) input))).getLsbD j =
      decide (spongeOutput (spongeView π) (blocks shakePadFirst input)
        ⟨j, lt_of_lt_of_le hj (by decide)⟩ = 1) := by
  rw [shakeReading_shake256With, Equiv.cast_apply, getLsbD_cast_congrArg hshake.symm,
    getLsbD_rateOutput _ _ _ _ hj]

/-! ### Under a simulation of the model's oracles -/

variable {r : Type → Type} [Monad r] [LawfulMonad r]
  (impl : QueryImpl Common.RandomPermutationOracles r)
  (himpl : ∀ s, impl (.inr (.forward s)) = pure (π s))

include himpl in
theorem simulateQ_absorbWith (first : UInt8) :
    ∀ (wholeBlockCount : ℕ) (state : KeccakState) (data : List UInt8),
      simulateQ impl (absorbWith Common.queryPermutation first wholeBlockCount state data) =
        absorbWith (fun s ↦ (pure (π s) : r KeccakState)) first wholeBlockCount state data
  | 0, state, data => by
    simp only [absorbWith, absorbBlockWith, Common.queryPermutation, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, himpl]
  | n + 1, state, data => by
    simp only [absorbWith, absorbBlockWith, simulateQ_bind, Common.queryPermutation,
      simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, himpl, pure_bind]
    exact simulateQ_absorbWith first n _ _

include himpl in
/-- **Keccak-256 of the model under a simulation answering forward queries with `π`** is the
sponge over `spongeView π`, read by `Rpm.keccakReading`. -/
theorem simulateQ_keccak256OverPermutation (input : List UInt8) :
    simulateQ impl (Common.keccak256OverPermutation input) =
      pure (Rpm.keccakReading.symm (rateOutput hashOutputBits (by decide)
        (spongeOutput (spongeView π) (blocks padFirst input)))) := by
  rw [← keccakReading_keccak256With, Equiv.symm_apply_apply, Common.keccak256OverPermutation,
    simulateQ_map]
  simp only [keccak256With, simulateQ_bind, simulateQ_absorbWith π impl himpl, simulateQ_pure]
  rw [absorbWith_pure π padFirst, pure_bind, map_pure]
  rfl

include himpl in
/-- **SHAKE256 of the model under a simulation answering forward queries with `π`** is the sponge
over `spongeView π`, read by `Rpm.bytesEquivBitVec 126`. -/
theorem simulateQ_shake256OverPermutation (input : List UInt8) :
    simulateQ impl (Common.shake256OverPermutation input) =
      pure ((Rpm.bytesEquivBitVec 126).symm (rateOutput 1008 (by decide)
        (spongeOutput (spongeView π) (blocks shakePadFirst input)))) := by
  rw [← bytesEquivBitVec_shake256With, Equiv.symm_apply_apply, Common.shake256OverPermutation]
  simp only [shake256With, simulateQ_bind, simulateQ_absorbWith π impl himpl, simulateQ_pure]
  rw [absorbWith_pure π shakePadFirst, pure_bind]
  rfl

end hashes

/-! ## Hash values and fibers -/

theorem card_rateBits : Fintype.card RateBits = 2 ^ rateBits := by
  simp

theorem card_capacityBits : Fintype.card CapacityBits = 2 ^ capacityBits := by
  simp

/-- **Each bit vector of `n` bits has `2^(1088 - n)` rates** whose first `n` bits it is. -/
theorem card_fiber_rateOutput {n k : ℕ} (hnk : n + k = rateBits) (vector : BitVec n) :
    #(univ.filter fun rate : RateBits ↦ rateOutput n (by omega) rate = vector) = 2 ^ k := by
  let split : RateBits ≃ (Fin n → ZMod 2) × (Fin k → ZMod 2) :=
    (Equiv.arrowCongr (finCongr hnk.symm) (Equiv.refl _)).trans
      ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
        (Equiv.sumArrowEquivProdArrow _ _ _))
  have hsplit : ∀ rate : RateBits, (split rate).1 = fun j : Fin n ↦ rate ⟨j, by omega⟩ :=
    fun _ ↦ rfl
  calc #(univ.filter fun rate : RateBits ↦ rateOutput n (by omega) rate = vector)
      = #(univ.filter fun p : (Fin n → ZMod 2) × (Fin k → ZMod 2) ↦ p.1 = bitsEquiv n vector) := by
        refine card_equiv split fun rate ↦ ?_
        rw [mem_filter, mem_filter, hsplit, rateOutput, (bitsEquiv n).symm_apply_eq]
        simp only [mem_univ, true_and]
    _ = #({bitsEquiv n vector} ×ˢ (univ : Finset (Fin k → ZMod 2))) := by
        congr 1
        ext p
        simp only [mem_filter, mem_product, mem_singleton, mem_univ, true_and, and_true]
    _ = 2 ^ k := by
        rw [card_product, card_singleton, one_mul, card_univ, Fintype.card_fun, ZMod.card,
          Fintype.card_fin]

/-- Each hash output has `2^832` rates. -/
theorem card_fiber_rateOutput_hashOutput (output : HashOutput) :
    #(univ.filter fun rate : RateBits ↦ rateOutput hashOutputBits (by decide) rate = output) =
      2 ^ 832 :=
  card_fiber_rateOutput (by decide) output

/-- Each SHAKE256 output of 126 bytes has `2^80` rates. -/
theorem card_fiber_rateOutput_1008 (output : BitVec 1008) :
    #(univ.filter fun rate : RateBits ↦ rateOutput 1008 (by decide) rate = output) = 2 ^ 80 :=
  card_fiber_rateOutput (by decide) output

section digest

variable [Params]

theorem digestBits_le_rateBits : digestBits ≤ rateBits := by
  rw [digestBits_eq]
  decide

/-- **The hash value of a rate**: its first `digestBits = 144` bits, `truncateHash` of its hash
output. -/
def rateDigest (rate : RateBits) : Digest :=
  rateOutput digestBits digestBits_le_rateBits rate

theorem getLsbD_rateDigest (rate : RateBits) (j : ℕ) (hj : j < digestBits) :
    (rateDigest rate).getLsbD j = decide (rate ⟨j, by have := digestBits_le_rateBits; omega⟩ = 1) :=
  getLsbD_rateOutput _ _ rate j hj

/-- `truncateHash` of the hash output of a rate is its hash value. -/
theorem truncateHash_rateOutput (rate : RateBits) :
    truncateHash (rateOutput hashOutputBits (by decide) rate) = rateDigest rate := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj' : j < digestBits := hj
  have h256 : j < hashOutputBits := lt_of_lt_of_le hj' digestBits_le_output
  rw [truncateHash, BitVec.getLsbD_extractLsb', getLsbD_rateDigest _ _ hj', zero_add,
    getLsbD_rateOutput _ _ _ _ h256]
  simp [hj']

/-- **Each hash value has `2^944` rates**: `1088 - 144`. -/
theorem card_fiber_rateDigest (digest : Digest) :
    #(univ.filter fun rate : RateBits ↦ rateDigest rate = digest) = 2 ^ 944 :=
  card_fiber_rateOutput (by rw [digestBits_eq]) digest

end digest

end leanSphincs.Quantum

end
