module

public import Quantum.SpongeAbsorb
public import Quantum.SpongeState
public import Proof.Generic.OverPermutation
public import Proof.Transfer.Lanes
public import Proof.Scheme.Basic

@[expose] public section

/-!
# Keccak-256 and SHAKE256 over a permutation as the sponge on `SpongeState`

Slice S1 of `quantum-security/qrpm-design.md` (the Keccak view at 144 bits). The classical model
computes Keccak-256 and SHAKE256 over a permutation `π` of `KeccakState`, lane by lane
(`Scheme/Keccak.lean`, `Scheme/Shake.lean`: `absorbWith`, `keccak256With`, `shake256With`). The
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
  digest as the little-endian number of its 32 bytes (`Rpm.keccakReading`):
  `keccakReading_keccak256With` says it is `rateOutput 256` of the sponge output
  `spongeOutput (spongeView π) (blocks padFirst input)`, in `Id`, in any lawful monad
  (`keccak256With_pure`) and under any simulation of the model's oracles answering forward
  queries with `π` (`simulateQ_keccak256OverPermutation`).
* SHAKE256 read to `bytes` bytes squeezes `⌊(bytes - 1) / 136⌋ + 1` blocks: the rate after the
  absorbed blocks, then the rate after each further permutation (`squeezeWith`,
  `Scheme/Shake.lean`).
  A further permutation is a round of the sponge on the zero block (`keccakStateEquiv_iterate`),
  so the `i`-th squeezed block is `spongeOutput (spongeView π) (blocks ++ replicate i 0)`. The
  model reads the `bytes` bytes as a little-endian number of `shakeOutputBits` bits
  (`Rpm.shakeReading`): `squeezeReading φ blocks bytes` is that reading off the sponge, bit `t`
  being rate bit `t % 1088` of block `t / 1088` and zero from `8 · bytes` on, and
  `shakeReading_shake256With` says the model's reading is it
  (`getLsbD_shakeReading_shake256With` bit by bit, `simulateQ_shake256OverPermutation` under a
  simulation).
* `rateDigest rate`: the hash value of a rate, `truncateHash` of its hash output, the first
  `digestBits = 144` rate bits (`truncateHash_rateOutput`). The fibers: each bit vector of `n`
  bits has `2^(1088 - n)` rates (`card_fiber_rateOutput`), so each hash value has `2^944`
  (`card_fiber_rateDigest`) and each hash output `2^832`.

The slot parser of leanSphincs's hash inputs is `Quantum/KeccakSlots.lean`, and the capacity
bounds at these sizes `Quantum/KeccakBounds.lean`.
-/

namespace leanSphincs.Quantum

open Finset OracleComp OracleSpec
open leanSphincs.Model (KeccakState RandomPermutationOracles queryPermutation)
open leanSphincs.Transfer (keccak256OverPermutation shake256OverPermutation DigestBytes
  uInt8EquivFin)
open leanSphincs.Keccak (lane)
open leanSphincs.Keccak (Digest256)
open leanSphincs.Keccak (rate padFirst padLast shakePadFirst littleEndianLane
  absorbBlockWith padBlock absorbWith keccak256With rateBytes squeezeWith shake256With wordBytes
  digestBytes)
open leanSphincs.Lanes (wordBytes_getD wordBytes_leLane_getD lanesBytes getD_lanesBytes
  lane_eq_getElem)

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
theorem getLsbD_keccakReading (digest : DigestBytes) (j : ℕ) (hj : j < hashOutputBits) :
    (Rpm.keccakReading digest).getLsbD j =
      (digest.toList.getD (j / 8) 0).toNat.testBit (j % 8) := by
  have h : Rpm.keccakReading digest = BitVec.ofNat hashOutputBits
      (digest.toList.foldr (fun (byte : UInt8) acc ↦ byte.toNat + 256 * acc) 0) :=
    Transfer.digestBytesEquivBitVec_apply digest
  rw [h, BitVec.getLsbD_ofNat, testBit_foldr_bytes]
  simp [hj]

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

/-- **Byte `k` of the rate of a state holds rate bits `8 k` to `8 k + 7`**: bit `j % 8` of byte
`j / 8` of the rate bytes is rate bit `j`. -/
theorem testBit_rateBytes_getD (state : KeccakState) (j : ℕ) (hj : j < rateBits) :
    ((rateBytes state).toList.getD (j / 8) 0).toNat.testBit (j % 8) =
      decide ((keccakStateEquiv state).1 ⟨j, hj⟩ = 1) := by
  have hj' : j < 1088 := hj
  simp only [keccakStateEquiv_fst, natBit_eq_one_iff, Bool.decide_eq_true]
  have hbyte : (rateBytes state).toList.getD (j / 8) 0 =
      (wordBytes (lane state (j / 8 / 8))).getD (j / 8 % 8) 0 := by
    rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, rateBytes]
    simp [show j / 8 < 136 by omega]
  rw [hbyte, testBit_wordBytes_getD _ _ (by omega) _ (Nat.mod_lt _ (by norm_num)),
    show j / 8 / 8 = j / 64 by omega, show 8 * (j / 8 % 8) + j % 8 = j % 64 by omega]

/-! ### Squeezing -/

section squeeze

variable (π : Equiv.Perm KeccakState)

/-- **A further permutation is a round of the sponge on the zero block**: the state after
`count` permutations from `state` is the sponge after `count` zero blocks. -/
theorem keccakStateEquiv_iterate :
    ∀ (count : ℕ) (state : KeccakState),
      keccakStateEquiv (π^[count] state) =
        absorbFrom (spongeView π) (keccakStateEquiv state) (List.replicate count 0)
  | 0, state => by simp [absorbFrom_nil]
  | count + 1, state => by
    rw [Function.iterate_succ_apply, keccakStateEquiv_iterate count (π state),
      List.replicate_succ, absorbFrom_cons, absorbStep, add_zero, Prod.mk.eta, spongeView,
      Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- Squeezing with `pure ∘ π` in `Id`: the rate bytes of `state`, `π state`, …, `π^[more] state`. -/
theorem squeezeWith_id :
    ∀ (more : ℕ) (state : KeccakState),
      squeezeWith (m := Id) (fun s ↦ pure (π s)) more state =
        (List.range (more + 1)).map fun i ↦ rateBytes (π^[i] state)
  | 0, _ => rfl
  | more + 1, state => by
    show rateBytes state :: squeezeWith (m := Id) (fun s ↦ pure (π s)) more (π state) = _
    rw [squeezeWith_id more (π state), List.range_succ_eq_map (n := more + 1), List.map_cons,
      List.map_map]
    congr 1

/-- Squeezing with `pure ∘ π` in a lawful monad is squeezing in `Id`. -/
theorem squeezeWith_pure {m : Type → Type} [Monad m] [LawfulMonad m] :
    ∀ (more : ℕ) (state : KeccakState),
      squeezeWith (m := m) (fun s ↦ pure (π s)) more state =
        pure (squeezeWith (m := Id) (fun s ↦ pure (π s)) more state)
  | 0, _ => rfl
  | more + 1, state => by
    simp only [squeezeWith, pure_bind]
    rw [squeezeWith_pure more (π state), pure_bind]
    rfl

/-- Byte `k` of the concatenation of blocks of 136 bytes is byte `k % 136` of block `k / 136`. -/
theorem getD_flatMap_toList :
    ∀ (vectors : List (Vector UInt8 136)) (k : ℕ), k < 136 * vectors.length →
      (vectors.flatMap Vector.toList).getD k 0 =
        (vectors.getD (k / 136) (Vector.replicate 136 0)).toList.getD (k % 136) 0
  | [], k, hk => by simp at hk
  | vector :: rest, k, hk => by
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append]
    by_cases hlt : k < 136
    · rw [ite_eq_left (by simpa using hlt), show k / 136 = 0 by omega, show k % 136 = k by omega,
        List.getD_cons_zero, List.getD_eq_getElem?_getD]
    · rw [ite_eq_right (by simpa using hlt), Vector.length_toList, ← List.getD_eq_getElem?_getD,
        getD_flatMap_toList rest (k - 136) (by simp at hk; omega),
        show k / 136 = (k - 136) / 136 + 1 by omega, show (k - 136) % 136 = k % 136 by omega,
        List.getD_cons_succ]

theorem getD_map_range {α : Type} (f : ℕ → α) (count i : ℕ) (hi : i < count) (default : α) :
    ((List.range count).map f).getD i default = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- **SHAKE256 over `π` read to `bytes` bytes, in `Id`**: the first `bytes` bytes of the squeezed
blocks of the absorbed state. -/
theorem shake256With_id (input : List UInt8) (bytes : ℕ) :
    Id.run (shake256With (fun s ↦ pure (π s)) input bytes) =
      Vector.ofFn fun j : Fin bytes ↦
        (((List.range ((bytes - 1) / rate + 1)).map fun i ↦ rateBytes (π^[i]
          (absorbWith (m := Id) (fun s ↦ pure (π s)) shakePadFirst (input.length / rate)
            (Vector.replicate 25 0) input))).flatMap Vector.toList).getD j 0 := by
  show Vector.ofFn (fun j : Fin bytes ↦ ((squeezeWith (m := Id) (fun s ↦ pure (π s))
    ((bytes - 1) / rate) _).flatMap Vector.toList).getD j 0) = _
  rw [squeezeWith_id]

end squeeze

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
theorem shake256With_pure {m : Type → Type} [Monad m] [LawfulMonad m] (input : List UInt8)
    (bytes : ℕ) :
    shake256With (m := m) (fun s ↦ pure (π s)) input bytes =
      pure (Id.run (shake256With (fun s ↦ pure (π s)) input bytes)) := by
  simp only [shake256With]
  rw [absorbWith_pure π shakePadFirst, pure_bind, squeezeWith_pure π, pure_bind]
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

/-- **The reading of a SHAKE256 call off the sponge**: `bytes` bytes squeezed after `blocks`, as
the model reads them (`Rpm.shakeReading`, a little-endian number of `shakeOutputBits` bits): bit
`t < 8 · bytes` is rate bit `t % 1088` of the sponge after `blocks` and `t / 1088` zero blocks,
the bits from `8 · bytes` on are zero. -/
def squeezeReading [Params] (φ : Equiv.Perm SpongeState) (blocks : List RateBits) (bytes : ℕ) :
    ShakeOutput :=
  (bitsEquiv shakeOutputBits).symm fun t ↦
    if t.val < 8 * bytes then
      spongeOutput φ (blocks ++ List.replicate (t.val / rateBits) 0)
        ⟨t.val % rateBits, Nat.mod_lt _ (by decide)⟩
    else 0

theorem getLsbD_squeezeReading [Params] (φ : Equiv.Perm SpongeState) (blocks : List RateBits)
    (bytes t : ℕ) (ht : t < shakeOutputBits) :
    (squeezeReading φ blocks bytes).getLsbD t =
      decide (t < 8 * bytes ∧ spongeOutput φ (blocks ++ List.replicate (t / rateBits) 0)
        ⟨t % rateBits, Nat.mod_lt _ (by decide)⟩ = 1) := by
  rw [squeezeReading, getLsbD_bitsEquiv_symm _ _ t ht]
  by_cases hlt : t < 8 * bytes
  · simp [hlt]
  · simp [hlt]

/-- **The reading of one rate** to `bytes` bytes, `8 · bytes ≤ 1088`: bit `t < 8 · bytes` is
rate bit `t`, the bits from `8 · bytes` on are zero. The reading of a SHAKE256 call to at most
one block is the reading of the sponge's first rate (`squeezeReading_eq_rateReading`). -/
def rateReading [Params] (bytes : ℕ) (hbytes : 8 * bytes ≤ rateBits) (rate : RateBits) :
    ShakeOutput :=
  (bitsEquiv shakeOutputBits).symm fun t ↦
    if ht : t.val < 8 * bytes then rate ⟨t.val, by omega⟩ else 0

theorem getLsbD_rateReading [Params] (bytes : ℕ) (hbytes : 8 * bytes ≤ rateBits)
    (rate : RateBits) (t : ℕ) (ht : t < shakeOutputBits) :
    (rateReading bytes hbytes rate).getLsbD t =
      decide (∃ h : t < 8 * bytes, rate ⟨t, by omega⟩ = 1) := by
  rw [rateReading, getLsbD_bitsEquiv_symm _ _ t ht]
  by_cases hlt : t < 8 * bytes
  · simp [hlt]
  · simp [hlt]

/-- A SHAKE256 call read to at most one block reads the sponge's first rate. -/
theorem squeezeReading_eq_rateReading [Params] (φ : Equiv.Perm SpongeState)
    (blocks : List RateBits) (bytes : ℕ) (hbytes : 8 * bytes ≤ rateBits) :
    squeezeReading φ blocks bytes = rateReading bytes hbytes (spongeOutput φ blocks) := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [getLsbD_squeezeReading _ _ _ _ ht, getLsbD_rateReading _ _ _ _ ht]
  by_cases hlt : t < 8 * bytes
  · have hrate : rateBits = 1088 := rfl
    have hdiv : t / rateBits = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : t % rateBits = t := Nat.mod_eq_of_lt (by omega)
    simp only [hlt, true_and, exists_true_left, hdiv, List.replicate_zero, List.append_nil]
    rw [show (⟨t % rateBits, Nat.mod_lt _ (by decide)⟩ : Fin rateBits) = ⟨t, by omega⟩ from
      Fin.ext hmod]
  · simp [hlt]

/-- Bit `t` of the model's reading of a byte string: bit `t % 8` of byte `t / 8`, for
`t < shakeOutputBits`. -/
theorem getLsbD_shakeReading [Params] (bytes : List UInt8) (t : ℕ) (ht : t < shakeOutputBits) :
    (Rpm.shakeReading bytes).getLsbD t = (bytes.getD (t / 8) 0).toNat.testBit (t % 8) := by
  rw [Rpm.shakeReading, BitVec.getLsbD_ofNat, testBit_foldr_bytes]
  simp [ht]

/-- **SHAKE256 over `π` read to `bytes` bytes, as the model reads it, bit by bit**: bit
`t < 8 · bytes` is rate bit `t % 1088` of the sponge over `spongeView π` after the padded blocks
of the input and `t / 1088` zero blocks; the bits from `8 · bytes` on are zero. -/
theorem getLsbD_shakeReading_shake256With [Params] (input : List UInt8) (bytes t : ℕ)
    (ht : t < shakeOutputBits) :
    (Rpm.shakeReading (Id.run (shake256With (fun s ↦ pure (π s)) input bytes)).toList).getLsbD
        t =
      decide (t < 8 * bytes ∧ spongeOutput (spongeView π)
        (blocks shakePadFirst input ++ List.replicate (t / rateBits) 0)
          ⟨t % rateBits, Nat.mod_lt _ (by decide)⟩ = 1) := by
  rw [getLsbD_shakeReading _ _ ht, shake256With_id]
  by_cases hlt : t < 8 * bytes
  · have hbyte : (Vector.ofFn fun j : Fin bytes ↦
        (((List.range ((bytes - 1) / rate + 1)).map fun i ↦ rateBytes (π^[i]
          (absorbWith (m := Id) (fun s ↦ pure (π s)) shakePadFirst (input.length / rate)
            (Vector.replicate 25 0) input))).flatMap Vector.toList).getD j 0).toList.getD
          (t / 8) 0 =
        (((List.range ((bytes - 1) / rate + 1)).map fun i ↦ rateBytes (π^[i]
          (absorbWith (m := Id) (fun s ↦ pure (π s)) shakePadFirst (input.length / rate)
            (Vector.replicate 25 0) input))).flatMap Vector.toList).getD (t / 8) 0 := by
      rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList]
      simp [show t / 8 < bytes by omega]
    have hrate : rate = 136 := rfl
    rw [hbyte, getD_flatMap_toList _ _ (by
        simp only [List.length_map, List.length_range, hrate]; omega),
      getD_map_range _ _ _ (show t / 8 / 136 < (bytes - 1) / rate + 1 by rw [hrate]; omega)]
    have hj : t / 8 % 136 * 8 + t % 8 < rateBits := by
      have : rateBits = 1088 := rfl
      omega
    have hbit := testBit_rateBytes_getD (π^[t / 8 / 136]
      (absorbWith (m := Id) (fun s ↦ pure (π s)) shakePadFirst (input.length / rate)
        (Vector.replicate 25 0) input)) _ hj
    rw [show (t / 8 % 136 * 8 + t % 8) / 8 = t / 8 % 136 by omega,
      show (t / 8 % 136 * 8 + t % 8) % 8 = t % 8 by omega] at hbit
    rw [hbit, keccakStateEquiv_iterate, keccakStateEquiv_absorbWith_zero, spongeOutput,
      absorbBlocks, absorbBlocks, absorbFrom_append]
    simp only [hlt, true_and]
    have hdiv : t / 8 / 136 = t / rateBits := by
      rw [show rateBits = 1088 from rfl]
      omega
    have hmod : (⟨t / 8 % 136 * 8 + t % 8, hj⟩ : Fin rateBits) =
        ⟨t % rateBits, Nat.mod_lt _ (by decide)⟩ := by
      ext
      show t / 8 % 136 * 8 + t % 8 = t % rateBits
      rw [show rateBits = 1088 from rfl]
      omega
    rw [hdiv, hmod]
  · have hzero : (Vector.ofFn fun j : Fin bytes ↦
        (((List.range ((bytes - 1) / rate + 1)).map fun i ↦ rateBytes (π^[i]
          (absorbWith (m := Id) (fun s ↦ pure (π s)) shakePadFirst (input.length / rate)
            (Vector.replicate 25 0) input))).flatMap Vector.toList).getD j 0).toList.getD
          (t / 8) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList]
      simp [show ¬ t / 8 < bytes by omega]
    rw [hzero]
    simp [hlt]

/-- **SHAKE256 over `π` read to `bytes` bytes, as the model reads it, is the reading off the
sponge** over `spongeView π` after the blocks padded with `0x1F`. -/
theorem shakeReading_shake256With [Params] (input : List UInt8) (bytes : ℕ) :
    Rpm.shakeReading (Id.run (shake256With (fun s ↦ pure (π s)) input bytes)).toList =
      squeezeReading (spongeView π) (blocks shakePadFirst input) bytes := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [getLsbD_shakeReading_shake256With π input bytes t ht, getLsbD_squeezeReading _ _ _ _ ht]

/-! ### Under a simulation of the model's oracles -/

variable {r : Type → Type} [Monad r] [LawfulMonad r]
  (impl : QueryImpl RandomPermutationOracles r)
  (himpl : ∀ s, impl (.inr (.forward s)) = pure (π s))

include himpl in
theorem simulateQ_absorbWith (first : UInt8) :
    ∀ (wholeBlockCount : ℕ) (state : KeccakState) (data : List UInt8),
      simulateQ impl
          (absorbWith leanSphincs.Model.queryPermutation first wholeBlockCount state data) =
        absorbWith (fun s ↦ (pure (π s) : r KeccakState)) first wholeBlockCount state data
  | 0, state, data => by
    simp only [absorbWith, absorbBlockWith, leanSphincs.Model.queryPermutation, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, himpl]
  | n + 1, state, data => by
    simp only [absorbWith, absorbBlockWith, simulateQ_bind, leanSphincs.Model.queryPermutation,
      simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, himpl, pure_bind]
    exact simulateQ_absorbWith first n _ _

include himpl in
/-- **Keccak-256 of the model under a simulation answering forward queries with `π`** is the
sponge over `spongeView π`, read by `Rpm.keccakReading`. -/
theorem simulateQ_keccak256OverPermutation (input : List UInt8) :
    simulateQ impl (keccak256OverPermutation input) =
      pure (Rpm.keccakReading.symm (rateOutput hashOutputBits (by decide)
        (spongeOutput (spongeView π) (blocks padFirst input)))) := by
  rw [← keccakReading_keccak256With, Equiv.symm_apply_apply, keccak256OverPermutation,
    simulateQ_map]
  simp only [keccak256With, simulateQ_bind, simulateQ_absorbWith π impl himpl, simulateQ_pure]
  rw [absorbWith_pure π padFirst, pure_bind, map_pure]
  rfl

include himpl in
theorem simulateQ_squeezeWith :
    ∀ (more : ℕ) (state : KeccakState),
      simulateQ impl (squeezeWith leanSphincs.Model.queryPermutation more state) =
        squeezeWith (fun s ↦ (pure (π s) : r KeccakState)) more state
  | 0, state => by simp only [squeezeWith, simulateQ_pure]
  | more + 1, state => by
    simp only [squeezeWith, simulateQ_bind, leanSphincs.Model.queryPermutation, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, himpl, pure_bind,
      simulateQ_pure]
    rw [simulateQ_squeezeWith more (π state)]

include himpl in
/-- **SHAKE256 of the model under a simulation answering forward queries with `π`**, read to
`bytes` bytes, is SHAKE256 over `π` in `Id`. -/
theorem simulateQ_shake256OverPermutation (input : List UInt8) (bytes : ℕ) :
    simulateQ impl (shake256OverPermutation input bytes) =
      pure (Id.run (shake256With (fun s ↦ pure (π s)) input bytes)) := by
  rw [shake256OverPermutation]
  simp only [shake256With, simulateQ_bind, simulateQ_absorbWith π impl himpl, simulateQ_pure]
  rw [absorbWith_pure π shakePadFirst, pure_bind, simulateQ_squeezeWith π impl himpl,
    squeezeWith_pure π, pure_bind]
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
