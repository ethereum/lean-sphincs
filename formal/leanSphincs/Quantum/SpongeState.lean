module

public import leanSphincs.Model.Keccak
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Two

@[expose] public section

/-!
# The Keccak state as a sponge state: rate bits and capacity bits

The quantum oracle of `Quantum/Model.lean` adds its answer into a response register, so the state
type it permutes must be a finite additive group. The classical model's state is `KeccakState`
(`Model/Keccak.lean`): twenty-five 64-bit lanes, a `Vector UInt64 25`, whose addition is not the
one the sponge uses. This file reads the same 1600 bits as a pair

`SpongeState = RateBits × CapacityBits`, `RateBits = Fin 1088 → ZMod 2`,
`CapacityBits = Fin 512 → ZMod 2`,

with the addition of `ZMod 2` in every coordinate, which is XOR. The split is the sponge's: the
first `1088` bits (lanes `0` to `16`) are the *rate*, the part of the state an absorbed block is
XORed into and the output is read from, and the last `512` bits (lanes `17` to `24`) the
*capacity*, which the input never touches (`quantum-security/qrpm-design.md`, §1). Keccak-256
and SHAKE256 share this split: both have rate 136 bytes (`Keccak.rate`).

`keccakStateEquiv : KeccakState ≃ SpongeState` is the bijection, bit `64 · l + b` of the sponge
state being bit `b` of lane `l` (its `b`-th binary digit, the least significant first), which is
how `Model/Keccak.lean` lays bytes into lanes (`littleEndianLane`): byte `8 · l + j` of a block is
bits `8 · j` to `8 · j + 7` of lane `l`. The equivalence is a relabelling of the state; that
`absorbWith` is XOR on the rate bits and that a digest is read from the rate bits are facts about
the sponge over this relabelling, proved where the sponge decomposition needs them (design note
§3, G2).
-/

namespace leanSphincs.Quantum

open LeanVM.Semantics (KeccakState)

/-- The number of rate bits of Keccak-256 and SHAKE256: `136` bytes. -/
abbrev rateBits : ℕ := 1088

/-- The number of capacity bits of Keccak-256 and SHAKE256: `1600 - 1088`. -/
abbrev capacityBits : ℕ := 512

/-- The rate bits of the state, with XOR as the addition. -/
abbrev RateBits : Type := Fin rateBits → ZMod 2

/-- The capacity bits of the state, with XOR as the addition. -/
abbrev CapacityBits : Type := Fin capacityBits → ZMod 2

/-- **The sponge state**: the rate bits beside the capacity bits, with XOR as the addition. -/
abbrev SpongeState : Type := RateBits × CapacityBits

/-- A 64-bit lane as its 64 binary digits, the least significant first. -/
def laneEquivBits : UInt64 ≃ (Fin 64 → ZMod 2) :=
  (⟨UInt64.toBitVec, UInt64.ofBitVec, fun _ ↦ rfl, fun _ ↦ rfl⟩ : UInt64 ≃ BitVec 64).trans <|
    (⟨BitVec.toFin, BitVec.ofFin, fun _ ↦ rfl, fun _ ↦ rfl⟩ : BitVec 64 ≃ Fin (2 ^ 64)).trans
      finFunctionFinEquiv.symm

/-- The 1600 bits of the state, bit `64 · l + b` being bit `b` of lane `l`. -/
def keccakStateEquivBits : KeccakState ≃ (Fin 1600 → ZMod 2) :=
  (arrayVectorEquivFin UInt64 25).trans <|
    (Equiv.arrowCongr (Equiv.refl (Fin 25)) laneEquivBits).trans <|
      (Equiv.curry (Fin 25) (Fin 64) (ZMod 2)).symm.trans <|
        Equiv.arrowCongr (finProdFinEquiv.trans (finCongr (by norm_num))) (Equiv.refl (ZMod 2))

/-- **The Keccak state as a sponge state**: the first `1088` bits are the rate, the last `512`
the capacity. -/
def keccakStateEquiv : KeccakState ≃ SpongeState :=
  keccakStateEquivBits.trans <|
    (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr (by norm_num))).symm
      (Equiv.refl (ZMod 2))).trans <|
      Equiv.sumArrowEquivProdArrow (Fin rateBits) (Fin capacityBits) (ZMod 2)

/-- The sponge state is a finite type with decidable equality and XOR as its addition. -/
example : Fintype SpongeState := inferInstance
example : DecidableEq SpongeState := inferInstance
example : AddCommGroup SpongeState := inferInstance

/-- In the sponge state every element is its own inverse: the addition is XOR. -/
theorem spongeState_add_self (s : SpongeState) : s + s = 0 := by
  ext i <;> exact CharTwo.add_self_eq_zero _

end leanSphincs.Quantum

end
