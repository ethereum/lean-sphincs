module

public import Model.Quantum.SufCma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Defs

/-! # Oracle registers and actions -/

@[expose] public section

namespace Quantum.Qrom

/-- Little-endian bits. Pointwise addition modulo two is XOR, not integer addition. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2
/-- The 32-byte digest. -/
abbrev DigestResponse := Bits 256
/-- The full 20,480-byte expansion, shared by requests for shorter prefixes. -/
abbrev ExpansionResponse := Bits (8 * 20480)

end Quantum.Qrom

namespace Quantum.Sponge

/-- The 17 lanes used for absorbing input and squeezing output. -/
abbrev KeccakRate : Type := Fin 1088 → ZMod 2
/-- The eight remaining lanes of the state. -/
abbrev KeccakCapacity : Type := Fin 512 → ZMod 2

end Quantum.Sponge

namespace leanSphincs.QuantumBridge

open Model (KeccakState)

/-- Encode a Boolean as a digit modulo two. -/
def bitOf (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Pack the digits starting at the least significant bit. -/
def ofBits {n : ℕ} (f : Fin n → ZMod 2) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn fun i ↦ decide (f i = 1))).cast List.length_ofFn

/-- Coordinate `i` is bit `i` from the low end of the vector. -/
def bitsEquiv (n : ℕ) : BitVec n ≃ (Fin n → ZMod 2) where
  toFun v i := bitOf (v.getLsbD i)
  invFun := ofBits
  left_inv v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have decode (b : Bool) : decide (bitOf b = 1) = b := by cases b <;> decide
    simp only [ofBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hi, Option.getD_some, decode]
  right_inv f := by
    funext i
    have encode : ∀ z : ZMod 2, bitOf (decide (z = 1)) = z := by decide
    simp only [ofBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some, encode]

/-- Rate coordinates of the permutation register. -/
abbrev X : Type := Quantum.Sponge.KeccakRate
/-- Capacity coordinates of the permutation register. -/
abbrev Z : Type := Quantum.Sponge.KeccakCapacity

/-- A lane's 64 bits, least significant first. -/
def laneEquiv : UInt64 ≃ (Fin 64 → ZMod 2) :=
  (⟨UInt64.toBitVec, UInt64.ofBitVec, fun _ ↦ rfl, fun _ ↦ rfl⟩ : UInt64 ≃ BitVec 64).trans
    (bitsEquiv 64)

/-- Rate bit `j` is in lane `j / 64`, capacity bit `j` in lane `17 + j / 64`.
Both use offset `j % 64` within the lane. -/
def keccakStateEquiv : KeccakState ≃ X × Z where
  toFun s := (fun j ↦ laneEquiv (Keccak.lane s (j / 64)) ⟨j % 64, Nat.mod_lt _ (by norm_num)⟩,
    fun j ↦ laneEquiv (Keccak.lane s (17 + j / 64)) ⟨j % 64, Nat.mod_lt _ (by norm_num)⟩)
  invFun p := Vector.ofFn fun i ↦ laneEquiv.symm fun b ↦
    if h : i.val < 17 then p.1 ⟨64 * i + b, by omega⟩ else p.2 ⟨64 * (i - 17) + b, by omega⟩
  left_inv s := by
    ext i hi
    have lane : Keccak.lane s i = s[i] := by simp [Keccak.lane, hi]
    simp only [Vector.getElem_ofFn]
    rw [Equiv.symm_apply_eq, ← lane]
    funext b
    split_ifs with h
    · simp only [show (64 * i + b) / 64 = i by omega, show (64 * i + b) % 64 = b by omega]
    · simp only [show 17 + (64 * (i - 17) + b) / 64 = i by omega,
        show (64 * (i - 17) + b) % 64 = b by omega]
  right_inv p := by
    have lane (lanes : Fin 25 → UInt64) (i : ℕ) (hi : i < 25) :
        Keccak.lane (Vector.ofFn lanes) i = lanes ⟨i, hi⟩ := by simp [Keccak.lane, hi]
    obtain ⟨x, z⟩ := p
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    all_goals
      simp only
      rw [lane _ _ (by omega), Equiv.apply_symm_apply]
      simp only
      split_ifs
    · exact congrArg x (Fin.ext (by simp only; omega))
    · omega
    · omega
    · exact congrArg z (Fin.ext (by simp only; omega))

end leanSphincs.QuantumBridge

namespace leanSphincs.QuantumGame

/-! ## Direct and measured queries -/

open _root_.Quantum _root_.Quantum.Qrom

/-- The `false` port uses `A`, the `true` port uses `B`. -/
abbrev pair (A B : QReg) : Bool → QReg := fun b ↦ if b then B else A
/-- Both hash ports take an address; the answer is a digest or an expansion. -/
abbrev romReg (D : Type) [Fintype D] [DecidableEq D] : Bool → QReg :=
  pair (QReg.of (D × DigestResponse)) (QReg.of (D × ExpansionResponse))
/-- Both permutation ports take a state and answer into another state. -/
abbrev rpmReg (S : Type) [Fintype S] [DecidableEq S] : Bool → QReg :=
  pair (QReg.of (S × S)) (QReg.of (S × S))

/-- Keep the address and XOR the digest (`false`) or expansion (`true`) into the answer. -/
def romAct {D : Type} [Fintype D] [DecidableEq D] (H : D → DigestResponse)
    (X : D → ExpansionResponse) : Action (romReg D)
  | false => oracleEquiv H
  | true => oracleEquiv X

/-- Add the forward (`false`) or inverse (`true`) image into the answer register. -/
def rpmAct {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S] (π : Equiv.Perm S) :
    Action (rpmReg S)
  | false => oracleEquiv π
  | true => oracleEquiv π.symm

/-- Dephase only the input, then add the answer. The caller gets no measurement record. -/
noncomputable def measureAndAnswer {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] (f : D → Y) : SubInstrument (D × Y) (D × Y) Unit :=
  ((DSubInstrument.classical (B := fun _ ↦ D) (fun _ : D ↦ ()) id).frame Y).bind
    fun _ ↦ SubInstrument.relabel (oracleEquiv f)

/-- Measure the input on every query in either direction of the permutation. -/
noncomputable def classicalRpmOracle {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (π : Equiv.Perm S) : QuantumRuntime (directSpec (rpmReg S)) where
  D := UnitRegister
  init := SubState.basis ()
  step
    | false => (measureAndAnswer π).frame Unit
    | true => (measureAndAnswer π.symm).frame Unit

/-! ## The scheme at one permutation -/

open Model Spec OracleComp

/-- Once seed and permutation are fixed, the remaining coin interface goes unused. -/
def deterministic {α : Type} (σ : Equiv.Perm KeccakState) (x : Perm α) : α :=
  evalWithAnswerFn (fun _ ↦ 0) (simulateQ (permutationImpl σ) x)

/-- Key generation, signing and verification in `Spec.scheme` all use the same permutation. -/
noncomputable def schemeAt (profile : Profile) (seed : Seed) (permutation : Equiv.Perm KeccakState) :
    Honest :=
  let algorithms := scheme profile
  let keys := deterministic permutation (algorithms.generateKeys seed)
  ⟨keys.1, fun message ↦ deterministic permutation (algorithms.sign keys.2 message),
    fun forgery ↦ deterministic permutation (algorithms.verify keys.1 forgery.1 forgery.2)⟩

end leanSphincs.QuantumGame
