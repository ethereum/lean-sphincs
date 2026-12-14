module

public import Model.Quantum.Encoding
public import Scheme.Keccak

@[expose] public section

namespace Quantum.Sponge

/-- The 1088-bit rate part of Keccak-256. -/
abbrev KeccakRate : Type := Fin 1088 → ZMod 2

/-- The 512-bit capacity part of Keccak-256. -/
abbrev KeccakCapacity : Type := Fin 512 → ZMod 2

end Quantum.Sponge

namespace leanSphincs.QuantumBridge

open Quantum.Sponge Model

/-- The rate of Keccak-256, 1088 bits. -/
abbrev X : Type := KeccakRate

/-- The capacity of Keccak-256, 512 bits. -/
abbrev Z : Type := KeccakCapacity

/-- A lane's 64 bits, least significant first. -/
def laneEquiv : UInt64 ≃ (Fin 64 → ZMod 2) :=
  (⟨UInt64.toBitVec, UInt64.ofBitVec, fun _ ↦ rfl, fun _ ↦ rfl⟩ : UInt64 ≃ BitVec 64).trans
    (bitsEquiv 64)

theorem laneEquiv_apply (w : UInt64) (b : Fin 64) : laneEquiv w b = bitOf (w.toBitVec.getLsbD b) :=
  rfl

theorem laneEquiv_xor (a b : UInt64) : laneEquiv (a ^^^ b) = laneEquiv a + laneEquiv b := by
  funext i
  simp only [laneEquiv_apply, UInt64.toBitVec_xor, BitVec.getLsbD_xor, bitOf_xor, Pi.add_apply]

theorem laneEquiv_zero : laneEquiv 0 = 0 := by
  funext i
  simp [laneEquiv_apply]

/-! ## The state as rate and capacity -/

theorem lane_eq_getElem (s : KeccakState) (i : ℕ) (h : i < 25) : Keccak.lane s i = s[i] := by
  simp [Keccak.lane, h]

theorem lane_ofFn (g : Fin 25 → UInt64) (i : ℕ) (h : i < 25) :
    Keccak.lane (Vector.ofFn g) i = g ⟨i, h⟩ := by
  simp [Keccak.lane, h]

/-- **The Keccak state as rate and capacity.** Rate bit `j` is bit `j % 64` of lane `j / 64`, capacity
bit `j` is bit `j % 64` of lane `17 + j / 64`. -/
def keccakStateEquiv : KeccakState ≃ X × Z where
  toFun s := (fun j ↦ laneEquiv (Keccak.lane s (j / 64)) ⟨j % 64, Nat.mod_lt _ (by norm_num)⟩,
    fun j ↦ laneEquiv (Keccak.lane s (17 + j / 64)) ⟨j % 64, Nat.mod_lt _ (by norm_num)⟩)
  invFun p := Vector.ofFn fun i ↦ laneEquiv.symm fun b ↦
    if h : i.val < 17 then p.1 ⟨64 * i + b, by omega⟩ else p.2 ⟨64 * (i - 17) + b, by omega⟩
  left_inv s := by
    ext i hi
    simp only [Vector.getElem_ofFn]
    rw [Equiv.symm_apply_eq, ← lane_eq_getElem s i hi]
    funext b
    split_ifs with h
    · simp only [show (64 * i + b) / 64 = i by omega, show (64 * i + b) % 64 = b by omega]
    · simp only [show 17 + (64 * (i - 17) + b) / 64 = i by omega,
        show (64 * (i - 17) + b) % 64 = b by omega]
  right_inv p := by
    obtain ⟨x, z⟩ := p
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · simp only
      rw [lane_ofFn _ _ (by omega), Equiv.apply_symm_apply]
      split_ifs with h
      · congr 1
        ext
        simp only
        omega
      · exfalso
        simp only [not_lt] at h
        omega
    · simp only
      rw [lane_ofFn _ _ (by omega), Equiv.apply_symm_apply]
      split_ifs with h
      · exfalso
        simp only at h
        omega
      · congr 1
        ext
        simp only
        omega

end leanSphincs.QuantumBridge
