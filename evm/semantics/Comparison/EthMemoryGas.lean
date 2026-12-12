module

public import Comparison.EthModel

/-!
# The price of memory in EthLib

The growth of memory in EthLib, `extendMemory`, pays the difference of `memCost` between the
new size and the old one. A frame whose memory size is a multiple of 32 and at most the words of
`cap` can always pay a growth that stays within `cap` out of the credit that `Rep` keeps.
-/

@[expose] public section
namespace Comparison.Eth.Memory
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm

theorem ceil32_eq (n : Nat) : ceil32 n = 32 * words n := by
  unfold ceil32 words WORD_BYTES
  split <;> omega

theorem wordCount_eq (n : Nat) : wordCount n = words n := by
  unfold wordCount
  rw [ceil32_eq]
  unfold WORD_BYTES
  omega

theorem memoryGasCost_eq (n : Nat) : memoryGasCost n = memCost n := by
  simp only [memoryGasCost, memCost, GasCosts.MEMORY_PER_WORD, wordCount_eq]
  omega

theorem memCost_mono {a b : Nat} (h : words a ≤ words b) : memCost a ≤ memCost b := by
  unfold memCost
  have := Nat.div_le_div_right (c := 512) (Nat.pow_le_pow_left h 2)
  omega

theorem toNat_eq_zero {N : Wd} : N.toNat = 0 ↔ N = 0 := by
  rw [BitVec.toNat_eq]
  simp

/-- The growth of memory for one range that fits in `cap`, from a size that is whole words
within `cap`. -/
theorem extend_one {size cap : Nat} {A N : Wd}
    (aligned : size % 32 = 0) (bound : size ≤ 32 * words cap)
    (fits : N.toNat = 0 ∨ A.toNat + N.toNat ≤ cap) :
    (extendMemory size [(A, N)]).cost + memCost size =
        memCost (size + (extendMemory size [(A, N)]).expandBy) ∧
      memCost (size + (extendMemory size [(A, N)]).expandBy) ≤ memCost cap ∧
      (size + (extendMemory size [(A, N)]).expandBy) % 32 = 0 ∧
      size + (extendMemory size [(A, N)]).expandBy ≤ 32 * words cap ∧
      (N.toNat = 0 ∨ A.toNat + N.toNat ≤ size + (extendMemory size [(A, N)]).expandBy) := by
  have hs : ceil32 size = size := by
    rw [ceil32_eq]
    unfold words
    omega
  have wcap : words size ≤ words cap := by unfold words at bound ⊢; omega
  unfold extendMemory
  by_cases hN : N = 0
  · simp only [hN, ite_true, extendMemory, Nat.add_zero, Nat.zero_add]
    exact ⟨by simp, memCost_mono wcap, aligned, bound, .inl rfl⟩
  have hN' : N.toNat ≠ 0 := fun h => hN (toNat_eq_zero.mp h)
  have hfit : A.toNat + N.toNat ≤ cap := fits.resolve_left hN'
  have wA : words (A.toNat + N.toNat) ≤ words cap := by unfold words; omega
  simp only [hN, ite_false]
  rw [hs, ceil32_eq]
  split
  · rename_i hle
    simp only [extendMemory, Nat.add_zero, Nat.zero_add]
    refine ⟨by simp, memCost_mono wcap, aligned, bound, .inr ?_⟩
    have : A.toNat + N.toNat ≤ 32 * words (A.toNat + N.toNat) := by unfold words; omega
    omega
  · rename_i hlt
    simp only [extendMemory, Nat.add_zero, memoryGasCost_eq]
    have hw : words size ≤ words (A.toNat + N.toNat) := by unfold words at hlt ⊢; omega
    have hsz : size + (32 * words (A.toNat + N.toNat) - size) = 32 * words (A.toNat + N.toNat) := by
      omega
    have hc : words (32 * words (A.toNat + N.toNat)) = words (A.toNat + N.toNat) := by
      unfold words; omega
    rw [hsz]
    have mono := memCost_mono (a := size) (b := 32 * words (A.toNat + N.toNat)) (by rw [hc]; exact hw)
    refine ⟨by omega, memCost_mono (by rw [hc]; exact wA), by omega, by omega, .inr ?_⟩
    unfold words
    omega

/-- A charge of `base` and of the growth of memory for one range that fits in `cap`. -/
theorem charge_memory {e : Frame} {cap credit base : Nat} {A N : Wd}
    (aligned : e.memory.size % 32 = 0) (bound : e.memory.size ≤ 32 * words cap)
    (paid : credit + memCost cap ≤ e.gas + memCost e.memory.size)
    (fits : N.toNat = 0 ∨ A.toNat + N.toNat ≤ cap) (base_le : base ≤ credit) :
    ∃ k gas, chargeGasAndMemory e base [(A, N)] =
        .ok { e with gas := gas, memory := memoryExtend e.memory k } ∧
      credit - base + memCost cap ≤ gas + memCost (e.memory.size + k) ∧
      (e.memory.size + k) % 32 = 0 ∧ e.memory.size + k ≤ 32 * words cap ∧
      (N.toNat = 0 ∨ A.toNat + N.toNat ≤ e.memory.size + k) := by
  obtain ⟨hcost, hcap, hal, hb, hfit⟩ := extend_one (A := A) aligned bound fits
  refine ⟨_, e.gas - (base + (extendMemory e.memory.size [(A, N)]).cost), ?_,
    by omega, hal, hb, hfit⟩
  have : ¬ e.gas < base + (extendMemory e.memory.size [(A, N)]).cost := by omega
  simp only [chargeGasAndMemory, chargeGas, GasMeter.charge, this, ite_false]
  rfl

end Comparison.Eth.Memory
