module

public import VerifierPowdr.Model

/-!
# The price of memory in powdr's semantics

The growth of the active words for one range that fits in `cap`, from active words within
`words cap`, stays within `words cap` and is paid out of the credit that `RepFor` keeps.
-/

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics (UInt256 MachineState)

theorem memCost_mono {a b : Nat} (h : a ≤ b) : MachineState.memCost a ≤ MachineState.memCost b := by
  unfold MachineState.memCost
  have := Nat.div_le_div_right (c := 512) (Nat.pow_le_pow_left h 2)
  omega

theorem memCost_words (n : Nat) : memCost n = MachineState.memCost (words n) := rfl

/-- The active words after touching `[x, x+n)` within `cap`. -/
theorem after_fits {curr cap x n : Nat} (bound : curr ≤ words cap) (fits : n = 0 ∨ x + n ≤ cap) :
    curr ≤ MachineState.activeWordsAfter curr x n ∧
      MachineState.activeWordsAfter curr x n ≤ words cap := by
  unfold MachineState.activeWordsAfter
  split
  · exact ⟨le_rfl, bound⟩
  · have := fits.resolve_left ‹_›
    simp only [Nat.max_def]
    split
    · unfold words at *; omega
    · omega

theorem after_lt {curr x n : Nat} (hc : curr < 2^256) (hx : x < 2^256) (hn : n < 2^256) :
    MachineState.activeWordsAfter curr x n < 2^256 := by
  unfold MachineState.activeWordsAfter
  split
  · exact hc
  · simp only [Nat.max_def]
    split <;> omega

/-- The gas of one range of memory, out of `RepFor`'s credit. -/
theorem expand {curr gas cap credit base x n : Nat} (hc : curr < 2^256) (hx : x < 2^256)
    (hn : n < 2^256) (bound : curr ≤ words cap)
    (paid : credit + memCost cap ≤ gas + MachineState.memCost curr)
    (fits : n = 0 ∨ x + n ≤ cap) (base_le : base ≤ credit) :
    base + MachineState.memExpansionDelta curr x n ≤ gas ∧
      (UInt256.ofNat (MachineState.activeWordsAfter curr x n)).toNat ≤ words cap ∧
      credit - base + memCost cap ≤ gas - (base + MachineState.memExpansionDelta curr x n) +
        MachineState.memCost (UInt256.ofNat (MachineState.activeWordsAfter curr x n)).toNat := by
  obtain ⟨lo, hi⟩ := after_fits bound fits
  have lt := after_lt hc hx hn
  have eq : (UInt256.ofNat (MachineState.activeWordsAfter curr x n)).toNat =
      MachineState.activeWordsAfter curr x n := Nat.mod_eq_of_lt lt
  rw [eq]
  have m1 := memCost_mono lo
  have m2 := memCost_mono hi
  rw [← memCost_words] at m2
  unfold MachineState.memExpansionDelta
  refine ⟨by omega, hi, by omega⟩

end Comparison.Pw
