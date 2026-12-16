import VerifierVerity.Rules

/-!
# The price of memory in EvmYul

EvmYul charges the growth of the active words through `memoryExpansionCost` before the
instruction's own cost `C'`. A frame whose active words are within `words cap` can always pay a
growth for a range that fits in `cap` out of the credit that `Rep` keeps, and keeps that credit.
-/

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256)
open EvmYul.EVM (Cₘ C' memoryExpansionCost)

theorem ofNat_toNat {n : Nat} (h : n < 2^256) : (UInt256.ofNat n).toNat = n := by
  change (BitVec.ofNat 256 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem cm_le {a b : UInt256} (h : a.toNat ≤ b.toNat) : Cₘ a ≤ Cₘ b := by
  simp only [Cₘ, GasConstants.Gmemory, Cₘ.QuadraticCeofficient]
  have := Nat.div_le_div_right (c := 512) (Nat.mul_le_mul h h)
  omega

theorem cm_memCost {a : UInt256} {cap : Nat} (h : a.toNat ≤ words cap) : Cₘ a ≤ memCost cap := by
  simp only [Cₘ, memCost, sq, GasConstants.Gmemory, Cₘ.QuadraticCeofficient]
  have := Nat.div_le_div_right (c := 512) (Nat.mul_le_mul h h)
  omega

/-- The active words after touching `[x, x+n)`, as EvmYul computes them. -/
abbrev after (aw : UInt256) (x n : Nat) : UInt256 := .ofNat (EvmYul.MachineState.M aw.toNat x n)

theorem after_bounds {aw : UInt256} {cap x n : Nat} (bound : aw.toNat ≤ words cap)
    (small : cap < 2^32) (fits : n = 0 ∨ x + n ≤ cap) :
    aw.toNat ≤ (after aw x n).toNat ∧ (after aw x n).toNat ≤ words cap := by
  unfold after
  by_cases hn : n = 0
  · subst hn
    rw [show EvmYul.MachineState.M aw.toNat x 0 = aw.toNat from rfl,
      ofNat_toNat (n := aw.toNat) aw.toBitVec.isLt]
    exact ⟨le_rfl, bound⟩
  · have hfit := fits.resolve_left hn
    have hm : EvmYul.MachineState.M aw.toNat x n = max aw.toNat ((x + n + 31) / 32) := by
      unfold EvmYul.MachineState.M
      split
      · contradiction
      · rfl
    unfold words at bound
    rw [hm, ofNat_toNat (by simp only [Nat.max_def]; split <;> omega)]
    simp only [Nat.max_def, words]
    split <;> omega

theorem Active.expand {m : Mem} {aw : UInt256} {cap x n : Nat} (h : Active m aw)
    (bound : aw.toNat ≤ words cap) (small : cap < 2^32) (fits : n = 0 ∨ x + n ≤ cap) :
    Active m (after aw x n) := by
  have := (after_bounds bound small fits).1
  exact fun i hi => h i (by omega)

theorem Active.write {m : Mem} {aw : UInt256} {cap x n : Nat} {d : Bytes} (h : Active m aw)
    (bound : aw.toNat ≤ words cap) (small : cap < 2^32) (fits : x + n ≤ cap) (hn : n ≠ 0) :
    Active (Evm.write m x n d) (after aw x n) := by
  intro i hi
  have below : x + n ≤ i := by
    have hm : EvmYul.MachineState.M aw.toNat x n = max aw.toNat ((x + n + 31) / 32) := by
      unfold EvmYul.MachineState.M
      split
      · contradiction
      · rfl
    unfold after at hi
    unfold words at bound
    rw [hm, ofNat_toNat (by omega)] at hi
    omega
  rw [Evm.write, ite_eq_left (by simp [below])]
  exact h.expand bound small (.inr fits) i hi

/-- The gas of one range of memory and a base fee, out of `Rep`'s credit. -/
theorem charge {aw : UInt256} {gas cap credit base x n : Nat} (bound : aw.toNat ≤ words cap)
    (small : cap < 2^32) (paid : credit + memCost cap ≤ gas + Cₘ aw)
    (fits : n = 0 ∨ x + n ≤ cap) (base_le : base ≤ credit) :
    (Cₘ (after aw x n) - Cₘ aw) + base ≤ gas ∧ (after aw x n).toNat ≤ words cap ∧
      credit - base + memCost cap ≤ gas - (Cₘ (after aw x n) - Cₘ aw) - base + Cₘ (after aw x n) := by
  obtain ⟨lo, hi⟩ := after_bounds bound small fits
  have m1 := cm_le lo
  have m2 := cm_memCost hi
  exact ⟨by omega, hi, by omega⟩

variable {e : Frame} {a b n : Wd} {rest : List UInt256}

theorem exp_keccak (h : e.stack = liftW a :: liftW b :: rest) :
    memoryExpansionCost e .KECCAK256 = Cₘ (after e.activeWords a.toNat b.toNat) - Cₘ e.activeWords := by
  simp [memoryExpansionCost, memoryExpansionCost.μᵢ', h]

theorem exp_return (h : e.stack = liftW a :: liftW b :: rest) :
    memoryExpansionCost e .RETURN = Cₘ (after e.activeWords a.toNat b.toNat) - Cₘ e.activeWords := by
  simp [memoryExpansionCost, memoryExpansionCost.μᵢ', h]

theorem exp_mstore (h : e.stack = liftW a :: liftW b :: rest) :
    memoryExpansionCost e .MSTORE = Cₘ (after e.activeWords a.toNat 32) - Cₘ e.activeWords := by
  simp [memoryExpansionCost, memoryExpansionCost.μᵢ', h]

theorem exp_calldatacopy (h : e.stack = liftW a :: liftW b :: liftW n :: rest) :
    memoryExpansionCost e .CALLDATACOPY =
      Cₘ (after e.activeWords a.toNat n.toNat) - Cₘ e.activeWords := by
  simp [memoryExpansionCost, memoryExpansionCost.μᵢ', h]

theorem cost_keccak (h : e.stack = liftW a :: liftW b :: rest) :
    C' e .KECCAK256 = 30 + 6 * words b.toNat := by
  simp [C', h, EvmYul.EVM.Ckeccak256Pure, words, GasConstants.Gkeccak256,
    GasConstants.Gkeccak256word]

theorem cost_return (e : Frame) : C' e .RETURN = 0 := by
  simp [C', EvmYul.EVM.InstructionGasGroups.Wcopy,
    EvmYul.EVM.InstructionGasGroups.Wextaccount, EvmYul.EVM.InstructionGasGroups.Wzero, GasConstants.Gzero]

theorem cost_mstore (e : Frame) : C' e .MSTORE = 3 := by
  simp [C', EvmYul.EVM.InstructionGasGroups.Wcopy,
    EvmYul.EVM.InstructionGasGroups.Wextaccount, EvmYul.EVM.InstructionGasGroups.Wzero,
    EvmYul.EVM.InstructionGasGroups.Wbase, EvmYul.EVM.InstructionGasGroups.Wverylow, GasConstants.Gverylow]

theorem cost_calldataload (e : Frame) : C' e .CALLDATALOAD = 3 := by
  simp [C', EvmYul.EVM.InstructionGasGroups.Wcopy,
    EvmYul.EVM.InstructionGasGroups.Wextaccount, EvmYul.EVM.InstructionGasGroups.Wzero,
    EvmYul.EVM.InstructionGasGroups.Wbase, EvmYul.EVM.InstructionGasGroups.Wverylow, GasConstants.Gverylow]

theorem cost_calldatacopy (h : e.stack = liftW a :: liftW b :: liftW n :: rest) :
    C' e .CALLDATACOPY = 3 + 3 * words n.toNat := by
  simp [C', h, words, EvmYul.EVM.InstructionGasGroups.Wcopy, EvmYul.EVM.CcopyPure,
    GasConstants.Gverylow, GasConstants.Gcopy]

end Comparison.Ve
