module

public import Comparison.Probe

@[expose] public section
namespace Comparison.Eth.Harness.Probe
open leanSphincs.Evm
open EthLib.Base (U256)
open EthLib.Execution.Evm (STACK_LIMIT)

/-- The compiler leaves `second, first, continuation, ok` on the stack.
DUP2 SUB computes `used` without charging these two opcodes to the interval. -/
theorem delta (m : ByteArray) (g : Nat) (first second cont ok : U256) (rest : List U256)
    (gas : 6 ≤ g) (room : rest.length + 8 ≤ 1024) :
    Block m gasDelta g (second :: first :: cont :: ok :: rest) (g - 6)
      ((first - second) :: first :: cont :: ok :: rest) := by
  rw [show gasDelta = [0x81, 0x03] by decide, show g - 6 = g - 3 - 3 by omega]
  refine .cons (dup (x := first) 1 rfl (by omega) ?_ rfl)
    (.cons (binary .sub EthLib.Execution.Evm.sub rfl rfl (by omega)) .nil)
  simp only [List.length_cons, STACK_LIMIT]
  omega

end Comparison.Eth.Harness.Probe

namespace Comparison.Eth.Harness
open leanSphincs leanSphincs.Evm
open EthLib.Base (U256)
open EthLib.Execution.Evm (GasMeter runFrame step_decreases)
open Nested (nested decision budget)

/-- The caller runs from the first GAS through the subtraction. `used` is the
word actually left on top of its stack. The second reading precedes the final
two instructions, which cost six gas and are outside the measured interval. -/
theorem used_for {pr : Bridge.Program} {start : Nat} {c : Input} {cd aw cont : U256}
    {rest : List U256} {e : Frame} (p : EntryFor pr start c cd aw cont rest e)
    (suffix : Probe.Region e.code (start + gasWindow.length) gasDelta)
    {bound : Nat} (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ (last : Frame) (charge first : U256),
      Probe.Trace e (gasWindow ++ gasDelta) last ∧ last.running = true ∧
      last.pc = start + 17 ∧
      last.stack.val = charge :: first :: cont :: (if decision pr c = some true then 1 else 0) :: rest ∧
      first.toNat = e.gas - 2 ∧ last.gas + 6 ≤ first.toNat ∧
      charge.toNat = first.toNat - (last.gas + 6) ∧ charge.toNat ≤ budget pr + 136 ∧
      (∃ f, Receipt pr c cd aw cont rest e f charge.toNat ∧ Probe.Trace f gasDelta last) ∧
      ∃ b', runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) e b =
        runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) last b' := by
  obtain ⟨f, first, second, amount, tr, running, code, pc, stack, h₁, h₂, le, diff, cost, enough, receipt⟩ :=
    probe p
  have bytes : Probe.Region f.code f.pc gasDelta := by rw [code, pc]; exact suffix
  obtain ⟨_, sub⟩ := (Probe.delta f.memory f.gas first second cont _ rest enough p.space).run
    running bytes stack
  have trace := tr.append sub
  have measured : (first - second).toNat = amount :=
    (BitVec.toNat_sub_of_le (BitVec.le_def.mpr le)).trans diff
  refine ⟨_, first - second, first, trace, running, ?_, rfl, h₁, ?_, ?_, measured.le.trans cost,
    ⟨f, measured.symm ▸ receipt, sub⟩, trace.loop b⟩
  · change f.pc + gasDelta.length = _
    rw [pc]; rfl
  · change f.gas - 6 + 6 ≤ first.toNat
    omega
  · change (first - second).toNat = first.toNat - (f.gas - 6 + 6)
    omega

theorem used {c : Input} {cd aw cont : U256} {rest : List U256} {e : Frame}
    (p : Entry c cd aw cont rest e)
    (suffix : Probe.Region e.code (gasWindowPC + gasWindow.length) gasDelta)
    {bound : Nat} (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ (last : Frame) (charge first : U256),
      Probe.Trace e (gasWindow ++ gasDelta) last ∧ last.running = true ∧
      last.pc = gasWindowPC + 17 ∧
      last.stack.val = charge :: first :: cont :: (if evmResult c = some true then 1 else 0) :: rest ∧
      first.toNat = e.gas - 2 ∧ last.gas + 6 ≤ first.toNat ∧
      charge.toNat = first.toNat - (last.gas + 6) ∧ charge.toNat ≤ 91330 ∧
      ∃ b', runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) e b =
        runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) last b' := by
  obtain ⟨last, charge, first, tr, live, pc, st, a, d, eq, gas, _, loop⟩ := used_for p suffix b
  exact ⟨last, charge, first, tr, live, pc, st, a, d, eq, gas, loop⟩

/-- The Geas gas sample, at any PC with the compiled 17-byte sequence.
The two GAS readings measure 136 plus the child's net charge. The first
GAS and the final DUP2/SUB cost eight more outside that interval. -/
theorem geas_used {start : Nat} {c : Input} {cd aw cont : U256} {rest : List U256} {e : Frame}
    (p : EntryFor .geas start c cd aw cont rest e)
    (suffix : Probe.Region e.code (start + gasWindow.length) gasDelta)
    {bound : Nat} (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ (last : Frame) (charge first : U256),
      Probe.Trace e (gasWindow ++ gasDelta) last ∧ last.running = true ∧
      last.pc = start + 17 ∧
      last.stack.val = charge :: first :: cont :: (if geasDecision c = some true then 1 else 0) :: rest ∧
      first.toNat = e.gas - 2 ∧ charge.toNat = first.toNat - (last.gas + 6) ∧
      charge.toNat ≤ 76688 ∧ e.gas = last.gas + charge.toNat + 8 ∧
      (∃ f, Receipt .geas c cd aw cont rest e f charge.toNat ∧ Probe.Trace f gasDelta last) ∧
      ∃ b', runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) e b =
        runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound (nested bound) last b' := by
  obtain ⟨last, charge, first, tr, live, pc, st, a, d, eq, gas, receipt, loop⟩ := used_for p suffix b
  exact ⟨last, charge, first, tr, live, pc, st, a, eq, gas, by omega, receipt, loop⟩

end Comparison.Eth.Harness
