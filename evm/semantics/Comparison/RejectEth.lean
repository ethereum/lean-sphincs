module

public import Comparison.EthSound

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm (GasMeter MessageRunner runFrame step_decreases memoryExtend revertStep
  returnStep)

/-- The frame stops with the revert error, no output and at least `reserve` gas left. -/
def Reverted (reserve : Nat) (e : Frame) : Prop :=
  ∃ f, Move e f ∧ f.running = false ∧ f.error = some .revert ∧ f.output.data.toList = [] ∧
    reserve ≤ f.gas

/-- `REVERT(0, 0)` keeps the credit of `Rep` as gas. -/
theorem revert {pr : Bridge.Program} {c : Input} {cap pc g : Nat} {xs : List Wd} {m : Mem} {e : Frame}
    (atpc : At pr.code pc [253]) (hrep : RepFor pr c cap pc (0 :: 0 :: xs) m g e) :
    Reverted g e := by
  obtain ⟨k, gas, p, hrun, -, left⟩ := Memory.return_run hrep.stack hrep.aligned hrep.bound
    hrep.paid (.inl rfl)
  have hrev : revertStep e = .ok { e with
      stack := ⟨xs, p⟩, gas := gas, memory := memoryExtend e.memory k, running := false,
      output := EthLib.Execution.Evm.memoryReadBytes (memoryExtend e.memory k) 0 0,
      error := some .revert } := by
    change (do let evm ← returnStep e; pure { evm with error := some .revert }) = _
    rw [hrun]
    rfl
  have empty : (EthLib.Execution.Evm.memoryReadBytes (memoryExtend e.memory k) 0 0).data.toList =
      [] := by
    rw [Reads.readBytes (Reads.extend hrep.reads k) (.inl rfl)]
    simpa [slice] using hrep.reads 0 0
  exact ⟨_, ⟨hrep.running, dispatch (op := .revert) (run := revertStep) hrep.code hrep.pos
    atpc rfl rfl hrev, ⟨rfl, rfl, rfl, rfl⟩⟩, rfl, rfl, empty, left⟩

private theorem preserve {c : Input} {pc credit reserve : Nat} {st : List Wd} {m : Mem} {e : Frame}
    (run : Rejects hashes c pc st m credit) (init : Rep c 950 pc st m (credit + reserve) e) :
    Halts model (Reverted reserve) e := by
  induction run generalizing e with
  | branch body exit dest paid _ ih =>
    refine block_run sound Halts.next body (by omega) init ?_
    intro f pos loc next hf
    rw [exit] at loc
    obtain ⟨_, mv, rep'⟩ := sound.branch loc dest (by omega) hf
    rw [next] at rep'
    exact .next mv (ih (sound.weaken (by omega) rep'))
  | revert body exit paid =>
    refine block_run sound Halts.next body (by omega) init ?_
    intro f pos loc _ hf
    rw [exit] at loc
    exact .last (revert (pr := .solidity) loc (sound.weaken (by omega) hf))

theorem complete_revert {pr : Bridge.Program} {reserve : Nat} {e : Frame}
    (exec : Halts (modelFor pr) (Reverted reserve) e)
    {g : Nat} (child : MessageRunner fork Nat g) (b : GasMeter.gasHeld e.gas ≤ g) :
    ∃ f : Frame, runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) g child e b = .ok f ∧
      f.running = false ∧ f.error = some .revert ∧ f.output.data.toList = [] ∧ reserve ≤ f.gas ∧
      Isolated e f := by
  obtain ⟨f, hf, halted, iso, err, output, left⟩ := halts_isolated
    (post := fun f => f.error = some .revert ∧ f.output.data.toList = [] ∧ reserve ≤ f.gas)
    exec child b
  exact ⟨f, hf, halted, err, output, left, iso⟩

/-- A local rejection is an empty REVERT of EthLib's interpreter from every frame related to the
start of the code. The credit bounds the gas spent: at least `reserve` is left on the meter. -/
theorem refund_reject {c : Input} {credit reserve : Nat} {e : Frame}
    (run : Rejects hashes c 0 [] zero credit) (init : Rep c 950 0 [] zero (credit + reserve) e)
    {g : Nat} (child : MessageRunner fork Nat g) (b : GasMeter.gasHeld e.gas ≤ g) :
    ∃ f : Frame, runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) g child e b = .ok f ∧
      f.running = false ∧ f.error = some .revert ∧ f.output.data.toList = [] ∧ reserve ≤ f.gas ∧
      Isolated e f :=
  complete_revert (preserve run init) child b

end Comparison.Eth

/-- info: 'Comparison.Eth.refund_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Eth.refund_reject
