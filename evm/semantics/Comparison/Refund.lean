module

public import Comparison.EthSound

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm (GasMeter MessageRunner runFrame step_decreases)

private def Paid (out : Bytes) (reserve : Nat) (e : Frame) : Prop :=
  ∃ f, Move e f ∧ f.running = false ∧ f.error = none ∧ f.output.data.toList = out ∧ reserve ≤ f.gas

private theorem preserve {c : Input} {out : Bytes} {cap pc credit reserve : Nat} {e : Frame}
    {st : List Wd} {m : Mem} (run : Runs program hashes c cap out pc st m credit)
    (init : Rep c cap pc st m (credit + reserve) e) : Halts model (Paid out reserve) e := by
  induction run generalizing e with
  | jump body exit dest paid _ ih =>
    refine block_run sound Halts.next body (by omega) init ?_
    intro f pos loc _ hf
    rw [exit] at loc
    obtain ⟨_, mv, rep'⟩ := sound.jump loc dest (by omega) hf
    exact .next mv (ih (sound.weaken (by omega) rep'))
  | branch body exit dest paid _ ih =>
    refine block_run sound Halts.next body (by omega) init ?_
    intro f pos loc next hf
    rw [exit] at loc
    obtain ⟨_, mv, rep'⟩ := sound.branch loc dest (by omega) hf
    rw [next] at rep'
    exact .next mv (ih (sound.weaken (by omega) rep'))
  | ret body exit fits paid res =>
    refine block_run sound Halts.next body (by omega) init ?_
    intro f pos loc _ hf
    rw [exit] at loc
    rw [← res]
    exact .last (ret_paid loc fits (sound.weaken (by omega) hf))

/-- The credit is an upper bound on gas *spent*, even if the caller forwards more.
The postcondition is on the interpreter's final meter, not a local gas estimate. -/
theorem refund {c : Input} {out : Bytes} {cap credit reserve : Nat} {e : Frame}
    (run : Runs program hashes c cap out 0 [] zero credit)
    (init : Rep c cap 0 [] zero (credit + reserve) e) {g : Nat}
    (child : MessageRunner fork Nat g) (b : GasMeter.gasHeld e.gas ≤ g) :
    ∃ f : Frame, runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) g child e b = .ok f ∧
      f.running = false ∧ f.error = none ∧ f.output.data.toList = out ∧ reserve ≤ f.gas := by
  have exec := preserve run init
  clear run init
  induction exec with
  | last stop =>
    obtain ⟨f, ⟨running, step⟩, halted, err, output, left⟩ := stop
    refine ⟨f, ?_, halted, err, output, left⟩
    rw [runFrame_next running step, runFrame_stopped halted]
  | next mv _ ih =>
    obtain ⟨running, step⟩ := mv
    rw [runFrame_next running step]
    exact ih _

end Comparison.Eth
