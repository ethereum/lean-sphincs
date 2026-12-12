module

public import VerifierPowdr.Model
public import EvmSemantics.EVM.StepDeterminism
public import Statements.Evm

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics.EVM (Eval ExecutionResult step_deterministic)

def initial (c : Input) (g : Nat) : Frame :=
  { powdrInit runtime g with executionEnv :=
      { powdrEnv runtime with calldata := ⟨c.data.toArray⟩, weiValue := liftW c.value } }

def ReturnsData (c : Input) (g : Nat) (out : Bytes) : Prop :=
  Eval (initial c g) (.returned ⟨out.toArray⟩)

private theorem complete {e : Frame} {out : Bytes} (h : Executes model out e) :
    Eval e (.returned ⟨out.toArray⟩) := by
  induction h with
  | last stop =>
    obtain ⟨f, st, halt, calls, output⟩ := stop
    refine .stepThen st ?_
    rw [← output, ← EvmSemantics.EVM.State.toResult_returned f halt]
    exact .halted (by simp [halt]) calls
  | next mv _ ih => exact .stepThen mv ih

theorem forward (sound : Sound model) {c : Input} {g : Nat} {out : Bytes}
    (run : Returns image hashes c g out) : ReturnsData c g out := by
  obtain ⟨cap, credit, gas, run⟩ := run
  have init : Rep c cap 0 [] zero credit (initial c g) := by
    refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Nat.zero_le _,
      gas.trans (Nat.le_add_right g _), Nat.zero_le _⟩
    · change EvmSemantics.EVM.Precompile.isPrecompileWithConfig
        (powdrEnv []).precompileConfig .Cancun powdrAddress = false
      decide +kernel
    · intro i n
      change List.replicate n (0 : UInt8) = slice [] i n
      simp [slice]
  exact complete (simulate sound run init)

theorem deterministic {e : Frame} {a b : ExecutionResult} (ha : Eval e a) (hb : Eval e b) : a = b := by
  induction ha generalizing b with
  | halted h cs =>
    cases hb with
    | halted => rfl
    | stepThen step _ => exact (step.not_from_done h cs).elim
  | stepThen step _ ih =>
    cases hb with
    | halted h cs => exact (step.not_from_done h cs).elim
    | stepThen step' rest =>
      cases step_deterministic step step'
      exact ih rest

theorem unique {c : Input} {g : Nat} {a b : Bytes} (ha : ReturnsData c g a) (hb : ReturnsData c g b) :
    a = b := by
  have h := ExecutionResult.returned.inj (deterministic ha hb)
  simpa using congrArg (fun x => x.data.toList) h

theorem equivalent (sound : Sound model) (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 407000 ≤ g) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image hashes (abi sig p r m n) g out := by
  have run := run_verify hashes sig p r m n hs g hg
  exact ⟨fun h => (unique h (forward sound run)).symm ▸ run, forward sound⟩

end Comparison.Pw
