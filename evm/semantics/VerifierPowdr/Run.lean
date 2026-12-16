module

public import VerifierPowdr.Model
public import EvmSemantics.EVM.StepDeterminism
public import Statements.Evm

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics.EVM (Eval ExecutionResult step_deterministic)

/-- The top-level frame with call data and value of `c`. A STATICCALL-mode frame
(`static = true`) does not permit state mutation. -/
def initialFor (prog : Bridge.Program) (static : Bool) (c : Input) (g : Nat) : Frame :=
  { powdrInit prog.code g with executionEnv := { powdrEnv prog.code with
      calldata := ⟨c.data.toArray⟩, weiValue := liftW c.value, permitStateMutation := !static } }

abbrev initialIn := initialFor .solidity
abbrev initial := initialIn false
abbrev staticInitial := initialIn true

def ReturnsDataIn (static : Bool) (c : Input) (g : Nat) (out : Bytes) : Prop :=
  Eval (initialIn static c g) (.returned ⟨out.toArray⟩)

abbrev ReturnsData := ReturnsDataIn false
abbrev StaticReturnsData := ReturnsDataIn true

theorem init_rep {prog : Bridge.Program} (static : Bool) {c : Input} {g cap credit : Nat} (paid : credit + memCost cap ≤ g) :
    RepFor prog c cap 0 [] zero credit (initialFor prog static c g) := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, Nat.zero_le _,
    paid.trans (Nat.le_add_right g _), Nat.zero_le _⟩
  · change EvmSemantics.EVM.Precompile.isPrecompileWithConfig
      (powdrEnv []).precompileConfig .Cancun powdrAddress = false
    decide +kernel
  · intro i n
    change List.replicate n (0 : UInt8) = slice [] i n
    simp [slice]

theorem complete {prog : Bridge.Program} {e : Frame} {out : Bytes} (h : Executes (modelFor prog) out e)
    (calls : e.callStack = []) : Eval e (.returned ⟨out.toArray⟩) := by
  induction h with
  | last stop =>
    obtain ⟨f, mv, halt, output⟩ := stop
    refine .stepThen mv.step ?_
    rw [← output, ← EvmSemantics.EVM.State.toResult_returned f halt]
    exact .halted (by simp [halt]) (mv.calls.trans calls)
  | next mv _ ih => exact .stepThen mv.step (ih (mv.calls.trans calls))

theorem forward (sound : Sound model) {static : Bool} {c : Input} {g : Nat} {out : Bytes}
    (run : Returns image hashes c g out) : ReturnsDataIn static c g out := by
  obtain ⟨_, _, gas, run⟩ := run
  exact complete (simulate sound run (init_rep static gas)) rfl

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

theorem returned_unique {e : Frame} {a b : Bytes} (ha : Eval e (.returned ⟨a.toArray⟩))
    (hb : Eval e (.returned ⟨b.toArray⟩)) : a = b := by
  have h := ExecutionResult.returned.inj (deterministic ha hb)
  simpa using congrArg (fun x => x.data.toList) h

theorem unique {static : Bool} {c : Input} {g : Nat} {a b : Bytes}
    (ha : ReturnsDataIn static c g a) (hb : ReturnsDataIn static c g b) : a = b :=
  returned_unique ha hb

theorem equivalentIn (sound : Sound model) (static : Bool) (sig : Bytes) (p r m n : Wd)
    (hs : sig.length < 2^64) (g : Nat) (hg : 91194 ≤ g) (out : Bytes) :
    ReturnsDataIn static (abi sig p r m n) g out ↔ Returns image hashes (abi sig p r m n) g out := by
  have run := run_verify hashes sig p r m n hs g hg
  exact ⟨fun h => (unique h (forward sound run)).symm ▸ run, forward sound⟩

theorem equivalent (sound : Sound model) (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 91194 ≤ g) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image hashes (abi sig p r m n) g out :=
  equivalentIn sound false sig p r m n hs g hg out

theorem static_equivalent (sound : Sound model) (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 91194 ≤ g) (out : Bytes) :
    StaticReturnsData (abi sig p r m n) g out ↔ Returns image hashes (abi sig p r m n) g out :=
  equivalentIn sound true sig p r m n hs g hg out

end Comparison.Pw
