module

public import Comparison.Bridge
public import Comparison.Eth
public import Proof.Evm.Concrete

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm (Evm validJumpDestinations)

abbrev Frame := Evm fork Nat

def rawFor (pr : Bridge.Program) : ByteArray := ⟨pr.code.toArray⟩

abbrev raw := rawFor .solidity

def hashes : Hashes Id := { concrete with keccak256 := fun b =>
  (EthLib.Cryptography.Hash.Keccak.keccak256 ⟨b.toArray⟩).toList }

structure RepFor (pr : Bridge.Program) (c : Input) (cap pc : Nat) (xs : List Wd) (m : Mem)
    (credit : Nat) (e : Frame) : Prop where
  running : e.running = true
  error : e.error = none
  code : e.code = rawFor pr
  flags : e.validJumpDestinations = validJumpDestinations (rawFor pr)
  data : e.message.data = ⟨c.data.toArray⟩
  value : e.message.value = c.value
  pos : e.pc = pc
  stack : e.stack.val = xs
  reads : Reads m e.memory
  aligned : e.memory.size % 32 = 0
  bound : e.memory.size ≤ 32 * words cap
  paid : credit + memCost cap ≤ e.gas + memCost e.memory.size

/-- A verifier frame leaves the entire transaction state and substate, its
message and its executing code untouched. No static-mode premise is needed. -/
structure Isolated (e f : Frame) : Prop where
  state : f.state = e.state
  substate : f.substate = e.substate
  message : f.message = e.message
  code : f.code = e.code

theorem Isolated.trans {e f z : Frame} (h : Isolated e f) (k : Isolated f z) : Isolated e z :=
  ⟨k.state.trans h.state, k.substate.trans h.substate, k.message.trans h.message,
    k.code.trans h.code⟩

structure Move (e f : Frame) : Prop where
  running : e.running = true
  step : EthLib.Execution.Evm.step fork e = .ok (.next f)
  isolated : Isolated e f

def Finish (e : Frame) (out : Bytes) : Prop :=
  ∃ f, Move e f ∧ f.running = false ∧ f.error = none ∧ f.output.data.toList = out

def modelFor (pr : Bridge.Program) : Model Frame := ⟨hashes, RepFor pr, Move, Finish⟩

abbrev Rep := RepFor .solidity
abbrev model := modelFor .solidity

open EthLib.Execution.Evm (GasMeter MessageRunner runFrame step_decreases)

/-- The real loop ends in an isolated frame satisfying `post`, independently
of the message runner. -/
def IsolatedRun (post : Frame → Prop) (e : Frame) : Prop :=
  ∀ {g : Nat} (child : MessageRunner fork Nat g) (b : GasMeter.gasHeld e.gas ≤ g),
    ∃ f, runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) g child e b = .ok f ∧
      f.running = false ∧ Isolated e f ∧ post f

theorem Move.terminal {e f : Frame} {post : Frame → Prop} (mv : Move e f)
    (stop : f.running = false) (h : post f) : IsolatedRun post e := by
  intro g child b
  refine ⟨f, ?_, stop, mv.isolated, h⟩
  rw [runFrame_next mv.running mv.step, runFrame_stopped stop]

theorem Move.prepend {e f : Frame} {post : Frame → Prop} (mv : Move e f)
    (rest : IsolatedRun post f) : IsolatedRun post e := by
  intro g child b
  rw [runFrame_next mv.running mv.step]
  obtain ⟨z, hz, stopped, iso, done⟩ := rest child (Nat.le_trans
    (EthLib.Execution.Evm.gasHeld_le_of_measure_lt (show EthLib.Execution.Evm.measure f <
      EthLib.Execution.Evm.measure e from step_decreases fork mv.running mv.step)) b)
  exact ⟨z, hz, stopped, mv.isolated.trans iso, done⟩

end Comparison.Eth
