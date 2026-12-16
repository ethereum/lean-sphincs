module

public import Comparison.Simulation
public import Comparison.EthModel
public import Statements.Evm
public import EthLib.Execution.Evm.Call.MessageCall

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm (GasMeter Message MessageRunner Substate runFrame startFrame step_decreases)
open EthLib.Execution.State (TransactionState)

/-- A frame at the start of the verifier's code. The caller, depth, state, substate
and the static flag of the message are arbitrary. -/
structure StartFor (pr : Bridge.Program) (c : Input) (g : Nat) (e : Frame) : Prop where
  running : e.running = true
  error : e.error = none
  code : e.code = rawFor pr
  flags : e.validJumpDestinations = EthLib.Execution.Evm.validJumpDestinations (rawFor pr)
  data : e.message.data = ⟨c.data.toArray⟩
  value : e.message.value = c.value
  pc : e.pc = 0
  stack : e.stack.val = []
  memory : e.memory = .empty
  gas : g ≤ e.gas

abbrev Start := StartFor .solidity

theorem StartFor.rep {pr : Bridge.Program} {c : Input} {g cap credit : Nat} {e : Frame}
    (s : StartFor pr c g e) (paid : credit + memCost cap ≤ g) :
    RepFor pr c cap 0 [] zero credit e := by
  refine ⟨s.running, s.error, s.code, s.flags, s.data, s.value, s.pc, s.stack, ?_, ?_, ?_, ?_⟩
  · intro i n
    rw [s.memory]
    change List.replicate n (0 : UInt8) = slice [] i n
    simp [slice]
  · rw [s.memory]; rfl
  · rw [s.memory]; exact Nat.zero_le _
  · exact (paid.trans s.gas).trans (Nat.le_add_right _ _)

/-- The frame that `processMessage` starts for a message to the verifier's code. -/
theorem start_frame {pr : Bridge.Program} {c : Input} (m : Message fork) (st : TransactionState)
    (sub : Substate) (r : Nat) (code : m.code = rawFor pr) (data : m.data = ⟨c.data.toArray⟩)
    (value : m.value = c.value) :
    StartFor pr c m.gas (startFrame m st sub (GasMeter.start m.gas r)) :=
  ⟨rfl, rfl, code, by simp only [startFrame, code], data, value, rfl, rfl, rfl, Nat.le_refl _⟩

/-- `Eth.frame` with call data, value and static flag of the message. -/
def start (bs : Bytes) (static : Bool) (c : Input) (g : Nat) : Frame :=
  { frame bs g with
    message := { message bs g with data := ⟨c.data.toArray⟩, value := c.value, isStatic := static } }

abbrev initialIn := start runtime
abbrev initial := initialIn false
/-- The frame of a STATICCALL-mode message: its `isStatic` flag is set. -/
abbrev staticInitial := initialIn true

/-- Generic in the code, so that no jump table of the runtime is evaluated. -/
private theorem start_flags (bs : Bytes) (static : Bool) (c : Input) (g : Nat) :
    (start bs static c g).validJumpDestinations =
      EthLib.Execution.Evm.validJumpDestinations ⟨bs.toArray⟩ := rfl

theorem start_for (pr : Bridge.Program) (static : Bool) (c : Input) (g : Nat) :
    StartFor pr c g (start pr.code static c g) :=
  ⟨rfl, rfl, rfl, start_flags pr.code static c g, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem start_initial (static : Bool) (c : Input) (g : Nat) : Start c g (initialIn static c g) :=
  start_for .solidity static c g

theorem init_rep (static : Bool) {c : Input} {g cap credit : Nat} (paid : credit + memCost cap ≤ g) :
    Rep c cap 0 [] zero credit (initialIn static c g) :=
  (start_initial static c g).rep paid

def ReturnsFor (bs : Bytes) (static : Bool) (c : Input) (g : Nat) (out : Bytes) : Prop :=
  ∀ child : MessageRunner fork Nat g, ∃ f : Frame,
    runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) g child
      (start bs static c g) (le_refl g) = .ok f ∧
    f.running = false ∧ f.error = none ∧ f.output.data.toList = out

abbrev ReturnsDataIn := ReturnsFor runtime

abbrev ReturnsData := ReturnsDataIn false
abbrev StaticReturnsData := ReturnsDataIn true

/-- A simulated normal exit preserves the whole state, substate, message and code. -/
theorem complete_isolated {pr : Bridge.Program} {e : Frame} {out : Bytes}
    (h : Executes (modelFor pr) out e) :
    IsolatedRun (fun f => f.error = none ∧ f.output.data.toList = out) e := by
  induction h with
  | last stop =>
    obtain ⟨f, mv, halted, done⟩ := stop
    exact Move.terminal mv halted done
  | next mv _ ih => exact Move.prepend mv ih

/-- A simulated run halts normally in `runFrame`, for any bound and any runner of messages. -/
theorem complete {pr : Bridge.Program} {e : Frame} {out : Bytes} (h : Executes (modelFor pr) out e)
    {bound : Nat} (child : MessageRunner fork Nat bound) (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ f : Frame, runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound child e b = .ok f ∧
      f.running = false ∧ f.error = none ∧ f.output.data.toList = out := by
  obtain ⟨f, hf, halted, _, done⟩ := complete_isolated h child b
  exact ⟨f, hf, halted, done⟩

theorem execute (sound : Sound model) {c : Input} {g : Nat} {out : Bytes} {e : Frame}
    (run : Returns image hashes c g out) (s : Start c g e) : Executes model out e := by
  obtain ⟨_, _, paid, run⟩ := run
  exact simulate sound run (s.rep paid)

theorem runs (sound : Sound model) {c : Input} {g : Nat} {out : Bytes} {e : Frame}
    (run : Returns image hashes c g out) (s : Start c g e)
    {bound : Nat} (child : MessageRunner fork Nat bound) (b : GasMeter.gasHeld e.gas ≤ bound) :
    ∃ f : Frame, runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) bound child e b = .ok f ∧
      f.running = false ∧ f.error = none ∧ f.output.data.toList = out :=
  complete (execute sound run s) child b

theorem forward (sound : Sound model) {static : Bool} {c : Input} {g : Nat} {out : Bytes}
    (run : Returns image hashes c g out) : ReturnsDataIn static c g out :=
  fun child => runs sound run (start_initial static c g) child (le_refl g)

theorem unique {bs : Bytes} {static : Bool} {c : Input} {g : Nat} {a b : Bytes}
    (ha : ReturnsFor bs static c g a) (hb : ReturnsFor bs static c g b) : a = b := by
  let child : MessageRunner fork Nat g := fun _ _ _ => .error .outOfGas
  obtain ⟨f, hf, _, _, ea⟩ := ha child
  obtain ⟨f', hf', _, _, eb⟩ := hb child
  rw [hf] at hf'
  cases hf'
  exact ea.symm.trans eb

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

end Comparison.Eth
