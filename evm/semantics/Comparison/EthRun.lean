module

public import Comparison.Simulation
public import Comparison.EthModel
public import Statements.Evm

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm (GasMeter MessageRunner runFrame step_decreases)

def start (bs : Bytes) (c : Input) (g : Nat) : Frame :=
  { frame bs g with message := { message bs g with data := ⟨c.data.toArray⟩, value := c.value } }

abbrev initial := start runtime

private theorem start_flags (bs : Bytes) (c : Input) (g : Nat) :
    (start bs c g).validJumpDestinations =
      EthLib.Execution.Evm.validJumpDestinations ⟨bs.toArray⟩ := rfl

def ReturnsData (c : Input) (g : Nat) (out : Bytes) : Prop :=
  ∀ child : MessageRunner fork Nat g, ∃ f : Frame,
    runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) g child (initial c g) (le_refl g) = .ok f ∧
    f.running = false ∧ f.error = none ∧ f.output.data.toList = out

private theorem complete {e : Frame} {out : Bytes} (h : Executes model out e)
    {g : Nat} (child : MessageRunner fork Nat g) (b : GasMeter.gasHeld e.gas ≤ g) :
    ∃ f : Frame, runFrame (EthLib.Execution.Evm.step fork) (step_decreases fork) g child e b = .ok f ∧
      f.running = false ∧ f.error = none ∧ f.output.data.toList = out := by
  induction h with
  | last stop =>
    obtain ⟨f, ⟨running, step⟩, halted, err, output⟩ := stop
    refine ⟨f, ?_, halted, err, output⟩
    rw [runFrame_next running step, runFrame_stopped halted]
  | next mv _ ih =>
    obtain ⟨running, step⟩ := mv
    rw [runFrame_next running step]
    exact ih _

theorem forward (sound : Sound model) {c : Input} {g : Nat} {out : Bytes}
    (run : Returns image hashes c g out) : ReturnsData c g out := by
  obtain ⟨cap, credit, gas, run⟩ := run
  have init : Rep c cap 0 [] zero credit (initial c g) := by
    refine ⟨rfl,rfl,rfl,start_flags runtime c g,
      rfl,rfl,rfl,rfl,?_,rfl,Nat.zero_le _,gas.trans (Nat.le_add_right g _)⟩
    intro i n
    change List.replicate n (0 : UInt8) = slice [] i n
    simp [slice]
  exact fun child => complete (simulate sound run init) child (le_refl g)

theorem unique {c : Input} {g : Nat} {a b : Bytes} (ha : ReturnsData c g a) (hb : ReturnsData c g b) :
    a = b := by
  let child : MessageRunner fork Nat g := fun _ _ _ => .error .outOfGas
  obtain ⟨f, hf, _, _, ea⟩ := ha child
  obtain ⟨f', hf', _, _, eb⟩ := hb child
  rw [hf] at hf'
  cases hf'
  exact ea.symm.trans eb

theorem equivalent (sound : Sound model) (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 407000 ≤ g) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image hashes (abi sig p r m n) g out := by
  have run := run_verify hashes sig p r m n hs g hg
  exact ⟨fun h => (unique h (forward sound run)).symm ▸ run, forward sound⟩

end Comparison.Eth
