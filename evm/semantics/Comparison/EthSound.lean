module

public import Comparison.EthJump
public import Comparison.EthMemory
public import Comparison.EthPush
public import Comparison.EthStack
public import Comparison.Simulation

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge

theorem soundFor (pr : Bridge.Program) : SoundAt pr (modelFor pr) where
  normal := by
    intro o h
    rcases h with stack | push | mem
    · exact @stack_normal pr o stack
    · exact @push_normal pr o push
    · exact @memory_normal pr o mem
  jump := @jump pr
  branch := @branch pr
  ret := @ret pr
  weaken := by
    intro c cap pc xs m g g' e le h
    change RepFor pr c cap pc xs m g e at h
    exact { h with paid := (Nat.add_le_add_right le _).trans h.paid }

theorem sound : Sound model := soundFor .solidity

theorem halts_isolated {pr : Bridge.Program} {post : Frame → Prop} {e : Frame}
    (exec : Halts (modelFor pr) (fun x => ∃ f, Move x f ∧ f.running = false ∧ post f) e) :
    IsolatedRun post e := by
  induction exec with
  | last stop =>
    obtain ⟨f, mv, halted, done⟩ := stop
    exact mv.terminal halted done
  | next mv _ ih => exact Move.prepend mv ih

end Comparison.Eth
