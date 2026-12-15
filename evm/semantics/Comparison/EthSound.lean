module

public import Comparison.EthJump
public import Comparison.EthMemory
public import Comparison.EthPush
public import Comparison.EthStack
public import Comparison.Simulation

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge

theorem sound : Sound model where
  normal := by
    intro o h
    rcases h with stack | push | mem
    · exact @stack_normal o stack
    · exact @push_normal o push
    · exact @memory_normal o mem
  jump := @jump
  branch := @branch
  ret := @ret
  weaken := by
    intro c cap pc xs m g g' e le h
    change Rep c cap pc xs m g e at h
    exact { h with paid := (Nat.add_le_add_right le _).trans h.paid }

end Comparison.Eth
