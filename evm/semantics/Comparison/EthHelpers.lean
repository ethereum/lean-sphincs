module

public import Comparison.EthModel
public import Comparison.Decode

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm (EvmError instruction stepWith)

variable {pr : Bridge.Program}

theorem RepFor.credit {c cap pc xs m g e} (h : RepFor pr c cap pc xs m g e) : g ≤ e.gas := by
  have b := h.bound
  have w : words e.memory.size ≤ words cap := by unfold words at b ⊢; omega
  have q := Nat.div_le_div_right (c := 512) (Nat.pow_le_pow_left w 2)
  have p := h.paid
  unfold memCost at p
  omega

theorem dispatch {e : Frame} {pc : Nat} {tag : UInt8} {tail : List UInt8}
    {run : Frame → Except EvmError Frame} {f : Frame} {op : EthLib.Execution.Evm.Op}
    (code : e.code = rawFor pr) (pos : e.pc = pc) (atpc : At pr.code pc (tag :: tail))
    (decode : EthLib.Execution.Evm.Op.ofByte fork tag = some op)
    (instr : instruction (Meter := Nat) fork op = some run) (exec : run e = .ok f) :
    EthLib.Execution.Evm.step fork e = .ok (.next f) := by
  subst pc
  obtain ⟨lt, byte⟩ := read_tag code atpc
  unfold EthLib.Execution.Evm.step stepWith
  simp only [dite_eq_left lt, byte, decode, instr, exec]
  rfl

end Comparison.Eth
