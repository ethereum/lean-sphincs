module

public import Comparison.Encoding
public import Comparison.CallerMeter

@[expose] public section
namespace Comparison

/-- Block certificates are incomplete for general Cancun programs.
`interior_jump` proves that the instruction interpreter accepts this witness. -/
theorem not_ethlib : ¬ Agrees eth := not_agrees eth_accepts

end Comparison

/-- info: 'Comparison.not_ethlib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.not_ethlib

/-- info: 'Comparison.local_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.local_rejects
