module

public import Comparison.Encoding
public import Comparison.Verifier

@[expose] public section
namespace Comparison

/-- Successful normal returns are not equivalent, even on Cancun instructions
implemented by the local machine and with more than enough gas. -/
theorem not_ethlib : ¬ Agrees eth := not_agrees eth_accepts

end Comparison

/-- info: 'Comparison.not_ethlib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.not_ethlib

/-- info: 'Comparison.local_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.local_rejects
