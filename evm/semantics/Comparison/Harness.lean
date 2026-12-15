module

public import Proof.Evm.Artifact
public import Comparison.Refund
public import EthLib.Execution.Evm.OpTables
public import EthLib.Execution.Evm.Gas.CallGas

@[expose] public section
namespace Comparison.Eth.Harness
open leanSphincs.Evm
open EthLib.Execution.Evm (messageCallGas callBaseCost maxMessageCallGas)
open EthLib.Execution.Evm.Op (ofByte constantGas)

/-- The benchmark reads the first meter *after* paying for GAS. Every instruction
in the window is a single byte. Both MLOADs and the STATICCALL buffers are in
already allocated memory. The call grant itself is not an execution charge. -/
def beforeCall := (gasWindow.drop 1).take 8
def afterCall := gasWindow.drop 10

def price (bs : List UInt8) : Option Nat :=
  ((bs.mapM (ofByte fork)).map (fun ops => (ops.map (constantGas fork)).sum))

theorem window :
    gasWindow.mapM (ofByte fork) = some [.gas, .swap 4, .dup 3, .dup 2, .mload, .swap 2,
      .add, .swap 0, .gas, .staticcall, .push 0, .mload, .and, .swap 1, .gas] ∧
    price beforeCall = some 23 ∧ price afterCall = some 13 ∧ callBaseCost fork false = 100 ∧
    callBaseCost fork true = 2600 := by decide +kernel

/-- `gas()` requests all remaining gas. EIP-150 can withhold more than the
caller needs after the call; the measured upper bound is not an entry budget. -/
theorem forwarding (left : Nat) (enough : 92741 ≤ left) :
    let call := messageCallGas fork 0 left left 0 (callBaseCost fork false)
    91194 ≤ call.subCall ∧ call.cost = call.subCall + 100 ∧ call.cost ≤ left := by
  simp only [messageCallGas, EthLib.Execution.Evm.messageCallGasUsing, window.2.2.2.1,
    show fork ≥ EthLib.Base.Fork.tangerineWhistle by decide, true_and, ite_true,
    show 100 ≤ left by omega, Nat.sub_zero, Nat.add_zero, maxMessageCallGas]
  omega

/-- Warm charge between the two gas probes, with the caller's actual resumed
meter. The charge is independent of how much gas was forwarded above the bound. -/
theorem measured {left grant childGas after : Nat} (enough : 92741 ≤ left)
    (afford : grant + 100 ≤ left) (unused : grant - 91194 ≤ childGas)
    (resume : after = left - (grant + 100) + childGas) :
    ∀ pre post, price beforeCall = some pre → price afterCall = some post →
      post ≤ after ∧ left + pre - (after - post) ≤ 91330 := by
  intro pre post hpre hpost
  rw [window.2.1, Option.some.injEq] at hpre
  rw [window.2.2.1, Option.some.injEq] at hpost
  omega

end Comparison.Eth.Harness
