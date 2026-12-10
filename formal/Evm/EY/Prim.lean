import EvmYul.Yul.Interpreter
import Evm.EY.Conv

/-!
# The primitive operations the verifier uses, in EVMYulLean

`toPrim o` is the EVMYulLean operation of our builtin `o`; `primCall` of it is EVMYulLean's `step`.
-/

namespace leanSphincs.EY
open EvmYul EvmYul.Yul leanSphincs.Evm

def toPrim : Op → Operation .Yul
  | .add => .ADD | .sub => .SUB | .mul => .MUL | .and => .AND | .or => .OR | .shl => .SHL
  | .shr => .SHR | .byte => .BYTE | .lt => .LT | .eq => .EQ | .iszero => .ISZERO
  | .keccak256 => .KECCAK256 | .calldataload => .CALLDATALOAD | .mstore => .MSTORE
  | .calldatacopy => .CALLDATACOPY | .ret => .RETURN

theorem primCall_eq (F : ℕ) (σ : Yul.State) (o : Op) (args : List UInt256) :
    primCall (F + 1) σ (toPrim o) args =
      match step (toPrim o) .none σ args with
      | .ok (s, lit) => .ok (s, lit.toList)
      | .error e => .error e := by
  cases o <;> rw [primCall] <;> first | (intro h; cases h) | (simp [toPrim]; done) | skip
  all_goals (rw [ite_eq_right (fun h ↦ absurd h.2 (by simp [toPrim]))]; rfl)

end leanSphincs.EY
