import Evm.Parse

/-! The verifier as committed: the Yul of `evm/src/LeanSphincs.sol`. -/

namespace leanSphincs.Evm

/-- The contract's source. `include_str` makes Lake rebuild this module, and so re-check every proof, when the file
changes; `yul_assembly%` reads the same file. -/
def source : String := include_str "../../evm/src/LeanSphincs.sol"

def contract : Program := yul_assembly% "../evm/src/LeanSphincs.sol"

/-- The names of `contract`'s functions and variables, as in the source. -/
def contractNames : Parse.Names := yul_names% "../evm/src/LeanSphincs.sol"

end leanSphincs.Evm

