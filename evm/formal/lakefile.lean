import Lake
open Lake DSL

package «leansphincs-evm-formal»

-- The EVM semantics and its program logic.
require «EthLib» from git "https://github.com/ethereum/EthLib" @ "762332b7c3775b69d6207a2823232f6b5464044e"
-- The scheme and its Keccak-256.
require leansphincs from ".." / ".." / "formal"

@[default_target]
lean_lib LeanSphincsFv where
  -- EthLib's modules use the module system, so the modules that import them do too.
  requiresModuleSystem := true
  -- The options of `formal/`: every name is bound.
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

/-- The checks of the statements, of their axioms and of known answers; a warning, such as a
`sorry`, fails the build. -/
@[default_target]
lean_lib Checks where
  requiresModuleSystem := true
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
