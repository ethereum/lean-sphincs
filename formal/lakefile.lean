import Lake

open System Lake DSL

package leansphincs where version := v!"0.1.0"

require VCVio from git
  "https://github.com/Verified-zkEVM/VCVio.git"@
  "f1e63c780de398fb62206dd5890f27e1ad64e0e6"

/-! The axiom gate only sees imported declarations. Check the source set on
default and library builds, including when a new module is added. -/
@[default_target]
target importClosure pkg : Unit := do
  let root := pkg.rootDir
  let dirs := #["Model", "Scheme", "Statements", "Proof"]
  let roots := #[`Model, `Scheme, `Statements, `Proof]
  let mut sources : Array Lean.Name := #[]
  for dir in dirs do
    for path in ← (root / dir).walkDir do
      if path.extension == some "lean" then
        sources := sources.push
          (← Lean.moduleNameOfFileName path (some root))
  let importsFile ← IO.FS.readFile (root / "leanSphincs.lean")
  let mut imports : Array Lean.Name := #[]
  for line in importsFile.splitOn "\n" do
    if line.startsWith "public import " then
      let raw := (line.drop "public import ".length).toString
      let name := raw.trimAscii.toString.toName
      if roots.contains name.getRoot then
        imports := imports.push name
  let missing := sources.filter fun name => !imports.contains name
  let extra := imports.filter fun name => !sources.contains name
  unless missing.isEmpty do
    error s!"unchecked project modules: missing {missing.toList}"
  unless extra.isEmpty do
    error s!"unchecked project modules: extra {extra.toList}"
  return .nil

-- `leanSphincs.lean` imports every module; `AxiomsCheck.lean` checks their axioms and
-- `StatementsCheck.lean` the headline statements, the security definitions and the keys' parameters.
-- `Model/` (the setting), `Scheme/` (the scheme), `Statements/` (the headline theorems), `Proof/`:
-- the modules are `Model.…`, `Scheme.…`, `Statements.…` and `Proof.…` (`roots` names them, `globs` the
-- files the library builds).
-- Every scheme module carries the `[Params]` instance, which has no free variables: `linter.concreteInstances`
-- would reject it.
@[default_target] lean_lib leanSphincs where
  roots := #[`leanSphincs, `Model, `Scheme, `Statements, `Proof]
  globs := #[`leanSphincs, `Model.+, `Scheme.+, `Statements.+, `Proof.+]
  extraDepTargets := #[`importClosure]
  leanOptions :=
  #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.unusedSectionVars, false⟩,
    ⟨`weak.linter.concreteInstances, false⟩]

-- The two checks, with warnings as errors: a `sorry` in either fails the build.
@[default_target] lean_lib Checks where
  roots := #[`AxiomsCheck, `StatementsCheck]
  extraDepTargets := #[`importClosure]
  leanOptions :=
    #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩,
      ⟨`relaxedAutoImplicit, false⟩]

-- Known answers of the Lean Keccak-256 and SHAKE256 (`Tests/*.lean`, `#guard`): the build runs them.
@[default_target] lean_lib Tests where
  globs := #[`Tests.+]
  extraDepTargets := #[`importClosure]
  leanOptions :=
  #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩, ⟨`pp.unicode.fun, true⟩]
