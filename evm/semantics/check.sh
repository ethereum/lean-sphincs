#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Include private helpers and modules not imported by any of the statement pins.
shopt -s globstar nullglob
sources=(Comparison.lean Comparison/**/*.lean Witness.lean Powdr.lean
  VerifierPowdr.lean VerifierPowdr/**/*.lean VerifierVerity.lean VerifierVerity/**/*.lean)
targets=(Comparison VerifierPowdr VerifierVerity +Comparison.Pins)
mkdir -p .lake
audit=$(mktemp .lake/AuditXXXXXXXX.lean)
trap 'rm -f "$audit"' EXIT
sweep() {
  local src mod
  {
    echo 'import Lean'
    for src in "${sources[@]}"; do
      mod=${src%.lean}
      echo "import ${mod//\//.}"
    done
    cat <<'LEAN'

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [`Comparison, `Witness, `Powdr, `VerifierPowdr, `VerifierVerity,
    `ConcretePowdr, `ConcreteVerity, `ConcreteAgreement]
  let mut modules := 0
  let mut decls := 0
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless roots.contains m.getRoot do continue
    modules := modules + 1
    for name in env.header.moduleData[i]!.constNames do
      decls := decls + 1
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError m!"{m}: {name} depends on unexpected axiom {ax}"
  IO.println s!"Checked axioms of {decls} declarations in {modules} modules."
LEAN
    echo "  unless modules == ${#sources[@]} do throwError \"missed proof modules\""
  } > "$audit"
  lake "$@" env lean "$audit"
}

# Check the upstream hash interfaces before specializing either interpreter.
port/materialize.sh
lake --log-level=error build "${targets[@]}"
sweep
echo 'Checked EthLib, powdr and Verity (upstream hash interfaces).'

port/verity.sh

concrete=port/.lake/concrete
rm -rf "$concrete"
cp -R port/.lake/src "$concrete"
patch -d "$concrete" -p1 --fuzz=0 --quiet < port/concrete.patch
{
  echo 'buildDir = ".lake/build-concrete"'
  sed 's|^srcDir = "port/.lake/src"$|srcDir = "port/.lake/concrete"|' lakefile.toml
  for target in ConcretePowdr ConcreteVerity ConcreteAgreement; do
    echo '[[lean_lib]]'
    echo "name = \"$target\""
    echo 'leanOptions = { autoImplicit = false, relaxedAutoImplicit = false, warningAsError = true }'
  done
} > .lake/concrete.toml
config=(-f .lake/concrete.toml --packages=port/verity-packages.json)
sources+=(ConcretePowdr.lean ConcreteVerity.lean ConcreteAgreement.lean)
lake "${config[@]}" --log-level=error build "${targets[@]}" ConcretePowdr ConcreteVerity ConcreteAgreement
sweep "${config[@]}"
echo 'Checked concrete powdr and Verity against EthLib and Spec.verify.'
