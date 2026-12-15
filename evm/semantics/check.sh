#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Check the upstream hash interfaces before specializing either interpreter.
port/materialize.sh
lake --log-level=error build Comparison VerifierPowdr VerifierVerity +Comparison.Pins
echo 'Checked EthLib, powdr and Verity (upstream hash interfaces).'

port/verity.sh

mkdir -p .lake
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
lake -f .lake/concrete.toml --packages=port/verity-packages.json --log-level=error \
  build ConcretePowdr ConcreteVerity ConcreteAgreement
echo 'Checked concrete powdr and Verity against EthLib and Spec.verify.'
