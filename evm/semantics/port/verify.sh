#!/usr/bin/env bash
# Rebuild the port from the pinned upstream commit and check it: every module
# (including EvmSemantics.EVM.StepDeterminism) elaborates and kernel-checks
# under Lean 4.36, and the upstream-pinned theorems use only standard axioms.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$here"
./materialize.sh
lake build
lake env lean AxiomPins.lean
echo "port verified"
