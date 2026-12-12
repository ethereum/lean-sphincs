#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# The Verity state bridge imports EvmYul, so both packages need fresh oleans.
extract() {
  local name=$1
  shift
  mkdir -p "port/.lake/$name"
  git -C ".lake/packages/$name" archive HEAD lakefile.lean lake-manifest.json "$@" |
    tar -x -C "port/.lake/$name"
}
extract verity Compiler Verity
extract evmyul EvmYul EvmYul.lean Conform
patch -d port/.lake/evmyul -p1 --fuzz=0 --quiet < port/verity.patch
