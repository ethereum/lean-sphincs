#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# The Verity state bridge imports EvmYul, so both packages need fresh oleans. Their sources come from
# the commits lake-manifest.json pins, never from a checkout's HEAD or working tree.
extract() {
  local name=$1
  shift
  local rev
  rev=$(python3 -c 'import json, sys
print(next(p["rev"] for p in json.load(open("lake-manifest.json"))["packages"] if p["name"] == sys.argv[1]))' "$name")
  if ! git -C ".lake/packages/$name" cat-file -e "$rev^{commit}" 2>/dev/null; then
    echo "$name $rev is not in .lake/packages/$name: run lake build first" >&2
    exit 1
  fi
  rm -rf "port/.lake/$name"
  mkdir -p "port/.lake/$name"
  git -C ".lake/packages/$name" archive "$rev" lakefile.lean lake-manifest.json "$@" |
    tar -x -C "port/.lake/$name"
}
extract verity Compiler Verity
extract evmyul EvmYul EvmYul.lean Conform
patch -d port/.lake/evmyul -p1 --fuzz=0 --quiet < port/verity.patch
