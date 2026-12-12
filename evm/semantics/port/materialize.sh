#!/usr/bin/env bash
# Materialize the pinned powdr EVM semantics into .lake/src and apply the
# proof-only Lean 4.36 compatibility patches. Idempotent: always rebuilds
# .lake/src from the pinned git commit object, never from a working tree.
#
# Source repository, first that contains the pinned commit:
#   $EVM_SEMANTICS_SRC, ../powdr/.lake/packages/evm_semantics, or a fresh
#   clone of $EVM_SEMANTICS_URL in .lake/upstream.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
rev=2f8714d6ba960a3de67720019b54513f5bc1a2e3
url="${EVM_SEMANTICS_URL:-https://github.com/powdr-labs/evm-semantics.git}"

has_rev() { [ -d "$1" ] && git -C "$1" cat-file -e "$rev^{commit}" 2>/dev/null; }

upstream=
for cand in "${EVM_SEMANTICS_SRC:-}" "$here/../powdr/.lake/packages/evm_semantics" \
            "$here/.lake/upstream"; do
  if [ -n "$cand" ] && has_rev "$cand"; then upstream="$cand"; break; fi
done
if [ -z "$upstream" ]; then
  upstream="$here/.lake/upstream"
  rm -rf "$upstream"
  git clone --quiet --filter=blob:none --no-checkout "$url" "$upstream"
  has_rev "$upstream"
fi

dst="$here/.lake/src"
rm -rf "$dst"
mkdir -p "$dst"
git -C "$upstream" archive --format=tar "$rev" EvmSemantics EvmSemantics.lean | tar -x -C "$dst"
for p in "$here"/patches/*.patch; do
  patch -d "$dst" -p1 --forward --no-backup-if-mismatch --quiet < "$p"
done
echo "materialized $rev from $upstream into $dst"
