#!/usr/bin/env python3
"""Points evm/semantics and its port at formal's checkouts of the packages they share.

    (cd formal && lake exe cache get) && evm/semantics/port/packages.py

Each package the two workspaces share with formal must be pinned to the same commit in their
lake-manifest.json files, and formal's checkout must be at that commit. Then there is one Mathlib, with
the cache formal downloaded, and evm/semantics reuses formal's builds. Lake clones the packages only
evm/semantics needs (EthLib, verity, evmyul) at the commits its manifest pins.
"""

import json
import os
import subprocess
import sys

SEMANTICS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FORMAL = os.path.join(os.path.dirname(os.path.dirname(SEMANTICS)), "formal")


def pins(workspace):
    manifest = json.load(open(os.path.join(workspace, "lake-manifest.json")))
    return {p["name"]: p["rev"] for p in manifest["packages"] if p["type"] == "git"}


def head(path):
    return subprocess.run(["git", "-C", path, "rev-parse", "HEAD"], check=True, text=True,
                          stdout=subprocess.PIPE).stdout.strip()


formal = pins(FORMAL)
for workspace in (SEMANTICS, os.path.join(SEMANTICS, "port")):
    packages = os.path.join(workspace, ".lake", "packages")
    os.makedirs(packages, exist_ok=True)
    for name, rev in pins(workspace).items():
        if name not in formal:
            continue
        if formal[name] != rev:
            sys.exit(f"{workspace}/lake-manifest.json pins {name} at {rev}, formal at {formal[name]}")
        source = os.path.join(FORMAL, ".lake", "packages", name)
        if not os.path.isdir(source) or head(source) != rev:
            sys.exit(f"formal/.lake/packages/{name} is not at {rev}: run `lake exe cache get` in formal")
        link = os.path.join(packages, name)
        if os.path.lexists(link):
            if os.path.isdir(link) and head(link) == rev:
                continue
            sys.exit(f"{link} does not point to the pinned checkout at {rev}")
        os.symlink(os.path.relpath(source, packages), link)
print("shared packages are at formal's pinned revisions")
