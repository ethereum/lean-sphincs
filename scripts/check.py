#!/usr/bin/env python3
"""Checks that the repository is consistent. Exits 1 and lists what differs.

    python3 scripts/check.py            (needs pycryptodome, as evm/gen.py does)
    python3 scripts/check.py --write    writes the generated files instead of comparing them
    python3 scripts/check.py --built    records the digest of the Lean sources in formal/BUILT, without building them

- the generated files are what their generators give now: the EVM verifier and its tests (evm/gen.py) and
  formal/StatementsCheck.lean (below, from the cost model);
- evm/gas.json records the hashes of that verifier and of those tests (not that its gas values are current);
- formal/BUILT records the digest of the Lean sources here.

This script runs neither Lean nor Forge. formal/BUILT does not show that a build ran, and does not bind the toolchain,
the dependencies or the build outputs. The proofs are checked by the commands of formal/README.md, not here: the build
also runs formal/AxiomsCheck.lean (the theorems use no `sorry` and no axiom beyond Lean's three).
formal/StatementsCheck.lean states the security level, the limits, the parameters, the size and the costs to Lean,
which fails to build if a theorem or a definition differs.
"""

import glob
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path[:0] = [HERE, os.path.join(ROOT, "evm")]
import gen
import scheme as S

errors = []


def check(ok, what):
    if not ok:
        errors.append(what)


def read(*path):
    return open(os.path.join(ROOT, *path)).read()


# ---------------------------------------------------------------- formal/BUILT: the digest of the Lean sources, recorded by --built

FORMAL = os.path.join(ROOT, "formal")
sources = sorted(p for p in glob.glob(os.path.join(FORMAL, "**", "*.lean"), recursive=True) if "/.lake/" not in p)
built = hashlib.sha256(b"".join(open(p, "rb").read() for p in sources)).hexdigest() + "\n"
if "--built" in sys.argv:
    open(os.path.join(FORMAL, "BUILT"), "w").write(built)
    sys.exit(0)
check(os.path.exists(os.path.join(FORMAL, "BUILT")) and read("formal", "BUILT") == built,
      "formal/ differs from the digest in formal/BUILT: check the proofs (formal/README.md), then `scripts/check.py --built`")

# ---------------------------------------------------------------- the generated files

# formal/StatementsCheck.lean is scripts/StatementsCheck.lean.in with the model's figures in place of its @NAME@.
standard, automated = S.PROFILES


def parameters(key, profile):
    fields = dict(signatureLimit=S.LIMITS[profile["kept"]], totalHeight=S.HEIGHT, numLayers=len(S.LAYERS), lowerHeight=S.LOWER[0],
                  subtreeHeight=S.reach(profile["kept"]), forsTrees=S.FORS_TREES, forsHeight=S.FORS_HEIGHT, hashBytes=S.N,
                  numChains=S.CHAINS, winternitzBits=S.CHAIN_LENGTH.bit_length() - 1, targetSum=S.TARGET_SUM)
    return "".join(f"example : @leanSphincs.Params.{f} leanSphincs.{key} = {v} := rfl\n" for f, v in fields.items())


figures = {
    "BITS": S.BITS, "MESSAGE_BITS": 8 * S.MESSAGE, "SIZE": S.SIZE, "VERIFY": S.VERIFY,
    "KEYGEN_STANDARD": S.keygen(standard["kept"]), "KEYGEN_AUTOMATED": S.keygen(automated["kept"]),
    "KEYGEN_CALLS_STANDARD": S.keygen_calls(standard["kept"]), "KEYGEN_CALLS_AUTOMATED": S.keygen_calls(automated["kept"]),
    "LIMIT_STANDARD": S.LIMITS[standard["kept"]], "LIMIT_AUTOMATED": S.LIMITS[automated["kept"]],
    "PARAMETERS": parameters("standardUsersKey", standard) + "\n" + parameters("automatedUsersKey", automated),
}
statements = read("scripts", "StatementsCheck.lean.in")
for name, value in figures.items():
    statements = statements.replace("@%s@" % name, str(value))

generated = {"formal/StatementsCheck.lean": statements}     # path: the text its generator gives
generated["evm/src/LeanSphincs.sol"], generated["evm/test/LeanSphincs.t.sol"] = gen.sources()

if "--write" in sys.argv:
    for path, text in generated.items():
        if not os.path.exists(os.path.join(ROOT, path)) or read(path) != text:
            open(os.path.join(ROOT, path), "w").write(text)
            print("written:", path)
    sys.exit(0)

for path, text in generated.items():
    now = read(path) if os.path.exists(os.path.join(ROOT, path)) else ""
    if now != text:
        lines = [i + 1 for i, (a, b) in enumerate(zip(now.split("\n"), text.split("\n"))) if a != b]
        where = "from line %d" % lines[0] if lines else "the lengths differ"
        check(False, f"{path} is stale ({where}): `scripts/check.py --write`")

# gas.json records the hashes of the verifier and the tests here, not that its gas values are current
gas = json.loads(read("evm", "gas.json"))
check(gas["verifier_sha256"] == gen.file_sha256("src", "LeanSphincs.sol")
      and gas["test_sha256"] == gen.file_sha256("test", "LeanSphincs.t.sol"),
      "evm/gas.json records other hashes of the verifier or its tests: `evm/gen.py --measure`")

if errors:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)
print("ok: the generated files are current, and evm/gas.json and formal/BUILT record the files here")
