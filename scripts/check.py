#!/usr/bin/env python3
"""Checks that the repository is consistent. Exits 1 and lists what differs.

    python3 scripts/check.py            (needs Go or GEAS for `make -C evm check`, no pip deps)
    python3 scripts/check.py --write    writes formal/StatementsCheck.lean
    python3 scripts/check.py --built    records the Lean sources as built: run it after `lake build` succeeds

Checks:
- formal/BUILT matches the current Lean sources;
- formal/StatementsCheck.lean matches scripts/scheme.py;
- `make -C evm check` passes (geas formatting, zero stack-comment warnings, bytecode/*.hex match asm/*.eas);
- evm/src/LeanSphincs.sol (RUNTIME_CODEHASH) matches evm/bytecode/leansphincs.hex.
"""

import glob
import hashlib
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
EVM = os.path.join(ROOT, "evm")
sys.path[:0] = [HERE, EVM]
import scheme as S
import sphincs

errors = []


def check(ok, what):
    if not ok:
        errors.append(what)


def read(*path):
    return open(os.path.join(ROOT, *path)).read()


# ---------------------------------------------------------------- formal/BUILT: the Lean sources of the last build

FORMAL = os.path.join(ROOT, "formal")
sources = sorted(p for p in glob.glob(os.path.join(FORMAL, "**", "*.lean"), recursive=True) if "/.lake/" not in p)
built = hashlib.sha256(b"".join(open(p, "rb").read() for p in sources)).hexdigest() + "\n"
if "--built" in sys.argv:
    open(os.path.join(FORMAL, "BUILT"), "w").write(built)
    sys.exit(0)
check(os.path.exists(os.path.join(FORMAL, "BUILT")) and read("formal", "BUILT") == built,
      "formal/ changed since the build that formal/BUILT records: build it, then `scripts/check.py --built`")

# ---------------------------------------------------------------- formal/StatementsCheck.lean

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

if "--write" in sys.argv:
    full = os.path.join(ROOT, "formal", "StatementsCheck.lean")
    if not os.path.exists(full) or read("formal", "StatementsCheck.lean") != statements:
        open(full, "w").write(statements)
        print("written: formal/StatementsCheck.lean")
    sys.exit(0)

now = read("formal", "StatementsCheck.lean") if os.path.exists(os.path.join(ROOT, "formal", "StatementsCheck.lean")) else ""
if now != statements:
    check(False, "formal/StatementsCheck.lean is stale: run `python3 scripts/check.py --write`")

# ---------------------------------------------------------------- evm/ assembly, bytecode & wrapper

make_check = subprocess.run(["make", "-C", EVM, "check"], capture_output=True, text=True)
check(make_check.returncode == 0, f"`make -C evm check` failed:\n{make_check.stdout}{make_check.stderr}")

runtime = bytes.fromhex(read("evm", "bytecode", "leansphincs.hex"))
runtime_codehash = "0x" + sphincs.keccak256(runtime).hex()
lib_src = read("evm", "src", "LeanSphincs.sol")
m_hash = re.search(r"RUNTIME_CODEHASH\s*=\s*(0x[0-9a-fA-F]{64})\s*;", lib_src)
check(m_hash is not None and m_hash.group(1).lower() == runtime_codehash,
      f"evm/src/LeanSphincs.sol RUNTIME_CODEHASH does not match evm/bytecode/leansphincs.hex ({runtime_codehash})")

if errors:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)
print("ok: evm/ bytecode and wrapper match asm/, and formal/ is current")
