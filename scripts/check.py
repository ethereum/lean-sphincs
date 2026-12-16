#!/usr/bin/env python3
"""Checks that the repository is consistent. Exits 1 and lists what differs.

    python3 scripts/check.py            (needs pycryptodome + geas v0.3.3)
    python3 scripts/check.py --write    writes generated artifacts (StatementsCheck.lean, bytecode/*)
    python3 scripts/check.py --built    records the Lean sources as built: run it after `lake build` succeeds

Checks:
- formal/BUILT matches the current Lean sources;
- formal/StatementsCheck.lean matches scripts/scheme.py;
- evm/asm/main.eas and evm/asm/ctor.eas pass `geas -f -check` and assemble cleanly (zero stack-comment
  warnings) to the exact committed evm/bytecode/leansphincs.hex and evm/bytecode/leansphincs_initcode.hex;
- evm/bytecode/leansphincs.json matches the assembled bytecode, source hashes, foundry.toml, and scheme.py;
- evm/src/LeanSphincs.sol (RUNTIME_CODEHASH) and evm/src/LeanSphincsDeployer.sol (INITCODE) match the bytecode.
"""

import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

from Crypto.Hash import keccak

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
EVM = os.path.join(ROOT, "evm")
sys.path[:0] = [HERE]
import scheme as S

GEAS_VERSION = "v0.3.3"
ABI_SIG = "verify(bytes,bytes,bytes)"
ABI_FULL = f"{ABI_SIG}(bool)"

errors = []


def check(ok, what):
    if not ok:
        errors.append(what)


def read(*path):
    return open(os.path.join(ROOT, *path)).read()


def keccak256(data):
    return keccak.new(digest_bits=256, data=data).digest()


def geas_version(geas):
    out = subprocess.run([geas, "-h"], capture_output=True, text=True)
    m = re.search(r"Version:\s*(\S+)", out.stdout + out.stderr)
    return m.group(1) if m else "unknown"


def find_geas():
    env = os.environ.get("GEAS")
    if env:
        if not (os.path.isfile(env) and os.access(env, os.X_OK)):
            raise RuntimeError(f"GEAS={env!r} is not an executable file")
        ver = geas_version(env)
        if ver != GEAS_VERSION:
            raise RuntimeError(f"GEAS={env!r} has version {ver!r}, expected {GEAS_VERSION!r}")
        return env
    candidates = [
        shutil.which("geas"),
        os.path.join(EVM, "bin", f"geas-{GEAS_VERSION.lstrip('v')}"),
        os.path.expanduser("~/go/bin/geas"),
    ]
    seen = []
    for cand in candidates:
        if cand and os.path.isfile(cand) and os.access(cand, os.X_OK):
            ver = geas_version(cand)
            if ver == GEAS_VERSION:
                return cand
            seen.append(f"{cand} ({ver})")
    detail = f" (found wrong versions: {', '.join(seen)})" if seen else ""
    raise RuntimeError(
        f"`geas` {GEAS_VERSION} not found{detail}; install with "
        f"`go install github.com/fjl/geas/cmd/geas@{GEAS_VERSION}` or set GEAS"
    )


def foundry_evm_version():
    text = read("evm", "foundry.toml")
    return re.search(r'^evm_version\s*=\s*"([^"]+)"', text, re.M).group(1)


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

# ---------------------------------------------------------------- evm/ Geas assembly, bytecode, manifest & wrappers

geas = find_geas()
for eas in ("asm/main.eas", "asm/ctor.eas"):
    fmt = subprocess.run([geas, "-f", "-check", eas], cwd=EVM, capture_output=True, text=True)
    check(fmt.returncode == 0, f"evm/{eas} is not formatted (`make -C evm fmt`):\n{fmt.stdout}{fmt.stderr}")

rt_proc = subprocess.run([geas, "-a", "-bin", "asm/main.eas"], cwd=EVM, capture_output=True)
check(rt_proc.returncode == 0 and not rt_proc.stderr,
      f"geas assemble evm/asm/main.eas failed or warned:\n{rt_proc.stderr.decode(errors='replace')}")
ic_proc = subprocess.run([geas, "-a", "-bin", "asm/ctor.eas"], cwd=EVM, capture_output=True)
check(ic_proc.returncode == 0 and not ic_proc.stderr,
      f"geas assemble evm/asm/ctor.eas failed or warned:\n{ic_proc.stderr.decode(errors='replace')}")

runtime = rt_proc.stdout
initcode = ic_proc.stdout
check(initcode.endswith(runtime), "evm/asm/ctor.eas initcode does not end with exact runtime bytecode")

main_eas_text = read("evm", "asm", "main.eas")
ctor_eas_text = read("evm", "asm", "ctor.eas")
evm_version = foundry_evm_version()
manifest = json.dumps(
    dict(
        verifier="LeanSphincs",
        assembler="geas",
        geas_version=GEAS_VERSION,
        evm_version=evm_version,
        byte_length=len(runtime),
        sha256=hashlib.sha256(runtime).hexdigest(),
        keccak256=keccak256(runtime).hex(),
        initcode_byte_length=len(initcode),
        initcode_sha256=hashlib.sha256(initcode).hexdigest(),
        initcode_keccak256=keccak256(initcode).hex(),
        main_eas_sha256=hashlib.sha256(main_eas_text.encode()).hexdigest(),
        ctor_eas_sha256=hashlib.sha256(ctor_eas_text.encode()).hexdigest(),
        selector="0x" + keccak256(ABI_SIG.encode())[:4].hex(),
        abi=ABI_FULL,
        n=S.N,
        layers=list(S.LAYERS),
        fors=[S.FORS_TREES, S.FORS_HEIGHT],
        wots=[S.CHAINS, S.CHAIN_LENGTH, S.TARGET_SUM],
        public_key_bytes=2 * S.N,
        message_bytes=S.MESSAGE,
        signature_bytes=S.SIZE,
    ),
    indent=1,
) + "\n"

generated = {
    "formal/StatementsCheck.lean": statements,
    "evm/bytecode/leansphincs.hex": runtime.hex() + "\n",
    "evm/bytecode/leansphincs_initcode.hex": initcode.hex() + "\n",
    "evm/bytecode/leansphincs.json": manifest,
}

if "--write" in sys.argv:
    for path, text in generated.items():
        full = os.path.join(ROOT, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        if not os.path.exists(full) or read(path) != text:
            open(full, "w").write(text)
            print("written:", path)
    sys.exit(0)

for path, text in generated.items():
    full = os.path.join(ROOT, path)
    now = read(path) if os.path.exists(full) else ""
    if now != text:
        lines = [i + 1 for i, (a, b) in enumerate(zip(now.split("\n"), text.split("\n"))) if a != b]
        where = "from line %d" % lines[0] if lines else "the lengths differ"
        check(False, f"{path} is stale ({where}): `scripts/check.py --write`")

# Verify Solidity wrapper constants match assembled bytecode.
runtime_codehash = "0x" + keccak256(runtime).hex()
lib_src = read("evm", "src", "LeanSphincs.sol")
m_hash = re.search(r"RUNTIME_CODEHASH\s*=\s*(0x[0-9a-fA-F]{64})\s*;", lib_src)
check(m_hash is not None and m_hash.group(1).lower() == runtime_codehash,
      f"evm/src/LeanSphincs.sol RUNTIME_CODEHASH does not match assembled runtime ({runtime_codehash})")

dep_src = read("evm", "src", "LeanSphincsDeployer.sol")
initcode_hash = "0x" + keccak256(initcode).hex()
m_ihash = re.search(r"INIT_CODE_HASH\s*=\s*(0x[0-9a-fA-F]{64})\s*;", dep_src)
check(m_ihash is not None and m_ihash.group(1).lower() == initcode_hash,
      f"evm/src/LeanSphincsDeployer.sol INIT_CODE_HASH does not match assembled initcode ({initcode_hash})")
m_init = re.search(r'return\s+hex"([0-9a-fA-F]+)"\s*;', dep_src)
check(m_init is not None and m_init.group(1).lower() == initcode.hex(),
      "evm/src/LeanSphincsDeployer.sol initCode() does not match assembled initcode")

if errors:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)
print("ok: evm/ bytecode, manifest, and wrappers match asm/, and formal/ is current")
