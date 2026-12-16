#!/usr/bin/env python3
"""Checks that the repository is consistent. Exits 1 and lists what differs.

    python3 scripts/check.py            (needs pycryptodome + geas v0.3.3, as evm/gen.py does)
    python3 scripts/check.py --write    writes the generated files instead of comparing them
    python3 scripts/check.py --built    records the Lean sources as built: run it after `lake build` succeeds

- the generated files are what their generators give now: the Geas verifier, its bytecode, manifest,
  Solidity wrappers and Foundry tests (evm/gen.py), and formal/StatementsCheck.lean (below, from the cost model);
- evm/gas.json measures that verifier with those tests (provenance hashes, metadata, and exact gas model);
- the Lean sources are the ones built last (formal/BUILT).

The proofs are checked by `lake build`, not here: it also runs formal/AxiomsCheck.lean (the theorems use no
`sorry` and no axiom beyond Lean's three). formal/StatementsCheck.lean states the security level, the
limits, the parameters, the size and the costs to Lean, which fails to build if a theorem or a definition differs.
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


# ---------------------------------------------------------------- formal/BUILT: the Lean sources of the last build

FORMAL = os.path.join(ROOT, "formal")
sources = sorted(p for p in glob.glob(os.path.join(FORMAL, "**", "*.lean"), recursive=True) if "/.lake/" not in p)
built = hashlib.sha256(b"".join(open(p, "rb").read() for p in sources)).hexdigest() + "\n"
if "--built" in sys.argv:
    open(os.path.join(FORMAL, "BUILT"), "w").write(built)
    sys.exit(0)
check(os.path.exists(os.path.join(FORMAL, "BUILT")) and read("formal", "BUILT") == built,
      "formal/ changed since the build that formal/BUILT records: build it, then `scripts/check.py --built`")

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

evm_generated, vectors = gen.generated_files()
generated = {"formal/StatementsCheck.lean": statements, **evm_generated}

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

# ---------------------------------------------------------------- evm/gas.json provenance & numerical consistency

gas = json.loads(read("evm", "gas.json"))
manifest = json.loads(read("evm", "bytecode", "leansphincs.json"))
solc_pin, evm_pin = gen.foundry_config()

hash_pins = [
    ("main_eas_sha256", ("asm", "main.eas")),
    ("ctor_eas_sha256", ("asm", "ctor.eas")),
    ("runtime_hex_sha256", ("bytecode", "leansphincs.hex")),
    ("initcode_hex_sha256", ("bytecode", "leansphincs_initcode.hex")),
    ("manifest_sha256", ("bytecode", "leansphincs.json")),
    ("interface_sha256", ("src", "ILeanSphincs.sol")),
    ("library_sha256", ("src", "LeanSphincs.sol")),
    ("deployer_sha256", ("src", "LeanSphincsDeployer.sol")),
    ("test_sha256", ("test", "LeanSphincs.t.sol")),
    ("gen_py_sha256", ("gen.py",)),
    ("foundry_toml_sha256", ("foundry.toml",)),
]
check(all(gas.get(key) == gen.file_sha256(*rel) for key, rel in hash_pins),
      "evm/gas.json provenance hashes are stale: `evm/gen.py --measure`")

check(gas.get("verifier") == "LeanSphincs"
      and gas.get("geas") == gen.GEAS_VERSION
      and gas.get("solc") == solc_pin
      and gas.get("evm_version") == evm_pin == gen.EVM_VERSION
      and gas.get("n") == S.N
      and gas.get("layers") == list(S.LAYERS)
      and gas.get("fors") == [S.FORS_TREES, S.FORS_HEIGHT]
      and gas.get("wots") == [S.CHAINS, S.CHAIN_LENGTH, S.TARGET_SUM]
      and gas.get("signature_bytes") == S.SIZE
      and gas.get("calldata_bytes") == S.CALLDATA
      and gas.get("runtime_bytes") == manifest["byte_length"]
      and gas.get("initcode_bytes") == manifest["initcode_byte_length"]
      and gas.get("hash_calls") == S.VERIFY_CALLS
      and gas.get("permutations") == S.VERIFY,
      "evm/gas.json metadata or tool configuration mismatches scheme/manifest/foundry.toml")

try:
    model = gas["execution_gas_model"]
    base = model["base"]
    merkle_bit_cost = model["merkle_zero_bit_cost"]
    cost = model["digit_costs"]
    check(type(base) is int and base > 0
          and merkle_bit_cost == 3
          and cost == [0] + [-(d - 1) for d in range(1, S.CHAIN_LENGTH)],
          "evm/gas.json execution_gas_model does not match expected Geas branch/ladder cost structure")
    bound, min_bound, _ = gen.gas_bounds(base, merkle_bit_cost, cost)
    check(gas.get("execution_gas") == bound and bound > 0,
          f"evm/gas.json execution_gas ({gas.get('execution_gas')}) != DP model bound ({bound})")

    worst_str = model.get("worst_layer_digits", "")
    check(isinstance(worst_str, str) and len(worst_str) == S.CHAINS
          and all(ch in "0123456789abcdef" for ch in worst_str),
          "evm/gas.json worst_layer_digits is malformed")
    if isinstance(worst_str, str) and len(worst_str) == S.CHAINS and all(ch in "0123456789abcdef" for ch in worst_str):
        worst_digits = [int(ch, 16) for ch in worst_str]
        w_counts = [0] * S.CHAIN_LENGTH
        for d in worst_digits:
            w_counts[d] += len(S.LAYERS)
        max_zbits = S.FORS_TREES * S.FORS_HEIGHT + S.HEIGHT if merkle_bit_cost >= 0 else 0
        check(sum(worst_digits) == S.TARGET_SUM
              and gen.predicted_gas(base, merkle_bit_cost, cost, max_zbits, w_counts) == bound,
              "evm/gas.json worst_layer_digits does not witness execution_gas")

    expected_vec_gas = [
        gen.predicted_gas(base, merkle_bit_cost, cost, *gen.signature_features(pk, m, sig))
        for _, pk, m, sig in vectors
    ]
    expected_vec_zeros = [gen.call(pk, m, sig).count(0) for _, pk, m, sig in vectors]
    check(gas.get("execution_gas_of_each_vector") == expected_vec_gas,
          "evm/gas.json execution_gas_of_each_vector disagrees with gas model on accepted vectors")
    check(gas.get("calldata_zero_bytes_of_each_vector") == expected_vec_zeros,
          "evm/gas.json calldata_zero_bytes_of_each_vector disagrees with ABI-encoded vectors")

    sample = gas["execution_gas_sample"]
    check(sample.get("signatures") == gen.GAS_SAMPLE
          and all(type(sample.get(k)) is int for k in ("least", "mean", "largest"))
          and min_bound <= sample["least"] <= sample["mean"] <= sample["largest"] <= bound,
          "evm/gas.json execution_gas_sample is inconsistent with model bounds")

    inv = gas["execution_gas_of_invalid_digit_sums"]
    check(inv.get("counters") == gen.INVALID_COUNTERS
          and isinstance(inv.get("of_each_layer"), list)
          and len(inv["of_each_layer"]) == len(S.LAYERS)
          and all(type(x) is int and 0 < x < min_bound for x in inv["of_each_layer"]),
          "evm/gas.json execution_gas_of_invalid_digit_sums is inconsistent with model bounds")
except Exception as exc:
    check(False, f"evm/gas.json validation error: {exc}")

if errors:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)
print("ok: the generated files are current, evm/gas.json measures this verifier, formal/ is the tree built last")
