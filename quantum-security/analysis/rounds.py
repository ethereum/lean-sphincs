#!/usr/bin/env python3
"""The honest rounds of leanSphincs and the floor they put on the quantum bound.

Mirrors `honestRoundBound` of `formal/Quantum/SignerRounds.lean` (with `keygenRoundBound` of
`formal/Quantum/RoundCounts.lean` and `derivationBlocks` of `formal/Quantum/SeedStage.lean`)
and prints, per pruning profile, the numbers that `formal/Quantum/ProfileRounds.lean` states:

* `R = honestRoundBound` and the exponent `r` with `R <= 2^r` (`honestRoundBound_..._le`);
* the separation rate `<= 2^-(143 - r)`, the non-head rate `<= 2^-(144 - r)` and the cells rate
  `<= (K + 1) 2^-(512 - 2r) + 2^-(143 - r)` (`cellsRate_le_of_le`);
* the floor at `K = 2` with the clean coins uncounted, `<= 2^-(142 - r)` (`floor_le_...`), and
  with them counted under the structural hypothesis, `<= 2^-e` with `e = 141 - r`
  (`structureFloor_le_...`);
* the least work it needs: `C_grover^2 * W_min >= 2^(144 - e)` (`floor_absorbed` of
  `formal/Quantum/Statement.lean`), and `W_min` at a given `C_grover`.

When the parameters change, run this script, update the exponents in
`formal/Quantum/ProfileRounds.lean` (the kernel evaluations there fail until they match) and the
numbers in `quantum-security/OPEN-DECISIONS.md` §1.4. The rates below are for `lambda = 144`
(hash values of 18 bytes, the Keccak rate 1088); a change of the hash length changes the
formulas of `separationRate`, `nonHeadRate` and `cellsRate` too.

Usage: `python3 rounds.py [C_grover]` (default 50, the design note's estimate).
"""

import math
import sys

PROFILES = {
    # name: (H, layers, low, b, k, a)   -- formal/Proof/Scheme/Basic.lean
    "standard": (28, 3, 5, 10, 16, 10),
    "automated": (28, 3, 5, 18, 16, 10),
}
HASH_BYTES = 18
CHAINS = 36  # v
CHAIN_LENGTH = 16  # w
ENCODING_ATTEMPT_LIMIT = 2 ** 32
TARGET_SUM = 340


def honest_round_bound(H, layers, low, b, k, a):
    n, v, w = HASH_BYTES, CHAINS, CHAIN_LENGTH
    shake_bytes = n * max(v, 2 ** a)
    derivation_blocks = (shake_bytes - 1) // 136 + 1
    leaf_rounds = (n + 22 + v * n) // 136 + 1
    leaf_cost = derivation_blocks + v * (w - 1) + leaf_rounds
    max_layer_height = H - low * (layers - 1)
    subtree_height = low * (layers - 1) + b
    kept = b  # keptHeight topLayer = subtreeHeight - heightBelow topLayer
    keygen = derivation_blocks + (derivation_blocks + (2 ** kept * (leaf_cost + 1) - 1)
                                  + (max_layer_height - kept))
    roots_rounds = (n + 22 + k * n) // 136 + 1
    fors_root = derivation_blocks + (2 ** (a + 1) - 1)
    fors_key = k * fors_root + roots_rounds
    ots_sign = ENCODING_ATTEMPT_LIMIT + (derivation_blocks + v * (w - 1))
    tree_root = derivation_blocks + (2 ** max_layer_height * (leaf_cost + 1) - 1) + max_layer_height
    tree_path = derivation_blocks + max_layer_height * (2 ** max_layer_height * (leaf_cost + 1))
    sign_layer = tree_root + fors_key + ots_sign + tree_path
    index_calls = k * fors_root + layers * sign_layer
    return keygen + 2 ** subtree_height * index_calls


def expected_counter_attempts():
    counts = [1]
    for _ in range(CHAINS):
        nxt = [0] * (len(counts) + CHAIN_LENGTH - 1)
        for i, c in enumerate(counts):
            for d in range(CHAIN_LENGTH):
                nxt[i + d] += c
        counts = nxt
    return CHAIN_LENGTH ** CHAINS / counts[TARGET_SUM]


def main():
    c_grover = float(sys.argv[1]) if len(sys.argv) > 1 else 50.0
    print(f"expected WOTS+C counter attempts: {expected_counter_attempts():.1f}"
          f" (limit 2^{int(math.log2(ENCODING_ATTEMPT_LIMIT))})")
    for name, params in PROFILES.items():
        R = honest_round_bound(*params)
        r = (R - 1).bit_length()  # least r with R <= 2^r
        e = 142 - r  # floor without the clean coins counted
        e_clean = 141 - r  # floor with the clean coins counted (structural hypothesis)
        need = 144 - e_clean
        w_min = 2 ** need / c_grover ** 2
        print(f"{name}: R = {R} (2^{math.log2(R):.2f}), R <= 2^{r}")
        print(f"  separation rate <= 2^-{143 - r}, non-head rate <= 2^-{144 - r},"
              f" cells rate <= (K + 1) 2^-{512 - 2 * r} + 2^-{143 - r}")
        print(f"  floor at K = 2 <= 2^-{e} (clean coins uncounted),"
              f" <= 2^-{e_clean} (clean coins counted)")
        print(f"  least work: C_grover^2 * W_min >= 2^{need};"
              f" at C_grover = {c_grover:g}: W_min >= 2^{math.log2(w_min):.2f}"
              f" (sequential: queries >= 2^{math.log2(w_min) / 2:.2f})")


if __name__ == "__main__":
    main()
