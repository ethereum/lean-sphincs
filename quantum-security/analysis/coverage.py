#!/usr/bin/env python3
"""FORS coverage rates of leanSphincs and the inputs of their kernel-checked certificates.

Parameters (`formal/Scheme/Spec.lean`): hash values of 18 bytes (144 bits); a hypertree of
height 28 (layers of 5, 5 and 18, the top layer last); FORS with `k = 16` trees of height
`a = 10`; the digest is one Keccak-256 call. A profile keeps the first `2^b` leaves of the
top tree (standard users `b = 10`, automated users `b = 18`), so its kept subtree holds
`2^kept` FORS instances with `kept = b + 10`, and may sign `N` messages (340,000 and
32,610,000).

**The coverage probability.** The signer's randomizer walk lands every signed message
uniformly in the kept subtree, so the load of one kept instance is `Bin(N, 2^-kept)`, and a
signature on an instance opens one uniform leaf of each of its `k` FORS trees. A forger's
digest of an unsigned message is a fresh uniform value: it lands in the kept subtree with
probability `2^(kept - 28)` and then on an instance of load `m`, where its `k` leaf selectors
are all opened with probability `c(m) = (1 - (1 - 2^-a)^m)^k` (the trees are independent).
The coverage probability is therefore

    coverage_probability(N) = 2^(kept - 28) · E_{m ~ Bin(N, 2^-kept)} [ c(m) ],

and the *coverage rate* is this probability in units of `2^-144`, the probability of a hit
on one hidden 144-bit target (design note §3.5, `coverage_rate · 2^-144`).

**The certificate** (`formal/Quantum/CoverageCertificate.lean`). The kernel checks an upper
bound on `E[c(m)]` in exact rational arithmetic, in three parts, for a cut `M₀` and an
expansion length `I`:

* the loads below the cut: `Σ_{m < M₀} C(N, m) p^m (1 - p)^(N - m) c(m)` with `p = 2^-kept`,
  where the factor `(1 - p)^(N - M₀)`, common to all terms, is bounded by the reciprocal of
  the first `I` terms of `(1 + p)^(N - M₀)`, since `(1 - p)^K (1 + p)^K ≤ 1`;
* the loads from the cut on, by the geometric tail `C(N, M₀) p^M₀ / (1 - r)` with the ratio
  `r = N p / (M₀ + 1)` (`c(m) ≤ 1` and `(1 - p)^(N - m) ≤ 1` there);
* the probability `2^(kept - 28)` of landing in the kept subtree.

This script computes the rates in floating point, the certificates' exact rationals, and
the lifetime at which a rate reaches a target. Run:
`python3 -I quantum-security/analysis/coverage.py`.
It must agree with the parameters of `formal/Scheme/Spec.lean` and the constants of
`formal/Quantum/CoverageCertificate.lean`; the Lean file names the rational bounds it checks.
"""
import math
from fractions import Fraction

HASH_BITS = 144
HYPERTREE_HEIGHT = 28
LAYERS_BELOW_TOP = 10
FORS_TREES = 16
FORS_HEIGHT = 10

PROFILES = {
    "standard": {"b": 10, "limit": 340_000},
    "automated": {"b": 18, "limit": 32_610_000},
}


def kept_bits(profile):
    return PROFILES[profile]["b"] + LAYERS_BELOW_TOP


def covered_fraction(m, k=FORS_TREES, a=FORS_HEIGHT):
    """`c(m)`: the probability that a fresh digest's `k` leaf selectors are all opened on an
    instance of load `m`."""
    return (1.0 - (1.0 - 2.0 ** -a) ** m) ** k


def log2_binomial_pmf(N, p, m):
    return (math.lgamma(N + 1) - math.lgamma(m + 1) - math.lgamma(N - m + 1)) / math.log(2) \
        + m * math.log2(p) + (N - m) * math.log2(1.0 - p)


def expected_covered_fraction(N, kept, k=FORS_TREES, a=FORS_HEIGHT):
    """`E_{m ~ Bin(N, 2^-kept)} [c(m)]` in floating point; the loads beyond 400 are negligible
    at these means (below 0.4)."""
    p = 2.0 ** -kept
    return sum(2.0 ** log2_binomial_pmf(N, p, m) * covered_fraction(m, k, a)
               for m in range(min(N, 400) + 1))


def coverage_rate(N, kept, k=FORS_TREES, a=FORS_HEIGHT):
    """The coverage probability in units of `2^-144`."""
    return 2.0 ** (HASH_BITS + kept - HYPERTREE_HEIGHT) * expected_covered_fraction(N, kept, k, a)


def lifetime(kept, target, k=FORS_TREES, a=FORS_HEIGHT):
    """The largest `N` whose coverage rate is at most `target`."""
    low, high = 1, 1
    while coverage_rate(high, kept, k, a) <= target:
        high *= 2
    while high - low > 1:
        mid = (low + high) // 2
        if coverage_rate(mid, kept, k, a) <= target:
            low = mid
        else:
            high = mid
    return low


def certificate(N, kept, cut, terms, k=FORS_TREES, a=FORS_HEIGHT):
    """The exact rational parts of the certificate's bound on `E[c(m)]`: the loads below the
    cut (with the expansion factor applied), the geometric tail, and the ratio `r`."""
    p = Fraction(1, 2 ** kept)
    miss = 1 - Fraction(1, 2 ** a)
    below = sum(Fraction(math.comb(N, m)) * p ** m * (1 - miss ** m) ** k for m in range(cut))
    expansion = sum(Fraction(math.comb(N - cut, i)) * p ** i for i in range(terms))
    ratio = N * p / (cut + 1)
    tail = Fraction(math.comb(N, cut)) * p ** cut / (1 - ratio)
    return below / expansion, tail, ratio


def certified_rate(N, kept, cut, terms, k=FORS_TREES, a=FORS_HEIGHT):
    """The certificate's bound on the coverage rate, exact."""
    below, tail, _ = certificate(N, kept, cut, terms, k, a)
    return (below + tail) * Fraction(2) ** (HASH_BITS + kept - HYPERTREE_HEIGHT)


def lean_constant(rate, digits=4):
    """The numerator `d` of the smallest `d / 10^digits` at or above `rate`."""
    return math.ceil(rate * 10 ** digits)


if __name__ == "__main__":
    CUT, TERMS = 40, 24
    print("# Coverage rates (units of 2^-144) at the limits of formal/Scheme/Spec.lean")
    for name, profile in PROFILES.items():
        kept, N = kept_bits(name), profile["limit"]
        rate = coverage_rate(N, kept)
        mean_load = N / 2 ** kept
        print(f"{name}: kept bits {kept}, limit {N:,}, mean load {mean_load:.4f}, "
              f"rate {rate:.5f} = 2^{math.log2(rate):.3f}")
        for target in (1.0, 2.0, 4.0):
            print(f"  lifetime at rate {target}: {lifetime(kept, target):,}")
    print(f"\n# Certificates: cut M0 = {CUT}, expansion terms I = {TERMS}")
    for name, profile in PROFILES.items():
        kept, N = kept_bits(name), profile["limit"]
        below, tail, ratio = certificate(N, kept, CUT, TERMS)
        unit = Fraction(2) ** (HASH_BITS + kept - HYPERTREE_HEIGHT)
        rate = certified_rate(N, kept, CUT, TERMS)
        const = lean_constant(rate)
        print(f"{name}: ratio r = {float(ratio):.4e}, below the cut {float(below * unit):.6f}, "
              f"tail {float(tail * unit):.3e}, certified rate {float(rate):.6f}, "
              f"Lean constant {const} / 10^4 (slack {float(const / 10 ** 4 - rate):.2e})")
        assert rate <= Fraction(const, 10 ** 4)
