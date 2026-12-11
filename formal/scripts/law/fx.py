"""Fixed-point arithmetic with directed rounding on naturals: the value X stands for X / 2^P, P = 128.

Every function transcribes literally into the structurally recursive Lean functions of
`Proof/Rom/LoadLaw/Basic.lean` (`mulUp`, `divDn`, `expUp`, `expNegDn`, ...): only +, -, *, // by a power of two or by a
small natural, comparisons and bit shifts, never rational normalisation.  `_up` results are upper bounds and `_dn`
results lower bounds of the exact real value, given inputs that are bounds in the stated direction.
"""
from fractions import Fraction

P = 128
ONE = 1 << P


class CertError(Exception):
    """A failed soundness check.  Raised explicitly (never via `assert`, which `python -O` strips)."""


def require(cond, msg):
    if not cond:
        raise CertError(msg)


def up(x):
    """ceil(x * 2^P) for a Fraction / int x."""
    x = Fraction(x)
    return -((-x.numerator << P) // x.denominator)


def dn(x):
    """floor(x * 2^P) for a Fraction / int x."""
    x = Fraction(x)
    return (x.numerator << P) // x.denominator


def to_fr(X):
    """The exact value X / 2^P."""
    return Fraction(X, ONE)


def mul_up(a, b):
    """a * b rounded up."""
    return -((-a * b) >> P)


def mul_dn(a, b):
    """a * b rounded down."""
    return (a * b) >> P


def div_up(a, b):
    """ceil(a / b) as fixed point, a, b fixed point, b > 0 (checked)."""
    require(b > 0, "div_up: divisor must be > 0")
    return -((-a << P) // b)


def div_dn(a, b):
    """floor(a / b) as fixed point, b > 0 (checked)."""
    require(b > 0, "div_dn: divisor must be > 0")
    return (a << P) // b


def _exp_series(y, n, rnd_up):
    """sum_{j<n} y^j/j! for fixed-point y >= 0, rounded in the given direction."""
    t = ONE
    acc = 0
    for j in range(n):
        acc += t
        if rnd_up:
            t = -((-t * y) >> P)
            t = -((-t) // (j + 1))
        else:
            t = (t * y) >> P
            t = t // (j + 1)
    return acc, t   # t = (upper/lower bound of) y^n/n!


def _reduce(x):
    """s with x / 2^s <= 2^-6 (in fixed point)."""
    require(x >= 0, "exp: argument must be >= 0")
    s = 0
    lim = ONE >> 6
    while (x >> s) > lim or ((x >> s) == lim and x & ((1 << s) - 1)):
        s += 1
    return s


NTERMS = 20


def exp_up(x):
    """Upper bound of e^x, x >= 0 fixed point (taken as exact)."""
    s = _reduce(x)
    y = -((-x) >> s)            # ceil(x / 2^s)
    acc, t = _exp_series(y, NTERMS, True)
    v = acc + 2 * t             # remainder <= y^n/n! * e^y <= 2 y^n/n!  (y <= 1/64)
    for _ in range(s):
        v = mul_up(v, v)
    return v


def exp_dn(x):
    """Lower bound of e^x, x >= 0 fixed point."""
    s = _reduce(x)
    y = x >> s                  # floor
    acc, t = _exp_series(y, NTERMS, False)
    v = acc
    for _ in range(s):
        v = mul_dn(v, v)
    return v


EXPNEG_CAP = 256


def expneg_up(x):
    """Upper bound of e^{-x}, x >= 0.  Never capped (a cap would not be an upper bound)."""
    return div_up(ONE, exp_dn(x))


def expneg_dn(x):
    """Lower bound of e^{-x}, x >= 0.  Capped: returns 0 for x >= 256 (0 is a valid lower bound;
    at P = 128 the uncapped value is also 0 there, since e^{-89} < 2^-128)."""
    require(x >= 0, "expneg_dn: argument must be >= 0")
    if x >= (EXPNEG_CAP << P):
        return 0
    return div_dn(ONE, exp_up(x))

