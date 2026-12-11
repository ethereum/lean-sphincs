"""The potential Phi+ of the obligation OBL (`Proof/Rom/Potential/Obl.lean`), with directed-rounding enclosures.

  Phi+_nu(c, ch, u) = 1 - min(P, D) (1 + g),
     P = (1-u) e^{-(1+nu)u},  D = e^{-c(1+c nu)u},  g = m (1 - e^{-rho u}),
     kappa = min(2-c, 1/2) - nu;  m = min(1/1261, (2-c-nu)/ch, kappa/35) (m = 0 if kappa <= 0);  rho = kappa/m,
  with nu = 2^-144 and ch = c + n_T <= 17 c.

Atoms are evaluated as phi_eps(c, u) := Phi+_eps(c, 17c, u) with eps = 2^-120 in every nu-slot.
Phi+ is nondecreasing in nu (`PhiPlusAt_mono_e`) and in ch, so phi_eps >= Phi+_nu(c, ch, u).

The Lipschitz step (remainder R >= 0 with E[R] <= T1) is taken for phi_nu(c, u) := Phi+_nu(c, 17c, u)
with the EXACT nu, before the nu -> eps substitution:  E[phi_nu(Y + R)] <= E[phi_nu(Y)] + u E[R]
and then phi_nu(Y) <= phi_eps(Y) atomwise.  The constant is exactly u:

  Lemma (`phiNu_lip`).  For any nu > 0 and u in [6 nu, 1], c -> phi_nu(c, u) is
  continuous, nondecreasing and u-Lipschitz on c >= 0.  The claim is used for u in [812 nu, 1/2].
  Proof.  (i) P vs D for c <= 2: ln(1-u) <= -u - u^2/2 gives P <= e^{-(2+nu)u - u^2/2}, and
      c(1+c nu) <= 2 + 4 nu gives D >= e^{-(2+4nu)u}; since u^2/2 >= 3 nu u for u >= 6 nu, P <= D:
      the min is P for all c <= 2.
  (ii) ch-branch: for c < 2 - nu, 17 c < 35 and kappa <= 2-c-nu give (2-c-nu)/(17c) >= kappa/35, so
      m = min(1/1261, kappa/35).
  (iii) Piecewise derivative of phi_nu in c (one-sided at the finitely many kinks; phi_nu is continuous
      since kappa, m and g = m(1 - e^{-kappa u/m}) are continuous and g -> 0 as kappa -> 0+):
      - c < 3/2: kappa = 1/2 - nu and m are constant: derivative 0.
      - 3/2 <= c < 2 - nu with kappa >= 35/1261: m = 1/1261 constant, dkappa/dc = -1,
        d phi/dc = P * u e^{-kappa u/m} in [0, u]  (0 <= P <= 1).
      - kappa < 35/1261: m = kappa/35, rho = 35, g = kappa (1 - e^{-35u})/35,
        d phi/dc = P (1 - e^{-35u})/35 in [0, u]  (1 - e^{-35u} <= 35u).
      - 2 - nu <= c <= 2: m = 0, phi = 1 - P: derivative 0 (by (i)).
      - c > 2: m = 0, phi = max(1 - P, 1 - D); 1 - P is constant and
        d(1 - D)/dc = u (1 + 2c nu) e^{-c(1+c nu)u} <= u, because
        ln(1 + 2c nu) <= 2 c nu <= c u <= c(1 + c nu) u for u >= 2 nu.  A max of functions with
        derivatives in [0, u] is nondecreasing and u-Lipschitz.
  So phi_nu(c', u) - phi_nu(c, u) is in [0, u (c' - c)] for c <= c'.  QED
  (For u < 812 nu the OBL claim is not needed: x = u/nu >= 812.  Note that the eps-version
  phi_eps is NOT u(1 + 2^-60)-Lipschitz for u < 2 eps: its sup slope is e^{-1/2} sqrt(2 eps/u) u, about
  123 u at x = 812, which is why the Lipschitz step uses the exact nu.)
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
import fx
from stmt import EPS


class ParamsOBL:
    """Potential parameters; built from a Statement by `from_statement` (the checker never takes
    them from a certificate)."""
    obl = True

    def __init__(self, NTC=16, slack1=Fraction(1, 2 ** 109)):
        self.NTC = NTC
        self.slack1 = Fraction(slack1)      # target T(u) = 2u - slack1 u  (OBL: 2^-109)

    @staticmethod
    def from_statement(st):
        return ParamsOBL(NTC=st.NTC, slack1=st.slack1)

    def m_k(self, c, nu=EPS):
        """(m, kappa) of Phi+_nu(c, (1+NTC) c, .) with the given value in the nu-slot (default eps).
        At c = 0 the ch-branch (2-c-nu)/ch is absent (it tends to +infinity as c -> 0+), so
        m(0) = min(1/1261, kappa/35) = 1/1261: this is the convention that makes c -> phi(c, u)
        nondecreasing on [0, infinity)."""
        c = Fraction(c)
        k = min(2 - c, Fraction(1, 2)) - nu
        if k <= 0:
            return Fraction(0), k
        cands = [Fraction(1, 1261), k / 35]
        if c > 0:
            cands.append((2 - c - nu) / ((1 + self.NTC) * c))
        return min(cands), k


def _S_dn(c, U):
    U1 = fx.mul_up(fx.up(1 + EPS), U)
    P = fx.mul_dn(fx.ONE - U, fx.expneg_dn(U1))
    D = fx.expneg_dn(fx.up(c * (1 + c * EPS) * fx.to_fr(U)))
    return min(P, D)


def phi_up_obl(par, c, U):
    """Upper bound of phi_eps(c, u), u = U / 2^P; requires c >= 0, 0 <= U <= ONE."""
    fx.require(c >= 0 and 0 <= U <= fx.ONE, "phi: needs c >= 0 and 0 <= u <= 1")
    if U == 0:
        return 0
    S = _S_dn(c, U)
    m, k = par.m_k(c)
    if m == 0:
        return fx.ONE - S
    Mdn = fx.dn(m)
    x = fx.div_dn(fx.mul_dn(fx.dn(k), U), Mdn)
    g = fx.mul_dn(Mdn, fx.ONE - fx.expneg_up(x))
    return fx.ONE - fx.mul_dn(S, fx.ONE + g)


def phi_lo_obl(par, c, U):
    """LOWER bound of phi_0(c, u) := Phi+_0(c, 17c, u) (value 0 in every nu-slot), u = U / 2^P.
    Since Phi+ is nondecreasing in nu, phi_0 <= phi_nu (exact nu) <= phi_eps.  Rounding is the
    mirror image of phi_up_obl: upper bounds of S = min(P, D) and of the credit g, so
    1 - S (1 + g) is rounded down.  g(m, kappa) = m (1 - e^{-kappa u/m}) is nondecreasing in m, so
    it is evaluated consistently at m' = up(m) >= m (with x rounded up and e^{-x} rounded down).
    Clamped at 0 (phi_0 >= 0 for u in [0, 1]).  Requires c >= 0 and 0 <= u <= 1."""
    fx.require(c >= 0 and 0 <= U <= fx.ONE, "phi_lo: needs c >= 0 and 0 <= u <= 1")
    if U == 0:
        return 0                                        # phi(c, 0) = 1 - 1 * (1 + 0) = 0 exactly
    P_up = fx.mul_up(fx.ONE - U, fx.expneg_up(U))      # (1-u) e^{-u} >= (1-u) e^{-(1+nu) u}
    S_up = P_up
    if c > 0:
        S_up = min(P_up, fx.expneg_up(fx.dn(c * fx.to_fr(U))))     # e^{-cu} >= e^{-c(1+c nu)u}
    m, k = par.m_k(c, nu=0)
    if m == 0:
        return max(0, fx.ONE - S_up)
    Mup = fx.up(m)
    x_up = fx.div_up(fx.mul_up(fx.up(k), U), Mup)      # >= kappa u / m'
    g_up = fx.mul_up(Mup, fx.ONE - fx.expneg_dn(x_up))  # >= m' (1 - e^{-kappa u/m'}) >= g(m, kappa)
    return max(0, fx.ONE - fx.mul_up(S_up, fx.ONE + g_up))


def phi0_lo(par, U):
    """phi0_lo(u) <= phi0(u) := phi_nu(0, u) = 1 - P(u)(1 + (1/1261)(1 - e^{-1261 (1/2 - nu) u})),
    the floor of the de-Poissonization.  Nondecreasing in u on [0, 1] (`PhiPlusAt_zero_mono_u`); the cover
    uses phi0_lo(u0) as a floor on all of [u0, u1].  The Lean form is `phi0Lo` (`Proof/Rom/LoadLaw/Defs.lean`)."""
    return phi_lo_obl(par, Fraction(0), U)


def dphi_up_obl(par, c, U0, U1):
    """sup over [u0,u1] of d phi_eps/du  <=  max(-P', -D')(u0) (1 + g(u1)) - S(u1) g'(u1)."""
    fx.require(c >= 0 and 0 <= U0 <= U1 <= fx.ONE, "dphi: needs c >= 0 and 0 <= u0 <= u1 <= 1")
    e1 = 1 + EPS
    hp = fx.mul_up(fx.up(e1 + 1) - fx.mul_dn(fx.dn(e1), U0), fx.expneg_up(fx.mul_dn(fx.dn(e1), U0)))
    cc = c * (1 + c * EPS)
    hd = fx.mul_up(fx.up(cc), fx.expneg_up(fx.dn(cc * fx.to_fr(U0))))
    h = max(hp, hd)
    m, k = par.m_k(c)
    if m == 0:
        return h
    Mup, Mdn = fx.up(m), fx.dn(m)
    xg2 = fx.div_up(fx.mul_up(fx.up(k), U1), Mup)
    g_up = fx.mul_up(Mup, fx.ONE - fx.expneg_dn(xg2))
    A = fx.mul_up(h, fx.ONE + g_up)
    xg = fx.div_up(fx.mul_up(fx.up(k), U1), Mdn)
    Bl = fx.mul_dn(fx.mul_dn(_S_dn(c, U1), fx.dn(k)), fx.expneg_dn(xg))
    return max(0, A - Bl)


def lip_up(par, U):
    """Lipschitz constant in c of phi_nu(., u) (exact nu), valid for u in [812 nu, 1/2]: exactly u."""
    return U


def dlip_up(par, U1):
    """d/du of lip_up: 1."""
    return fx.ONE


def phi_float_obl(par, c, u):
    """phi_eps(c, u) in floating point, for the generator's choices (never in a check)."""
    import math
    if u == 0:
        return 0.0
    c = Fraction(c)
    S = min((1 - u) * math.exp(-u), math.exp(-float(c) * u))
    m, k = par.m_k(c)
    if m == 0:
        return 1 - S
    m, k = float(m), float(k)
    return 1 - S * (1 + m * (-math.expm1(-k * u / m)))


phi_up, dphi_up, phi_float = phi_up_obl, dphi_up_obl, phi_float_obl


def selftest_obl():
    """Compare the enclosures with floating-point values at random points (`python3 -I phi.py`)."""
    import math, random
    par = ParamsOBL()
    random.seed(2)
    for _ in range(4000):
        c = Fraction(random.randint(0, 6 << 10), 1 << 10)
        u = Fraction(random.randint(1, 1 << 20), 1 << 21) * Fraction(1, 2 ** random.randint(0, 12))
        U = fx.up(u)
        pu = float(fx.to_fr(phi_up(par, c, U)))
        pf = phi_float(par, c, float(u))
        fx.require(pu >= pf - 1e-15 and pu - pf < 1e-12, ('enclosure', c, u, pu, pf))
        d = phi_float(par, c + Fraction(1, 1024), float(u)) - pf
        fx.require(-1e-14 <= d <= float(u) / 1024 * (1 + 1e-9) + 1e-14, ('lip', c, u, d))
        u1 = u * Fraction(101, 100)
        D = float(fx.to_fr(dphi_up(par, c, U, fx.up(u1))))
        inc = phi_float(par, c, float(u1)) - pf
        fx.require(-1e-15 <= inc <= D * float(u1 - u) + 1e-15, ('deriv', c, u, inc, D))
        pl = float(fx.to_fr(phi_lo_obl(par, c, U)))
        fx.require(pl <= pf + 1e-15 and pf - pl < 1e-12 and pl <= pu, ('lower', c, u, pl, pf, pu))
    # phi0 at c = 0 equals phi at every c in (0, 1] (flat region), and is nondecreasing in u
    prev = 0
    for j in range(0, 1 << 12):
        U = (j * fx.ONE) >> 12
        lo0 = phi0_lo(par, U)
        fx.require(lo0 >= prev - (1 << 8), ('phi0 monotone', j))
        fx.require(lo0 <= phi_up_obl(par, Fraction(1, 2), U), ('phi0 <= phi', j))
        prev = lo0
    print("OBL phi self-test ok")


if __name__ == "__main__":
    selftest_obl()
