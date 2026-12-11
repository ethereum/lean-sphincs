"""The statement that a certificate is checked against (`Statement` of `Proof/Rom/LoadLaw/Basic.lean`).

Everything in `Statement` is fixed by the claim being proved: the profile (L = 2^b kept instances), the signature
limit, the Poissonization shift, the grids, the law settings, the potential and the target.  A certificate never
supplies any of these: `cert.verify(statement, cert)` reads them from here and recomputes every derived quantity
(p_up, the law, T1, the windows and kmax per class) itself.

`Statement.check()` raises `fx.CertError` unless every precondition of the soundness argument holds; it is the
Python form of `statementOk`.  Loads 1..RL form the low part (Chernoff bound on the fine grid 2^-GF), loads RL+1..RX
the exact block (windowed Poisson tables on the fine grid), loads RX+1..RH the high block (truncated Poisson tables
on the grid 2^-G), and loads above RH the heavy part (first moment).  The Poissonization parameter z is a statement
constant (Lambda = Nsig + ceil(z sqrt N)); the de-Poissonization tail p_up >= Pr[Pois(Lambda) <= Nsig - 1] and the
check p_up < 1 are computed by the checker (`law.py`), never read from a certificate.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dataclasses import dataclass, field
from fractions import Fraction
import math
import fx
from fx import require

NU = Fraction(1, 2 ** 144)      # nu = 2^-144: one digest query covers a fraction nu of the 144-bit digest space
EPS = Fraction(1, 2 ** 120)     # nu-slot over-approximation used when evaluating atoms (EPS >= nu)
X_MIN = 812                     # x = q + 812 >= 812, so u = x nu >= 812 nu
U_MIN = X_MIN * NU              # the claim is for u in [U_MIN, 1/2]
U_MAX = Fraction(1, 2)          # x < 2^143  <=>  u < 1/2
SLACK1 = Fraction(1, 2 ** 109)  # target 2u - SLACK1 u = 2u (1 - 2^-110)


def dP_of(N, kP=Fraction(3)):
    """ceil(kP * sqrt(N)) in exact integer arithmetic (smallest d >= 0 with d^2 >= kP^2 N)."""
    kP = Fraction(kP)
    t = kP * kP * N
    d = math.isqrt(t.numerator // t.denominator)
    while Fraction(d * d) < t:
        d += 1
    while d > 0 and Fraction((d - 1) ** 2) >= t:
        d -= 1
    return d


def default_z(b):
    """The Poissonization parameter of the two profiles: 3 automated (b = 28), 5/2 standard (b = 20)."""
    return Fraction(3) if b >= 28 else Fraction(5, 2)


def default_J(r):
    """The class-detail depth J_r of load r: 4 for r <= 6, 2 for r <= 8, 1 above."""
    return 4 if r <= 6 else (2 if r <= 8 else 1)


@dataclass(frozen=True)
class Statement:
    b: int                       # profile: L = 2^b instances
    N: int                       # claimed signature limit
    Nsig: int                    # signatures in the load law: N + 64 (the 64 extra views absorb the phantoms)
    dP: int                      # Poissonization shift: Lambda = Nsig + dP, dP = ceil(z sqrt(N)) (checked)
    z: Fraction = Fraction(3)    # Poissonization parameter (statement constant; any z >= 0 is sound)
    depoisson: str = 'floor'     # 'floor': e <= (E - p phi0)/(1 - p) (the Lean checker); 'plain': e <= E/(1 - p)
    G: int = 10                  # grid: delta = 2^-G
    RL: int = 2                  # low loads 1..RL (Chernoff, on the fine grid 2^-GF)
    RX: int = 4                  # exact loads RL+1..RX: windowed Poisson tables, convolved on the fine grid 2^-GF
    GF: int = 14                 # fine grid of the low part and the exact block: 2^-GF (G <= GF <= 44)
    RH: int = 13                 # high loads RX+1..RH (compound Poisson on the 2^-G grid); heavy > RH (first moment)
    Jsched: tuple = ()           # J per class-detailed load r = RL+1..RH (class-detail depth)
    isplit_c: int = 4            # uniform grid up to c = isplit_c, geometric beyond
    gamma: Fraction = Fraction(65, 64)
    ptiny: Fraction = Fraction(1, 10 ** 20)
    low_tail: Fraction = Fraction(1, 10 ** 20)
    mu_min: Fraction = Fraction(1, 10 ** 15)
    slack1: Fraction = SLACK1    # target T(u) = 2u - slack1 u  (the obligation OBL: slack1 = 2^-109)
    eps: Fraction = EPS
    NTC: int = 16                # ch <= (1 + NTC) c
    u_min: Fraction = U_MIN
    u_max: Fraction = U_MAX

    @staticmethod
    def make(b, N, z=None, **kw):
        """The statement of profile b at limit N; z defaults to `default_z(b)`, other fields to the defaults."""
        RL = kw.get('RL', 2)
        RH = kw.get('RH', 13)
        kw.setdefault('Jsched', tuple(default_J(r) for r in range(RL + 1, RH + 1)))
        z = default_z(b) if z is None else Fraction(z)
        return Statement(b=b, N=N, Nsig=N + 64, dP=dP_of(N, z), z=z, **kw)

    def J(self, r):
        """J_r, for RL < r <= RH."""
        return self.Jsched[r - self.RL - 1]

    def lam(self):
        """The per-instance Poisson intensity lambda = (Nsig + dP)/2^b."""
        return Fraction(self.Nsig + self.dP, 1 << self.b)

    def check(self):
        """Preconditions of the soundness argument; raises fx.CertError."""
        for name in ('b', 'N', 'Nsig', 'dP', 'G', 'GF', 'RL', 'RX', 'RH', 'isplit_c', 'NTC'):
            require(isinstance(getattr(self, name), int), f"statement: {name} must be an int")
        require(self.b > 0, "statement: b > 0")
        require(self.N >= 1 and self.Nsig == self.N + 64, "statement: Nsig = N + 64")
        require(self.Nsig >= 2, "statement: Nsig >= 2 (tau uses k = Nsig - 1 >= 1)")
        require(isinstance(self.z, Fraction) and self.z >= 0, "statement: z must be a Fraction >= 0")
        require(self.dP == dP_of(self.N, self.z), "statement: dP = ceil(z sqrt(N))")
        require(self.Nsig + self.dP > self.Nsig - 1, "statement: Lambda = Nsig + dP > Nsig - 1")
        require(self.dP <= self.Nsig - 1, "statement: dP <= Nsig - 1 (Robbins exponent >= 0)")
        require(self.depoisson in ('floor', 'plain'), "statement: depoisson must be 'floor' or 'plain'")
        require(self.G >= 1, "statement: G >= 1")
        require(1 <= self.RL < self.RX <= self.RH, "statement: 1 <= RL < RX <= RH")
        require(self.G <= self.GF <= 44, "statement: G <= GF <= 44 (fine grid)")
        require(len(self.Jsched) == self.RH - self.RL, "statement: one J per high load")
        require(all(isinstance(j, int) and 0 <= j <= 16 for j in self.Jsched), "statement: 0 <= J <= 16")
        require(self.isplit_c >= 1, "statement: isplit_c >= 1")
        require(Fraction(self.gamma) > 1, "statement: gamma > 1")
        require(Fraction(self.ptiny) >= 0, "statement: ptiny >= 0")
        require(0 < Fraction(self.low_tail) <= 1, "statement: 0 < low_tail <= 1")
        require(Fraction(self.mu_min) >= 0, "statement: mu_min >= 0")
        lam = self.lam()
        # p_low <= pi_{RL+1} / (1 - lam/(RL+2)) (and p_H, with RX >= RL) needs a convergent geometric ratio
        require(lam < self.RL + 2, "statement: lambda < RL + 2 (p_low geometric bound)")
        # heavy-tail first moment: ratio lam/(RH+2) * ((RH+2)/(RH+1))^16 < 1
        r1 = self.RH + 1
        require(lam / (r1 + 1) * Fraction(r1 + 1, r1) ** 16 < 1, "statement: heavy-tail ratio < 1")
        # the potential and the target are fixed by the obligation OBL:
        # target T(u) = (2 - slack1) u, and slack1 >= 2^-109 proves OBL or something stronger
        require(SLACK1 <= Fraction(self.slack1) < 2, "statement: 2^-109 <= slack1 < 2")
        require(self.eps == EPS and EPS >= NU, "statement: eps = 2^-120 >= nu")
        require(self.NTC == 16, "statement: ch <= 17 c")
        require(self.u_min == U_MIN and self.u_max == U_MAX, "statement: u-range [812 nu, 1/2]")
        return True

    def summary(self):
        """The statement as it is echoed in a JSON certificate."""
        return dict(b=self.b, N=self.N, Nsig=self.Nsig, dP=self.dP, z=str(self.z), depoisson=self.depoisson,
                    G=self.G, GF=self.GF, RL=self.RL, RX=self.RX, RH=self.RH,
                    Jsched=list(self.Jsched), isplit_c=self.isplit_c, gamma=str(self.gamma),
                    ptiny=str(self.ptiny), low_tail=str(self.low_tail), mu_min=str(self.mu_min))
