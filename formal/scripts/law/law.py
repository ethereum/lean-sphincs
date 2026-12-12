"""The dominating law of the coverage C of one key, recomputed from the statement and the Chernoff thetas.

`Law` is the Python form of `lawOk` (`Proof/Rom/LoadLaw/Law.lean`), which recomputes the same law bit for bit.  C is in
units of nu per digest query:

  C = sum over kept instances i of c_i,  c_i = 2^-44 * prod_{kappa<16} d_{i,kappa},
  d_{i,kappa} = number of distinct opened leaves (of 1024) in tree kappa of instance i.

Pipeline (each step is an inequality proved in `Proof/Rom/LoadLaw/`):
  (P) monotone Poissonization, Lam = Nsig + dP with dP = ceil(z sqrt N) (statement):
      tau = p_up >= Pr[Pois(Lam) <= Nsig-1] (Robbins' Stirling bound and a geometric tail; checked 0 <= p_up < 1),
      and E_mult(Nsig)[phi(C)] <= (E_Pois(Lam)[phi(C)] - p_up phi(0)) / (1 - p_up) ('floor', the Lean checker's
      mode), or E_mult(Nsig)[phi(C)] <= E_Pois(Lam)[phi(C)] / (1 - p_up) ('plain').
      Per-instance loads become iid Pois(lam), lam = Lam / L.
  (S) split each instance by load: LOW (1..RL), EXACT (RL+1..RX), HIGH (RX+1..RH), HEAVY (> RH).
      Condition on H = the set of instances with load > RX and their types; p_H >= Pr[load > RX].
      Given H, the other n <= L instances are iid with the law conditional on load <= RX.
      LOW: per instance A = V 1[load <= RL] is replaced by A~ >= A, A~ = V on {load <= RL} and a fresh
      draw of (V | load <= RL) otherwise, so A~ is independent of the exact one-hot vector X; the sum
      of the A~ has survival bounded by a Chernoff bound uniform in H (intensity F = L / (1 - p_low),
      p_low >= Pr[load > RL]), giving Q_low on the fine grid 2^-GF.
      EXACT: the one-hot class vector X over loads RL+1..RX (total probability s <= sE given load <= RX)
      is dominated by independent Poisson counts with intensities c L p_j / (1 - p_H),
      c = 1 + sE/(2(1 - sE)) >= -ln(1 - s)/s (`Proof/Rom/LoadLaw/LawSubset.lean`);
      each count gets a windowed Poisson table (ratio method, normalisation anchor), the tables are
      summed onto fine-grid shifts and convolved with Q_low on the fine grid, then the result is
      rounded up to the 2^-G grid.
      HIGH: the unconditional one-hot vector over loads RX+1..RH is dominated, jointly, by
      independent Poisson counts with intensities mu_j >= L p_j / (1 - p_H).
  (D) dominating 'super-law' Q on a grid (positions rounded up, pmf rounded up, total mass >= 1),
      plus a first-moment term T1 >= E[R] for the remainder R >= 0: the HEAVY loads, the truncated
      Poisson tails (exact windows and high tables), and the low part above the last Chernoff point.
Result, for every phi(., u) with values in [0, 1] that is nondecreasing and u-Lipschitz in c ('floor' mode):
  E_mult[phi(C, u)] <= ( sum_i q_i phi(a_i, u) + u * T1 - p_up phi(0, u) ) / (1 - tau).
All checks raise fx.CertError (no `assert`).  The only float use is the generator-mode choice of the
Chernoff parameters theta_j, which are certificate data (any theta > 0 is sound).
"""
import math
from bisect import bisect_left
from fractions import Fraction
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fx
from fx import require

M = 1024
K = 16
SHIFT = 44          # c_i = prod d / 2^44  (2^116 / 1024^16)


def falling(n, k):
    r = 1
    for i in range(k):
        r *= (n - i)
    return r


def stirling2(n, k):
    S = [[0] * (n + 1) for _ in range(n + 1)]
    S[0][0] = 1
    for i in range(1, n + 1):
        for j in range(1, i + 1):
            S[i][j] = j * S[i - 1][j] + S[i - 1][j - 1]
    return S[n][k]


def tree_counts(r):
    """{d: number of ordered r-tuples over 1024 symbols with exactly d distinct}; total 1024^r."""
    return {d: stirling2(r, d) * falling(M, d) for d in range(1, r + 1)}


def tree_moments(r):
    cnt = tree_counts(r)
    den = M ** r
    e1 = Fraction(sum(d * w for d, w in cnt.items()), den)
    e2 = Fraction(sum(d * d * w for d, w in cnt.items()), den)
    return e1, e2


def instance_classes(r, J):
    """Collision classes of one load-r instance: list of (prob Fraction, value-numerator prod).
    Tree states: d=r (w0), d=r-1 (w1), d<=r-2 (w2, valued r-2).  Class (j1,j2), j1+j2<=J exact;
    every class with > J deficient trees is folded into the value r^(16-J) (r-1)^J (upward)."""
    w0 = falling(M, r)
    w1 = (r * (r - 1) // 2) * falling(M, r - 1)
    w2 = M ** r - w0 - w1
    den = (M ** r) ** K
    out = []
    mass = 0
    for j1 in range(J + 1):
        for j2 in range(J + 1 - j1):
            j0 = K - j1 - j2
            mult = math.factorial(K) // (math.factorial(j0) * math.factorial(j1) * math.factorial(j2))
            wt = mult * w0 ** j0 * w1 ** j1 * w2 ** j2
            mass += wt
            out.append([Fraction(wt, den), r ** j0 * (r - 1) ** j1 * max(r - 2, 0) ** j2, (j1, j2)])
    rest = Fraction(den - mass, den)
    if rest > 0:
        vfold = r ** (K - J) * (r - 1) ** J
        for o in out:
            if o[1] == vfold and o[2] == (J, 0):
                o[0] += rest
                break
    return [(p, v) for p, v, _ in out if p > 0]


KMAX_STOP_SHIFT = 12            # kmax rule: stop once the pmf bound is < ptiny * 2^-12


def pois_pmf_up(mu, ptiny):
    """Truncated Poisson table with a deterministic integer stopping rule (no floats).

    mu: the intensity, an exact dyadic Fraction at precision P.  The table t_k is
        t_0 = expneg_up(MU),  t_{k+1} = ceil(mul_up(t_k, MU) / (k + 1)),
    so t_k >= e^{-mu} mu^k / k! for every k.
    kmax := the least k >= 1 with  k * ONE > MU + ONE  (i.e. k > mu + 1)  and  t_k < (up(ptiny) >> 12).
    Returns (kmax, pm, ex):
      pm[k] = t_k for k < kmax  (upper bound of Pr[K = k]),
      pm[kmax] >= Pr[K >= kmax]   (geometric bound t_kmax / (1 - mu/(kmax+1))),
      ex >= E[(K - kmax)^+]       (= sum_{j>=1} Pr[K >= kmax + j] <= t_{kmax+1} / (1 - mu/(kmax+2))^2).
    Soundness needs only mu < kmax + 1 (checked); the stopping rule just fixes kmax deterministically."""
    MU = fx.up(mu)
    require(fx.to_fr(MU) == mu, "pois_pmf_up: intensity must be dyadic at precision P")
    require(MU > 0, "pois_pmf_up: intensity must be > 0")
    stop = fx.up(ptiny) >> KMAX_STOP_SHIFT
    t = fx.expneg_up(MU)
    out = [t]
    k = 0
    while True:
        t = -((-fx.mul_up(t, MU)) // (k + 1))
        k += 1
        out.append(t)
        if k * fx.ONE > MU + fx.ONE and t < stop:
            break
    kmax = k
    out.append(-((-fx.mul_up(t, MU)) // (kmax + 1)))     # t_{kmax+1}
    rho = mu / (kmax + 1)
    require(rho < 1, "pois_pmf_up: mu < kmax + 1")
    tail = fx.div_up(out[kmax], fx.dn(1 - rho))
    rho2 = mu / (kmax + 2)
    ex = fx.div_up(out[kmax + 1], fx.dn((1 - rho2) ** 2))
    return kmax, out[:kmax] + [tail], ex


def pois_window_up(mu, ptiny):
    """Windowed Poisson table by the ratio method, anchored by normalisation (no exp, no Stirling).

    mu: the intensity, an exact dyadic Fraction at precision P (MU = mu 2^P exactly), mu > 0.
    Ratios to the mode m = floor(mu): R_k = p_k / p_m, R_{k+1} = R_k mu/(k+1), R_{k-1} = R_k k/mu.
    Rhi_k / Rlo_k are R_k rounded up / down at every step (fixed point, R_m = 1 exactly).
    Window [klo, khi] (deterministic integer stop rule, stop = up(ptiny) >> 12):
      khi := least k > m with k > mu + 1 and Rhi_k < stop;
      klo := k + 1 for the largest k < m with Rhi_k < stop (going down from m), or 0 if there is none.
    Anchor: p_m = 1 / sum_{j >= 0} R_j <= 1 / S_lo with S_lo = sum_{klo <= j <= khi} Rlo_j, so p_k <= Rhi_k / S_lo.
    Returns (klo, khi, pm, ex):
      pm[k - klo] >= Pr[Z = k] for klo < k < khi;
      pm[0] >= Pr[Z <= klo]   (Pr[Z = klo] plus the lower tail p_{klo-1} / (1 - (klo-1)/mu); if klo > 0);
      pm[khi - klo] >= Pr[Z >= khi]   (p_khi / (1 - mu/(khi+1)));
      ex >= E[(Z - khi)^+]   (p_{khi+1} / (1 - mu/(khi+2))^2).
    So pm tail-dominates min(max(Z, klo), khi) >= min(Z, khi), with total mass >= 1."""
    MU = fx.up(mu)
    require(fx.to_fr(MU) == mu, "pois_window_up: intensity must be dyadic at precision P")
    require(MU > 0, "pois_window_up: intensity must be > 0")
    ONE = fx.ONE
    stop = fx.up(ptiny) >> KMAX_STOP_SHIFT
    m = MU >> fx.P                                   # floor(mu)
    up_hi, up_lo = [ONE], [ONE]                      # k = m, m+1, ...
    k = m
    while True:
        k += 1
        up_hi.append(-((-up_hi[-1] * MU) // (k * ONE)))
        up_lo.append((up_lo[-1] * MU) // (k * ONE))
        if k * ONE > MU + ONE and up_hi[-1] < stop:
            break
    khi = k
    h_next = -((-up_hi[-1] * MU) // ((khi + 1) * ONE))          # Rhi_{khi+1}
    dn_hi, dn_lo = [], []                                       # k = m-1, m-2, ..., klo
    ch, cl = ONE, ONE
    k = m
    tail = None
    while k > 0:
        nh = -((-ch * k * ONE) // MU)                           # Rhi_{k-1} = ceil(Rhi_k k / mu)
        nl = (cl * k * ONE) // MU
        k -= 1
        if nh < stop:
            tail = (k, nh)                                      # index k = klo - 1, Rhi_k
            break
        ch, cl = nh, nl
        dn_hi.append(ch)
        dn_lo.append(cl)
    klo = tail[0] + 1 if tail is not None else 0
    Rhi = list(reversed(dn_hi)) + up_hi
    Rlo = list(reversed(dn_lo)) + up_lo
    require(len(Rhi) == khi - klo + 1, "pois_window_up: window length")
    S_lo = sum(Rlo)
    require(S_lo > 0, "pois_window_up: S_lo > 0")
    pm = [fx.div_up(r, S_lo) for r in Rhi]                      # >= p_k (fixed point)
    if tail is not None:
        kt, rt = tail
        require(kt * ONE < MU, "pois_window_up: lower tail needs klo - 1 < mu")
        q1 = (MU - kt * ONE) * ONE // MU                         # dn(1 - (klo-1)/mu)
        pm[0] += fx.div_up(fx.div_up(rt, S_lo), q1)
    require(MU < (khi + 1) * ONE, "pois_window_up: mu < khi + 1")
    pm[-1] = fx.div_up(pm[-1], ((khi + 1) * ONE - MU) // (khi + 1))           # / dn(1 - mu/(khi+1))
    d2 = ((khi + 2) * ONE - MU) ** 2 // ((khi + 2) ** 2 * ONE)                 # dn((1 - mu/(khi+2))^2)
    ex = fx.div_up(fx.div_up(h_next, S_lo), d2)
    return klo, khi, pm, ex


def chernoff_theta(Kf, t):
    """Float: theta minimising K(theta) - theta t (golden search on log theta).  Generator only."""
    lo, hi = -6.0, 12.0
    f = lambda lt: Kf(10 ** lt) - 10 ** lt * t
    for _ in range(80):
        a = lo + (hi - lo) * 0.382
        b = lo + (hi - lo) * 0.618
        if f(a) < f(b):
            hi = b
        else:
            lo = a
    return 10 ** ((lo + hi) / 2)


THBITS = 40                     # Chernoff parameters theta_j are shipped as integers over 2^40


class Law:
    """Dominating super-law of C for a fixed `Statement` (stmt.py).

    Everything is recomputed from the statement.  The only optional input is `thetas`, the list of
    Chernoff parameters (integers over 2^THBITS, each >= 1): any positive theta gives a valid
    bound, so they are certificate data.  With thetas=None they are chosen by a float search
    (generator mode); the float search never enters an inequality.  The number of low-part points
    is fixed by the deterministic stopping rule "stop at the first B_j < low_tail", which is
    re-enforced when thetas are supplied.
    """

    def __init__(self, st, thetas=None):
        st.check()
        b, Nsig, dP, G = st.b, st.Nsig, st.dP, st.G
        RL, RH = st.RL, st.RH
        self.st = st
        self.b, self.N, self.dP, self.G = b, Nsig, dP, G
        L = 1 << b
        Lam = Nsig + dP
        self.Lam = Lam
        lam = Fraction(Lam, L)            # dyadic
        self.lam = lam
        # --- (P) Poissonization tail  tau >= Pr[Pois(Lam) <= Nsig-1]  (Robbins + geometric)
        k = Nsig - 1
        require(k >= 1 and Lam > k, "tau: needs Nsig >= 2 and Lambda > Nsig - 1 (dP >= 1)")
        z = Fraction(Lam - k, k)
        expo = k * z * z / 2 - k * z ** 3 / 3            # <= k (z - ln(1+z)) = -(k - Lam + k ln(Lam/k))
        require(expo >= 0, "tau: Robbins exponent must be >= 0 (z <= 3/2)")
        ebound = fx.expneg_up(fx.dn(expo))
        # 1/sqrt(2 pi k) <= 1/sqrt(6.28 k): lower bound of sqrt via isqrt
        sq = math.isqrt((628 * k << (2 * fx.P)) // 100)            # floor(sqrt(6.28 k) * 2^P)
        self.tau = fx.to_fr(fx.mul_up(fx.div_up(ebound, sq), fx.up(Fraction(Lam, Lam - k))))
        require(0 <= self.tau < 1, "p_up (tau): must satisfy 0 <= p_up < 1")
        # --- Poisson load probabilities (upper bounds), p_H, intensity factor
        LAM = fx.up(lam)
        e = fx.expneg_up(LAM)
        pi = [e]
        for r in range(1, RH + 3):
            pi.append(-((-fx.mul_up(pi[-1], LAM)) // r))
        self.pi_up = pi
        RX = st.RX
        require(lam < RL + 2, "p_H: needs lambda < RL + 2")
        # Chernoff part (loads 1..RL): conditional law given load <= RL; p_low >= Pr[load > RL]
        p_low = fx.div_up(pi[RL + 1], fx.dn(1 - lam / (RL + 2)))
        require(p_low < fx.ONE, "p_low: must be < 1")
        F = fx.div_up(fx.up(L), fx.ONE - p_low)             # L / (1 - p_low), upper
        self.F = F
        # high block and heavy part (loads > RX): p_H >= Pr[load > RX] (the conditioning set H)
        pH = fx.div_up(pi[RX + 1], fx.dn(1 - lam / (RX + 2)))
        require(pH < fx.ONE, "p_H: must be < 1")
        Fhi = fx.div_up(fx.up(L), fx.ONE - pH)              # L / (1 - p_H), upper
        self.Fhi = Fhi
        # exact block (loads RL+1..RX): one-hot class vector given not-H, total probability
        # s_E = Pr[RL < load <= RX] / Pr[load <= RX] <= sE; Poisson intensities L p_j c with
        # c = 1 + sE/(2(1 - sE)) >= -ln(1 - s_E)/s_E, so the intensity factor is FE = Fhi c (upper)
        sE = fx.div_up(sum(pi[RL + 1:RX + 1]), fx.ONE - pH)
        require(sE < fx.ONE, "s_E: must be < 1")
        cE = fx.ONE + fx.div_up(sE, 2 * (fx.ONE - sE))
        FE = fx.mul_up(Fhi, cE)
        self.FE = FE
        # --- LOW part: Chernoff survival table
        mom = {}
        for r in range(1, RL + 1):
            e1, e2 = tree_moments(r)
            mom[r] = (e1 ** K / 2 ** SHIFT, e2 ** K / 2 ** (2 * SHIFT), Fraction(r ** K, 2 ** SHIFT))
        wts = {r: fx.mul_up(F, pi[r]) for r in range(1, RL + 1)}          # intensity of load-r instances
        self.low_mean = sum(fx.to_fr(wts[r]) * mom[r][0] for r in mom)

        def Kup(TH):
            """Rigorous upper bound (fixed point) of the low cumulant F K(theta) at theta = TH."""
            s = 0
            for r in mom:
                m1, m2, v = mom[r]
                V = fx.up(v)
                y = fx.mul_up(TH, V)
                ex = fx.exp_up(y) - fx.ONE - fx.mul_dn(TH, fx.dn(v))   # >= e^{theta v} - 1 - theta v
                # m2 (e^y - 1 - y) / v^2 with the exact ratio m2 / v^2 = (E[d^2] / r^2)^16
                term = fx.mul_up(TH, fx.up(m1)) + fx.mul_up(fx.up(m2 / (v * v)), ex)
                s += fx.mul_up(wts[r], term)
            return s

        if thetas is None:
            wf = {r: float(fx.to_fr(wts[r])) for r in wts}
            mf = {r: tuple(float(x) for x in mom[r]) for r in mom}

            def Kf(th):
                s = 0.0
                for r in mom:
                    m1, m2, v = mf[r]
                    y = th * v
                    g = (math.expm1(y) - y) / (v * v) if y > 1e-6 else th * th / 2 * (1 + y / 3)
                    s += wf[r] * (th * m1 + m2 * g)
                return s

            def pick(t):
                th = chernoff_theta(Kf, float(t))
                return max(1, math.floor(Fraction(th) * (1 << THBITS)))
        else:
            require(len(thetas) >= 1, "low part: at least one Chernoff point")
            require(all(isinstance(x, int) and x >= 1 for x in thetas), "low part: theta_j >= 2^-40")

        GF = st.GF
        delta = Fraction(1, 1 << GF)                      # the low part lives on the fine grid 2^-GF
        self.delta = delta
        i0 = math.ceil(self.low_mean / delta)
        low_tail = fx.up(st.low_tail)
        Bt = []
        ths = []
        j = 0
        prevB = fx.ONE
        while True:
            t = (i0 + j) * delta
            if thetas is None:
                th40 = pick(t)
            else:
                require(j < len(thetas), "low part: certificate has too few Chernoff points")
                th40 = thetas[j]
            ths.append(th40)
            TH = th40 << (fx.P - THBITS)
            ex = Kup(TH) - fx.mul_dn(TH, fx.dn(t))
            Braw = fx.exp_up(ex) if ex >= 0 else fx.expneg_up(-ex)       # >= e^{F K(theta) - theta t}
            B = min(Braw, prevB, fx.ONE)                                  # Pr[low > t_j] <= B
            Bt.append((i0 + j, B, TH, Braw))
            prevB = B
            if B < low_tail:
                break
            j += 1
        if thetas is not None:
            require(len(thetas) == len(Bt), "low part: certificate has more Chernoff points than the stop rule")
        self.thetas = ths
        self.low_table = Bt
        # Q_low atoms on t_0 < ... < t_J:  t_0 gets 1 - B_0;  t_{j+1} gets B_j - B_{j+1} (j+1 < J);
        # the last point t_J gets B_{J-1} (everything above t_{J-1}).  One point (J = 0): t_0 gets 1.
        X = {}
        if len(Bt) == 1:
            X[Bt[0][0]] = fx.ONE
        else:
            X[Bt[0][0]] = fx.ONE - Bt[0][1]
            for jj in range(len(Bt) - 1):
                X[Bt[jj + 1][0]] = Bt[jj][1] - (Bt[jj + 1][1] if jj + 1 < len(Bt) - 1 else 0)
        require(all(m >= 0 for m in X.values()), "low part: Q_low masses must be >= 0")
        require(sum(X.values()) == fx.ONE, "low part: Q_low must have mass exactly 1")
        # overflow above t_J: E[(low - t_J)^+] <= E[e^{theta(low - t_J)}] / (e theta) <= Braw_J / theta_J,
        # with the raw (unclamped) Chernoff value of the last point
        BJraw, THJ = Bt[-1][3], Bt[-1][2]
        T1 = fx.div_up(BJraw, THJ)
        self.Xlow = dict(X)
        # --- class-detailed loads RL+1..RH: exact block (r <= RX) and high block (r > RX)
        classes = []
        for r in range(RL + 1, RH + 1):
            Jr = st.J(r)
            wr = fx.mul_up(FE if r <= RX else Fhi, pi[r])
            cl = sorted(instance_classes(r, Jr), key=lambda z: -z[1])      # by value, descending
            # fold classes whose intensity is below mu_min into the next class of higher value
            kept = []
            for p, prod in cl:
                if kept and fx.to_fr(fx.mul_up(wr, fx.up(p))) < st.mu_min:
                    kept[-1] = (kept[-1][0] + p, kept[-1][1])
                else:
                    kept.append((p, prod))
            for p, prod in kept:
                mu = fx.mul_up(wr, fx.up(p))
                classes.append((Fraction(prod, 1 << SHIFT), fx.to_fr(mu), r, prod))
        # heavy tail first moment: F * sum_{r>RH} pi_r r^16 / 2^44, geometric in r
        r1 = RH + 1
        ratio = lam / (r1 + 1) * Fraction(r1 + 1, r1) ** K
        require(ratio < 1, "heavy part: geometric ratio must be < 1")
        heavy = fx.to_fr(fx.mul_up(Fhi, pi[r1])) * Fraction(r1 ** K, 1 << SHIFT) / (1 - ratio)
        T1f = fx.to_fr(T1) + heavy
        # support rounding: uniform up to isplit, geometric beyond (ceil keeps the grid >= exact)
        isplit = st.isplit_c << G
        geo = []
        x = Fraction(isplit)
        while x < (1 << (G + 24)):
            x *= st.gamma
            geo.append(math.ceil(x))
        self.geo = geo
        self.isplit = isplit
        tiny = fx.up(st.ptiny)
        self.tiny = tiny
        trunc = Fraction(0)
        nops = 0
        exact = sorted([c for c in classes if c[2] <= st.RX], key=lambda z: z[0])
        high = sorted([c for c in classes if c[2] > st.RX], key=lambda z: z[0])
        # (E) exact block on the fine grid 2^-GF: windowed tables, summed onto grid shifts, then convolved
        self.windows = []
        self.exact_pmfs = []
        for v, mu, r, prod in exact:
            if mu == 0:
                continue
            klo, khi, pm, ex = pois_window_up(mu, st.ptiny)
            trunc += v * fx.to_fr(ex)
            T = {}
            for k in range(klo, khi + 1):
                s_k = -((-prod * k) >> (SHIFT - GF))                  # ceil(v k / 2^-GF)
                T[s_k] = T.get(s_k, 0) + pm[k - klo]
            Y = {}
            for i, pX in X.items():
                for s_k, q in T.items():
                    nops += 1
                    Y[i + s_k] = Y.get(i + s_k, 0) + fx.mul_up(pX, q)
            X = self._carry(Y, tiny)
            self.windows.append((klo, khi))
            self.exact_pmfs.append((r, prod, mu, klo, khi, sorted(T.items())))
        # round the fine-grid law up to the 2^-G grid (positions ceil(i / 2^(GF-G))), then compact
        Z = {}
        for i, m_ in X.items():
            j = -((-i) >> (GF - G))
            Z[j] = Z.get(j, 0) + m_
        X = self._compact(Z, tiny)
        # (H) high block on the 2^-G grid
        self.class_pmfs = []
        self.kmax = []
        for v, mu, r, prod in high:
            if mu == 0:
                continue
            kmax, pm, ex = pois_pmf_up(mu, st.ptiny)
            trunc += v * fx.to_fr(ex)
            sh = [-((-prod * k) >> (SHIFT - G)) for k in range(kmax + 1)]   # ceil(v k / delta)
            Y = {}
            for i, pX in X.items():
                for kk in range(kmax + 1):
                    q = pm[kk]
                    if q == 0:
                        continue
                    m = fx.mul_up(pX, q)
                    nops += 1
                    j2 = i + sh[kk]
                    Y[j2] = Y.get(j2, 0) + m
            X = self._compact(Y, tiny)
            self.kmax.append(kmax)
            self.class_pmfs.append((r, prod, mu, kmax, pm, sh))
        self.T1 = T1f + trunc
        self.X = X
        self.conv_ops = nops
        require(all(m >= 0 for m in X.values()), "final law: masses must be >= 0")
        self.mass = fx.to_fr(sum(X.values()))
        require(self.mass >= 1, "final law: total mass must be >= 1")

    @staticmethod
    def _carry(Y, tiny):
        """Move masses < tiny up to the next key (sorted); the last key is always kept."""
        keys = sorted(Y)
        out = {}
        carry = 0
        for idx, i in enumerate(keys):
            m = Y[i] + carry
            if m < tiny and idx < len(keys) - 1:
                carry = m
                continue
            carry = 0
            out[i] = m
        return out

    def _round_idx(self, i):
        if i <= self.isplit:
            return i
        k = bisect_left(self.geo, i)
        return self.geo[k] if k < len(self.geo) else i     # beyond the geometric grid: exact (no rounding)

    def _compact(self, Y, tiny):
        """Round support up to the grid; move tiny masses up to the next kept support point."""
        Z = {}
        for i, m in Y.items():
            j = self._round_idx(i)
            Z[j] = Z.get(j, 0) + m
        keys = sorted(Z)
        out = {}
        carry = 0
        for idx, i in enumerate(keys):
            m = Z[i] + carry
            if m < tiny and idx < len(keys) - 1:
                carry = m
                continue
            carry = 0
            out[i] = m
        return out

    def atoms(self):
        """Sorted list of (c position Fraction, mass upper int)."""
        return [(Fraction(i, 1 << self.G), m) for i, m in sorted(self.X.items())]
