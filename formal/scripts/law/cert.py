"""Certificate generator and Python checker for the numeric obligation OBL (`Proof/Rom/Potential/Obl.lean`):

  for all u in [812 nu, 1/2):  E_{V ~ Lambda^{N+64}}[ Phi+(c(V), ch(V), u) ] <= 2u (1 - 2^-110).

De-Poissonization (statement field `depoisson`):
  'floor' (default, the Lean checker's mode):
                      e_Nsig(u) <= (F(u) - p phi0_lo(u)) / (1 - p),   p = p_up >= Pr[Pois(Lambda) <= Nsig-1],
                      phi0 = phi_nu(0, u) (the empty configuration); interval check
                      A0 + (u - u0) D <= (1 - p) 2u (1 - 2^-110) at u0 and u1, A0 = F(u0) - p phi0_lo(u0).
  'plain':            e_Nsig(u) <= F(u) / (1 - p).
The certificate field `tau` is p_up (recomputed by the checker and compared).

The statement (stmt.Statement: b, N, Nsig = N + 64, dP, G, law settings, target) is fixed by the claim.
`verify(statement, cert)` takes nothing else from the certificate than
  thetas (Chernoff parameters), kmax and windows (per class; recomputed and compared), tau and T1 (recomputed and
  compared), cells (top, mass) and the u-intervals,
recomputes everything derivable, and raises fx.CertError on any disagreement or failed check.  It is the Python form
of `check` (`Proof/Rom/LoadLaw/Defs.lean`).  The generator `run` is deterministic: the same statement gives the same
certificate, byte for byte.

Usage (z = Poissonization parameter, '-' or omitted for stmt.default_z(b); key=value tokens set statement fields,
see parse_args):
  python3 -I cert.py run    <b> <N> [z] [outfile.json] [k=v ...]   build, verify, print stats (and save cert)
  python3 -I cert.py check  <b> <N> <cert.json> [z] [k=v ...]      verify a saved certificate
The shipped certificates are
  certs/std_348900.json     run 20 348900 5/2 OUT gamma=1025/1024 premerge=2e-8
  certs/auto_34845500.json  run 28 34845500 3 OUT G=11 gamma=257/256 GF=13 premerge=5e-9
(the other settings at their defaults; `premerge=` is the generator's pre-merge tolerance, not part of the
statement, and `check` ignores it: `check 20 348900 certs/std_348900.json 5/2 gamma=1025/1024`).
"""
import os, sys, math, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
import fx
from fx import require, CertError
import law as LW
import phi as PH
import stmt as SM

UBITS = 40                     # u endpoints are multiples of 2^-UBITS
UTOP = Fraction(1, 2)          # the claim is for u in [812 nu, 1/2] (x < 2^143); dyadic endpoint


def build_cells(atoms, par, eta, ureps):
    """Greedy merge of sorted atoms (c, q) into cells; returns [(top c, mass int)].
    Design choice only (floats); soundness does not depend on it."""
    cells = []
    i = 0
    n = len(atoms)
    qf = [float(fx.to_fr(q)) for _, q in atoms]
    phis = [[PH.phi_float(par, c, u) for u in ureps] for c, _ in atoms]
    while i < n:
        j = i
        qsum = qf[i]
        while j + 1 < n:
            q2 = qsum + qf[j + 1]
            ok = all(q2 * (phis[j + 1][k] - phis[i][k]) <= eta * 2 * u for k, u in enumerate(ureps))
            if not ok:
                break
            j += 1
            qsum = q2
        mass = sum(q for _, q in atoms[i:j + 1])
        cells.append((atoms[j][0], mass))
        i = j + 1
    return cells


def dphi_float(par, c, u0, u1):
    return float(fx.to_fr(PH.dphi_up(par, c, fx.up(Fraction(u0)), fx.up(Fraction(u1)))))


def build_cells_budget(atoms, par, ivs, ev_atoms, tau, theta=0.5):
    """Merge atoms into cells so that every interval check keeps >= (1 - theta) of its slack.
    Selection uses floats; the final certificate is re-checked rigorously."""
    qf = [float(fx.to_fr(q)) for _, q in atoms]
    checks = []
    for u0, u1 in ivs:
        U0, U1 = fx.up(u0), fx.up(u1)
        F0 = ev_atoms.A(U0, ev_atoms.F(U0))
        D = ev_atoms.D(U0, U1)
        sF = float(fx.to_fr(target_dn(par, tau, U0) - F0)) if u0 > 0 else float('inf')
        sD = float(fx.to_fr(target_dn(par, tau, U1) - F0 - fx.mul_up(U1 - U0, D)))
        checks.append((float(u0), float(u1), sF, sD))
    fv = [[PH.phi_float(par, c, u0) for (u0, u1, _, _) in checks] for c, _ in atoms]
    dv = [[dphi_float(par, c, u0, u1) for (u0, u1, _, _) in checks] for c, _ in atoms]
    nk = len(checks)
    n = len(atoms)

    def greedy(lam):
        cells = []
        tot = [0.0] * nk
        i = 0
        while i < n:
            j = i
            cur = [0.0] * nk
            Sq = qf[i]
            Sf = [qf[i] * fv[i][k] for k in range(nk)]
            Sd = [qf[i] * dv[i][k] for k in range(nk)]
            while j + 1 < n:
                t = j + 1
                Sq2 = Sq + qf[t]
                new = []
                ok = True
                for k, (u0, u1, sF, sD) in enumerate(checks):
                    lf = Sq2 * fv[t][k] - (Sf[k] + qf[t] * fv[t][k])
                    ld = lf + (u1 - u0) * (Sq2 * dv[t][k] - (Sd[k] + qf[t] * dv[t][k]))
                    if lf > lam * theta * sF or max(lf, ld) > lam * theta * sD:
                        ok = False
                        break
                    new.append(max(lf, ld))
                if not ok:
                    break
                cur = new
                Sq = Sq2
                for k in range(nk):
                    Sf[k] += qf[t] * fv[t][k]
                    Sd[k] += qf[t] * dv[t][k]
                j = t
            for k in range(nk):
                tot[k] += cur[k]
            cells.append((i, j))
            i = j + 1
        okb = all(tot[k] <= theta * min(checks[k][2], checks[k][3]) for k in range(nk))
        return cells, okb

    lo, hi = 0.0, 1.0
    best, okb = greedy(0.0)
    c1, ok1 = greedy(1.0)
    if ok1:
        best = c1
    else:
        for _ in range(30):
            mid = (lo + hi) / 2 if lo > 0 else hi / 4
            cm, okm = greedy(mid)
            if okm:
                lo, best = mid, cm
            else:
                hi = mid
            if hi - lo < 0.02 * hi:
                break
    cells = [(atoms[j][0], sum(q for _, q in atoms[i:j + 1])) for i, j in best]
    return cells


def target_dn(par, tau_up, U):
    """(1 - tau) (2u - slack1 u), rounded down (fixed point).  The obligation OBL has slack1 = 2^-109."""
    t = 2 * U - fx.mul_up(fx.up(par.slack1), U)
    return fx.mul_dn(fx.ONE - fx.up(tau_up), t)


class Evaluator:
    """The rounded F(u) = sum_k Q_k phi_eps(top_k, u) + u T1 of a cover by cells, and its u-slope on an interval."""

    def __init__(self, cells, T1, par, p_up, depoisson):
        fx.require(depoisson in ('floor', 'plain'), "Evaluator: unknown de-Poissonization")
        self.cells = cells
        self.T1 = fx.up(T1)
        self.par = par
        self.P = fx.up(p_up)          # p' = P / 2^P >= p_up; the same p' is used in target_dn
        self.mode = depoisson
        self.nphi = 0

    def A(self, U0, F0):
        """A0 >= F(u0) - p' phi0_lo(u0) ('floor'), or F0 ('plain').  The subtracted product is
        rounded down; a negative result is clamped at 0 (still an upper bound)."""
        if self.mode == 'plain':
            return F0
        return max(0, F0 - fx.mul_dn(self.P, PH.phi0_lo(self.par, U0)))

    def F(self, U):
        s = 0
        for c, q in self.cells:
            s += fx.mul_up(q, PH.phi_up(self.par, c, U))
        self.nphi += len(self.cells)
        return s + fx.mul_up(self.T1, PH.lip_up(self.par, U))

    def D(self, U0, U1):
        s = 0
        for c, q in self.cells:
            s += fx.mul_up(q, PH.dphi_up(self.par, c, U0, U1))
        self.nphi += len(self.cells)
        return s + fx.mul_up(self.T1, PH.dlip_up(self.par, U1))


def check_interval(ev, tau, U0, U1, F0=None, keep=None):
    """First-order check on [u0, u1]; returns (ok, ratio0, ratio1).  keep: optional fixed-point
    factor (<= ONE) applied to the target (design-time reserve; the certificate uses keep=None)."""
    par = ev.par
    if F0 is None:
        F0 = ev.F(U0)
    F0 = ev.A(U0, F0)                # 'floor': subtract p' phi0_lo(u0) (valid on all of [u0, u1])
    D = ev.D(U0, U1)
    T0 = target_dn(par, tau, U0)
    T1_ = target_dn(par, tau, U1)
    if keep is not None:
        T0, T1_ = fx.mul_dn(T0, keep), fx.mul_dn(T1_, keep)
    lhs1 = F0 + fx.mul_up(U1 - U0, D)
    ok = U0 < U1 and F0 <= T0 and lhs1 <= T1_ and T1_ > 0
    r0 = (F0 / T0) if T0 > 0 else 0.0           # diagnostics only
    return ok, r0, (lhs1 / T1_ if T1_ > 0 else float('inf'))


def build_intervals(ev, tau, verbose=False, keep=None):
    """Greedy first-order cover of [0, UTOP]."""
    step = Fraction(1, 1 << UBITS)
    u0 = Fraction(0)
    ivs = []
    grow = Fraction(1, 1 << 16)
    worst = (0.0, None)
    while u0 < UTOP:
        U0 = fx.up(u0)
        F0 = ev.F(U0)
        A0 = ev.A(U0, F0)
        if u0 > 0 and A0 > target_dn(ev.par, tau, U0) * (1 if keep is None else fx.to_fr(keep)):
            return None, (A0 / target_dn(ev.par, tau, U0), float(u0))
        # find largest u1 = u0 + w passing; w doubles from previous success
        w = max(grow, step)
        best = None
        lo_fail = None
        for _ in range(60):
            u1 = min(UTOP, u0 + w)
            u1 = Fraction(math.floor(u1 / step), 1 << UBITS) if u1 < UTOP else UTOP
            if u1 <= u0:
                break
            ok, r0, r1 = check_interval(ev, tau, U0, fx.up(u1), F0, keep)
            if ok:
                best = (u1, r0, r1)
                if u1 >= UTOP or (lo_fail is not None and lo_fail - w < w / 16):
                    break
                if lo_fail is None:
                    w *= 2
                else:
                    w = (w + lo_fail) / 2
            else:
                lo_fail = w
                if best is not None and best[0] - u0 >= w / 2 * Fraction(15, 16):
                    break
                w = (best[0] - u0 + w) / 2 if best is not None else w / 2
        if best is None:
            return None, (1.0, float(u0))
        u1, r0, r1 = best
        ivs.append((u0, u1))
        if max(r0, r1) > worst[0]:
            worst = (max(r0, r1), float(u0))
        grow = (u1 - u0)
        u0 = u1
    return ivs, worst


CERT_KEYS = {'statement', 'thetas', 'kmax', 'windows', 'tau', 'T1', 'cells', 'ivs'}


def _is_dyadic(u, bits):
    """u is a multiple of 2^-bits."""
    return Fraction(u) * (1 << bits) == int(Fraction(u) * (1 << bits))


def verify(st, cert):
    """Check `cert` against the statement `st`; returns True or raises fx.CertError.
    Never uses `assert`; every accepted inequality is an exact integer/rational comparison."""
    require(isinstance(st, SM.Statement), "verify: statement must be a stmt.Statement")
    st.check()
    require(isinstance(cert, dict), "cert: must be a dict")
    # problem parameters come from the statement only; a certificate may echo the statement but must agree
    extra = set(cert) - CERT_KEYS
    require(not extra, f"cert: unknown fields {sorted(extra)}")
    if 'statement' in cert:
        require(cert['statement'] == st.summary(), "cert disagrees with statement (echoed statement)")
    for k in ('thetas', 'kmax', 'windows', 'tau', 'T1', 'cells', 'ivs'):
        require(k in cert, f"cert: missing field {k}")
    par = PH.ParamsOBL.from_statement(st)
    # recompute the law (tau, Q_low, classes, kmax, T1) from the statement and the Chernoff thetas
    Lw = LW.Law(st, thetas=list(cert['thetas']))
    require(list(cert['kmax']) == Lw.kmax, "cert disagrees with recomputed kmax per class")
    require([tuple(w) for w in cert['windows']] == Lw.windows, "cert disagrees with recomputed exact-block windows")
    require(Fraction(cert['tau']) == Lw.tau, "cert disagrees with recomputed tau")
    require(Fraction(cert['T1']) == Lw.T1, "cert disagrees with recomputed T1")
    require(0 <= Lw.tau < 1, "tau must be in [0, 1)")
    require(sum(Lw.Xlow.values()) == fx.ONE, "Q_low must have mass exactly 1")
    require(Lw.mass >= 1, "final law must have total mass >= 1")
    atoms = Lw.atoms()
    # cells: strictly increasing tops >= 0, masses >= 0; every atom goes to the first top >= its
    # position, and each cell's mass must cover the atoms assigned to it
    cells = [(Fraction(c), q) for c, q in cert['cells']]
    require(len(cells) >= 1, "cells: at least one")
    require(all(isinstance(q, int) and q >= 0 for _, q in cells), "cells: masses must be ints >= 0")
    tops = [c for c, _ in cells]
    require(tops[0] >= 0 and all(tops[i] < tops[i + 1] for i in range(len(tops) - 1)),
            "cells: tops must be >= 0 and strictly increasing")
    need = [0] * len(tops)
    k = 0
    for c, q in atoms:
        while k < len(tops) and tops[k] < c:
            k += 1
        require(k < len(tops), "cells: atom above the last cell top")
        need[k] += q
    for (c, q), nq in zip(cells, need):
        require(q >= nq, "cells: cell mass below the atoms it covers")
    # u-intervals: dyadic endpoints in [0, 1], contiguous, start <= 812 nu, end >= 1/2
    ivs = [(Fraction(a), Fraction(b)) for a, b in cert['ivs']]
    require(len(ivs) >= 1, "ivs: at least one interval")
    require(0 <= ivs[0][0] <= st.u_min, "ivs: must start at some u0 <= 812 nu")
    ev = Evaluator(cells, Lw.T1, par, Lw.tau, st.depoisson)
    prev = ivs[0][0]
    for u0, u1 in ivs:
        require(u0 == prev and u0 < u1 <= 1, "ivs: contiguous, increasing, within [0, 1]")
        require(_is_dyadic(u0, fx.P) and _is_dyadic(u1, fx.P), "ivs: endpoints must be exact at precision P")
        ok, _, _ = check_interval(ev, Lw.tau, fx.up(u0), fx.up(u1))
        require(ok, f"interval check fails on [{float(u0)}, {float(u1)}]")
        prev = u1
    require(prev >= st.u_max, "ivs: must cover up to u = 1/2")
    return True


def cert_to_json(st, cert):
    """The JSON form of a certificate: rationals as [numerator, denominator], tops at 2^G, endpoints at 2^40."""
    j = dict(statement=st.summary(), thetas=cert['thetas'], kmax=cert['kmax'], windows=[list(w) for w in cert['windows']],
             tau=[cert['tau'].numerator, cert['tau'].denominator], T1=[cert['T1'].numerator, cert['T1'].denominator],
             cells=[[int(c * (1 << st.G)) if c * (1 << st.G) == int(c * (1 << st.G)) else str(c), q] for c, q in cert['cells']],
             ivs=[[int(a * (1 << UBITS)), int(b * (1 << UBITS))] for a, b in cert['ivs']],
             units=dict(cells_top=f"/2^{st.G}", cells_mass=f"/2^{fx.P}", ivs=f"/2^{UBITS}", thetas=f"/2^{LW.THBITS}"))
    return j


def cert_from_json(st, j):
    """Read a certificate written by `cert_to_json`."""
    cells = [(Fraction(t, 1 << st.G) if isinstance(t, int) else Fraction(t), q) for t, q in j['cells']]
    return dict(statement=j['statement'], thetas=j['thetas'], kmax=j['kmax'], windows=[tuple(w) for w in j['windows']], tau=Fraction(*j['tau']),
                T1=Fraction(*j['T1']), cells=cells, ivs=[(Fraction(a, 1 << UBITS), Fraction(b, 1 << UBITS)) for a, b in j['ivs']])


ZETAS = (3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 0.0)


def run(st, verbose=True, do_verify=True, zetas=ZETAS, premerge=2e-7, outfile=None):
    """Generator: build the law, cells and intervals for statement `st`; optionally verify."""
    par = PH.ParamsOBL.from_statement(st)
    t0 = time.time()
    Lw = LW.Law(st)
    atoms = Lw.atoms()
    t1 = time.time()
    # phi(., u) is constant on [0, 1] (m = 1/1261, kappa = 1/2 - eps): merging those atoms at c = 1 is exact
    flat = sum(q for c, q in atoms if c <= 1)
    atoms = ([(Fraction(1), flat)] if flat else []) + [(c, q) for c, q in atoms if c > 1]
    natoms = len(atoms)
    # pre-merge (moves mass up: sound) with a tiny per-cell loss, to speed up the interval search
    atoms = build_cells(atoms, par, premerge, [2.0 ** (-k / 8) for k in range(24, 88)])
    ev_at = Evaluator(atoms, Lw.T1, par, Lw.tau, st.depoisson)
    nphi = 0
    ivs = None
    for zeta in zetas:
        keep = fx.dn(1 - Fraction(zeta).limit_denominator(10 ** 9))
        ivs, worst = build_intervals(ev_at, Lw.tau, keep=keep)
        if ivs:
            break
    cells = []
    nphi += ev_at.nphi
    if ivs:
        for theta in (0.95, 0.5, 0.2):
            cells = build_cells_budget(atoms, par, ivs, ev_at, Lw.tau, theta)
            ev = Evaluator(cells, Lw.T1, par, Lw.tau, st.depoisson)
            okall = all(check_interval(ev, Lw.tau, fx.up(a), fx.up(b_))[0] for a, b_ in ivs)
            nphi += ev.nphi
            if okall:
                break
        else:
            cells = atoms
    t2 = time.time()
    res = dict(variant='obl', b=st.b, N=st.N, Nsig=st.Nsig, z=float(st.z), dP=st.dP, depoisson=st.depoisson,
               G=st.G, tau=float(Lw.tau), T1=float(Lw.T1),
               lowpts=len(Lw.thetas), exact=len(Lw.windows), classes=len(Lw.kmax), support=natoms, premerged=len(atoms),
               cells=len(cells), ivs=(len(ivs) if ivs else None), closes=ivs is not None,
               worst_ratio=worst[0], worst_u=worst[1], nphi=nphi, convops=Lw.conv_ops,
               t_law=round(t1 - t0, 1), t_cert=round(t2 - t1, 1))
    if ivs:
        res['checks'] = 2 * len(ivs) * len(cells)
        res['ivs_log2u'] = [round(math.log2(a), 2) if a > 0 else None for a, _ in ivs]
        # exact worst ratio over the final cells (both endpoints of every interval)
        ev = Evaluator(cells, Lw.T1, par, Lw.tau, st.depoisson)
        wr = max(max(r0, r1) for r0, r1 in (check_interval(ev, Lw.tau, fx.up(a), fx.up(b_))[1:] for a, b_ in ivs))
        res['worst_ratio_cells'] = wr
    res['zeta'] = zeta if ivs else None
    cert = dict(statement=st.summary(), thetas=list(Lw.thetas), kmax=list(Lw.kmax), windows=list(Lw.windows), tau=Lw.tau, T1=Lw.T1,
                cells=cells, ivs=ivs)
    if verbose:
        print(json.dumps(res), flush=True)
    if ivs and do_verify:
        t3 = time.time()
        verify(st, cert)
        print(f"  verify ok ({time.time() - t3:.1f}s)", flush=True)
        res['verified'] = True
    if ivs and outfile:
        j = cert_to_json(st, cert)
        with open(outfile, 'w') as f:
            json.dump(j, f, separators=(',', ':'))
        print(f"  cert written: {outfile} ({os.path.getsize(outfile)} bytes)", flush=True)
    return res, cert, Lw


def parse_args(argv):
    """Positional tokens: [z] [outfile.json]; key=value tokens set statement fields:
    mode=floor|plain, G=, GF=, RL=, RX=, RH=, J=a,b,..., isplit_c=, gamma=, ptiny=, mu_min=, low_tail=;
    and premerge= sets the generator's pre-merge tolerance (`run` only; not part of the statement)."""
    pos, kw = [], {}
    for t in argv:
        if '=' in t:
            k, v = t.split('=', 1)
            if k == 'mode':
                kw['depoisson'] = v
            elif k == 'J':
                kw['Jsched'] = tuple(int(x) for x in v.split(','))
            elif k in ('G', 'GF', 'RL', 'RX', 'RH', 'isplit_c'):
                kw[k] = int(v)
            elif k in ('gamma', 'ptiny', 'mu_min', 'low_tail'):
                kw[k] = Fraction(v)
            elif k == 'premerge':
                kw[k] = float(v)
            else:
                raise SystemExit(f"unknown option {k}")
        else:
            pos.append(t)
    z = Fraction(pos[0]) if pos and pos[0] != '-' else None     # None: stmt.default_z(b)
    out = pos[1] if len(pos) > 1 else None
    return z, out, kw


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else ''
    if cmd == 'run':
        b, N = int(sys.argv[2]), int(sys.argv[3])
        z, out, kw = parse_args(sys.argv[4:])
        pm = kw.pop('premerge', 2e-7)
        run(SM.Statement.make(b, N, z, **kw), premerge=pm, outfile=out)
    elif cmd == 'check':
        b, N, path = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
        z, _, kw = parse_args(sys.argv[5:])
        kw.pop('premerge', None)
        st = SM.Statement.make(b, N, z, **kw)
        with open(path) as f:
            c = cert_from_json(st, json.load(f))
        try:
            verify(st, c)
            print("verify ok")
        except CertError as e:
            print("REJECTED:", e)
            sys.exit(1)
    else:
        raise SystemExit(__doc__)
