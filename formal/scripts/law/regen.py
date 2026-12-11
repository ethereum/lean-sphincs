"""Regenerate the certificate files of `Proof/Rom/LoadLaw/Data/` and `Proof/Rom/LoadLaw/Check/` from the JSON
certificates.

Usage: python3 -I scripts/law/regen.py [ROOT] [--check]
  ROOT     the `formal/` directory (default: the one that contains this script);
  --check  write nothing; report every generated file that differs from the one on disk, and exit 1 if any does.

For each profile (`Std`: `certs/std_340000.json`, then `Auto`: `certs/auto_32610000.json`) it reads the statement
from the certificate, recomputes the law with `law.py`, replays it operation by operation exactly as `lawOps` and
`runOps` of `Proof/Rom/LoadLaw/Law.lean` define the pipeline (add / carry / regrid / compact), checks the replay against
`law.py`'s final law, cuts the operations into chunks, and writes:
  Data/<P>/Hints.lean        thetas, windows, kmax, tau, T1 (rounded up), cells, interval endpoints
  Data/<P>/StateNN.lean      one noncomputable LawState per mark (chunk boundary)
  Data/<P>.lean              the marks, the law data, the atoms (= the last state's X) and the certificate
  Check/<P>/ChunkNN.lean     one `decide +kernel` per chunk (each imports the previous one, to serialise the builds)
  Check/<P>/Prefix.lean      statement match, lawPrefixOk, p_up, tau, cells, intervals
  Check/<P>.lean             the assembly: `<p>Cert_ok : check <p>Statement <p>Cert = true`
`State*.lean` and `Chunk*.lean` files of a profile that it no longer generates are removed.

A chunk is a run of whole classes of at most `BUDGET` units of kernel work (add: |X| multiplications plus |Y| + |X|
merge steps; carry and compact: |Y|; regrid: |X|); a class above the budget is split inside into balanced pieces.
The first `Auto` chunk imports the last `Std` chunk, so that the chunk checks of both profiles build one after
another.  The Lean statement `<p>Statement` (`Proof/Rom/LoadLaw/Basic.lean`) must carry the certificate's parameters;
the generated `<p>Statement_matches` checks that it does.
"""
import json
import os
import re
import sys
import textwrap
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fx  # noqa: E402
import law as LW  # noqa: E402
import stmt as SM  # noqa: E402

BUDGET = 500000
PROFILES = [('Std', 'standard', 'std_340000.json'), ('Auto', 'automated', 'auto_32610000.json')]
GEN = 'scripts/law/regen.py'


def para(t):
    """One docstring paragraph, reflowed to at most 116 characters per line, never inside a `code span`."""
    t = re.sub(r'`[^`]*`', lambda m: m.group(0).replace(' ', '\0'), ' '.join(t.split()))
    return textwrap.fill(t, 116, break_long_words=False, break_on_hyphens=False).replace('\0', ' ')


def pairs(xs):
    return '[' + ', '.join(f'({a}, {b_})' for a, b_ in xs) + ']'


def biglist(xs):
    if len(xs) <= 1000:
        return pairs(xs)
    parts = [pairs(xs[i:i + 1000]) for i in range(0, len(xs), 1000)]
    return 'List.flatten [' + ',\n    '.join(parts) + ']'


def fr(x):
    return f'({x.numerator}, {x.denominator})'


def export(cpath, P, prof, budget=BUDGET, prev_chain=''):
    """The generated files of one profile, as {path relative to ROOT: text}, and the module of its last chunk."""
    p = P[0].lower() + P[1:]
    name = p
    stname = f'{p}Statement'
    cfile = 'scripts/law/certs/' + os.path.basename(cpath)
    with open(cpath, encoding='utf-8') as fh:
        cert = json.load(fh)
    out = {}

    # ---- the statement, from the certificate
    sj = cert['statement']
    FRACS = ('z', 'gamma', 'ptiny', 'low_tail', 'mu_min')
    kw = {k: (Fraction(v) if k in FRACS else tuple(v) if k == 'Jsched' else v) for k, v in sj.items()}
    st = SM.Statement(**kw)
    st.check()
    assert st.summary() == sj, "the certificate's statement does not round-trip through stmt.py"
    assert st.depoisson == 'floor', "the Lean law implements depoisson = 'floor' only"
    b, N, z = st.b, st.N, st.z
    Lw = LW.Law(st, thetas=list(cert['thetas']))
    assert list(cert['kmax']) == Lw.kmax and [tuple(w) for w in cert['windows']] == Lw.windows
    assert Fraction(*cert['tau']) == Lw.tau and Fraction(*cert['T1']) == Lw.T1
    G, GF = st.G, st.GF
    tiny = Lw.tiny

    # ---- the operation list, as lawOps
    ops = []
    for (r, prod, mu, klo, khi, T) in Lw.exact_pmfs:
        ops += [('add', s, q) for s, q in T] + [('carry',)]
    ops.append(('regrid',))
    for (r, prod, mu, kmax, pm, sh) in Lw.class_pmfs:
        ops += [('add', sh[k], pm[k]) for k in range(kmax + 1) if pm[k] != 0] + [('compact',)]

    # ---- replay, with costs and all states
    X = dict(Lw.Xlow)
    Y = {}
    costs = []
    states = [(sorted(X.items()), [])]
    for op in ops:
        if op[0] == 'add':
            _, s, q = op
            costs.append(2 * len(X) + len(Y))
            for i, pX in X.items():
                Y[i + s] = Y.get(i + s, 0) + fx.mul_up(pX, q)
        elif op[0] == 'carry':
            costs.append(len(Y))
            X = LW.Law._carry(Y, tiny)
            Y = {}
        elif op[0] == 'regrid':
            costs.append(len(X))
            Z = {}
            for i, m in sorted(X.items()):
                j = -((-i) >> (GF - G))
                Z[j] = Z.get(j, 0) + m
            X = Lw._compact(Z, tiny)
            Y = {}
        else:
            costs.append(len(Y))
            X = Lw._compact(Y, tiny)
            Y = {}
        states.append((sorted(X.items()), sorted(Y.items())))
    assert dict(states[-1][0]) == Lw.X and states[-1][1] == [], "replay disagrees with law.py"
    assert dict(states[0][0]) == Lw.Xlow

    # ---- chunk boundaries: whole classes, greedily up to `budget` units per chunk; a class above the budget is
    # split inside (by operation) into ceil(cost/budget) balanced pieces
    groups = []
    k0 = 0
    for k, op in enumerate(ops):
        if op[0] != 'add':
            groups.append((k0, k + 1))
            k0 = k + 1
    marks = [0]
    acc = 0
    for (a, b_) in groups:
        c = sum(costs[a:b_])
        if c > budget:
            if acc > 0:
                marks.append(a)
            n = -(-c // budget)
            tgt = c / n
            run = 0
            for k in range(a, b_):
                if run + costs[k] > tgt and run > 0 and len([m for m in marks if m > a]) < n - 1:
                    marks.append(k)
                    run = 0
                run += costs[k]
            marks.append(b_)
            acc = 0
            continue
        if acc + c > budget and acc > 0:
            marks.append(a)
            acc = 0
        acc += c
    if marks[-1] != len(ops):
        marks.append(len(ops))
    units = [sum(costs[a:b_]) for a, b_ in zip(marks, marks[1:])]

    def opclass(k):
        """(block, class index) of op k, for the chunk docstrings."""
        e = 0
        j = 0
        for (r, prod, mu, klo, khi, T) in Lw.exact_pmfs:
            n = len(T) + 1
            if k < e + n:
                return f"exact class {j} (load {r}, value {prod}/2^44, op {k - e} of {n})"
            e += n
            j += 1
        if k == e:
            return "regrid"
        e += 1
        j = 0
        for (r, prod, mu, kmax, pm, sh) in Lw.class_pmfs:
            n = len([x for x in pm if x != 0]) + 1
            if k < e + n:
                return f"high class {j} (load {r}, value {prod}/2^44, op {k - e} of {n})"
            e += n
            j += 1
        return "the end"

    t1 = Lw.T1

    # ---- Data/<P>/StateNN.lean
    ddir = f'Proof/Rom/LoadLaw/Data/{P}'
    long_note = f"Generated by `{GEN}`; lines may exceed 120 characters (one data row per line)."
    for idx, (m, (Xs, Ys)) in enumerate(zip(marks, [states[m] for m in marks])):
        nn = f"{idx:02d}"
        where = "the start, `(Q_low, [])`" if m == 0 else ("the end: `X` is the final law" if m == len(ops) else
                                                            f"operation {m}, the start of {opclass(m)}")
        out[f'{ddir}/State{nn}.lean'] = f"""module

public import Proof.Rom.LoadLaw.Law

@[expose] public section

/-!
# The {prof} law state at mark {idx} (operation {m} of {len(ops)})

The state `(X, Y)` of the convolution pipeline (`LawState`, `Proof/Rom/LoadLaw/Law.lean`) at {where}:
`|X| = {len(Xs)}`, `|Y| = {len(Ys)}`. Untrusted certificate data, recomputed by the chunk checks. {long_note}
`noncomputable`: the kernel reads the data, nothing runs it.
-/

namespace leanSphincs.Rom.LoadLaw

/-- The {prof} law state at mark {idx}. -/
noncomputable def {p}S{nn} : LawState :=
  ⟨{biglist(Xs)},
   {biglist(Ys)}⟩

end leanSphincs.Rom.LoadLaw
"""

    # ---- Data/<P>/Hints.lean
    cells = cert['cells']
    assert all(isinstance(t, int) for t, _ in cells)
    ivs = cert['ivs']
    assert all(ivs[i][1] == ivs[i + 1][0] for i in range(len(ivs) - 1))
    ends = [ivs[0][0]] + [x[1] for x in ivs]
    tau = cert['tau']
    assert tau[1] == 1 << 128
    T1up = -((-t1.numerator << 128) // t1.denominator)
    out[f'{ddir}/Hints.lean'] = f"""module

public import Proof.Rom.LoadLaw.Law

@[expose] public section

/-!
# The {name} certificate: hints and small data

The {prof} profile: `b = {b}`, `N = {N:,}`, `z = {z}`; `{cfile}`:
{len(cert['thetas'])} `θ`{'s' if len(cert['thetas']) != 1 else ''}, {len(cert['windows'])} windows, {len(cert['kmax'])} `kmax`, {len(cells)} cells, {len(ivs)} intervals. The law pipeline has
{len(ops):,} operations ({sum(costs):,} units), checked in {len(marks) - 1} chunks between {len(marks)} marks.
Untrusted certificate data, which `check` (`Proof/Rom/LoadLaw/Defs.lean`) verifies. {long_note}
-/

namespace leanSphincs.Rom.LoadLaw

/-- The Chernoff `θ`s at scale `2^40`. -/
def {p}Thetas : List ℕ := {cert['thetas']}

/-- One window `[klo, khi]` per exact class (ascending value, `μ > 0`). -/
def {p}Windows : List (ℕ × ℕ) := {pairs([tuple(x) for x in cert['windows']])}

/-- One `kmax` per high class (ascending value, `μ > 0`). -/
def {p}Kmax : List ℕ := {cert['kmax']}

/-- The echo of `p_up` at scale `2^128`. -/
def {p}Tau : ℕ := {tau[0]}

/-- `T₁ = {t1.numerator}/{t1.denominator}`, rounded up at scale `2^128`. -/
def {p}T1 : ℕ := {T1up}

/-- The cells: top at scale `2^{G}`, mass at scale `2^128`. -/
def {p}Cells : List (ℕ × ℕ) := {pairs([tuple(x) for x in cells])}

/-- The interval endpoints at scale `2^40`. -/
def {p}Ivs : List ℕ := {ends}

end leanSphincs.Rom.LoadLaw
"""

    # ---- Data/<P>.lean: the certificate
    nst = len(marks)
    imports = '\n'.join(f'public import Proof.Rom.LoadLaw.Data.{P}.State{i:02d}' for i in range(nst))
    marklist = ',\n    '.join(f'({m}, {p}S{i:02d})' for i, m in enumerate(marks))
    out[f'Proof/Rom/LoadLaw/Data/{P}.lean'] = f"""module

public import Proof.Rom.LoadLaw.Defs
public import Proof.Rom.LoadLaw.Data.{P}.Hints
{imports}

@[expose] public section

/-!
# The {prof} certificate data

{para(f'''The {prof} profile: `b = {b}`, `N = {N:,}`, `z = {z}`; `{cfile}`: {len(cert['thetas'])} `θ`{'s' if len(cert['thetas']) != 1 else ''},
{len(cert['windows'])} windows, {len(cert['kmax'])} `kmax`, {len(cells)} cells, {len(ivs)} intervals. The law pipeline has {len(ops):,} operations
({sum(costs):,} units), cut into {nst - 1} chunks by {nst} marks; the states at the marks are in `Data/{P}/StateNN.lean`.''')}

{para(f'''Untrusted data, generated by `{GEN}` from the JSON certificate and the law states that `scripts/law/law.py`
computes. The atoms are the final law: the state at the last mark.''')}
-/

namespace leanSphincs.Rom.LoadLaw

/-- The marks of the {prof} law: (operation index, state). -/
noncomputable def {p}Marks : List (ℕ × LawState) :=
  [{marklist}]

/-- The {prof} law data. -/
noncomputable def {p}Law : LawData := ⟨{p}Thetas, {p}Windows, {p}Kmax, {p}Marks⟩

/-- The {prof} atoms: the final law (the state at the last mark), positions at scale `2^128`. -/
noncomputable def {p}Atoms : List (ℕ × ℕ) := atomsOf {stname}.G {p}S{nst - 1:02d}.X

/-- The {prof} certificate. -/
noncomputable def {p}Cert : Certificate := ⟨{p}Law, {p}Atoms, {p}Tau, {p}T1, {p}Cells, {p}Ivs⟩

end leanSphincs.Rom.LoadLaw
"""

    # ---- Check/<P>/ChunkNN.lean
    cdir = f'Proof/Rom/LoadLaw/Check/{P}'
    for i, (a, b_) in enumerate(zip(marks, marks[1:])):
        if i == 0:
            ser = f'import {prev_chain}\n' if prev_chain else ''
        else:
            ser = f'import Proof.Rom.LoadLaw.Check.{P}.Chunk{i - 1:02d}\n'
        sernote = (' The file imports the previous chunk only so that the chunk checks build one after another (each '
                   'needs several GB).') if ser else ''
        out[f'{cdir}/Chunk{i:02d}.lean'] = f"""module

public import Proof.Rom.LoadLaw.LawKernel
public import Proof.Rom.LoadLaw.Data.{P}.Hints
public import Proof.Rom.LoadLaw.Data.{P}.State{i:02d}
public import Proof.Rom.LoadLaw.Data.{P}.State{i + 1:02d}
{ser}
@[expose] public section

/-!
# The {prof} law, chunk {i} of {nst - 1}: operations {a}..{b_}

{para(f'''From operation {a} ({opclass(a)}) to operation {b_} ({opclass(b_)});
{units[i]:,} units (one unit: one convolution multiplication or one merge step). The kernel runs the kernel-tuned pipeline (`chunkOkR`,
`Proof/Rom/LoadLaw/LawKernel.lean`) from the state at mark {i} and compares the result with the state at mark {i + 1};
`chunkOkR_eq` reads the check as `chunkOk`.{sernote}''')}
-/

namespace leanSphincs.Rom.LoadLaw

/-- The {prof} law, chunk {i}: operations `{a} ≤ k < {b_}` take mark {i} to mark {i + 1}. -/
theorem {p}Chunk{i:02d} :
    chunkOk (lawEnv {stname}) (lawOps {stname} {p}Windows {p}Kmax) {a} {b_} {p}S{i:02d} {p}S{i + 1:02d} = true := by
  rw [← chunkOkR_eq]
  decide +kernel

end leanSphincs.Rom.LoadLaw
"""
    last_chunk = f'Proof.Rom.LoadLaw.Check.{P}.Chunk{nst - 2:02d}'

    # ---- Check/<P>/Prefix.lean: the statement match and everything but the chunks
    match = [f'{stname}.b = {st.b}', f'{stname}.N = {st.N}', f'{stname}.Nsig = {st.Nsig}', f'{stname}.z = {fr(st.z)}',
             f'{stname}.dP = {st.dP}', f'{stname}.G = {st.G}', f'{stname}.RL = {st.RL}', f'{stname}.RX = {st.RX}',
             f'{stname}.GF = {st.GF}', f'{stname}.RH = {st.RH}', f'{stname}.J = {list(st.Jsched)}',
             f'{stname}.isplit = {st.isplit_c}', f'{stname}.gammaNum = {st.gamma.numerator}',
             f'{stname}.gammaDen = {st.gamma.denominator}', f'{stname}.ptiny = {fr(st.ptiny)}',
             f'{stname}.muMin = {fr(st.mu_min)}', f'{stname}.lowTail = {fr(st.low_tail)}']
    lines, cur = [], ''
    for i, m in enumerate(match):
        piece = m + (' ∧' if i < len(match) - 1 else ' := by')
        if cur and len(cur) + 1 + len(piece) > 114 - 4:
            lines.append(cur)
            cur = piece
        else:
            cur = piece if not cur else cur + ' ' + piece
    lines.append(cur)
    matchtxt = '\n    '.join(lines)
    out[f'{cdir}/Prefix.lean'] = f"""module

public import Proof.Rom.LoadLaw.Data.{P}

@[expose] public section

/-!
# The {prof} certificate: everything but the law's chunks

{para(f'''`{p}Statement_matches`: the Lean statement `{stname}` carries the parameters of the JSON certificate
(`{cfile}`) from which the data was generated. Then the kernel checks (`decide +kernel`) of the parts of
`check {stname} {p}Cert` other than the chunks of the law pipeline: `lawPrefixOk` (coefficients, the Chernoff walk and
`Q_low`, the window and `kmax` hints against their stop rules, `T₁`, the first and last marks), `p_up < 1` and its
echo, the cells, and the interval checks. `Proof/Rom/LoadLaw/Check/{P}.lean` assembles them with the chunks.''')}
-/

namespace leanSphincs.Rom.LoadLaw

/-- The {prof} statement has the parameters of the certificate's JSON statement. -/
theorem {p}Statement_matches :
    {matchtxt}
  decide

/-- The {prof} law, all but the chunks. -/
theorem {p}LawPrefix_ok : lawPrefixOk {stname} {p}Law {p}Atoms {p}T1 = true := by
  decide +kernel

/-- `p_up < 1` and the Robbins precondition, {prof} profile. -/
theorem {p}PUp_ok : pUpOk {stname} = true := by
  decide +kernel

/-- The certificate's `tau` is `p_up`, {prof} profile. -/
theorem {p}Tau_ok : {p}Tau = pUp {stname} := by
  decide +kernel

/-- The cells dominate the atoms, {prof} profile. -/
theorem {p}Cells_ok : cellsDominate {stname}.G {p}Atoms {p}Cells = true := by
  decide +kernel

/-- The interval checks, {prof} profile. -/
theorem {p}Ivs_ok : intervalsOk {stname}.G {p}Cells (pUp {stname}) {p}T1 {p}Ivs = true := by
  decide +kernel

end leanSphincs.Rom.LoadLaw
"""

    # ---- Check/<P>.lean: the assembly
    nch = nst - 1
    cimports = '\n'.join(f'public import Proof.Rom.LoadLaw.Check.{P}.Chunk{i:02d}' for i in range(nch))
    names = [f'{p}Chunk{i:02d}' for i in range(nch)] + ['Bool.and_self]']
    lines, cur = [], 'simp only [chunksOk_cons_cons, chunksOk_singleton,'
    for nmx in names:
        piece = nmx if nmx.endswith(']') else nmx + ','
        if len(cur) + 1 + len(piece) > 116:
            lines.append(cur)
            cur = '  ' + piece
        else:
            cur = cur + ' ' + piece
    lines.append(cur)
    simptxt = '\n  '.join(lines)
    ntheta = len(cert['thetas'])
    out[f'Proof/Rom/LoadLaw/Check/{P}.lean'] = f"""module

public import Proof.Rom.LoadLaw.LawFacts
public import Proof.Rom.LoadLaw.Check.{P}.Prefix
{cimports}

@[expose] public section

/-!
# The {prof} certificate passes the checker

{para(f'''The {prof} profile: `b = {b}`, `N = {N:,}`, `z = {z}`; `{cfile}`: {ntheta} `θ`{'s' if ntheta != 1 else ''},
{len(cert['windows'])} windows, {len(cert['kmax'])} `kmax`, {len(cells)} cells, {len(ivs)} intervals; the law pipeline has
{len(ops):,} operations in {nch} chunks.''')}

{para(f'''`check {stname} {p}Cert = true` is assembled from separate kernel checks (`decide +kernel`), with no
monolithic evaluation: `Proof/Rom/LoadLaw/Check/{P}/Prefix.lean` (everything but the law's chunks) and one file per
chunk of the law pipeline (`Proof/Rom/LoadLaw/Check/{P}/ChunkNN.lean`).''')}
-/

namespace leanSphincs.Rom.LoadLaw

/-- Every chunk of the {prof} law. -/
theorem {p}Chunks_ok :
    chunksOk (lawEnv {stname}) (lawOps {stname} {p}Windows {p}Kmax) {p}Marks = true := by
  unfold {p}Marks
  {simptxt}

/-- The {prof} law passes `lawOk`. -/
theorem {p}Law_ok : lawOk {stname} {p}Law {p}Atoms {p}T1 = true :=
  lawOk_eq_true {p}LawPrefix_ok {p}Chunks_ok

/-- The {prof} certificate passes the checker. -/
theorem {p}Cert_ok : check {stname} {p}Cert = true :=
  check_eq_true {stname}_ok {p}PUp_ok {p}Tau_ok {p}Law_ok (by decide) {p}Cells_ok {p}Ivs_ok

end leanSphincs.Rom.LoadLaw
"""
    print(f"{name}: {len(ops)} operations, {sum(costs):,} units, {nch} chunks")
    return out, last_chunk


def stale(root, out):
    """Generated-pattern files (`State*.lean`, `Chunk*.lean`) on disk in the profiles' folders that `out` lacks."""
    res = []
    for P, _, _ in PROFILES:
        for sub, pat in ((f'Proof/Rom/LoadLaw/Data/{P}', r'State\d+\.lean'), (f'Proof/Rom/LoadLaw/Check/{P}', r'Chunk\d+\.lean')):
            d = os.path.join(root, sub)
            if os.path.isdir(d):
                res += [f'{sub}/{f}' for f in sorted(os.listdir(d)) if re.fullmatch(pat, f) and f'{sub}/{f}' not in out]
    return res


def main(argv):
    args = [a for a in argv if not a.startswith('--')]
    flags = [a for a in argv if a.startswith('--')]
    if any(f != '--check' for f in flags) or len(args) > 1:
        raise SystemExit(__doc__)
    check = '--check' in flags
    root = os.path.abspath(args[0]) if args else os.path.dirname(os.path.dirname(HERE))
    out = {}
    prev = ''
    for P, prof, cname in PROFILES:
        files, prev = export(os.path.join(HERE, 'certs', cname), P, prof, BUDGET, prev)
        out.update(files)
    old = stale(root, out)
    differ = []
    for rel, text in sorted(out.items()):
        path = os.path.join(root, rel)
        cur = None
        if os.path.exists(path):
            with open(path, encoding='utf-8', newline='') as fh:
                cur = fh.read()
        if cur == text:
            continue
        differ.append(rel)
        if not check:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, 'w', encoding='utf-8', newline='\n') as fh:
                fh.write(text)
    if not check:
        for rel in old:
            os.remove(os.path.join(root, rel))
    verb = 'differ' if check else 'written'
    print(f"{len(out)} files generated, {len(differ)} {verb}, {len(old)} stale"
          f"{'' if check else ' removed'}")
    for rel in differ + old:
        print('  ' + rel)
    if check and (differ or old):
        sys.exit(1)


if __name__ == '__main__':
    main(sys.argv[1:])
