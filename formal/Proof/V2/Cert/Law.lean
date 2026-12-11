module

public import Proof.V2.Cert.Basic

@[expose] public section

/-!
# The load law of the checker (PHASE2-v4; SOUNDNESS-exactlow; reference `rig/law.py`, class `Law`)

The dominating super-law of the Poissonized coverage, recomputed from the statement and the certificate's
untrusted hints, bit for bit as `rig/law.py` computes it. Every definition reads `RL`, `RX`, `RH`, `G`, `GF` and
`J` from the `Statement`, so another split of the loads is a change of data.

- **Load probabilities** (`piTab`): `π^up_r ≥ e^{−λ}λ^r/r!` for `r ≤ RH + 2`. **Coefficients** (`lawCoeffs`):
  `p_low ≥ Pr[r > RL]`, `F = L/(1 − p_low)` (low part), `p_H ≥ Pr[r > RX]`, `F_hi = L/(1 − p_H)` (high block,
  heavy part), `s_E`, `c_E = 1 + s_E/(2(1 − s_E))` and `F_E = F_hi c_E` (exact block), all rounded up.
- **Low part** (loads `1..RL`, fine grid `2^-GF`): the Chernoff walk `chernoffGo` over the certificate's `θ`s,
  stopped exactly at the first point with `B < low_tail`; `Q_low` (`qLow`) has mass exactly `1`.
- **Classes** (`loadClasses`): the collision classes of loads `RL+1..RH`, folded at `J_r` and at `μ_min`, with
  intensities `F_E π_r P(j|r)` (exact block, `r ≤ RX`) or `F_hi π_r P(j|r)` (high block).
- **Exact block**: per class, the windowed Poisson table (`windowPm`; ratio method from the mode, normalisation
  anchor, the two geometric tails, the excess) on the certificate's window `[klo, khi]`, which `windowOk` checks
  against the stop rule of `pois_window_up`; the table is summed onto fine-grid shifts (`exactTable`).
- **High block**: per class, the truncated Poisson table (`poisTable`) with the certificate's `kmax`, checked
  against the stop rule of `pois_pmf_up` by `poisOk`.
- **The convolution pipeline** as a list of elementary operations (`LawOp`, `lawOps`) on a state `(X, Y)`
  (`LawState`): `add sh q` adds the copy of `X` shifted by `sh` and scaled by `q` (`mulUp` per pair) into `Y`;
  `carry` ends an exact class (`X := carry(Y)`), `regrid` ends the exact block (fine grid → `2^-G`, then
  `compact`), `compact` ends a high class. `runOps` folds them.
- **Chunks**: the certificate carries the state after every chunk boundary (`LawData.marks`); `chunkOk` checks one
  chunk, so each chunk is a separate kernel check. `runOps_of_chunksOk` composes them.
- **`lawOk`** (`lawPrefixOk && chunksOk`): coefficients, the Chernoff walk, `Q_low`, the windows and `kmax`
  hints, `T₁` (low overflow + heavy part + truncation excess, exact, dominated by the certificate's `T₁`), the
  first mark (`Q_low`), the last mark (the certificate's atoms, total mass `≥ 1`), and every chunk.

`Proof/V2/Cert/LawKernel.lean` has the kernel-tuned form of the pipeline and proves it equal to this one.
-/

namespace leanSphincs.V2.Cert

/-! ## Integer helpers -/

/-- `⌈a / b⌉` (for `b > 0`). -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- `fx.up(n/d)`: `n/d` at scale `2^128`, rounded up. -/
def upQ (n d : ℕ) : ℕ := cdiv (n * Fx) d

/-- Apply `f` to the last element. -/
def mapLast (f : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | [x] => [f x]
  | x :: y :: ys => x :: mapLast f (y :: ys)

/-- Apply `f` to the first element. -/
def mapHead (f : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => f x :: xs

/-- `bs` is `[false, …, false, true]`: a stop rule that fires exactly at the last index. -/
def stopsAtLast (bs : List Bool) : Bool :=
  bs.getLast? == some true && bs.dropLast.all (fun b => !b)

/-! ## Combinatorics of one instance (`law.py`: `tree_counts`, `tree_moments`, `instance_classes`) -/

def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- `n (n−1) ⋯ (n−k+1)`. -/
def falling (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => falling n k * (n - k)

/-- Stirling numbers of the second kind. -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

/-- `Σ_d d^e S(r, d) (1024)_d` over `d = 1..r`: the numerator over `1024^r` of `E[d^e]` for one tree of a load-`r`
instance (`d` = distinct opened leaves). -/
def treeMom (r e : ℕ) : ℕ :=
  ((List.range r).map fun i => (i + 1) ^ e * (stirling2 r (i + 1) * falling 1024 (i + 1))).sum

/-- The collision classes of one load-`r` instance at detail `J`: `(weight numerator over 2^(160 r), value
numerator over 2^44)`. Per tree, `d = r` (weight `w0`), `d = r − 1` (`w1`) or `d ≤ r − 2` (`w2`, valued `r − 2`);
class `(j1, j2)` with `j1 + j2 ≤ J`; the remaining mass is folded into class `(J, 0)` (value `r^(16−J)(r−1)^J`,
an upward fold); zero-weight classes are dropped. -/
def instanceClasses (r J : ℕ) : List (ℕ × ℕ) :=
  let w0 := falling 1024 r
  let w1 := (r * (r - 1) / 2) * falling 1024 (r - 1)
  let w2 := 1024 ^ r - w0 - w1
  let den := 2 ^ (160 * r)
  let raw := (List.range (J + 1)).flatMap fun j1 => (List.range (J + 1 - j1)).map fun j2 =>
    let j0 := 16 - j1 - j2
    (fact 16 / (fact j0 * fact j1 * fact j2) * w0 ^ j0 * w1 ^ j1 * w2 ^ j2,
      r ^ j0 * (r - 1) ^ j1 * (r - 2) ^ j2, j1, j2)
  let rest := den - (raw.map (·.1)).sum
  (raw.map fun (w, v, j1, j2) => (if j1 = J ∧ j2 = 0 then w + rest else w, v)).filter (0 < ·.1)

/-- Stable insertion into a list sorted by `le` (after every element `y` with `le y x`). -/
def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le y x then y :: insertBy le x ys else x :: y :: ys

/-- Stable insertion sort (Python's `sorted` is stable). -/
def sortBy {α : Type} (le : α → α → Bool) (xs : List α) : List α := xs.foldl (fun acc x => insertBy le x acc) []

/-! ## Load probabilities and coefficients (`Law.__init__`, first part) -/

/-- `λ = Λ/2^b` at scale `2^128`, rounded up (exact, as `b ≤ 128`). -/
def lamFx (s : Statement) : ℕ := upQ (s.Nsig + s.dP) (2 ^ s.b)

/-- `[t_r, t_{r+1}, …, t_{r+n}]` with `t_{k+1} = ⌈mulUp(t_k, Λ)/(k + 1)⌉`. -/
def poisTabGo (LAM : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, t => [t]
  | n + 1, r, t => t :: poisTabGo LAM n (r + 1) (cdiv (mulUp t LAM) (r + 1))

/-- `π^up_r ≥ e^{−λ}λ^r/r!` for `r = 0..RH+2` (rounded up at every step). -/
def piTab (s : Statement) : List ℕ := poisTabGo (lamFx s) (s.RH + 2) 0 (expNegUp (lamFx s))

/-- `fx.dn(1 − λ/R) = ⌊(1 − λ/R)·2^128⌋` (for `λ < R`). -/
def oneMinusLamDn (s : Statement) (R : ℕ) : ℕ := (R * 2 ^ s.b - (s.Nsig + s.dP)) * Fx / (R * 2 ^ s.b)

/-- `div_up(π_{R+1}, dn(1 − λ/(R+2))) ≥ Pr[load > R]` (geometric tail from `π_{R+1}`, ratio `≤ λ/(R+2)`). -/
def tailUp (s : Statement) (pi : List ℕ) (R : ℕ) : ℕ := divUp (pi.getD (R + 1) 0) (oneMinusLamDn s (R + 2))

/-- The coefficients of the law (SOUNDNESS-exactlow §2–§4), all at scale `2^128`. -/
structure LawCoeffs where
  /-- `π^up_r`, `r = 0..RH+2`. -/
  pi : List ℕ
  /-- `p_low ≥ Pr[load > RL]`. -/
  pLow : ℕ
  /-- `F ≥ L/(1 − p_low)`, the intensity factor of the low part. -/
  F : ℕ
  /-- `p_H ≥ Pr[load > RX]`. -/
  pH : ℕ
  /-- `F_hi ≥ L/(1 − p_H)`, the intensity factor of the high block and the heavy part. -/
  Fhi : ℕ
  /-- `s_E ≥ Pr[RL < load ≤ RX]/Pr[load ≤ RX]`. -/
  sE : ℕ
  /-- `c_E ≥ 1 + s_E/(2(1 − s_E)) ≥ −ln(1 − s_E)/s_E`. -/
  cE : ℕ
  /-- `F_E = F_hi c_E`, the intensity factor of the exact block. -/
  FE : ℕ

/-- The coefficients (`law.py`: `p_low`, `F`, `pH`, `Fhi`, `sE`, `cE`, `FE`). -/
def lawCoeffs (s : Statement) : LawCoeffs :=
  let pi := piTab s
  let pLow := tailUp s pi s.RL
  let pH := tailUp s pi s.RX
  let Fhi := divUp (2 ^ s.b * Fx) (Fx - pH)
  let sE := divUp ((List.range (s.RX - s.RL)).map fun i => pi.getD (s.RL + 1 + i) 0).sum (Fx - pH)
  let cE := Fx + divUp sE (2 * (Fx - sE))
  { pi, pLow, F := divUp (2 ^ s.b * Fx) (Fx - pLow), pH, Fhi, sE, cE, FE := mulUp Fhi cE }

/-- The `require`s of the coefficients: positive divisors, `p_low < 1`, `p_H < 1`, `s_E < 1`. -/
def coeffsOk (s : Statement) (c : LawCoeffs) : Bool :=
  decide (0 < oneMinusLamDn s (s.RL + 2)) && decide (c.pLow < Fx) &&
    decide (0 < oneMinusLamDn s (s.RX + 2)) && decide (c.pH < Fx) && decide (c.sE < Fx)

/-! ## The low part: Chernoff table and `Q_low` (SOUNDNESS-exactlow §2) -/

/-- One low load `r`: the intensity `w = mulUp(F, π_r)`, `m1 = E[V | r]` and `q = E[V² | r]/v_r²` rounded up, and
`V = v_r·2^128 = r^16·2^84` (exact). -/
structure LowRow where
  w : ℕ
  m1 : ℕ
  q : ℕ
  V : ℕ

def lowRow (F : ℕ) (pi : List ℕ) (r : ℕ) : LowRow :=
  let A := treeMom r 1
  let B := treeMom r 2
  ⟨mulUp F (pi.getD r 0), cdiv (A ^ 16 * Fx) (2 ^ (160 * r + 44)), cdiv (B ^ 16 * Fx) (2 ^ (160 * r) * r ^ 32),
    r ^ 16 * 2 ^ 84⟩

def lowRows (s : Statement) (c : LawCoeffs) : List LowRow :=
  (List.range s.RL).map fun i => lowRow c.F c.pi (i + 1)

/-- The low cumulant `F K(θ)` at `θ = TH`, rounded up: `Σ_r w_r (θ m1_r + q_r (e^{θ v_r} − 1 − θ v_r))`. -/
def kUp (rows : List LowRow) (TH : ℕ) : ℕ :=
  (rows.map fun x => mulUp x.w (mulUp TH x.m1 + mulUp x.q (expUp (mulUp TH x.V) - Fx - mulDn TH x.V))).sum

/-- `i₀ = ⌈E_low 2^GF⌉`, the first Chernoff point on the fine grid (`E_low = Σ_r w_r m1_r` exactly). -/
def lowStart (s : Statement) (c : LawCoeffs) : ℕ :=
  let lm := ((List.range s.RL).map fun i =>
    mulUp c.F (c.pi.getD (i + 1) 0) * treeMom (i + 1) 1 ^ 16 * 2 ^ (160 * (s.RL - (i + 1)))).sum
  cdiv (lm * 2 ^ s.GF) (2 ^ (128 + 44 + 160 * s.RL))

/-- One Chernoff point: fine-grid index `t`, clamped bound `B`, `θ` at scale `2^128`, raw bound `B_raw`. -/
structure ChernoffPt where
  idx : ℕ
  B : ℕ
  TH : ℕ
  Braw : ℕ

/-- **The Chernoff walk** at points `t_j = (i₀ + j)2^-GF` with the certificate's `θ_j` (at `2^40`, each `≥ 1`):
`B_raw = e^{F K(θ) − θ t}` rounded up, `B = min(B_raw, B_prev, 1)`; it must stop exactly at the first `B < low_tail`
with no `θ` left over (`none` otherwise). -/
def chernoffGo (GF lowTail : ℕ) (rows : List LowRow) : List ℕ → ℕ → ℕ → Option (List ChernoffPt)
  | [], _, _ => none
  | th :: rest, idx, prevB =>
      let TH := th * 2 ^ 88
      let K := kUp rows TH
      let m := mulDn TH (idx * 2 ^ (128 - GF))
      let Braw := if m ≤ K then expUp (K - m) else expNegUp (m - K)
      let B := min Braw (min prevB Fx)
      if B < lowTail then (if rest.isEmpty ∧ 1 ≤ th then some [⟨idx, B, TH, Braw⟩] else none)
      else if 1 ≤ th then (chernoffGo GF lowTail rows rest (idx + 1) B).map (⟨idx, B, TH, Braw⟩ :: ·) else none

/-- The Chernoff table of the statement and the `θ`s. -/
def chernoffTable (s : Statement) (c : LawCoeffs) (thetas : List ℕ) : Option (List ChernoffPt) :=
  chernoffGo s.GF (upQ s.lowTail.1 s.lowTail.2) (lowRows s c) thetas (lowStart s c) Fx

def qLowGo : List ChernoffPt → List (ℕ × ℕ)
  | p :: q :: rest =>
      match rest with
      | [] => [(q.idx, p.B)]
      | _ :: _ => (q.idx, p.B - q.B) :: qLowGo (q :: rest)
  | _ => []

/-- `Q_low` on the fine grid: `t_0 ↦ 1 − B_0`, `t_{j+1} ↦ B_j − B_{j+1}`, the last point `↦ B_{J−1}`; one point
`↦ 1`. -/
def qLow (tab : List ChernoffPt) : List (ℕ × ℕ) :=
  match tab with
  | [p] => [(p.idx, Fx)]
  | p :: _ => (p.idx, Fx - p.B) :: qLowGo tab
  | [] => []

/-! ## The classes of loads `RL+1..RH` (SOUNDNESS-exactlow §1, §3, §4) -/

/-- A class: value `prod/2^44`, intensity `mu` at scale `2^128`, load `r`. -/
structure LoadClass where
  prod : ℕ
  mu : ℕ
  r : ℕ

/-- Fold the classes (by value, descending) whose intensity is below `μ_min = muN/muD` into the previous kept class
(of larger value). The accumulator is reversed. -/
def foldKept (r wr muN muD : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | acc, [] => acc.reverse
  | [], (p, v) :: cs => foldKept r wr muN muD [(p, v)] cs
  | (p0, v0) :: acc, (p, v) :: cs =>
      if mulUp wr (cdiv p (2 ^ (160 * r - 128))) * muD < muN * Fx then foldKept r wr muN muD ((p0 + p, v0) :: acc) cs
      else foldKept r wr muN muD ((p, v) :: (p0, v0) :: acc) cs

/-- All classes of loads `RL+1..RH` in order of load, each load's classes by value descending: intensity
`mulUp(mulUp(F_E or F_hi, π_r), up(P(j|r)))`. -/
def loadClasses (s : Statement) (c : LawCoeffs) : List LoadClass :=
  (List.range (s.RH - s.RL)).flatMap fun i =>
    let r := s.RL + 1 + i
    let wr := mulUp (if r ≤ s.RX then c.FE else c.Fhi) (c.pi.getD r 0)
    let cl := sortBy (fun a b => decide (b.2 ≤ a.2)) (instanceClasses r (s.J.getD i 0))
    (foldKept r wr s.muMin.1 s.muMin.2 [] cl).map fun (p, v) => ⟨v, mulUp wr (cdiv p (2 ^ (160 * r - 128))), r⟩

/-- The exact classes (`r ≤ RX`) with `μ > 0`, by value ascending (stable). -/
def exactClasses (s : Statement) (c : LawCoeffs) : List LoadClass :=
  (sortBy (fun a b => decide (a.prod ≤ b.prod)) ((loadClasses s c).filter (·.r ≤ s.RX))).filter (0 < ·.mu)

/-- The high classes (`r > RX`) with `μ > 0`, by value ascending (stable). -/
def highClasses (s : Statement) (c : LawCoeffs) : List LoadClass :=
  (sortBy (fun a b => decide (a.prod ≤ b.prod)) ((loadClasses s c).filter (s.RX < ·.r))).filter (0 < ·.mu)

/-! ## Windowed Poisson tables of the exact block (`pois_window_up`, SOUNDNESS-exactlow §6) -/

/-- Ratios `(R^hi_k, R^lo_k)` of `p_k/p_m` going up: from `(hi, lo)` at `k`, the entries at `k+1, …, k+n`
(`R_{k+1} = R_k μ/(k+1)`, rounded up and down). -/
def ratiosUp (MU : ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | n + 1, k, hi, lo =>
      let hi' := cdiv (hi * MU) ((k + 1) * Fx)
      let lo' := lo * MU / ((k + 1) * Fx)
      (hi', lo') :: ratiosUp MU n (k + 1) hi' lo'

/-- Ratios going down: from `(hi, lo)` at `k`, the entries at `k−1, …, k−n` (`R_{k−1} = R_k k/μ`). -/
def ratiosDown (MU : ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | n + 1, k, hi, lo =>
      let hi' := cdiv (hi * k * Fx) MU
      let lo' := lo * k * Fx / MU
      (hi', lo') :: ratiosDown MU n (k - 1) hi' lo'

/-- The ratio walks of a window `[klo, khi]` around the mode `m = ⌊μ⌋`: `down` at `k = m−1, …, klo` and, if
`klo > 0`, `klo − 1`; `up` at `k = m+1, …, khi, khi+1`. -/
structure WindowRatios where
  m : ℕ
  down : List (ℕ × ℕ)
  up : List (ℕ × ℕ)

def windowRatios (MU klo khi : ℕ) : WindowRatios :=
  let m := MU / Fx
  ⟨m, ratiosDown MU (m - klo + (if 0 < klo then 1 else 0)) m Fx Fx, ratiosUp MU (khi - m + 1) m Fx Fx⟩

/-- `(R^hi_k, R^lo_k)` for `k = klo..khi`. -/
def WindowRatios.table (w : WindowRatios) (klo khi : ℕ) : List (ℕ × ℕ) :=
  (w.down.take (w.m - klo)).reverse ++ (Fx, Fx) :: w.up.take (khi - w.m)

/-- `S_lo = Σ_{klo..khi} R^lo_k`, the normalisation anchor `p_m ≤ 1/S_lo`. -/
def WindowRatios.sLo (w : WindowRatios) (klo khi : ℕ) : ℕ := ((w.table klo khi).map (·.2)).sum

/-- **The window table** `(pm, ex)` of one exact class (`pois_window_up`): `pm_k = div_up(R^hi_k, S_lo) ≥ p_k` for
`k = klo..khi`; the lower tail `p_{klo−1}/(1 − (klo−1)/μ)` added at `klo` (if `klo > 0`); at `khi` the bound
`pm_khi/(1 − μ/(khi+1)) ≥ Pr[Z ≥ khi]`; and `ex = p_{khi+1}/(1 − μ/(khi+2))² ≥ E(Z − khi)⁺`. -/
def windowPm (MU klo khi : ℕ) : List ℕ × ℕ :=
  let w := windowRatios MU klo khi
  let sLo := w.sLo klo khi
  let pm := (w.table klo khi).map fun x => divUp x.1 sLo
  let pm := if 0 < klo then
      mapHead (· + divUp (divUp (w.down.getD (w.m - klo) (0, 0)).1 sLo) ((MU - (klo - 1) * Fx) * Fx / MU)) pm
    else pm
  let pm := mapLast (fun p => divUp p (((khi + 1) * Fx - MU) / (khi + 1))) pm
  (pm, divUp (divUp (w.up.getD (khi - w.m) (0, 0)).1 sLo) (((khi + 2) * Fx - MU) ^ 2 / ((khi + 2) ^ 2 * Fx)))

/-- **The window hint is the one of the stop rule** (`stop = up(ptiny) >> 12`), and the `require`s of
`pois_window_up` hold: `μ > 0`; `klo ≤ m < khi`; going up, `k > μ + 1 ∧ R^hi_k < stop` first holds at `khi`;
going down, `R^hi_k ≥ stop` on `[klo, m)` and `R^hi_{klo−1} < stop` (or `klo = 0`); `S_lo > 0`; `(klo−1) < μ`
(if `klo > 0`) and `μ < khi + 1`; every divisor is positive. -/
def windowOk (stop MU klo khi : ℕ) : Bool :=
  let w := windowRatios MU klo khi
  let sLo := w.sLo klo khi
  decide (0 < MU) && decide (klo ≤ w.m) && decide (w.m < khi) &&
    stopsAtLast ((w.up.take (khi - w.m)).zipIdx.map fun (x, j) =>
      decide (MU + Fx < (w.m + 1 + j) * Fx) && decide (x.1 < stop)) &&
    (w.down.take (w.m - klo)).all (fun x => decide (stop ≤ x.1)) &&
    decide (0 < sLo) &&
    (klo == 0 || (decide ((w.down.getD (w.m - klo) (0, 0)).1 < stop) && decide ((klo - 1) * Fx < MU) &&
      decide (0 < (MU - (klo - 1) * Fx) * Fx / MU))) &&
    decide (MU < (khi + 1) * Fx) && decide (0 < ((khi + 1) * Fx - MU) / (khi + 1)) &&
    decide (0 < ((khi + 2) * Fx - MU) ^ 2 / ((khi + 2) ^ 2 * Fx))

/-- Merge consecutive equal keys, adding their masses (the run of key `k` so far has mass `acc`). -/
def groupGo : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | k, acc, [] => [(k, acc)]
  | k, acc, (i, m) :: ys => if i = k then groupGo k (acc + m) ys else (k, acc) :: groupGo i m ys

/-- Merge consecutive equal keys (on a key-sorted list: one entry per key, masses summed). -/
def groupKeys : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (i, m) :: ys => groupGo i m ys

/-- The table of an exact class summed onto fine-grid shifts: `k ↦ s_k = ⌈prod·k/2^(44−GF)⌉`, equal shifts merged
(`s_k` is nondecreasing in `k`). -/
def exactTable (GF : ℕ) (cl : LoadClass) (klo : ℕ) (pm : List ℕ) : List (ℕ × ℕ) :=
  groupKeys ((pm.zipIdx).map fun (q, j) => (cdiv (cl.prod * (klo + j)) (2 ^ (44 - GF)), q))

/-! ## Truncated Poisson tables of the high block (`pois_pmf_up`, PHASE2-v2 §2.5–§2.6) -/

/-- `[t_k, …, t_{k+n}]` with `t_{k+1} = ⌈mulUp(t_k, μ)/(k + 1)⌉`. -/
def poisSeq (MU : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, t => [t]
  | n + 1, k, t => t :: poisSeq MU n (k + 1) (cdiv (mulUp t MU) (k + 1))

/-- `t_0..t_{kmax+1}` from `t_0 = e^{−μ}` rounded up. -/
def poisTerms (MU kmax : ℕ) : List ℕ := poisSeq MU (kmax + 1) 0 (expNegUp MU)

/-- **The truncated table** `(pm, ex)` (`pois_pmf_up`): `pm = [t_0, …, t_{kmax−1}, t_kmax/(1 − μ/(kmax+1))]` and
`ex = t_{kmax+1}/(1 − μ/(kmax+2))² ≥ E(K − kmax)⁺`. -/
def poisTable (MU kmax : ℕ) : List ℕ × ℕ :=
  let t := poisTerms MU kmax
  ((t.take kmax) ++ [divUp (t.getD kmax 0) (((kmax + 1) * Fx - MU) / (kmax + 1))],
    divUp (t.getD (kmax + 1) 0) (((kmax + 2) * Fx - MU) ^ 2 / ((kmax + 2) ^ 2 * Fx)))

/-- **The `kmax` hint is the one of the stop rule** (`k > μ + 1 ∧ t_k < stop` first holds at `k = kmax ≥ 1`), and
the `require`s of `pois_pmf_up` hold: `μ > 0`, `μ < kmax + 1`, positive divisors. -/
def poisOk (stop MU kmax : ℕ) : Bool :=
  let t := poisTerms MU kmax
  decide (0 < MU) && decide (1 ≤ kmax) &&
    stopsAtLast (((t.drop 1).take kmax).zipIdx.map fun (x, j) =>
      decide (MU + Fx < (j + 1) * Fx) && decide (x < stop)) &&
    decide (MU < (kmax + 1) * Fx) && decide (0 < ((kmax + 1) * Fx - MU) / (kmax + 1)) &&
    decide (0 < ((kmax + 2) * Fx - MU) ^ 2 / ((kmax + 2) ^ 2 * Fx))

/-! ## The convolution pipeline -/

/-- The constants of the pipeline: `tiny = up(ptiny)`, the end `isplit·2^G` of the uniform grid, the geometric grid,
and `GF − G`. -/
structure LawEnv where
  tiny : ℕ
  isplit : ℕ
  geo : List ℕ
  dG : ℕ

/-- The geometric grid above `isplit` (in units `2^-G`): `x_0 = isplit`, `x_{n+1} = γ x_n`, the points `⌈x_n⌉`,
`n ≥ 1`, until `x ≥ 2^(G+24)` (exact fractions `num/den`; the fuel exceeds the number of points). -/
def geoGo (gn gd top : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, num, den =>
      if num < top * den then cdiv (num * gn) (den * gd) :: geoGo gn gd top f (num * gn) (den * gd) else []

def geoGrid (s : Statement) : List ℕ :=
  geoGo s.gammaNum s.gammaDen (2 ^ (s.G + 24)) ((s.G + 25) * s.gammaNum / (s.gammaNum - s.gammaDen) + 2)
    (s.isplit * 2 ^ s.G) 1

def lawEnv (s : Statement) : LawEnv := ⟨upQ s.ptiny.1 s.ptiny.2, s.isplit * 2 ^ s.G, geoGrid s, s.GF - s.G⟩

/-- A copy of `X` shifted by `sh` with every mass scaled by `q` (`mulUp`). -/
def shiftScale (sh q : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (i, p) :: xs => (i + sh, mulUp p q) :: shiftScale sh q xs

/-- `mergeAdd (x :: xs) ys`, given the merge `rec` of `xs` with any list. -/
def mergeAddCons (x : ℕ × ℕ) (xs : List (ℕ × ℕ)) (rec : List (ℕ × ℕ) → List (ℕ × ℕ)) :
    List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => x :: xs
  | y :: ys =>
      if x.1 < y.1 then x :: rec (y :: ys)
      else if y.1 < x.1 then y :: mergeAddCons x xs rec ys
      else (x.1, x.2 + y.2) :: rec ys

/-- **Merge two key-sorted sparse laws**, adding the masses of equal keys. -/
def mergeAdd : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], ys => ys
  | x :: xs, ys => mergeAddCons x xs (mergeAdd xs) ys

/-- **Carry** (`Law._carry`): along the keys, a mass (plus the carried mass) below `tiny` moves to the next key; the
last key is always kept. -/
def carryGo (tiny : ℕ) : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | (i, m) :: rest, c =>
      match rest with
      | [] => [(i, m + c)]
      | _ :: _ => if m + c < tiny then carryGo tiny rest (m + c) else (i, m + c) :: carryGo tiny rest 0

/-- Round each key up to the grid (`Law._round_idx`): unchanged up to `isplit`, else the least grid point `≥` it,
or itself beyond the grid. On key-sorted input the grid pointer only advances. -/
def roundKeys (isplit : ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | geo, (i, m) :: ys =>
      if i ≤ isplit then (i, m) :: roundKeys isplit geo ys
      else
        let geo' := geo.dropWhile (· < i)
        (geo'.headD i, m) :: roundKeys isplit geo' ys

/-- **Compact** (`Law._compact`): round the keys up to the grid, merge equal keys, carry the tiny masses. -/
def compact (e : LawEnv) (Y : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  carryGo e.tiny (groupKeys (roundKeys e.isplit e.geo Y)) 0

/-- Fine grid `2^-GF` → grid `2^-G`: key `i ↦ ⌈i/2^(GF−G)⌉`, equal keys merged. -/
def regrid (dG : ℕ) (X : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  groupKeys (X.map fun (i, m) => (cdiv i (2 ^ dG), m))

/-- An elementary operation of the pipeline. -/
inductive LawOp
  /-- `Y += mulUp(X, q)` shifted by `sh`. -/
  | add (sh q : ℕ)
  /-- End of an exact class: `X := carry(Y)`, `Y := []`. -/
  | carry
  /-- End of the exact block: `X := compact(regrid(X))`. -/
  | regrid
  /-- End of a high class: `X := compact(Y)`, `Y := []`. -/
  | compact
  deriving DecidableEq

/-- The state of the pipeline: the law `X` before the current class, the partial convolution `Y` of the class. -/
structure LawState where
  X : List (ℕ × ℕ)
  Y : List (ℕ × ℕ)
  deriving DecidableEq

def applyOp (e : LawEnv) (S : LawState) : LawOp → LawState
  | .add sh q => ⟨S.X, mergeAdd S.Y (shiftScale sh q S.X)⟩
  | .carry => ⟨carryGo e.tiny S.Y 0, []⟩
  | .regrid => ⟨compact e (regrid e.dG S.X), []⟩
  | .compact => ⟨compact e S.Y, []⟩

/-- Run a list of operations. -/
def runOps (e : LawEnv) (ops : List LawOp) (S : LawState) : LawState := ops.foldl (applyOp e) S

/-- The operations of one exact class: one `add` per fine-grid shift of its table, then `carry`. -/
def exactOps (tbl : List (ℕ × ℕ)) : List LawOp := tbl.map (fun x => LawOp.add x.1 x.2) ++ [.carry]

/-- The operations of one high class: one `add` per nonzero table entry (shift `⌈prod·k/2^(44−G)⌉`), then
`compact`. -/
def highOps (G : ℕ) (cl : LoadClass) (pm : List ℕ) : List LawOp :=
  (pm.zipIdx.filterMap fun (q, k) => if q = 0 then none else some (LawOp.add (cdiv (cl.prod * k) (2 ^ (44 - G))) q))
    ++ [.compact]

/-- **The whole pipeline** from `(Q_low, [])`: the exact classes (ascending value) with the window hints, `regrid`,
the high classes (ascending value) with the `kmax` hints. -/
def lawOps (s : Statement) (windows : List (ℕ × ℕ)) (kmax : List ℕ) : List LawOp :=
  let c := lawCoeffs s
  (((exactClasses s c).zip windows).flatMap fun (cl, klo, khi) =>
      exactOps (exactTable s.GF cl klo (windowPm cl.mu klo khi).1)) ++ [.regrid] ++
    ((highClasses s c).zip kmax).flatMap fun (cl, k) => highOps s.G cl (poisTable cl.mu k).1

/-! ## Chunks -/

/-- **One chunk**: the operations `a ≤ … < b` take the state `Sa` to `Sb`. -/
def chunkOk (e : LawEnv) (ops : List LawOp) (a b : ℕ) (Sa Sb : LawState) : Bool :=
  decide (a ≤ b) && decide (runOps e ((ops.drop a).take (b - a)) Sa = Sb)

/-- Every chunk between consecutive marks. -/
def chunksOk (e : LawEnv) (ops : List LawOp) : List (ℕ × LawState) → Bool
  | (a, Sa) :: (b, Sb) :: rest => chunkOk e ops a b Sa Sb && chunksOk e ops ((b, Sb) :: rest)
  | _ => true

theorem runOps_append (e : LawEnv) (o₁ o₂ : List LawOp) (S : LawState) :
    runOps e (o₁ ++ o₂) S = runOps e o₂ (runOps e o₁ S) := by
  simp [runOps, List.foldl_append]

/-- Two consecutive chunks compose. -/
theorem runOps_chunk_trans (e : LawEnv) (ops : List LawOp) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (S : LawState) :
    runOps e ((ops.drop a).take (c - a)) S =
      runOps e ((ops.drop b).take (c - b)) (runOps e ((ops.drop a).take (b - a)) S) := by
  rw [← runOps_append, show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop,
    show a + (b - a) = b by omega]

/-- **Chunks compose**: if every chunk between consecutive marks checks, the operations from the first mark to the
last take the first state to the last. -/
theorem runOps_of_chunksOk (e : LawEnv) (ops : List LawOp) :
    ∀ (marks : List (ℕ × LawState)) (a : ℕ) (Sa : LawState), chunksOk e ops ((a, Sa) :: marks) = true →
      ∃ b, a ≤ b ∧ ((a, Sa) :: marks).getLast (List.cons_ne_nil _ _) = (b, runOps e ((ops.drop a).take (b - a)) Sa)
  | [], a, Sa, _ => ⟨a, Nat.le_refl a, by simp [runOps]⟩
  | (b, Sb) :: rest, a, Sa, h => by
      simp only [chunksOk, chunkOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hab, hrun⟩, hrest⟩ := h
      obtain ⟨c, hbc, hlast⟩ := runOps_of_chunksOk e ops rest b Sb hrest
      refine ⟨c, Nat.le_trans hab hbc, ?_⟩
      rw [List.getLast_cons (List.cons_ne_nil _ _), hlast, runOps_chunk_trans e ops hab hbc, hrun]

/-! ## The certificate's law data and `lawOk` -/

/-- **The law data** (untrusted hints, PHASE2-v4 §1): the Chernoff `θ`s (at `2^40`), one window `[klo, khi]` per
exact class and one `kmax` per high class (both checked against their stop rules), and the marks: the state of
the pipeline at chunk boundaries (operation index, state), from `(0, (Q_low, []))` to `(#ops, (atoms, []))`. -/
structure LawData where
  thetas : List ℕ
  windows : List (ℕ × ℕ)
  kmax : List ℕ
  marks : List (ℕ × LawState)

/-- `T₁ = low overflow + heavy + truncation` as an exact fraction `(num, den)`:
`low overflow = div_up(B_raw,J, θ_J)` (at `2^128`), `heavy = F_hi π_{RH+1} (RH+1)^16 2^-44/(1 − λ/(RH+2)·
((RH+2)/(RH+1))^16)`, `truncation = Σ_j prod_j ex_j / 2^172` over the exact and high classes. -/
def t1Frac (s : Statement) (c : LawCoeffs) (tab : List ChernoffPt) (d : LawData) : ℕ × ℕ :=
  let last := tab.getLastD ⟨0, 0, 0, 0⟩
  let T1low := divUp last.Braw last.TH
  let trunc := (((exactClasses s c).zip d.windows).map fun (cl, klo, khi) => cl.prod * (windowPm cl.mu klo khi).2).sum +
    (((highClasses s c).zip d.kmax).map fun (cl, k) => cl.prod * (poisTable cl.mu k).2).sum
  let r1 := s.RH + 1
  let hden := 2 ^ s.b * r1 ^ 16 - (s.Nsig + s.dP) * (r1 + 1) ^ 15
  let hnum := mulUp c.Fhi (c.pi.getD r1 0) * r1 ^ 16 * 2 ^ s.b * r1 ^ 16
  ((T1low * 2 ^ 44 + trunc) * hden + hnum, 2 ^ 172 * hden)

/-- The atoms of a law on the grid `2^-G`, with positions at scale `2^128`. -/
def atomsOf (G : ℕ) (X : List (ℕ × ℕ)) : List (ℕ × ℕ) := X.map fun (i, m) => (i * 2 ^ (128 - G), m)

/-- **Everything of `lawOk` but the chunks**: the coefficients, the Chernoff walk and `Q_low` (mass exactly `1`),
the window and `kmax` hints (one per class, each the one of its stop rule), `T₁` (positive heavy denominator, the
certificate's `T₁` at `2^128` dominates the exact value), the first mark `(0, (Q_low, []))`, the last mark at
`#ops` with the certificate's atoms and total mass `≥ 1`. -/
def lawPrefixOk (s : Statement) (d : LawData) (atoms : List (ℕ × ℕ)) (T1 : ℕ) : Bool :=
  let c := lawCoeffs s
  let stop := (lawEnv s).tiny / 2 ^ 12
  coeffsOk s c &&
  (match chernoffTable s c d.thetas with
  | none => false
  | some tab =>
    let X0 := qLow tab
    let t1 := t1Frac s c tab d
    decide ((X0.map (·.2)).sum = Fx) &&
      (exactClasses s c).length == d.windows.length &&
      ((exactClasses s c).zip d.windows).all (fun (cl, klo, khi) => windowOk stop cl.mu klo khi) &&
      (highClasses s c).length == d.kmax.length &&
      ((highClasses s c).zip d.kmax).all (fun (cl, k) => poisOk stop cl.mu k) &&
      decide (0 < t1.2) && decide (t1.1 * Fx ≤ T1 * t1.2) &&
      (match d.marks.head?, d.marks.getLast? with
      | some (a0, S0), some (am, Sm) =>
          a0 == 0 && decide (S0 = ⟨X0, []⟩) && am == (lawOps s d.windows d.kmax).length &&
            decide (atoms = atomsOf s.G Sm.X) && decide (Fx ≤ (Sm.X.map (·.2)).sum)
      | _, _ => false))

/-- **The law recomputation** (PHASE2-v4, SOUNDNESS-exactlow; `rig/law.py`) at `Λ = N_sig + dP`: `lawPrefixOk` and
every chunk of the pipeline. True iff the recomputed law is the certificate's atoms and the recomputed `T₁` is
dominated by the certificate's. The de-Poissonization tail is `pUp`, outside the law. -/
def lawOk (s : Statement) (d : LawData) (atoms : List (ℕ × ℕ)) (T1 : ℕ) : Bool :=
  lawPrefixOk s d atoms T1 && chunksOk (lawEnv s) (lawOps s d.windows d.kmax) d.marks

end leanSphincs.V2.Cert
