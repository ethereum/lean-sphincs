module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# The statement of the numeric obligation and the fixed-point arithmetic of its checker

The constants of the theorem (`Statement`), their preconditions (`statementOk`, the checks of `Statement.check` in
`scripts/law/stmt.py`) and the two profiles (`autoStatement`, `stdStatement`); then the fixed-point arithmetic at
scale `2^128` with directed rounding (as in `scripts/law/fx.py`): `mulUp`/`mulDn`, `divUp`/`divDn`, `expUp`/`expDn`
(halving to `≤ 2^-6`, 20 Taylor terms, squaring), `expNegUp` (`2^-128` from `256`) and `expNegDn` (`0` from
`256`).

The checker itself (`check`) is in `Proof/Rom/LoadLaw/Defs.lean`, the load law (`lawOk`) in
`Proof/Rom/LoadLaw/Law.lean`.
-/

namespace leanSphincs.Rom.LoadLaw

/-! ## The statement -/

/-- The constants of the theorem that a certificate is checked against. Rationals are `(numerator, denominator)`.
Loads split into the low part `1..RL` (Chernoff table), the exact block `RL+1..RX` (windowed Poisson tables) on the
fine grid `2^-GF`, the high block `RX+1..RH` (truncated Poisson tables) on the grid `2^-G`, and the heavy part
`> RH` (first moment). -/
structure Statement where
  /-- `L = 2^b` kept instances. -/
  b : ℕ
  /-- The signature limit `N`. -/
  N : ℕ
  /-- `N_sig = N + 64`. -/
  Nsig : ℕ
  /-- The Poissonization parameter `z ≥ 0`. -/
  z : ℕ × ℕ
  /-- `dP = ⌈z √N⌉`, the Poisson margin: `Λ = N_sig + dP`. -/
  dP : ℕ
  /-- The grid step `δ = 2^-G` of the high block and of the final law. -/
  G : ℕ
  /-- The low loads `1..RL`. -/
  RL : ℕ
  /-- The exact loads `RL+1..RX`. -/
  RX : ℕ
  /-- The fine grid `2^-GF` of the low part and the exact block. -/
  GF : ℕ
  /-- The high loads `RX+1..RH`; the heavy loads are `> RH`. -/
  RH : ℕ
  /-- `J_r` for `r = RL+1..RH` (the class-detail depth). -/
  J : List ℕ
  /-- The grid is uniform up to `c = isplit` (positions `≤ isplit·2^G`) and geometric with ratio `γ` above. -/
  isplit : ℕ
  gammaNum : ℕ
  gammaDen : ℕ
  /-- `ptiny`, `μ_min`, `low_tail`. -/
  ptiny : ℕ × ℕ
  muMin : ℕ × ℕ
  lowTail : ℕ × ℕ
  /-- The target's slack `2^-slackExp` (`2u − 2^-109 u = 2u(1 − 2^-110)`). -/
  slackExp : ℕ
  /-- `ε = 2^-epsExp`, `ν = 2^-nuExp`. -/
  epsExp : ℕ
  nuExp : ℕ
  /-- The number of FORS trees `NTC` and the `ĉ` factor `NTC + 1`. -/
  ntc : ℕ
  chatFactor : ℕ

/-- The exact `dP = ⌈z √N⌉` for `z = z.1/z.2`: the least `d` with `z.2² d² ≥ z.1² N` (`z.2 > 0`). -/
def dPOk (z : ℕ × ℕ) (N d : ℕ) : Bool :=
  decide (0 < z.2) && decide (z.1 ^ 2 * N ≤ z.2 ^ 2 * d ^ 2) &&
    (d == 0 || decide (z.2 ^ 2 * (d - 1) ^ 2 < z.1 ^ 2 * N))

/-- **The preconditions of the statement** (`Statement.check` in `scripts/law/stmt.py`). The Poisson margin is
`dP = ⌈z√N⌉` exactly, with `Λ = N_sig + dP > N_sig − 1` (the de-Poissonization needs nothing more) and
`dP ≤ N_sig − 1` (the Robbins tail of `pUp`). The load ranges satisfy `1 ≤ RL < RX ≤ RH` and the grids
`G ≤ GF ≤ 44`. `b ≤ 128` makes `λ = Λ/2^b` exact at scale `2^128`, so the load probabilities start from `e^{-λ}`
at the exact `λ`. -/
def statementOk (s : Statement) : Bool :=
  decide (0 < s.b) && decide (s.b ≤ 128) && decide (1 ≤ s.N) && s.Nsig == s.N + 64 && decide (2 ≤ s.Nsig) &&
  dPOk s.z s.N s.dP && decide (s.Nsig - 1 < s.Nsig + s.dP) && decide (s.dP ≤ s.Nsig - 1) &&
  decide (1 ≤ s.G) && decide (1 ≤ s.RL) && decide (s.RL < s.RX) && decide (s.RX ≤ s.RH) &&
  decide (s.G ≤ s.GF) && decide (s.GF ≤ 44) &&
  s.J.length == s.RH - s.RL && s.J.all (fun j => decide (j ≤ 16)) &&
  decide (1 ≤ s.isplit) && decide (0 < s.gammaDen) && decide (s.gammaDen < s.gammaNum) &&
  decide (0 < s.ptiny.2) && decide (0 < s.muMin.2) &&
  decide (0 < s.lowTail.1) && decide (s.lowTail.1 ≤ s.lowTail.2) &&
  -- `λ = (N_sig + dP)/2^b < RL + 2` (the geometric tails `p_low` and, as `RL ≤ RX`, `p_H`)
  decide (s.Nsig + s.dP < (s.RL + 2) * 2 ^ s.b) &&
  -- the heavy ratio `λ/(RH+2) · ((RH+2)/(RH+1))^16 < 1`
  decide ((s.Nsig + s.dP) * (s.RH + 2) ^ 16 < 2 ^ s.b * (s.RH + 2) * (s.RH + 1) ^ 16) &&
  -- the target's slack, `ε = 2^-120 ≥ ν = 2^-144` (the value `epsFx` of the fixed-point code)
  s.slackExp == 109 && s.epsExp == 120 && s.nuExp == 144 &&
  s.ntc == 16 && s.chatFactor == s.ntc + 1

/-- The statement for a profile: `b`, `N`, `z`, `dP` and the law settings `G`, `RX`, `GF`, `RH`, `J` and
`γ = gamma.1/gamma.2` are the profile's; the other constants are common: low loads `1..2`, the uniform part of the
grid up to `isplit = 4`, `ptiny = low_tail = 10^-20`, `μ_min = 10^-15`, and the target's constants. -/
def mkStatement (b N : ℕ) (z : ℕ × ℕ) (dP G RX GF RH : ℕ) (J : List ℕ) (gamma : ℕ × ℕ) : Statement where
  b := b
  N := N
  Nsig := N + 64
  z := z
  dP := dP
  G := G
  RL := 2
  RX := RX
  GF := GF
  RH := RH
  J := J
  isplit := 4
  gammaNum := gamma.1
  gammaDen := gamma.2
  ptiny := (1, 10 ^ 20)
  muMin := (1, 10 ^ 15)
  lowTail := (1, 10 ^ 20)
  slackExp := 109
  epsExp := 120
  nuExp := 144
  ntc := 16
  chatFactor := 17

/-- Automated: `b = 28`, `N = 34,845,500`, `z = 3`, `dP = ⌈3√N⌉ = 17,710`; high loads `5..13` on the grid `2^-11`
(`G`), exact loads `3..4` on the fine grid `2^-13` (`GF`), `J_r = 4` for `r ≤ 6`, `2` for `r ≤ 8`, `1` above, and
`γ = 257/256`. -/
def autoStatement : Statement :=
  mkStatement (b := 28) (N := 34845500) (z := (3, 1)) (dP := 17710) (G := 11) (RX := 4) (GF := 13) (RH := 13)
    (J := [4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]) (gamma := (257, 256))

/-- Standard: `b = 20`, `N = 348,900`, `z = 5/2`, `dP = ⌈(5/2)√N⌉ = 1,477`; high loads `5..13` on the grid `2^-10`
(`G`), exact loads `3..4` on the fine grid `2^-14` (`GF`), `J_r = 4` for `r ≤ 6`, `2` for `r ≤ 8`, `1` above, and
`γ = 1025/1024`. -/
def stdStatement : Statement :=
  mkStatement (b := 20) (N := 348900) (z := (5, 2)) (dP := 1477) (G := 10) (RX := 4) (GF := 14) (RH := 13)
    (J := [4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]) (gamma := (1025, 1024))

theorem autoStatement_ok : statementOk autoStatement = true := by decide

theorem stdStatement_ok : statementOk stdStatement = true := by decide

/-! ## Fixed-point arithmetic at scale `2^128` -/

/-- The scale `2^128`: `a : ℕ` stands for `a / 2^128`. -/
def Fx : ℕ := 2 ^ 128

def mulDn (a b : ℕ) : ℕ := a * b / Fx

def mulUp (a b : ℕ) : ℕ := (a * b + Fx - 1) / Fx

/-- `a / b` rounded down (`0` if `b = 0`; callers check `b > 0`). -/
def divDn (a b : ℕ) : ℕ := a * Fx / b

def divUp (a b : ℕ) : ℕ := (a * Fx + b - 1) / b

/-- The halvings that bring `x` to at most `2^-6`: the least `k` with `⌈x / 2^k⌉ ≤ 2^122`. -/
def halvings (x : ℕ) : ℕ := Nat.log2 (x - 1) + 1 - 122

/-- `Σ_{i<n} y^i/i!` rounded down, by the recurrence `t_{i+1} = t_i y/(i+1)` (step `n + 1` of `20` is `i = 19 − n`). -/
def taylorDn : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, y, t, acc => taylorDn n y (mulDn t y / (20 - n)) (acc + t)

/-- `Σ_{i<20} y^i/i!` rounded up, plus the remainder `2 t_20` (`≥ Σ_{i≥20} y^i/i!` for `y ≤ 1`). -/
def taylorUp : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, t, acc => acc + 2 * t
  | n + 1, y, t, acc => taylorUp n y ((mulUp t y + (20 - n) - 1) / (20 - n)) (acc + t)

def squareDn : ℕ → ℕ → ℕ
  | 0, v => v
  | k + 1, v => squareDn k (mulDn v v)

def squareUp : ℕ → ℕ → ℕ
  | 0, v => v
  | k + 1, v => squareUp k (mulUp v v)

/-- `e^x` rounded down. -/
def expDn (x : ℕ) : ℕ :=
  let k := halvings x
  squareDn k (taylorDn 20 (x / 2 ^ k) Fx 0)

/-- `e^x` rounded up. -/
def expUp (x : ℕ) : ℕ :=
  let k := halvings x
  squareUp k (taylorUp 20 ((x + 2 ^ k - 1) / 2 ^ k) Fx 0)

/-- `e^-x` rounded up. For `x ≥ 256` it returns `1` (that is `2^-128 ≥ e^-256 ≥ e^-x`), which keeps it an upper
bound and avoids squaring huge numbers under `decide`. -/
def expNegUp (x : ℕ) : ℕ := if 256 * Fx ≤ x then 1 else divUp Fx (expDn x)

/-- `e^-x` rounded down, `0` for `x ≥ 256`. -/
def expNegDn (x : ℕ) : ℕ := if 256 * Fx ≤ x then 0 else divDn Fx (expUp x)

end leanSphincs.Rom.LoadLaw
