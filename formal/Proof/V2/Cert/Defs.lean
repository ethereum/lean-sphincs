module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# The certificate of the numeric obligation: statement, data and checker (PHASE2-v2 §2.8, §3, §4, §7)

All values are natural numbers over fixed powers of two: positions and masses at scale `2^128` (`Fx`), cell tops at
`2^G`, interval endpoints at `2^40`. The checker functions are computable and structurally recursive (fuel where
two lists are walked together), for `decide` in `Proof/V2/Cert/Check/`.

- `Statement`: the constants of the theorem (PHASE2-v2 §4.1). `statementOk` asserts the preconditions of §4.1;
  the checker never reads them from certificate data. `autoStatement` and `stdStatement` are the two profiles.
- Fixed-point arithmetic with directed rounding (§2.8): `mulUp`/`mulDn`, `divUp`/`divDn`, `expUp`/`expDn`
  (halving to `≤ 2^-6`, 20 Taylor terms, squaring), `expNegUp` (`2^-128` from `256`) and `expNegDn` (`0` from
  `256`).
- `phiUp`, `dphiUp` (§3.1): upper bounds for `φ_ε(c, u) = Φ⁺_ε(c, 17c, u)` and for its `u`-derivative on an
  interval.
- `cellsDominate` (§3.4), `intervalsOk` (§3.5).
- `lawOk` (§2.2–§2.7, §7.1 items 3–7): the recomputation of the Poissonized load law from the certificate's
  Chernoff `θ`s and `kmax` list. **It is a placeholder (`sorry`) in this slice**; its output (atoms, `τ`, `T₁`) is
  carried in the certificate and checked against it.
-/

namespace leanSphincs.V2.Cert

/-! ## The statement (PHASE2-v2 §4.1) -/

/-- The constants of the theorem (PHASE2-v2 §4.1). Rationals are `(numerator, denominator)`. -/
structure Statement where
  /-- `L = 2^b` kept instances. -/
  b : ℕ
  /-- The signature limit `N`. -/
  N : ℕ
  /-- `N_sig = N + 64`. -/
  Nsig : ℕ
  /-- `dP = ⌈4.2 √N⌉`, the Poisson margin. -/
  dP : ℕ
  /-- The grid step `δ = 2^-G`. -/
  G : ℕ
  /-- The low and high load ranges `1..RL`, `RL+1..RH`. -/
  RL : ℕ
  RH : ℕ
  /-- `J_r` for `r = RL+1..RH`. -/
  J : List ℕ
  /-- The end of the fine grid and the geometric ratio `γ`. -/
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
  deriving DecidableEq

/-- The exact `⌈4.2 √N⌉`: the least `d` with `100 d² ≥ 1764 N`. -/
def dPOk (N d : ℕ) : Bool :=
  decide (1764 * N ≤ 100 * d ^ 2) && (d == 0 || decide (100 * (d - 1) ^ 2 < 1764 * N))

/-- **The preconditions of PHASE2-v2 §4.1.** -/
def statementOk (s : Statement) : Bool :=
  decide (0 < s.b) && decide (1 ≤ s.N) && s.Nsig == s.N + 64 && decide (2 ≤ s.Nsig) &&
  dPOk s.N s.dP && decide (1 ≤ s.dP) && decide (s.dP ≤ s.Nsig - 1) &&
  decide (1 ≤ s.G) && decide (1 ≤ s.RL) && decide (s.RL < s.RH) &&
  s.J.length == s.RH - s.RL && s.J.all (fun j => decide (j ≤ 16)) &&
  decide (1 ≤ s.isplit) && decide (0 < s.gammaDen) && decide (s.gammaDen < s.gammaNum) &&
  decide (0 < s.ptiny.2) && decide (0 < s.muMin.2) &&
  decide (0 < s.lowTail.1) && decide (s.lowTail.1 ≤ s.lowTail.2) &&
  -- `λ = (N_sig + dP)/2^b < RL + 2`
  decide (s.Nsig + s.dP < (s.RL + 2) * 2 ^ s.b) &&
  -- the heavy ratio `λ/(RH+2) · ((RH+2)/(RH+1))^16 < 1`
  decide ((s.Nsig + s.dP) * (s.RH + 2) ^ 16 < 2 ^ s.b * (s.RH + 2) * (s.RH + 1) ^ 16) &&
  s.slackExp == 109 && decide (s.epsExp ≤ s.nuExp) && s.nuExp == 144 &&
  s.ntc == 16 && s.chatFactor == s.ntc + 1

/-- The statement for a profile: `b`, `N`, `dP`; the other constants are common (PHASE2-v2 §4.1). -/
def mkStatement (b N dP : ℕ) : Statement where
  b := b
  N := N
  Nsig := N + 64
  dP := dP
  G := 10
  RL := 4
  RH := 13
  J := [4, 4, 2, 2, 1, 1, 1, 1, 1]
  isplit := 4
  gammaNum := 65
  gammaDen := 64
  ptiny := (1, 10 ^ 20)
  muMin := (1, 10 ^ 15)
  lowTail := (1, 10 ^ 20)
  slackExp := 109
  epsExp := 120
  nuExp := 144
  ntc := 16
  chatFactor := 17

/-- Automated: `b = 28`, `N = 32,610,000`, `dP = 23,985`. -/
def autoStatement : Statement := mkStatement 28 32610000 23985

/-- Standard: `b = 20`, `N = 340,000`, `dP = 2,449`. -/
def stdStatement : Statement := mkStatement 20 340000 2449

theorem autoStatement_ok : statementOk autoStatement = true := by decide

theorem stdStatement_ok : statementOk stdStatement = true := by decide

/-! ## Fixed-point arithmetic at scale `2^128` (PHASE2-v2 §2.8) -/

/-- The scale `2^128`: `a : ℕ` stands for `a / 2^128`. -/
def Fx : ℕ := 2 ^ 128

def mulDn (a b : ℕ) : ℕ := a * b / Fx

def mulUp (a b : ℕ) : ℕ := (a * b + Fx - 1) / Fx

/-- `a / b` rounded down (`0` if `b = 0`; callers check `b > 0`). -/
def divDn (a b : ℕ) : ℕ := a * Fx / b

def divUp (a b : ℕ) : ℕ := (a * Fx + b - 1) / b

/-- The halvings that bring `x` to at most `2^-6` (`x / 2^k < 2^122`). -/
def halvings (x : ℕ) : ℕ := Nat.log2 x + 1 - 122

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

/-! ## `φ_ε` and its `u`-derivative (PHASE2-v2 §3.1) -/

/-- `ε = 2^-120` at scale `2^128`. -/
def epsFx : ℕ := 2 ^ 8

/-- `κ = min(2 − c, ½) − ε` (exact, in `ℤ`). -/
def kappaFx (c : ℕ) : ℤ := min (2 * (Fx : ℤ) - c) ((Fx : ℤ) / 2) - epsFx

/-- `m = min(1/1261, (2 − c − ε)/(17c), κ/35)`, `0` if `κ ≤ 0`, rounded down (`up = false`) or up. -/
def mFx (up : Bool) (c : ℕ) : ℕ :=
  let k := kappaFx c
  if k ≤ 0 then 0 else
    let branch := if c = 0 then Fx
      else if up then divUp (2 * Fx - c - epsFx) (17 * c) else divDn (2 * Fx - c - epsFx) (17 * c)
    min (if up then (Fx + 1260) / 1261 else Fx / 1261)
      (min branch (if up then (k.toNat + 34) / 35 else k.toNat / 35))

/-- `S⁻(c, u) = min(P, D)` rounded down: `P = (1 − u)e^{−(1+ε)u}`, `D = e^{−c(1+cε)u}` (`u ≤ 1`). -/
def sminusDn (c u : ℕ) : ℕ :=
  min (mulDn (Fx - u) (expNegDn (mulUp (Fx + epsFx) u)))
    (expNegDn (mulUp (mulUp c (Fx + mulUp c epsFx)) u))

/-- `h = m(1 − e^{−κu/m})` rounded down (nondecreasing in `m` and `κ`). -/
def hDn (c u : ℕ) : ℕ :=
  let m := mFx false c
  if m = 0 then 0 else mulDn m (Fx - expNegUp (divDn (mulDn (kappaFx c).toNat u) m))

/-- `h` rounded up. -/
def hUp (c u : ℕ) : ℕ :=
  let m := mFx true c
  if m = 0 then 0 else mulUp m (Fx - expNegDn (divUp (mulUp (kappaFx c).toNat u) m))

/-- **`φ_ε(c, u)` rounded up**: `1 − S⁻(1 + h)` with `S⁻` and `h` rounded down. -/
def phiUp (c u : ℕ) : ℕ := Fx - mulDn (sminusDn c u) (Fx + hDn c u)

/-- **`sup_{[u₀, u₁]} ∂_u φ_ε` rounded up**: `max(−P′, −D′)(u₀)(1 + h(u₁)) − S⁻(u₁) κ e^{−ρu₁}`
(PHASE2-v2 §3.1; truncated at `0`, which only raises it). -/
def dphiUp (c u0 u1 : ℕ) : ℕ :=
  let a := mulUp c (Fx + mulUp c epsFx)
  let negP := mulUp (expNegUp (mulDn (Fx + epsFx) u0)) (Fx + mulUp (Fx + epsFx) (Fx - u0))
  let negD := mulUp a (expNegUp (mulDn (mulDn c (Fx + mulDn c epsFx)) u0))
  let mDn := mFx false c
  let k := (kappaFx c).toNat
  let gain := if mDn = 0 then 0 else
    mulDn (mulDn (sminusDn c u1) k) (expNegDn (mulUp (divUp k mDn) u1))
  mulUp (max negP negD) (Fx + hUp c u1) - gain

/-! ## Cells and intervals (PHASE2-v2 §3.4, §3.5) -/

/-- **The domination walk** (§3.4): every atom `(a, q)` (position and mass at scale `2^128`) goes to the first cell
top `≥ a` (tops at scale `2^G`), and each cell's mass is at least the sum of its atoms' masses. -/
def dominate (G : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → Bool
  | 0, _, _, _ => false
  | _ + 1, [], _, _ => true
  | _ + 1, _ :: _, [], _ => false
  | f + 1, (a, q) :: as, (t, Q) :: cs, acc =>
      if a ≤ t * 2 ^ (128 - G) then decide (acc + q ≤ Q) && dominate G f as ((t, Q) :: cs) (acc + q)
      else dominate G f ((a, q) :: as) cs 0

/-- Strictly increasing tops. -/
def increasing : List (ℕ × ℕ) → Bool
  | a :: b :: rest => decide (a.1 < b.1) && increasing (b :: rest)
  | _ => true

def cellsDominate (G : ℕ) (atoms cells : List (ℕ × ℕ)) : Bool :=
  increasing cells && dominate G (atoms.length + cells.length + 1) atoms cells 0

/-- `F(u) = Σ_k Q_k φ_ε(top_k, u) + u T₁`, rounded up. -/
def FUp (G : ℕ) (cells : List (ℕ × ℕ)) (T1 u : ℕ) : ℕ :=
  (cells.map fun c => mulUp c.2 (phiUp (c.1 * 2 ^ (128 - G)) u)).sum + mulUp u T1

/-- `D̄ = Σ_k Q_k dphiUp(top_k, u₀, u₁) + T₁`. -/
def DUp (G : ℕ) (cells : List (ℕ × ℕ)) (T1 u0 u1 : ℕ) : ℕ :=
  (cells.map fun c => mulUp c.2 (dphiUp (c.1 * 2 ^ (128 - G)) u0 u1)).sum + T1

/-- `T(u) = (1 − τ)(2u − 2^-109 u)`, rounded down (`τ` rounded up). -/
def targetDn (tau u : ℕ) : ℕ := mulDn (Fx - tau) (mulDn u (2 * Fx - 2 ^ (128 - 109)))

/-- The two checks on `[u₀, u₁]`: `F(u₀) ≤ T(u₀)` and `F(u₀) + (u₁ − u₀) D̄ ≤ T(u₁)`. -/
def intervalOk (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 u0 u1 : ℕ) : Bool :=
  let F0 := FUp G cells T1 u0
  decide (F0 ≤ targetDn tau u0) && decide (F0 + mulUp (u1 - u0) (DUp G cells T1 u0 u1) ≤ targetDn tau u1)

/-- Consecutive endpoints (at scale `2^40`), each interval checked. -/
def intervalsWalk (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 : ℕ) : List ℕ → Bool
  | e0 :: e1 :: rest =>
      decide (e0 < e1) && intervalOk G cells tau T1 (e0 * 2 ^ 88) (e1 * 2 ^ 88) &&
        intervalsWalk G cells tau T1 (e1 :: rest)
  | _ => true

/-- **The interval checks** (§3.5): contiguous endpoints from `u₀ ≤ 812ν` (`u₀ = 0` at scale `2^-40`) to at least
`½`, all `≤ 1`, every interval passing `intervalOk`. -/
def intervalsOk (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 : ℕ) (ivs : List ℕ) : Bool :=
  match ivs.head?, ivs.getLast? with
  | some e0, some el =>
      decide (e0 * 2 ^ 144 ≤ 812 * 2 ^ 40) && decide (2 ^ 39 ≤ el) && ivs.all (fun e => decide (e ≤ 2 ^ 40)) &&
        intervalsWalk G cells tau T1 ivs
  | _, _ => false

/-! ## The certificate (PHASE2-v2 §4.3) -/

/-- The law data: the Chernoff `θ`s (at `2^40`) and the `kmax` list. -/
structure LawData where
  thetas : List ℕ
  kmax : List ℕ

/-- The certificate: law data, the law's output (atoms at `2^128`, `τ` and `T₁` rounded up at `2^128`), cells
(top at `2^G`, mass at `2^128`) and interval endpoints (at `2^40`). -/
structure Certificate where
  law : LawData
  atoms : List (ℕ × ℕ)
  tau : ℕ
  T1 : ℕ
  cells : List (ℕ × ℕ)
  ivs : List ℕ

/-- **The law recomputation** (PHASE2-v2 §2.2–§2.7; §7.1 items 3–7): Robbins `τ` with `0 ≤ τ < 1`, the Chernoff
table, the class tables, `kmax`, the convolution, final masses `≥ 0` with `Σ ≥ 1`, `T₁`; true iff the recomputed
atoms, `τ` and `T₁` are dominated by the given ones. A placeholder in this slice. -/
def lawOk (s : Statement) (d : LawData) (atoms : List (ℕ × ℕ)) (tau T1 : ℕ) : Bool := sorry

/-- **The checker** (PHASE2-v2 §7.1). -/
def check (s : Statement) (c : Certificate) : Bool :=
  statementOk s && lawOk s c.law c.atoms c.tau c.T1 && decide (c.tau < Fx) && decide (s.G ≤ 128) &&
    cellsDominate s.G c.atoms c.cells && intervalsOk s.G c.cells c.tau c.T1 c.ivs

end leanSphincs.V2.Cert
