module

public import Proof.V2.Cert.Basic
public import Proof.V2.Cert.Law

@[expose] public section

/-!
# The certificate of the numeric obligation: the checker (PHASE2-v2 §2.8, §3, §4, §7; PHASE2-v3; PHASE2-v4)

All values are natural numbers over fixed powers of two: positions and masses at scale `2^128` (`Fx`), cell tops at
`2^G`, interval endpoints at `2^40`. The checker functions are computable and structurally recursive, for the kernel
checks in `Proof/V2/Cert/Check/`. Every rounding is the one of the reference checker `rig/cert.py` (`verify`) of the
v4 law, so both accept the same certificates.

- `Statement`, `statementOk` and the fixed-point arithmetic are in `Proof/V2/Cert/Basic.lean`.
- `pUp` (PHASE2-v3 §2.5, §4.2): the de-Poissonization tail `p_up ≥ P(Pois(Λ) ≤ N_sig − 1)`, computed from the
  statement alone; `pUpOk` asserts its preconditions and `p_up < 1`.
- `phiUp`, `dphiUp` (§3.1): upper bounds for `φ_ε(c, u) = Φ⁺_ε(c, 17c, u)` and for its `u`-derivative on an
  interval. `phi0Lo` (PHASE2-v3 §2.7): a lower bound for the floor `φ₀(u) = φ_ν(0, u)`.
- `cellsDominate` (§3.4), `intervalsOk` (PHASE2-v3 §2.8: the floor `p_up·φ₀_lo(u₀)` is subtracted at each
  interval's left end).
- `lawOk` (`Proof/V2/Cert/Law.lean`; PHASE2-v4, SOUNDNESS-exactlow): the recomputation of the Poissonized load law
  from the certificate's hints (`LawData`: Chernoff `θ`s, windows, `kmax`, the states at chunk boundaries); the law
  must be the certificate's atoms, and its `T₁` must be dominated by the certificate's.
- `check`: all of the above.
-/

namespace leanSphincs.V2.Cert

/-! ## The de-Poissonization tail `p_up` (PHASE2-v2 §2.2; PHASE2-v3 §2.5, §4.2) -/

/-- The Robbins exponent `k(z_k²/2 − z_k³/3)` with `z_k = d/k`, rounded down: `(3d²k − 2d³)/(6k²)` at scale `2^128`
(`pUpOk` asserts `2d ≤ 3k`, so the subtraction is exact). -/
def robbinsExpoDn (k d : ℕ) : ℕ := (3 * d ^ 2 * k - 2 * d ^ 3) * Fx / (6 * k ^ 2)

/-- **`p_up`** at scale `2^128`, rounded up: with `k = N_sig − 1`, `Λ = N_sig + dP` and `d = Λ − k`,
`p_up = e^{−k(z_k²/2 − z_k³/3)}/√(6.28 k) · Λ/d ≥ pmf(k)·Λ/(Λ − k) ≥ P(Pois(Λ) ≤ k)` (Robbins' Stirling bound and
the geometric tail). `√(6.28 k)` is rounded down by `Nat.sqrt`. It depends on the statement alone; the
certificate's `tau` must equal it. -/
def pUp (s : Statement) : ℕ :=
  let k := s.Nsig - 1
  let lam := s.Nsig + s.dP
  let d := lam - k
  mulUp (divUp (expNegUp (robbinsExpoDn k d)) (Nat.sqrt (628 * k * 2 ^ 256 / 100))) ((lam * Fx + d - 1) / d)

/-- The preconditions of `pUp`: the Robbins exponent is `≥ 0` (`2d ≤ 3k`, that is `z_k ≤ 3/2`), and `p_up < 1`. -/
def pUpOk (s : Statement) : Bool :=
  decide (2 * (s.Nsig + s.dP - (s.Nsig - 1)) ≤ 3 * (s.Nsig - 1)) && decide (pUp s < Fx)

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

/-- `c(1 + cε)u` rounded up, from the exact product: `⌈c u (2^248 + c) / 2^376⌉` at scale `2^128`. -/
def ccuUp (c u : ℕ) : ℕ := (c * u * (2 ^ 248 + c) + 2 ^ 376 - 1) / 2 ^ 376

/-- `c(1 + cε)u` rounded down. -/
def ccuDn (c u : ℕ) : ℕ := c * u * (2 ^ 248 + c) / 2 ^ 376

/-- `S⁻(c, u) = min(P, D)` rounded down: `P = (1 − u)e^{−(1+ε)u}`, `D = e^{−c(1+cε)u}` (`u ≤ 1`). -/
def sminusDn (c u : ℕ) : ℕ :=
  min (mulDn (Fx - u) (expNegDn (mulUp (Fx + epsFx) u))) (expNegDn (ccuUp c u))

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

/-- **`sup_{[u₀, u₁]} ∂_u φ_ε` rounded up**: `max(−P′, −D′)(u₀)(1 + h(u₁)) − S⁻(u₁) κ e^{−κu₁/m}`
(PHASE2-v2 §3.1; truncated at `0`, which only raises it). `−P′(u₀) = (2 + ε − (1+ε)u₀)e^{−(1+ε)u₀}` and
`−D′(u₀) = c(1+cε)e^{−c(1+cε)u₀}`. -/
def dphiUp (c u0 u1 : ℕ) : ℕ :=
  let a := (c * (2 ^ 248 + c) + 2 ^ 248 - 1) / 2 ^ 248
  let negP := mulUp (2 * Fx + epsFx - mulDn (Fx + epsFx) u0) (expNegUp (mulDn (Fx + epsFx) u0))
  let negD := mulUp a (expNegUp (ccuDn c u0))
  let mDn := mFx false c
  let k := (kappaFx c).toNat
  let gain := if mDn = 0 then 0 else
    mulDn (mulDn (sminusDn c u1) k) (expNegDn (divUp (mulUp k u1) mDn))
  mulUp (max negP negD) (Fx + hUp c u1) - gain

/-- The rounded-down `m` is positive wherever `κ > 0`. The reference checker rejects a cell top where
`0 < m < 2^-128` (it divides by the rounded `m`); with tops on the `2^-G` grid this needs `G ≥ 120`. -/
def mPos (c : ℕ) : Bool := decide (kappaFx c ≤ 0) || decide (0 < mFx false c)

/-! ## The floor `φ₀_lo` (PHASE2-v3 §2.7) -/

/-- `m′ = 1/1261` rounded up: the `m` of `φ₀` (`ĉ = 0`, `κ = ½`) at `ν`-slot `0`. -/
def m0Up : ℕ := (Fx + 1260) / 1261

/-- **`φ₀_lo(u)`** (PHASE2-v3 §2.7, Lemma R): a lower bound for `φ₀⁽⁰⁾(u) = 1 − (1 − u)e^{−u}(1 + h₀(u))`,
`h₀(u) = (1/1261)(1 − e^{−1261u/2})`, hence for `φ₀(u) = φ_ν(0, u)` on `u ∈ [0, 1]`. It is `phiUp`'s formula at
`c = 0` with the `ν` slot at `0` and every rounding reversed: `S_up = (1 − u)e^{−u}` and `g_up = m′(1 − e^{−x′})`,
`x′ = κ₀u/m′`, rounded up, the result rounded down; the truncated subtraction is the clamp at `0`. -/
def phi0Lo (u : ℕ) : ℕ :=
  let sUp := mulUp (Fx - u) (expNegUp u)
  let gUp := mulUp m0Up (Fx - expNegDn (divUp (mulUp (Fx / 2) u) m0Up))
  Fx - mulUp sUp (Fx + gUp)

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
  !cells.isEmpty && increasing cells && dominate G (atoms.length + cells.length + 1) atoms cells 0

/-- `F(u) = Σ_k Q_k φ_ε(top_k, u) + u T₁`, rounded up. -/
def FUp (G : ℕ) (cells : List (ℕ × ℕ)) (T1 u : ℕ) : ℕ :=
  (cells.map fun c => mulUp c.2 (phiUp (c.1 * 2 ^ (128 - G)) u)).sum + mulUp u T1

/-- `D̄ = Σ_k Q_k dphiUp(top_k, u₀, u₁) + T₁`. -/
def DUp (G : ℕ) (cells : List (ℕ × ℕ)) (T1 u0 u1 : ℕ) : ℕ :=
  (cells.map fun c => mulUp c.2 (dphiUp (c.1 * 2 ^ (128 - G)) u0 u1)).sum + T1

/-- `T(u) = (1 − τ)(2u − 2^-109 u)`, rounded down (`τ` rounded up). -/
def targetDn (tau u : ℕ) : ℕ := mulDn (Fx - tau) (mulDn u (2 * Fx - 2 ^ (128 - 109)))

/-- The checks on `[u₀, u₁]` (PHASE2-v3 §2.8): with `A₀ = max(0, F(u₀) − τ·φ₀_lo(u₀))` (the product rounded down,
the truncated subtraction the clamp), `A₀ ≤ T(u₀)`, `A₀ + (u₁ − u₀) D̄ ≤ T(u₁)` and `T(u₁) > 0`. -/
def intervalOk (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 u0 u1 : ℕ) : Bool :=
  let A0 := FUp G cells T1 u0 - mulDn tau (phi0Lo u0)
  decide (A0 ≤ targetDn tau u0) && decide (A0 + mulUp (u1 - u0) (DUp G cells T1 u0 u1) ≤ targetDn tau u1) &&
    decide (0 < targetDn tau u1)

/-- Consecutive endpoints (at scale `2^40`), each interval checked. -/
def intervalsWalk (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 : ℕ) : List ℕ → Bool
  | e0 :: e1 :: rest =>
      decide (e0 < e1) && intervalOk G cells tau T1 (e0 * 2 ^ 88) (e1 * 2 ^ 88) &&
        intervalsWalk G cells tau T1 (e1 :: rest)
  | _ => true

/-- **The interval checks** (PHASE2-v2 §3.5, PHASE2-v3 §2.8): contiguous endpoints from `u₀ ≤ 812ν` (`u₀ = 0` at
scale `2^-40`) to at least `½`, all `≤ 1`, every interval passing `intervalOk`, and `mPos` at every cell top. -/
def intervalsOk (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 : ℕ) (ivs : List ℕ) : Bool :=
  match ivs.head?, ivs.getLast? with
  | some e0, some el =>
      decide (e0 * 2 ^ 144 ≤ 812 * 2 ^ 40) && decide (2 ^ 39 ≤ el) && ivs.all (fun e => decide (e ≤ 2 ^ 40)) &&
        cells.all (fun c => mPos (c.1 * 2 ^ (128 - G))) && intervalsWalk G cells tau T1 ivs
  | _, _ => false

/-! ## The certificate (PHASE2-v2 §4.3, PHASE2-v3 §4.3, PHASE2-v4 §1) -/

/-- The certificate: law data (`LawData`, `Proof/V2/Cert/Law.lean`), the law's output (atoms: positions and masses at
`2^128`; `T₁` rounded up at `2^128`), the echo `tau` of `p_up` (at `2^128`; `check` requires `tau = pUp s` and
otherwise uses only `pUp s`), cells (top at `2^G`, mass at `2^128`) and interval endpoints (at `2^40`). -/
structure Certificate where
  law : LawData
  atoms : List (ℕ × ℕ)
  tau : ℕ
  T1 : ℕ
  cells : List (ℕ × ℕ)
  ivs : List ℕ

/-- **The checker** (PHASE2-v2 §7.1, PHASE2-v3 §4): the statement's preconditions, `p_up < 1` computed from the
statement, the echo `tau = p_up`, the law, the cells, and the intervals at `τ = p_up`. -/
def check (s : Statement) (c : Certificate) : Bool :=
  statementOk s && pUpOk s && c.tau == pUp s && lawOk s c.law c.atoms c.T1 && decide (s.G ≤ 128) &&
    cellsDominate s.G c.atoms c.cells && intervalsOk s.G c.cells (pUp s) c.T1 c.ivs

/-- `check` from its parts, each checked on its own (`Proof/V2/Cert/Check/`). -/
theorem check_eq_true {s : Statement} {c : Certificate} (h1 : statementOk s = true) (h2 : pUpOk s = true)
    (h3 : c.tau = pUp s) (h4 : lawOk s c.law c.atoms c.T1 = true) (h5 : s.G ≤ 128)
    (h6 : cellsDominate s.G c.atoms c.cells = true) (h7 : intervalsOk s.G c.cells (pUp s) c.T1 c.ivs = true) :
    check s c = true := by
  simp [check, h1, h2, h3, h4, h5, h6, h7]

end leanSphincs.V2.Cert
