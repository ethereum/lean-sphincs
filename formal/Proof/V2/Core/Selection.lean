module

public import Proof.V2.Core.Potential
public import Proof.V2.Front.Rows
public import Proof.ScanSigner.Group
public import Proof.CoverPotential.FairCoin

@[expose] public section

/-!
# Selection: the group law of `T_m`, the identity mass, the cap (SELECTION §2–§4; PHASE1B-v2 §6.2)

For an unsigned message `m` with a nonempty cache, the selection draw `T_m` is the scan walk from a uniform start
(SELECTION §2.1): it ends at the first cached hit `x` (outcome `sel x`: the view `v(x)` tagged `sel (m, x)`), at an
uncached position whose `λ`-coin succeeds (outcome `none` for an uncached start, a phantom `ph` for a cached start),
or after `2^32` attempts (`none`). Its expectation operator is the existing `LoopWalk.grp`, with `ph` as the
average over phantoms (`phantomSet`); `N₀ = P(T_m = none)` is the existing `LoopWalk.idMass`. `tExp` composes the
groups of all live messages (independent draws).

Lemma N0 (identity mass), Lemma GR (group row), Lemmas EX, Y, MT (PHASE1B-v2 §6.2) and the cap supermartingale
`Λ(L, n) = (65/64)^(L − Lmax) (1 + λ/64)^n` (the existing `H0.lam`, with `Lmax = H0.LmaxOf x`) are stated here.
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

open LoopWalk Base.Domination

/-! ## The group law of `T_m` (SELECTION §2.1) -/

/-- The status map `st_m` of a message. -/
def stOf (σ : HState) (m : Message) (R : Randomness) : LoopWalk.St :=
  match σ.cache m R with
  | .fresh => .fresh
  | .miss => .miss
  | .hit _ => .hit

/-- The outcome `sel x` of a cached hit: the view `v(x)` tagged `sel (m, x)`. -/
def extOf (σ : HState) (m : Message) (R : Randomness) : Multiset Addition :=
  match σ.cache m R with
  | .hit v => {Addition.tagged ⟨.real m R, v⟩}
  | _ => 0

/-- The phantom additions, over which the `ph` outcome averages. -/
noncomputable def phantomSet : Finset Addition := Finset.univ.image Addition.phantom

/-- The messages whose `T_m` is drawn: unsigned, with a nonempty cache. -/
def liveMsgs (σ : HState) : Finset Message := σ.cachedMsgs.filter (· ∉ σ.signed)

/-- `G_st(F)(d) = E_{T_m}[F(d + T_m)]` (SELECTION §2.1): the existing `LoopWalk.grp`. -/
noncomputable def tGroup (σ : HState) (m : Message) (F : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    ℝ≥0∞ :=
  grp succRand landE digestAttemptLimit phantomSet (stOf σ m) (extOf σ m) F d

/-- `E_T[F(d + T)]`: the independent groups of all live messages. -/
noncomputable def tExp (σ : HState) (F : Multiset Addition → ℝ≥0∞) : Multiset Addition → ℝ≥0∞ :=
  (liveMsgs σ).toList.foldr (fun m G => tGroup σ m G) F

/-- `N₀(σ, m) = P(T_m = none)`, the identity mass (the existing `LoopWalk.idMass`). -/
noncomputable def idMassOf (σ : HState) (m : Message) : ℝ≥0∞ :=
  idMass succRand landE digestAttemptLimit (stOf σ m)

/-! ## Lemma N0 (SELECTION §3) -/

/-- `φ(g) = (1 − λ)(1 − (1 − λ)^g)/λ`. -/
noncomputable def phiSel (g : ℝ) : ℝ :=
  (1 - (landNN : ℝ)) * (1 - (1 - (landNN : ℝ)) ^ g) / (landNN : ℝ)

/-- The number of uncached and of landed positions of a message. -/
noncomputable def freshCount (σ : HState) (m : Message) : ℕ :=
  (Finset.univ.filter fun R => stOf σ m R = .fresh).card

noncomputable def hitCount (σ : HState) (m : Message) : ℕ :=
  (Finset.univ.filter fun R => stOf σ m R = .hit).card

/-- **Lemma N0** (SELECTION §3): `N₀ ≥ ν (f − h φ(f/h))` for `h ≥ 1` hits and `f` fresh positions. -/
theorem idMass_ge_N0 (σ : HState) (m : Message) (h1 : 1 ≤ hitCount σ m) :
    ENNReal.ofReal (nu * (freshCount σ m - hitCount σ m * phiSel (freshCount σ m / hitCount σ m))) ≤
      idMassOf σ m := by
  sorry

/-- The cap `Lmax(x)`: the existing `LmaxOf` at `x` (SELECTION §2.3 uses `⌈(65/64)λx⌉ + 2^15 ≤ LmaxOf x`). -/
def capOf (x : ℕ) : ℕ := Security.H0.LmaxOf x

/-- `N₀min(u) = ν[(S − x) − h̄ φ((S − x)/h̄)]`, `h̄ = Lmax(x) − 1` (SELECTION §3). -/
noncomputable def N0min (x : ℕ) : ℝ :=
  nu * ((Security.HiddenDebt.spaceReal - x) - ((capOf x : ℝ) - 1) *
    phiSel ((Security.HiddenDebt.spaceReal - x) / ((capOf x : ℝ) - 1)))

/-- **Lemma N0, per state** (SELECTION §3, monotonicity): under the cap (`h ≤ L < Lmax`, so `h ≤ Lmax − 1`) and
with at least `S − x` uncached positions, `N₀(σ, m) ≥ N₀min(u)`. -/
theorem idMass_ge_N0min (σ : HState) (m : Message) (x : ℕ) (hcap : σ.landedLive < capOf x)
    (hh : hitCount σ m ≤ σ.landedLive)
    (hlive : m ∈ liveMsgs σ) (hfresh : Security.HiddenDebt.spaceReal - x ≤ freshCount σ m) :
    ENNReal.ofReal (N0min x) ≤ idMassOf σ m := by
  sorry

/-- **N₀min ≥ 0.18277** on `[812ν, ½)` for the standard key (`λ = 2^-8`; SELECTION §3; [num], one evaluation at
`u = ½` and monotonicity in `u`). -/
theorem N0min_ge (hH : totalHeight = 28) (hb : subtreeHeight = 20) (x : ℕ) (hx : 812 ≤ x) (hx' : x < 2 ^ 143) :
    (18277 / 100000 : ℝ) ≤ N0min x := by
  sorry

/-! ## The payment coin (SELECTION §2.2) -/

/-- `p_Y` on automated: `2ν`. -/
noncomputable def pAuto : ℝ≥0∞ := 2 * nuE

/-- `p_std(x) = (2 − λ)ν / ((1 − λ) N₀min(u))` (SELECTION §2.2). -/
noncomputable def pStd (x : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 - (landNN : ℝ)) * nu / ((1 - (landNN : ℝ)) * N0min x))

/-! ## Lemma GR (SELECTION §4.2) -/

/-- **Lemma GR** (SELECTION §4.2). For a fresh `y` of an unsigned `m`, base functions `F¹_v` (landed with view `v`)
and `F⁰` (not landed) nondecreasing in the completion, with `F¹_v ≥ F⁰`, and the exact item
`E_v F¹_v(sel y) ≤ F⁰(ph)` (label invariance, fact (i)):
`λ E_v G_{st[y→hit,v]}(F¹_v) + (1 − λ) G_{st[y→miss]}(F⁰) ≤ G_st(H) + (2 − λ)ν δ₀`, with
`H = λ E_v F¹_v + (1 − λ) F⁰` and `δ₀ = F⁰(ph) − F⁰(∅)`. -/
theorem group_row (σ : HState) (m : Message) (y : Randomness) (hy : σ.cache m y = .fresh)
    (F1 : View → Multiset Addition → ℝ≥0∞) (F0 : Multiset Addition → ℝ≥0∞)
    (hF1 : ∀ v, Monotone' (F1 v)) (hF0 : Monotone' F0) (h10 : ∀ v d, F0 d ≤ F1 v d)
    (hfin : ∀ v d, F1 v d ≠ ⊤)
    (hitem : expect (unif View) (fun v => F1 v {Addition.tagged ⟨.real m y, v⟩}) ≤
      freshAvg phantomSet (fun a => F0 {a})) :
    landE * expect (unif View) (fun v => tGroup (σ.landDigest m y v) m (F1 v) 0) +
        (1 - landE) * tGroup (σ.missDigest m y) m F0 0 ≤
      tGroup σ m (fun d => landE * expect (unif View) (fun v => F1 v d) + (1 - landE) * F0 d) 0 +
        (2 - landE) * nuE * (freshAvg phantomSet (fun a => F0 {a}) - F0 0) := by
  sorry

/-! ## Lemmas EX, Y, MT (PHASE1B-v2 §6.2) -/

/-- **Lemma EX** (exchangeability): `E_v g(X + e_v ⊕ v_tag) ≤ E_{u,v} g(X + e_v ⊕ ph(u))`, for a fresh `(m, R)` at a
completed state whose pending phantoms have their own disclosures. -/
theorem exchange (X : HState) (m : Message) (R : Randomness) (n : ℕ) (hX : X.PhantomsDisclosed)
    (hR : X.cache m R = .fresh) :
    expect (unif View) (fun v => gfun ((X.landDigest m R v).complete {Addition.tagged ⟨.real m R, v⟩}) n) ≤
      expect (unif View) (fun v => expect (unif View) fun u =>
        gfun ((X.landDigest m R v).complete {Addition.phantom u}) n) := by
  sorry

/-- **Lemma MT** (mass transfer; automated form, `λ = 1`): with no misses in `m`'s cache, `T_m` selects each hit
with probability `ν` and is `none` otherwise; a landed fresh digest at `R ∉ Q_m` moves mass `ν` from `none` to the
new pair and leaves the old pairs' masses unchanged. Stated additively (no truncated subtraction):
`G'(F) + ν F(∅) = G(F) + ν F(sel (m, R))`. -/
theorem mass_transfer_auto (σ : HState) (m : Message) (R : Randomness) (hR : σ.cache m R = .fresh)
    (hland : landE = 1) (hmiss : ∀ R', σ.cache m R' ≠ .miss) (v : View) (F : Multiset Addition → ℝ≥0∞) :
    tGroup (σ.landDigest m R v) m F 0 + nuE * F 0 =
      tGroup σ m F 0 + nuE * F {Addition.tagged ⟨.real m R, v⟩} := by
  sorry

/-! ## The cap supermartingale (SELECTION §2.3, §4.3) -/

/-- `Λ(L, n) = (65/64)^L (1 + λ/64)^n (64/65)^Lmax`: the existing `ForsPotential.lam`. -/
noncomputable def capLam (x L n : ℕ) : ℝ≥0∞ := Security.ForsPotential.lam (capOf x) L n

/-- The exact one-step identity on a fresh digest for an unsigned message:
`λ Λ(L+1, n) + (1 − λ) Λ(L, n) = Λ(L, n+1)` (SELECTION §4.3, "Cap part"; the existing `lam_newPair`). -/
theorem capLam_step (x L n : ℕ) :
    landE * capLam x (L + 1) n + (1 - landE) * capLam x L n = capLam x L (n + 1) := by
  sorry

/-- `Λ ≥ 1` once `L ≥ Lmax` (the existing `one_le_lam`). -/
theorem one_le_capLam (x L n : ℕ) (h : capOf x ≤ L) : 1 ≤ capLam x L n :=
  Security.ForsPotential.one_le_lam h n

/-- `Λ` is nondecreasing in `L` and `n` (the existing `lam_mono`). -/
theorem capLam_mono {x L L' n n' : ℕ} (hL : L ≤ L') (hn : n ≤ n') : capLam x L n ≤ capLam x L' n' :=
  Security.ForsPotential.lam_mono hL hn

/-- The start value: `Λ(0, x) ≤ 2^-512` (SELECTION §5 step 4 has `(64/65)^(2^15) = 2^-732.9`; the existing
`lam_start_le_pow` stops at `2^-512`, which the closing arithmetic allows). -/
theorem capLam_start (x : ℕ) : capLam x 0 x ≤ ((2 : ℝ≥0∞)⁻¹) ^ 512 :=
  Security.H0.lam_start_le_pow x 512 le_rfl

end leanSphincs.V2
