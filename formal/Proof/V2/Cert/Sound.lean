module

public import Proof.V2.Core.Obl
public import Proof.V2.Cert.Check.Auto
public import Proof.V2.Cert.Check.Std

@[expose] public section

/-!
# Soundness of the checker: (OBL) from a passing certificate (PHASE1B-v2 §8.3; PHASE2-v2 §2.1, §3, §7.1)

PHASE1B-v2 §8.3, "What the certificate discharges":
- **(Law)** (`LawHolds`, from `law_sound`): for every bounded nondecreasing `φ` that is `u`-Lipschitz on `[0, ∞)`,
  `E_{Λ^{N+64}}[φ(c(V))] ≤ (Σ_i q_i φ(a_i) + u T₁)/(1 − τ)`;
- **(Check)** (`intervalsOk_sound`): `F(u) = Σ_k Q_k φ_ε(top_k, u) + u T₁ ≤ (1 − τ)·2u(1 − 2^-110)` on `[0, ½]`;
- **(Lemma)** (`check_sound`, proved here): apply (Law) to `φ_ν(·, u)` (bounded and nondecreasing by (F1),
  `u`-Lipschitz by Lemma Lip), replace `ν` by `ε` at each atom (F4), move atoms to cell tops (`cellsDominate_sound`),
  and close with (Check). The first step uses `ĉ ≤ 17c` at flag-free states (Lemma 1.2(c)) and (F1).

The fixed-point lemmas (`expUp_ge`, `expDn_le`, `phiUp_ge`, `dphiUp_ge`) are the ingredients of
`intervalsOk_sound` (PHASE2-v2 §7.1 item 1: "the only non-decide proof in the numeric layer").
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

open Cert

/-- A value at scale `2^128` as a real number. -/
noncomputable def fxR (a : ℕ) : ℝ := a / 2 ^ 128

theorem fxR_nonneg (a : ℕ) : 0 ≤ fxR a := by unfold fxR; positivity

/-! ## Fixed-point leaves (PHASE2-v2 §2.8, §3.1) -/

/-- `expUp` is an upper bound for `exp` (PHASE2-v2 §2.8). -/
theorem expUp_ge (x : ℕ) : Real.exp (fxR x) ≤ fxR (expUp x) := by
  sorry

/-- `expDn` is a lower bound for `exp` (PHASE2-v2 §2.8). -/
theorem expDn_le (x : ℕ) : fxR (expDn x) ≤ Real.exp (fxR x) := by
  sorry

/-- `phiUp` is an upper bound for `φ_ε` on `u ∈ [0, 1]` (PHASE2-v2 §3.1). -/
theorem phiUp_ge (c u : ℕ) (hu : u ≤ Fx) : phiEps (fxR c) (fxR u) ≤ fxR (phiUp c u) := by
  sorry

/-- `dphiUp` bounds the `u`-slope of `φ_ε` on `[u₀, u₁]` (PHASE2-v2 §3.1). -/
theorem dphiUp_ge (c u0 u1 : ℕ) (h01 : u0 ≤ u1) (hu1 : u1 ≤ Fx) (u : ℝ) (hu0 : fxR u0 ≤ u) (hu : u ≤ fxR u1) :
    phiEps (fxR c) u ≤ phiEps (fxR c) (fxR u0) + (u - fxR u0) * fxR (dphiUp c u0 u1) := by
  sorry

/-! ## The three facts the checker certifies (PHASE1B-v2 §8.3) -/

/-- **(Law)** (PHASE1B-v2 §8.3; PHASE2-v2 §2.1 chain (2.1)–(2.7)): for every `u ≥ 0` and every `φ` on `[0, ∞)`
with values in `[0, 1]`, nondecreasing and `u`-Lipschitz, the expectation of `φ(c(V))` over `N + 64` uniform kept
views is at most `(Σ_i q_i φ(a_i) + u T₁)/(1 − τ)`. -/
def LawHolds (N : ℕ) (atoms : List (ℕ × ℕ)) (tau T1 : ℕ) : Prop :=
  ∀ (u : ℝ) (φ : ℝ → ℝ), 0 ≤ u →
    (∀ c, 0 ≤ c → 0 ≤ φ c ∧ φ c ≤ 1) →
    (∀ c c', 0 ≤ c → c ≤ c' → φ c ≤ φ c' ∧ φ c' - φ c ≤ u * (c' - c)) →
    viewsAvg (N + 64) (fun W => ENNReal.ofReal (φ (HState.init.complete W).cR)) 0 ≤
      ENNReal.ofReal (((atoms.map fun a => fxR a.2 * φ (fxR a.1)).sum + u * fxR T1) / (1 - fxR tau))

/-- **The load law** (PHASE2-v2 §2.2 monotone Poissonization, §2.3 exact classes, §2.4 Chernoff low part, §2.5
compound-Poisson high part, §2.6 `kmax`, §2.7 heavy part and grid super-law, with Lemma Lip at exact `ν`): a law
that passes `lawOk` satisfies (Law), for the key whose kept instances and signature limit are the statement's. -/
theorem law_sound (s : Statement) (d : LawData) (atoms : List (ℕ × ℕ)) (tau T1 : ℕ)
    (hs : statementOk s = true) (hlaw : lawOk s d atoms tau T1 = true)
    (hb : subtreeHeight = s.b) (hN : signatureLimit = s.N) (hH : totalHeight = 28) (hk : forsTrees = 16)
    (ha : forsHeight = 10) :
    LawHolds s.N atoms tau T1 := by
  sorry

/-- **Cells** (PHASE2-v2 §3.4): if the atoms are dominated by the cells, then for every nonnegative nondecreasing
`φ`, `Σ_i q_i φ(a_i) ≤ Σ_k Q_k φ(top_k)`. -/
theorem cellsDominate_sound (G : ℕ) (atoms cells : List (ℕ × ℕ)) (h : cellsDominate G atoms cells = true)
    (hG : G ≤ 128) (φ : ℝ → ℝ) (hφ : ∀ c, 0 ≤ c → 0 ≤ φ c) (hmono : ∀ c c', 0 ≤ c → c ≤ c' → φ c ≤ φ c') :
    (atoms.map fun a => fxR a.2 * φ (fxR a.1)).sum ≤ (cells.map fun c => fxR c.2 * φ (c.1 / 2 ^ G)).sum := by
  sorry

/-- **(Check)** (PHASE2-v2 §3.5): passing intervals give `F ≤ T` on `[0, ½]`, `T(u) = (1 − τ)·2u(1 − 2^-110)`.
From `phiUp_ge`, `dphiUp_ge`, (F2)-free first-order steps and linearity of the target. -/
theorem intervalsOk_sound (G : ℕ) (cells : List (ℕ × ℕ)) (tau T1 : ℕ) (ivs : List ℕ) (hG : G ≤ 128)
    (htau : tau < Fx) (h : intervalsOk G cells tau T1 ivs = true) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (cells.map fun c => fxR c.2 * phiEps (c.1 / 2 ^ G) u).sum + u * fxR T1 ≤
      (1 - fxR tau) * (2 * u * (1 - (1 / 2) ^ 110)) := by
  sorry

/-! ## (OBL) from the checker (PHASE1B-v2 §8.3, "(Lemma)") -/

/-- **(Lemma)** of PHASE1B-v2 §8.3: a certificate that passes the checker proves (OBL) for the key whose kept
instances and signature limit are the statement's. -/
theorem check_sound (s : Statement) (c : Certificate) (h : check s c = true)
    (hb : subtreeHeight = s.b) (hN : signatureLimit = s.N) (hH : totalHeight = 28) (hk : forsTrees = 16)
    (ha : forsHeight = 10) :
    OBL signatureLimit := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hs, hlaw⟩, htau⟩, hG⟩, hcells⟩, hivs⟩ := h
  have hL := law_sound s c.law c.atoms c.tau c.T1 hs hlaw hb hN hH hk ha
  intro u hu hu1
  have hnu : 0 < nu := nu_pos
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  have hu1' : u ≤ 1 := by linarith
  -- Step 1: `Φ⁺(c, ĉ, u) ≤ φ_ν(c, u)` pointwise (Lemma 1.2(c), `ĉ ≤ 17c` at flag-free states, and (F1)).
  have hstep1 : oblExp signatureLimit u ≤
      viewsAvg (signatureLimit + 64) (fun W => ENNReal.ofReal (phiNu (HState.init.complete W).cR u)) 0 := by
    unfold oblExp
    refine viewsAvg_mono _ (fun W => ENNReal.ofReal_le_ofReal ?_) 0
    have hff : (HState.init.complete W).FlagFree := ⟨rfl, rfl, rfl⟩
    obtain ⟨hC0, hCC, -⟩ := coverC_le_coverHat (HState.init.complete W)
    have h17 := coverHat_le_flagFree (HState.init.complete W) hff
    rw [hk] at h17
    norm_num at h17
    have hcR : 0 ≤ (HState.init.complete W).cR := div_nonneg hC0 hnu.le
    have hcHat0 : 0 ≤ (HState.init.complete W).cHat := div_nonneg (hC0.trans hCC) hnu.le
    have hcHat : (HState.init.complete W).cHat ≤ 17 * (HState.init.complete W).cR := by
      unfold HState.cHat HState.cR
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right h17 hnu.le
    exact PhiPlusAt_mono nu _ _ _ _ u hnu.le hcR le_rfl hcHat0 hcHat hu0 hu1'
  -- Step 2: (Law) at `φ = φ_ν(·, u)`.
  have hb01 : ∀ x, 0 ≤ x → 0 ≤ phiNu x u ∧ phiNu x u ≤ 1 := fun x hx =>
    PhiPlusAt_mem nu x (17 * x) u hnu.le hx (by positivity) hu0 hu1'
  have hlip : ∀ x x', 0 ≤ x → x ≤ x' → phiNu x u ≤ phiNu x' u ∧ phiNu x' u - phiNu x u ≤ u * (x' - x) :=
    fun x x' hx hxx => by
      obtain ⟨h1, h2⟩ := phiNu_lip x x' u hx hxx hu hu1.le
      exact ⟨by linarith, h2⟩
  have hstep2 := hL u (fun x => phiNu x u) hu0 hb01 hlip
  rw [← hN] at hstep2
  refine hstep1.trans (hstep2.trans (ENNReal.ofReal_le_ofReal ?_))
  -- Steps 3–5: (F4) at each atom, cells, (Check).
  have hτ : 0 < 1 - fxR c.tau := by
    have : fxR c.tau < 1 := by
      unfold fxR
      rw [div_lt_one (by positivity)]
      exact_mod_cast htau
    linarith
  rw [div_le_iff₀ hτ]
  have hF4 : ∀ a ∈ c.atoms, fxR a.2 * phiNu (fxR a.1) u ≤ fxR a.2 * phiEps (fxR a.1) u := fun a _ =>
    mul_le_mul_of_nonneg_left
      (PhiPlusAt_mono_e nu epsCert _ _ u hnu.le nu_le_epsCert (fxR_nonneg _)
        (by have := fxR_nonneg a.1; positivity) hu0 hu1')
      (fxR_nonneg _)
  have hcell := cellsDominate_sound s.G c.atoms c.cells hcells hG (fun x => phiEps x u)
    (fun x hx => (PhiPlusAt_mem epsCert x (17 * x) u (by unfold epsCert; positivity) hx (by positivity) hu0
      hu1').1)
    (fun x x' hx hxx => PhiPlusAt_mono epsCert x x' (17 * x) (17 * x') u (by unfold epsCert; positivity) hx hxx
      (by positivity) (by linarith) hu0 hu1')
  have hiv := intervalsOk_sound s.G c.cells c.tau c.T1 c.ivs hG htau hivs u hu0 hu1.le
  calc (c.atoms.map fun a => fxR a.2 * phiNu (fxR a.1) u).sum + u * fxR c.T1
      ≤ (c.atoms.map fun a => fxR a.2 * phiEps (fxR a.1) u).sum + u * fxR c.T1 :=
        add_le_add (List.sum_le_sum hF4) le_rfl
    _ ≤ (c.cells.map fun x => fxR x.2 * phiEps (x.1 / 2 ^ s.G) u).sum + u * fxR c.T1 :=
        add_le_add hcell le_rfl
    _ ≤ (1 - fxR c.tau) * (2 * u * (1 - (1 / 2) ^ 110)) := hiv
    _ = 2 * u * (1 - (1 / 2) ^ 110) * (1 - fxR c.tau) := by ring

/-- **(OBL), automated** (`b = 28`, `N = 32,610,000`). -/
theorem obl_auto (hb : subtreeHeight = 28) (hN : signatureLimit = 32610000) (hH : totalHeight = 28)
    (hk : forsTrees = 16) (ha : forsHeight = 10) : OBL signatureLimit :=
  check_sound autoStatement autoCert autoCert_ok hb hN hH hk ha

/-- **(OBL), standard** (`b = 20`, `N = 340,000`). -/
theorem obl_std (hb : subtreeHeight = 20) (hN : signatureLimit = 340000) (hH : totalHeight = 28)
    (hk : forsTrees = 16) (ha : forsHeight = 10) : OBL signatureLimit :=
  check_sound stdStatement stdCert stdCert_ok hb hN hH hk ha

end leanSphincs.V2
