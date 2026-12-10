module

public import Proof.V2.Core.Armed
public import Proof.V2.Core.Functionals

@[expose] public section

/-!
# The base survival `Ψ₀` of a completed state (PHASE1B-v2 §1.5, §3)

`Ψ₀(τ, n) = 0` if `τ` is bad, else `A_C(p, n) · θ_τ^n · M_τ(n) · ζ^T`, with `θ_τ = θ` in class C (else 1),
`M_τ(n) = M_n(c, ĉ)` in class U (else 1), `T` the total tickets, and `C = C(τ)`. `g = 1 − Ψ₀`.

Lemma F-mono (`psi0_anti`), Lemma M-c (`Mfac_anti`) and the consequences (M1)–(M4) are stated here; (M5)–(M7)
concern the risk-to-go and are in `Proof/V2/Core/Risk.lean`.
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

open Security.HiddenDebt (spaceReal)

open Classical in
/-- The class factor `θ_τ^n M_τ(n)`: `θ^n` in class C, `M_n(c, ĉ)` in class U, `1` otherwise. -/
noncomputable def classFactor (τ : HState) (n : ℕ) : ℝ :=
  (if τ.InC then theta ^ n else 1) * (if τ.InU then Mfac τ.cR τ.cHat n else 1)

open Classical in
/-- `Ψ₀(τ, n)` (PHASE1B-v2 §1.5). -/
noncomputable def psi0 (τ : HState) (n : ℕ) : ℝ≥0∞ :=
  if τ.IsBad then 0
  else armedA (ENNReal.ofReal τ.coverC) τ.probes n * ENNReal.ofReal (classFactor τ n * zeta ^ τ.ticketCount)

/-- `g(τ, n) = 1 − Ψ₀(τ, n)`. -/
noncomputable def gfun (τ : HState) (n : ℕ) : ℝ≥0∞ := 1 - psi0 τ n

theorem psi0_of_bad {τ : HState} (h : τ.IsBad) (n : ℕ) : psi0 τ n = 0 := by
  simp [psi0, h]

theorem gfun_of_bad {τ : HState} (h : τ.IsBad) (n : ℕ) : gfun τ n = 1 := by
  simp [gfun, psi0_of_bad h]

theorem gfun_le_one (τ : HState) (n : ℕ) : gfun τ n ≤ 1 := tsub_le_self

/-- `Ψ₀ ≤ 1` while `p + n < S` (PHASE1B-v2 §1.5: `g ∈ [0, 1]`; in class U it uses `(1 − ν)^n (1 + nν/2) ≤ 1`). -/
theorem psi0_le_one (τ : HState) (n : ℕ) (hb : (τ.probes + n : ℝ) < spaceReal) : psi0 τ n ≤ 1 := by
  sorry

/-! ## Monotonicity (PHASE1B-v2 §3) -/

/-- **Lemma M-c**: `M_n(c, ĉ)` is nonincreasing in `c` and in `ĉ`. -/
theorem Mfac_anti {c c' chat chat' : ℝ} (hc : c ≤ c') (hchat : chat ≤ chat') (h0 : 0 ≤ c) (hcc : c ≤ chat)
    (hnu : chat' * nu ≤ 1) (n : ℕ) : Mfac c' chat' n ≤ Mfac c chat n := by
  sorry

/-- **Lemma F-mono**: `τ ⪯ τ'` implies `Ψ₀(τ', n) ≤ Ψ₀(τ, n)`. -/
theorem psi0_anti {τ τ' : HState} (h : τ.Le τ') (n : ℕ) : psi0 τ' n ≤ psi0 τ n := by
  sorry

/-- `g` is nondecreasing in `⪯`. -/
theorem gfun_mono {τ τ' : HState} (h : τ.Le τ') (n : ℕ) : gfun τ n ≤ gfun τ' n :=
  tsub_le_tsub_left (psi0_anti h n) 1

/-- **(M1), (M2)**: completions (disclosures, tagged selections, phantoms, pending elements) lower `Ψ₀`. -/
theorem gfun_le_complete (τ : HState) (W : Multiset Addition) (n : ℕ) : gfun τ n ≤ gfun (τ.complete W) n :=
  gfun_mono (τ.le_complete W) n

/-- **(M1), (M2)** for nested completions. -/
theorem gfun_complete_mono (τ : HState) (W W' : Multiset Addition) (h : W ≤ W') (n : ℕ) :
    gfun (τ.complete W) n ≤ gfun (τ.complete W') n := by
  sorry

/-- **(M4)**: `Ψ₀(τ, n+1) ≤ Ψ₀(τ, n)` (A5, `M_{n+1}/M_n ≤ 1 + ν/2`, `θ ≤ 1`, `(1 − ν)²(1 + ν/2) ≤ 1`). -/
theorem psi0_succ_le (τ : HState) (n : ℕ) (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    psi0 τ (n + 1) ≤ psi0 τ n := by
  sorry

/-- **(M4)** for `g`. -/
theorem gfun_le_succ (τ : HState) (n : ℕ) (hb : (τ.probes + n + 1 : ℝ) < spaceReal) :
    gfun τ n ≤ gfun τ (n + 1) :=
  tsub_le_tsub_left (psi0_succ_le τ n hb) 1

/-- **Label invariance** (PHASE1B-v2 Lemma EX, first equality; SELECTION §4.2 fact (i)): `Ψ₀` sees a pending
element only through its view and shield, so a landed pending element disclosed with its own tag is a phantom
(stated as the inequality the consumers use). Restricted to completed states whose pending phantoms have their
own disclosures and with no pending copy of `(m, R)`. -/
theorem psi0_phantom_le_tagged (τ : HState) (m : Message) (R : Randomness) (v : View) (n : ℕ)
    (hτ : τ.PhantomsDisclosed) (hmR : ∀ e ∈ τ.pending, e.id ≠ .real m R) :
    psi0 (τ.complete {Addition.phantom v}) n ≤
      psi0 ((τ.landDigest m R v).complete {Addition.tagged ⟨.real m R, v⟩}) n := by
  sorry

end leanSphincs.V2
