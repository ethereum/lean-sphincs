module

public import Proof.Unified.Bellman
public import Proof.V2.Core.Params

@[expose] public section

/-!
# The armed budget `A_C(p, n)` (PHASE1B-v2 §1.2, §2)

- `B(p, n) = ∏_{i<n} r_{p,i} = (1 − ν)^n (S − p − n)/(S − p)`: the existing core's `Unified.budget`.
- `D_C(n) = (1 − C)^n` and `A_C(p, n) = min(B(p, n), D_C(n))`: the existing core's `Unified.bellmanA p n (1 − C)`.

Lemmas A1 (probe) and A2 (digest) are the existing core's `bellmanA_probe` and `bellmanA_digest`. A5 (any step)
and A6 (monotonicity) are stated here. Everything is in `ℝ≥0∞`, as the existing core.
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

open Security.HiddenDebt (spaceReal space probeFactor)

/-- `B(p, n)`, the exact armed budget (PHASE1B-v2 §1.2). -/
noncomputable abbrev armedB (p n : ℕ) : ℝ≥0∞ := Security.Unified.budget p n

/-- `A_C(p, n) = min(B(p, n), (1 − C)^n)` (PHASE1B-v2 §1.2). -/
noncomputable def armedA (C : ℝ≥0∞) (p n : ℕ) : ℝ≥0∞ := Security.Unified.bellmanA p n (1 - C)

/-- `f_p` in `ℝ≥0∞`: the existing core's `probeFactor p · (1 − 1/S)`. -/
noncomputable def fPE (p : ℕ) : ℝ≥0∞ := probeFactor p * (1 - 1 / space)

/-- `B(p, n) = (1 − ν)^n (S − p − n)/(S − p)`. -/
theorem armedB_eq (p n : ℕ) :
    armedB p n = ENNReal.ofReal ((1 - nu) ^ n * ((spaceReal - p - n) / (spaceReal - p))) := by
  unfold armedB Security.Unified.budget nu
  congr 1
  ring

/-- `fPE p = f_p`. -/
theorem fPE_eq (p : ℕ) (hp : (p : ℝ) + 1 ≤ spaceReal) : fPE p = ENNReal.ofReal (fP p) := by
  sorry

/-- **A1** (probe; PHASE1B-v2 §2): `A(p, n+1) ≤ f_p A(p+1, n)`. The existing core's `bellmanA_probe`. -/
theorem armedA_probe (C : ℝ≥0∞) (p n : ℕ) (hb : (p + n + 1 : ℝ) < spaceReal) :
    armedA C p (n + 1) ≤ fPE p * armedA C (p + 1) n :=
  Security.Unified.bellmanA_probe p n (1 - C) hb

/-- **A2** (digest; PHASE1B-v2 §2): `A(p, n+1) ≤ (1 − C) A(p, n)`. The existing core's `bellmanA_digest`. -/
theorem armedA_digest (C : ℝ≥0∞) (p n : ℕ) (hb : (p + n + 1 : ℝ) < spaceReal) :
    armedA C p (n + 1) ≤ (1 - C) * armedA C p n :=
  Security.Unified.bellmanA_digest p n (1 - C) hb

/-- **A5** (any step; PHASE1B-v2 §2): `A(p, n+1) ≤ (1 − γ⋆) A(p, n)`, with `1 − γ⋆ = (1 − ν)²`. -/
theorem armedA_step (C : ℝ≥0∞) (p n : ℕ) (hb : (p + n + 1 : ℝ) < spaceReal) :
    armedA C p (n + 1) ≤ ENNReal.ofReal (1 - gammaStar) * armedA C p n := by
  sorry

/-- **A6** (PHASE1B-v2 §2): `A` is nonincreasing in `p`. -/
theorem armedA_anti_p (C : ℝ≥0∞) (p n : ℕ) (hb : (p + n + 1 : ℝ) < spaceReal) :
    armedA C (p + 1) n ≤ armedA C p n := by
  sorry

/-- **A6**: `A` is nonincreasing in `n`. -/
theorem armedA_anti_n (C : ℝ≥0∞) (p n : ℕ) (hb : (p + n + 1 : ℝ) < spaceReal) :
    armedA C p (n + 1) ≤ armedA C p n :=
  Security.Unified.bellmanA_anti_r p (tsub_le_self) hb

/-- **A6**: `A` is nonincreasing in `C`. -/
theorem armedA_anti_C {C C' : ℝ≥0∞} (h : C ≤ C') (p n : ℕ) : armedA C' p n ≤ armedA C p n :=
  Security.Unified.bellmanA_mono_u p n (tsub_le_tsub_left h 1)

/-- **A6**: `A ≤ 1`. -/
theorem armedA_le_one (C : ℝ≥0∞) (p n : ℕ) (hb : (p + n : ℝ) < spaceReal) : armedA C p n ≤ 1 :=
  Security.Unified.bellmanA_le_one p n (1 - C) hb

/-- **A6**: `min(B, rD) ≥ r·min(B, D)` for `r ≤ 1`, in the form used by L-Δc: a cover larger by `ΔC` costs at
most a factor `(1 − ΔC/(1 − C))^n`. -/
theorem armedA_cover_step (C ΔC : ℝ≥0∞) (hC : C + ΔC < 1) (p n : ℕ) :
    (1 - ΔC / (1 - C)) ^ n * armedA C p n ≤ armedA (C + ΔC) p n := by
  sorry

end leanSphincs.V2
