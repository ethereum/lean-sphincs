module

public import Proof.Quantum.Games.Hybrid
public import Proof.Quantum.Read.Weights

@[expose] public section

/-!
# Comparisons with a charge on the direct ports

A hidden-key comparison that charges every direct call the same density `δ` of a fixed basis
input loses the width of a round. Here the
density of port `i` may be `κ i * δ`, for a charge `κ` on the direct ports: for a round of `w`
slots, the union over its lanes gives `w * δ`. If every path has at most `n` charge, the averaged
mass of the changed inputs is at most `n * δ` (`avg_changed_charged`), and with `q` direct calls
the comparison costs `√(q · 4 n δ)` (`compare_games_charged`): Cauchy-Schwarz over the calls, with
the total density summed over the calls. For rounds of any width, `q` rounds and `n` slots give
`2 √(q n δ)` instead of `2 q √(P δ)`.
-/

namespace leanSphincs.QuantumGame.Compare

open _root_.Quantum _root_.Quantum.Xmss.Hybrid IPFunctor
open scoped ENNReal Kronecker ComplexOrder

variable {I Θ : Type} [Fintype Θ] [Nonempty Θ] {R : I → QReg}

/-- A charge on the direct ports, `0` on signing requests. -/
def onDirect (κ : I → ℕ) : Port I → ℕ
  | .direct i => κ i
  | .sign _ => 0

private theorem charge_eq_portCharge (cost : Port I → ℕ) :
    charge (R := R) cost = Sponge.portCharge (L := .instruments) (spec := spec R) cost := by
  funext A c
  cases c <;> rfl

private theorem sum_le_of_avg_le' {f : Θ → ℝ≥0∞} {δ : ℝ≥0∞} (hf : avg f ≤ δ) :
    ∑ t, f t ≤ Fintype.card Θ * δ := by
  calc ∑ t, f t = Fintype.card Θ * avg f := by
        rw [avg, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ _ := by gcongr

/-- **Charged changes.** If the density of a direct port `i` is at most `κ i * δ` and every path
has at most `n` charge `κ`, the averaged mass of the changed direct inputs is at most `n * δ`. -/
theorem avg_changed_charged (A : Action R) (B : Θ → Action R) (h : Honest) {a : Adversary R}
    (κ : I → ℕ) {n : ℕ} (hn : IFreeM.IsChargeBound (a h.pk) (charge (onDirect κ)) n)
    {δ : ℝ≥0∞} (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ B t i x)) ≤ κ i * δ) :
    avg (fun t ↦ total A h a (changed A (B t))) ≤ (n : ℝ≥0∞) * δ := by
  let Rt := runtime A h.sign
  let ρ₀ := (SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix
  have hρ : ρ₀.PosSemidef := (SubState.basis _).posSemidef.kronecker Rt.init.posSemidef
  have htr : ENNReal.ofReal ρ₀.trace.re ≤ 1 := by
    rw [Matrix.trace_kronecker, SubState.trace_basis, one_mul]
    exact ENNReal.ofReal_le_one.2 Rt.init.trace_re_le_one
  have hx : IFreeM.IsChargeBound (logged (a h.pk))
      (Sponge.portCharge (L := .instruments) (spec := spec R) (onDirect κ)) n := by
    rw [← charge_eq_portCharge]
    exact charge_logSigns _ [] hn
  let c : ℝ≥0∞ := Fintype.card Θ * δ
  have hw : ∀ i σ, σ.PosSemidef → (∑ t, changed A (B t) i σ) ≤
      c * ((onDirect κ i : ℝ≥0∞) * ENNReal.ofReal σ.trace.re) := by
    intro i σ hσ
    cases i with
    | sign m =>
      exact (Finset.sum_eq_zero fun _ _ ↦ rfl).trans_le zero_le
    | direct i =>
      refine (sum_diagMass_le _ (Fintype.card Θ * (κ i * δ)) (fun p ↦ ?_) hσ).trans_eq ?_
      · refine le_of_eq_of_le (Finset.sum_congr rfl fun t _ ↦ ?_) (sum_le_of_avg_le' (hb i p.1))
        by_cases hp : A i p.1 = B t i p.1
        · rw [flag_false (not_not.2 hp)]
          exact Set.indicator_of_notMem (not_not.2 hp) _
        · rw [flag_true hp]
          exact Set.indicator_of_mem hp _
      · change _ = Fintype.card Θ * δ * ((κ i : ℝ≥0∞) * _)
        ring
  have htot : Rt.totalWeight .instruments (fun i σ ↦ ∑ t, changed A (B t) i σ) (logged (a h.pk)) ρ₀ ≤
      c * n := by
    calc _ ≤ Rt.totalWeight .instruments
          (fun i σ ↦ c * ((onDirect κ i : ℝ≥0∞) * ENNReal.ofReal σ.trace.re)) (logged (a h.pk)) ρ₀ :=
          totalWeight_le_totalWeight _ _ hw _ hρ
      _ = c * Rt.totalWeight .instruments
          (fun i σ ↦ (onDirect κ i : ℝ≥0∞) * ENNReal.ofReal σ.trace.re) (logged (a h.pk)) ρ₀ :=
          Sponge.totalWeight_const_mul_weight _ _ c _ _ _
      _ ≤ c * (n * 1) := by
          gcongr
          exact (Sponge.totalWeight_chargeTrace_le Rt .instruments (onDirect κ) _ hx hρ).trans
            (mul_le_mul_right htr _)
      _ = c * n := by rw [mul_one]
  have he : avg (fun t ↦ total A h a (changed A (B t))) =
      (Fintype.card Θ : ℝ≥0∞)⁻¹ * Rt.totalWeight .instruments
        (fun i σ ↦ ∑ t, changed A (B t) i σ) (logged (a h.pk)) ρ₀ := by
    rw [avg]
    congr 1
    exact (totalWeight_fintype_sum Rt .instruments (fun t ↦ changed A (B t)) (logged (a h.pk))
      _).symm
  rw [he]
  calc (Fintype.card Θ : ℝ≥0∞)⁻¹ * _ ≤ (Fintype.card Θ : ℝ≥0∞)⁻¹ * (c * n) := by gcongr
    _ = n * δ := by
      simp only [c]
      rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul,
        mul_comm]

/-- **The charged comparison at a fixed public key.** With at most `q` direct calls and `n`
charge on every path, the direct calls cost `√(q · 4 n δ)`. -/
theorem compare_fixed_pk_charged (A : Action R) (B : Θ → Action R) (h : Honest) (g : Θ → Honest)
    {a : Adversary R} {q s : ℕ} (ha : Bounded a q s) (κ : I → ℕ) {n : ℕ}
    (hn : ∀ pk, IFreeM.IsChargeBound (a pk) (charge (onDirect κ)) n) {δ η ν : ℝ≥0∞}
    (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ B t i x)) ≤ κ i * δ)
    (hp : ∀ t, h.pk = (g t).pk)
    (hs : ∀ m, avg (fun t ↦ flag (h.sign m ≠ (g t).sign m)) ≤ η)
    (hv : ∀ f, avg (fun t ↦ flag (h.verify f ≠ (g t).verify f)) ≤ ν) :
    avg (fun t ↦ win (B t) (g t) a) ^ (2⁻¹ : ℝ) ≤
      win A h a ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ) + ((q : ℝ≥0∞) * (4 * (n * δ))) ^ (2⁻¹ : ℝ) +
        (s * η) ^ (2⁻¹ : ℝ) := by
  refine (avg_three _ _ _ _ (fun t ↦ compare_pointwise A (B t) h (g t) ha (hp t))).trans ?_
  rw [avg_mul, avg_mul]
  refine add_le_add (add_le_add (root_add (avg_event A h g a hv)) (root_mono ?_))
    (root_mono (avg_differing A h g ha hs))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (avg_changed_charged A B h κ (hn h.pk) hb) zero_le) zero_le

/-- **The charged comparison**, with an exceptional setup paid once. -/
theorem compare_games_charged (A : Action R) (B : Θ → Action R) (h : Honest) (g : Θ → Honest)
    {a : Adversary R} {q s : ℕ} (ha : Bounded a q s) (κ : I → ℕ) {n : ℕ}
    (hn : ∀ pk, IFreeM.IsChargeBound (a pk) (charge (onDirect κ)) n) {δ η ν β : ℝ≥0∞}
    (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ B t i x)) ≤ κ i * δ)
    (bad : Θ → Prop) (hk : avg (fun t ↦ flag (bad t)) ≤ β)
    (hp : ∀ t, ¬bad t → h.pk = (g t).pk)
    (hs : ∀ m, avg (fun t ↦ flag (¬bad t ∧ h.sign m ≠ (g t).sign m)) ≤ η)
    (hv : ∀ f, avg (fun t ↦ flag (¬bad t ∧ h.verify f ≠ (g t).verify f)) ≤ ν) :
    avg (fun t ↦ win (B t) (g t) a) ^ (2⁻¹ : ℝ) ≤
      win A h a ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ) + ((q : ℝ≥0∞) * (4 * (n * δ))) ^ (2⁻¹ : ℝ) +
        (s * η) ^ (2⁻¹ : ℝ) + β ^ (2⁻¹ : ℝ) := by
  classical
  let G (t : Θ) := if bad t then h else g t
  have he : avg (fun t ↦ win (B t) (g t) a) ≤ avg (fun t ↦ win (B t) (G t) a) + β := by
    refine le_trans ?_ (add_le_add le_rfl hk)
    rw [← avg_add]
    exact avg_mono fun t ↦ win_le_of_agree _ _ _ _ fun ht ↦ by simp [G, ht]
  refine (root_add he).trans (add_le_add (compare_fixed_pk_charged A B h G ha κ hn hb ?_ ?_ ?_)
    le_rfl)
  · intro t
    by_cases e : bad t
    · simp [G, e]
    · simpa only [G, ite_eq_right e] using hp t e
  · intro m
    refine le_trans (avg_mono fun t ↦ flag_mono ?_) (hs m)
    by_cases e : bad t <;> simp [G, e]
  · intro f
    refine le_trans (avg_mono fun t ↦ flag_mono ?_) (hv f)
    by_cases e : bad t <;> simp [G, e]

end leanSphincs.QuantumGame.Compare
