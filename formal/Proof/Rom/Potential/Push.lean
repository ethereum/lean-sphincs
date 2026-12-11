module

public import Proof.Rom.Potential.Steps

@[expose] public section

/-!
# The hazard laws seen from a completed state

Fix a non-bad state `σ`, a local step (neither a sign step nor a fresh digest) with real kernel `μ` at `σ`
(`KernelRow`), and a completion `W` (uniform views, tagged selections, phantoms). The *pushed law* at
`τ = σ ⊕ W` is the law of `σ' ⊕ W`, `σ' ∼ μ`. `hpush` proves that it satisfies (Row) at `τ`, case by case over
the step classes, with the generic step lemmas of `Proof/Rom/Potential/Steps.lean`. The rates of `μ` are computed at
`σ` and do not depend on `W`; what `W` can change is which outcomes are bad or targets at `τ`:
- a local step changes only `p`, exclusion sets, flags, WOTS data and `bad`, and a completion only appends
  disclosures and pending elements, so `σ' ⊕ W` is `τ` with the step's change applied
  (`KernelRow.local_frozen`);
- in class U no pending element is near, so by the sibling condition (`sibling_single_flag`) no single flag makes a
  pending element Covered.

The base digest row `base_digest_row` (a fresh digest at a completed state, `λ E_v[g(Z + e_v, n)] +
(1 − λ) g(Z, n) ≤ g(Z, n+1)`) is stated here too.
-/

open ENNReal

namespace leanSphincs.Rom

variable [Params]

open Security.HiddenDebt (spaceReal)

/-! ## Updates and badness

A local step changes only `p`, flags, WOTS data and `bad`, and a completion only appends disclosures and pending
elements, so `σ' ⊕ W` is `σ ⊕ W` with the step's change applied, definitionally. Below, the change applied at
`τ = σ ⊕ W` is classified: it is bad at `τ` only if it makes a pending element Covered, reveals an opened leaf, or
makes a key Compatible or doubly deficient. -/

namespace HState

variable {σ : HState}

theorem isBad_of_bad (h : σ.bad = true) : σ.IsBad := Or.inl h

/-- In class U a held secret makes nothing bad: no pending element is near, so the sibling condition applies to
each, and a held secret reveals nothing. -/
theorem not_isBad_addSkH_of_inU (hU : σ.InU) (t : LeafAt) : ¬ (σ.withProbe.addSkH t).IsBad := by
  rintro (h | ⟨e, he, h⟩ | h | h)
  · exact hU.1 (Or.inl h)
  · exact (sibling_single_flag σ.withProbe e (fun hc => hU.1 (Or.inr (Or.inl ⟨e, he, hc⟩)))
      (fun hn => hU.2.1 ⟨hU.1, Or.inl ⟨e, he, hn⟩⟩) t).1 h
  · exact hU.1 (Or.inr (Or.inr (Or.inl h)))
  · exact hU.1 (Or.inr (Or.inr (Or.inr h)))

/-- In class U a held label makes nothing bad (the sibling condition). -/
theorem not_isBad_addLabH_of_inU (hU : σ.InU) (t : LeafAt) : ¬ (σ.withProbe.addLabH t).IsBad := by
  rintro (h | ⟨e, he, h⟩ | h | h)
  · exact hU.1 (Or.inl h)
  · exact (sibling_single_flag σ.withProbe e (fun hc => hU.1 (Or.inr (Or.inl ⟨e, he, hc⟩)))
      (fun hn => hU.2.1 ⟨hU.1, Or.inl ⟨e, he, hn⟩⟩) t).2.2 h
  · exact hU.1 (Or.inr (Or.inr (Or.inl h)))
  · exact hU.1 (Or.inr (Or.inr (Or.inr h)))

/-- In class U a chain contact at a key with `D_ℓ = 0` is not bad: class U has no stored marker at such a key. -/
theorem not_isBad_setDepth_of_inU (hU : σ.InU) {ℓ : Key} (hD : σ.depth ℓ = none) (i : ChainIndex) :
    ¬ (σ.withProbe.setDepth ℓ i).IsBad := by
  rintro (h | ⟨e, he, h⟩ | h | ⟨ℓ', i', hd, hm⟩)
  · exact hU.1 (Or.inl h)
  · exact hU.1 (Or.inr (Or.inl ⟨e, he, h⟩))
  · exact hU.1 (Or.inr (Or.inr (Or.inl h)))
  · by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      exact hU.2.1 ⟨hU.1, Or.inr ⟨ℓ', hD, ⟨i', hm⟩⟩⟩
    · simp only [setDepth, withProbe, Function.update_of_ne hℓ] at hd
      exact hU.1 (Or.inr (Or.inr (Or.inr ⟨ℓ', i', hd, hm⟩)))

/-- A new marker at a key with `D_ℓ = 0` is not bad at a non-bad state. -/
theorem not_isBad_addMark (hσ : ¬ σ.IsBad) {ℓ : Key} (hD : σ.depth ℓ = none) (i : ChainIndex) :
    ¬ (σ.addMark ℓ i).IsBad := by
  rintro (h | ⟨e, he, h⟩ | h | ⟨ℓ', i', hd, hm⟩)
  · exact hσ (Or.inl h)
  · exact hσ (Or.inr (Or.inl ⟨e, he, h⟩))
  · exact hσ (Or.inr (Or.inr (Or.inl h)))
  · change σ.depth ℓ' = some i' at hd
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      rw [hD] at hd
      exact absurd hd (by simp)
    · simp only [addMark, Function.update_of_ne hℓ] at hm
      exact hσ (Or.inr (Or.inr (Or.inr ⟨ℓ', i', hd, hm⟩)))

/-- A new marker at a key with `D_ℓ = 0` arms the state (class A). -/
theorem inA_addMark (hσ : ¬ σ.IsBad) {ℓ : Key} (hD : σ.depth ℓ = none) (i : ChainIndex) : (σ.addMark ℓ i).InA :=
  ⟨not_isBad_addMark hσ hD i, Or.inr ⟨ℓ, hD, ⟨i, by simp [addMark]⟩⟩⟩

theorem inC_addMark_iff (hσ : ¬ σ.IsBad) {ℓ : Key} (hD : σ.depth ℓ = none) (i : ChainIndex) :
    (σ.addMark ℓ i).InC ↔ σ.InC :=
  ⟨fun hC => ⟨hσ, hC.2⟩, fun hC => ⟨not_isBad_addMark hσ hD i, hC.2⟩⟩

/-- A stored marker is not new. -/
theorem addMark_of_mem {ℓ : Key} {i : ChainIndex} (h : i ∈ σ.mark ℓ) : σ.addMark ℓ i = σ := by
  cases σ
  simp [addMark, Finset.insert_eq_of_mem h]

end HState

/-! ## Armed successors

A successor that arms the state (class A) and keeps its cover, probes, tickets and contact class keeps `θ^n` in
class C and drops the class-U bonus, so it is worth `A_C(p, n) ζ^T` times `θ^n` in class C. -/

open Classical in
theorem psi0_armed {τ s : HState} (hs : ¬ s.IsBad) (hA : s.InA) (hC : s.InC ↔ τ.InC)
    (hcov : s.coverC = τ.coverC) (hp : s.probes = τ.probes) (hT : s.ticketCount = τ.ticketCount) (n : ℕ) :
    psi0 s n = armedA (ENNReal.ofReal τ.coverC) τ.probes n *
      ENNReal.ofReal ((if τ.InC then theta ^ n else 1) * zeta ^ τ.ticketCount) := by
  have hU : ¬ s.InU := fun hU => hU.2.1 hA
  rw [psi0_of_not_bad hs, classFactor_of_not_InU hU, hcov, hp, hT]
  by_cases hc : τ.InC
  · simp [hc, hC.2 hc]
  · simp [hc, mt hC.1 hc]

/-- With the class-U bonus an armed successor is worth exactly `A_C(p, n) ζ^T`. -/
theorem psi0_armed_of_bonus {τ s : HState} (hM : BonusOn τ) (hs : ¬ s.IsBad) (hA : s.InA) (hC : s.InC ↔ τ.InC)
    (hcov : s.coverC = τ.coverC) (hp : s.probes = τ.probes) (hT : s.ticketCount = τ.ticketCount) (n : ℕ) :
    psi0 s n = baseValue τ τ.probes n := by
  rw [psi0_armed hs hA hC hcov hp hT]
  simp only [hM.1.2.2, ↓reduceIte, one_mul]
  rfl

/-- Without the class-U bonus an armed successor has the `Ψ₀` of `τ`. -/
theorem psi0_armed_of_not_bonus {τ s : HState} (hτ : ¬ τ.IsBad) (hM : ¬ BonusOn τ) (hs : ¬ s.IsBad) (hA : s.InA)
    (hC : s.InC ↔ τ.InC) (hcov : s.coverC = τ.coverC) (hp : s.probes = τ.probes)
    (hT : s.ticketCount = τ.ticketCount) (n : ℕ) : psi0 s n = psi0 τ n := by
  rw [psi0_armed hs hA hC hcov hp hT, psi0_of_not_bad hτ]
  congr 3
  by_cases hU : τ.InU
  · have hm : mPar τ.cR τ.cHat = 0 := le_antisymm (not_lt.1 fun hm => hM ⟨hU, hm⟩) (mPar_nonneg _ _)
    simp [classFactor_of_InU hU, Mfac, hm, hU.2.2]
  · rw [classFactor_of_not_InU hU]

/-! ## Masses of pushed laws -/

/-- The mass of `PMF.toOuterMeasure` as an expectation. -/
theorem toOuterMeasure_eq_expect {α : Type} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S = expect μ fun a => S.indicator 1 a := by
  rw [PMF.toOuterMeasure_apply, expect]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ S <;> simp [ha]

open Classical in
/-- The indicator of the bad states. -/
noncomputable def badInd (s : HState) : ℝ≥0∞ := if s.IsBad then 1 else 0

open Classical in
/-- The indicator of the states counted by `π_w + π_tr` against `τ'`: bad, or worth less than `τ'`. -/
noncomputable def lossInd (τ' : HState) (n : ℕ) (s : HState) : ℝ≥0∞ :=
  if s.IsBad ∨ psi0 s n < psi0 τ' n then 1 else 0

theorem badInd_le_one (s : HState) : badInd s ≤ 1 := by
  unfold badInd
  split_ifs <;> simp

theorem badInd_of_not_isBad {s : HState} (h : ¬ s.IsBad) : badInd s = 0 := by
  simp [badInd, h]

theorem lossInd_le_one (τ' : HState) (n : ℕ) (s : HState) : lossInd τ' n s ≤ 1 := by
  unfold lossInd
  split_ifs <;> simp

theorem lossInd_of_le {τ' s : HState} {n : ℕ} (h : ¬ s.IsBad) (hle : psi0 τ' n ≤ psi0 s n) :
    lossInd τ' n s = 0 := by
  simp [lossInd, h, not_lt.2 hle]

theorem badMass_map (μ : PMF HState) (F : HState → HState) :
    badMass (μ.map F) = expect μ fun s => badInd (F s) := by
  rw [badMass, toOuterMeasure_eq_expect, expect_map]
  congr 1

theorem badMass_add_targetMass_map (μ : PMF HState) (F : HState → HState) (τ' : HState) (n : ℕ) :
    badMass (μ.map F) + targetMass (μ.map F) τ' n = expect μ fun s => lossInd τ' n (F s) := by
  rw [badMass, targetMass, toOuterMeasure_eq_expect, toOuterMeasure_eq_expect, ← expect_add, expect_map]
  congr 1
  funext s
  by_cases h : (F s).IsBad <;> by_cases hl : psi0 (F s) n < psi0 τ' n <;> simp [lossInd, h, hl]

open Classical in
theorem expect_ite_eq {α : Type} (μ : PMF α) (a : α) : expect μ (fun s => if s = a then 1 else 0) = μ a := by
  unfold expect
  rw [tsum_eq_single a fun b hb => by simp [hb]]
  simp

/-- A function at most `1` at `a` and vanishing elsewhere on the support has expectation at most `μ a`. -/
theorem expect_le_apply {α : Type} {μ : PMF α} {S : Set α} (hS : SupportedOn μ S) {g : α → ℝ≥0∞} (a : α)
    (hg : ∀ s ∈ S, s ≠ a → g s = 0) (ha : g a ≤ 1) : expect μ g ≤ μ a := by
  classical
  rw [← expect_ite_eq μ a]
  refine expect_mono_support μ fun s hs => ?_
  by_cases h : s = a
  · subst h
    simpa using ha
  · simp [h, hg s (hS hs) h]

/-- Two points: expectation at most `μ a + μ b`. -/
theorem expect_le_apply_add {α : Type} {μ : PMF α} {S : Set α} (hS : SupportedOn μ S) {g : α → ℝ≥0∞} (a b : α)
    (hg : ∀ s ∈ S, s ≠ a → s ≠ b → g s = 0) (ha : g a ≤ 1) (hb : g b ≤ 1) : expect μ g ≤ μ a + μ b := by
  classical
  rw [← expect_ite_eq μ a, ← expect_ite_eq μ b, ← expect_add]
  refine expect_mono_support μ fun s hs => ?_
  by_cases h : s = a
  · subst h
    exact ha.trans (by simp)
  by_cases h' : s = b
  · subst h'
    exact hb.trans (by simp)
  · simp [h, h', hg s (hS hs) h h']

/-! ## Rates -/

/-- `1 − x = (1 − x)` across `ENNReal.ofReal`. -/
theorem one_sub_ofReal {x : ℝ} (hx : 0 ≤ x) : 1 - ENNReal.ofReal x = ENNReal.ofReal (1 - x) := by
  rw [ENNReal.ofReal_sub _ hx, ENNReal.ofReal_one]

/-- A two-hazard probe: a contact with probability `x ≤ a_p`, otherwise a hit with probability at most `ν`, has total
rate at most `γ_p = a_p + (1 − a_p)ν`. -/
theorem twoHazard_le {p : ℕ} (hp : (p : ℝ) + 1 ≤ spaceReal) {x : ℝ≥0∞} (hx : x ≤ aPE p) :
    x + (1 - x) * nuE ≤ gammaPE p := by
  have hS := Security.HiddenDebt.spaceReal_pos
  have ha0 : 0 ≤ aP p := by unfold aP; exact div_nonneg zero_le_one (by linarith)
  have ha1 : aP p ≤ 1 := by unfold aP; rw [div_le_one (by linarith)]; linarith
  have hν := nu_pos
  have hν1 := nu_le_half
  have hxt : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
  have hy0 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have hya : x.toReal ≤ aP p := (ENNReal.ofReal_le_ofReal_iff ha0).1 (by
    rw [ENNReal.ofReal_toReal hxt]; exact hx)
  rw [← ENNReal.ofReal_toReal hxt, one_sub_ofReal hy0, nuE, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add hy0 (mul_nonneg (by linarith) hν.le), gammaPE]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold gammaP fP
  nlinarith [mul_nonneg (sub_nonneg.2 hya) (by linarith : (0 : ℝ) ≤ 1 - nu)]

theorem nuE_le_gammaPE {p : ℕ} (hp : (p : ℝ) + 1 ≤ spaceReal) : nuE ≤ gammaPE p := by
  simpa using twoHazard_le hp (zero_le : (0 : ℝ≥0∞) ≤ aPE p)

/-- The hazard bound of a single hit: `ν ≤ γ_p − (1 − γ_p)κν`. -/
theorem nuE_le_IIb {p : ℕ} (c : ℝ) (hp : (p : ℝ) + 1 ≤ spaceReal / 2) :
    nuE ≤ ENNReal.ofReal (gammaP p - (1 - gammaP p) * kappa c * nu) :=
  ENNReal.ofReal_le_ofReal (IIb_instances p c hp).2.1

/-- The pair² rate in `ℝ`. -/
theorem pairSq_eq (p : ℕ) (ha0 : 0 ≤ aP p) : nuE + 2 * aPE p ^ 2 = ENNReal.ofReal (nu + 2 * aP p ^ 2) := by
  rw [ENNReal.ofReal_add nu_pos.le (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow ha0,
    ENNReal.ofReal_ofNat]
  rfl

/-- The sum of the unit-neighbour counts of a codeword is at most `1260`
(`Security.EncodingCode.neighborBound`). -/
theorem sum_unitCount_le (x : Encoding) : ∑ i, unitCount x i ≤ 1260 := by
  calc ∑ i, unitCount x i ≤ ∑ _i : ChainIndex, Security.EncodingCode.unitNeighborBound :=
        Finset.sum_le_sum fun i _ => Security.EncodingCode.unitNeighbors_card_le x i
    _ = Security.EncodingCode.neighborBound := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          Security.EncodingCode.neighborBound, Security.EncodingCode.unitNeighborBound]
    _ = 1260 := by
        unfold Security.EncodingCode.neighborBound
        rw [Params.code.2.2.1]

/-! ## Generic rows -/

/-- (Row) from a single stay: every outcome is bad or worth at least `Ψ₀(τ', n)`, the bad mass is at most `r`, and
`Ψ₀(τ, n+1) ≤ (1 − r) Ψ₀(τ', n)` (used without the bonus and for the ticket rows). -/
theorem row_stay (ν : PMF HState) (τ τ' : HState) (n : ℕ) (r : ℝ≥0∞)
    (hout : ∀ s ∈ ν.support, s.IsBad ∨ psi0 τ' n ≤ psi0 s n) (hbad : badMass ν ≤ r)
    (hratio : psi0 τ (n + 1) ≤ (1 - r) * psi0 τ' n) : Row ν τ n := by
  have htarget : targetMass ν τ' n = 0 := by
    rw [targetMass, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    rintro s hs ⟨hb', hlt⟩
    rcases hout s hs with h | h
    · exact hb' h
    · exact absurd hlt (not_lt.2 h)
  have hsplit := split_le_expect ν τ' n 0 (Target := fun _ => False)
    (fun s hs => (hout s hs).elim Or.inl fun h => Or.inr (Or.inl h)) fun _ h => h.elim
  rw [htarget, tsub_zero, zero_mul, add_zero] at hsplit
  refine hratio.trans ((mul_le_mul_left (tsub_le_tsub_left hbad 1) _).trans ?_)
  rw [mul_comm]
  exact hsplit

/-- The probe rows: `row_II` in class U with `m > 0`, `row_II_zero` otherwise. -/
theorem row_probe (ν : PMF HState) (τ : HState) (n : ℕ) (hτ : ¬ τ.IsBad)
    (hb : (τ.probes + n + 1 : ℝ) < spaceReal)
    (hIIa : badMass ν + targetMass ν τ.withProbe n ≤ gammaPE τ.probes)
    (hII : BonusOn τ → Outcomes ν τ.withProbe n (fun s =>
        ENNReal.ofReal (Efac τ.cR τ.cHat n) * baseValue τ (τ.probes + 1) n ≤ psi0 s n) ∧
      badMass ν ≤ ENNReal.ofReal (gammaP τ.probes - (1 - gammaP τ.probes) * kappa τ.cR * nu)) :
    Row ν τ n := by
  by_cases hM : BonusOn τ
  · exact row_II ν τ n hM hb (hII hM).1 hIIa (hII hM).2
  · exact row_II_zero ν τ n hτ hM hb hIIa

/-- The two-point probe rows (hit-only, leaf at an opened `t`, pair with both labels known or both hidden, chain
contact): a bad outcome of mass at most `r`, otherwise the stay `σ⁺`. -/
theorem row_twoPt (σ : HState) (W : Multiset Addition) (μ : PMF HState) (n : ℕ) (r : ℝ≥0∞)
    (hτ : ¬ (σ.complete W).IsBad) (hb : (σ.probes + n + 1 : ℝ) < spaceReal)
    (hsup : SupportedOn μ {σ.withProbe.setBad, σ.withProbe}) (hrate : μ σ.withProbe.setBad ≤ r)
    (hr : r ≤ gammaPE σ.probes)
    (hrb : BonusOn (σ.complete W) →
      r ≤ ENNReal.ofReal (gammaP σ.probes - (1 - gammaP σ.probes) * kappa (σ.complete W).cR * nu)) :
    Row (μ.map fun σ' => σ'.complete W) (σ.complete W) n := by
  have hstay : lossInd (σ.complete W).withProbe n (σ.withProbe.complete W) = 0 := lossInd_of_le hτ le_rfl
  have hloss : badMass (μ.map fun σ' => σ'.complete W) +
      targetMass (μ.map fun σ' => σ'.complete W) (σ.complete W).withProbe n ≤ r := by
    rw [badMass_add_targetMass_map]
    refine (expect_le_apply (g := fun s => lossInd (σ.complete W).withProbe n (s.complete W)) hsup σ.withProbe.setBad ?_ (lossInd_le_one _ _ _)).trans hrate
    rintro s (rfl | rfl) h
    · exact (h rfl).elim
    · exact hstay
  refine row_probe _ _ n hτ hb (hloss.trans hr) fun hU =>
    ⟨fun s hs => ?_, (le_self_add.trans hloss).trans (hrb hU)⟩
  rw [PMF.support_map] at hs
  obtain ⟨s0, hs0, rfl⟩ := hs
  rcases hsup hs0 with rfl | rfl
  · exact Or.inl (HState.isBad_of_bad rfl)
  · exact Or.inr (Or.inl le_rfl)

/-- The three-point probe rows (chain frontier, leaf with a known label, pair with one hidden label): a contact `X`
with probability at most `a_p`, a bad hit with probability at most `(1 − μ X)ν`, otherwise the stay `σ⁺`. In class U
with `m > 0` the contact must be a non-bad target (`LK` or `LDc`). -/
theorem row_threePt (σ : HState) (W : Multiset Addition) (μ : PMF HState) (n : ℕ) (X : HState)
    (hτ : ¬ (σ.complete W).IsBad) (hb : (σ.probes + n + 1 : ℝ) < spaceReal)
    (hp1 : (σ.probes : ℝ) + 1 ≤ spaceReal / 2)
    (hsup : SupportedOn μ {σ.withProbe.setBad, X, σ.withProbe}) (hX : μ X ≤ aPE σ.probes)
    (hrate : μ σ.withProbe.setBad ≤ (1 - μ X) * nuE)
    (hbonus : BonusOn (σ.complete W) → ¬ (X.complete W).IsBad ∧
      ENNReal.ofReal (Efac (σ.complete W).cR (σ.complete W).cHat n) * baseValue (σ.complete W) (σ.probes + 1) n ≤
        psi0 (X.complete W) n) :
    Row (μ.map fun σ' => σ'.complete W) (σ.complete W) n := by
  have hpS : (σ.probes : ℝ) + 1 ≤ spaceReal := by linarith [Security.HiddenDebt.spaceReal_pos]
  have hstay : lossInd (σ.complete W).withProbe n (σ.withProbe.complete W) = 0 := lossInd_of_le hτ le_rfl
  have hloss : badMass (μ.map fun σ' => σ'.complete W) +
      targetMass (μ.map fun σ' => σ'.complete W) (σ.complete W).withProbe n ≤ gammaPE σ.probes := by
    rw [badMass_add_targetMass_map]
    refine (expect_le_apply_add (g := fun s => lossInd (σ.complete W).withProbe n (s.complete W)) hsup σ.withProbe.setBad X ?_ (lossInd_le_one _ _ _)
      (lossInd_le_one _ _ _)).trans ?_
    · rintro s (rfl | rfl | rfl) h1 h2
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
      · exact hstay
    · rw [add_comm]
      exact (add_le_add_right hrate _).trans (twoHazard_le hpS hX)
  refine row_probe _ _ n hτ hb hloss fun hU => ⟨fun s hs => ?_, ?_⟩
  · rw [PMF.support_map] at hs
    obtain ⟨s0, hs0, rfl⟩ := hs
    rcases hsup hs0 with rfl | rfl | rfl
    · exact Or.inl (HState.isBad_of_bad rfl)
    · exact Or.inr (Or.inr (hbonus hU).2)
    · exact Or.inr (Or.inl le_rfl)
  · rw [badMass_map]
    refine ((expect_le_apply (g := fun s => badInd (s.complete W)) hsup σ.withProbe.setBad ?_ (badInd_le_one _)).trans ?_).trans (nuE_le_IIb _ hp1)
    · rintro s (rfl | rfl | rfl) h1
      · exact (h1 rfl).elim
      · exact badInd_of_not_isBad (hbonus hU).1
      · exact badInd_of_not_isBad hτ
    · exact hrate.trans ((mul_le_mul_left tsub_le_self _).trans (one_mul _).le)

/-- `LDc` at `σ ⊕ W` for the flags of `σ⁺`. -/
theorem LDc_complete (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (σ : HState)
    (W : Multiset Addition) (t : LeafAt) (n : ℕ) (hU : BonusOn (σ.complete W))
    (hb : (σ.probes + n + 1 : ℝ) < spaceReal) :
    ∀ X ∈ ({σ.withProbe.addSkH t, σ.withProbe.addPre t, σ.withProbe.addLabH t} : Set HState),
      ¬ (X.complete W).IsBad → ENNReal.ofReal (Efac (σ.complete W).cR (σ.complete W).cHat n) *
        baseValue (σ.complete W) (σ.probes + 1) n ≤ psi0 (X.complete W) n := by
  rintro X (rfl | rfl | rfl) hX
  · exact LDc hH hk ha _ t n hU hb _ (Set.mem_insert _ _) hX
  · exact LDc hH hk ha _ t n hU hb _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hX
  · exact LDc hH hk ha _ t n hU hb _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) hX

/-- The leaf row with a hidden label (neither the leaf nor its sibling opened or held): a contact `skH t` with
probability at most `a_p`, an oracle hit `pre t` with probability at most `(1 − μ skH)ν` (bad at `σ ⊕ W` only when
revealed), otherwise the stay `σ⁺`. -/
theorem row_leafHidden (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (σ : HState)
    (W : Multiset Addition) (μ : PMF HState) (n : ℕ) (t : LeafAt)
    (hτ : ¬ (σ.complete W).IsBad) (hb : (σ.probes + n + 1 : ℝ) < spaceReal)
    (hp1 : (σ.probes : ℝ) + 1 ≤ spaceReal / 2)
    (hsup : SupportedOn μ {σ.withProbe.addSkH t, σ.withProbe.addPre t, σ.withProbe})
    (hX : μ (σ.withProbe.addSkH t) ≤ aPE σ.probes)
    (hrate : μ (σ.withProbe.addPre t) ≤ (1 - μ (σ.withProbe.addSkH t)) * nuE) :
    Row (μ.map fun σ' => σ'.complete W) (σ.complete W) n := by
  have hpS : (σ.probes : ℝ) + 1 ≤ spaceReal := by linarith [Security.HiddenDebt.spaceReal_pos]
  have hstay : lossInd (σ.complete W).withProbe n (σ.withProbe.complete W) = 0 := lossInd_of_le hτ le_rfl
  have hloss : badMass (μ.map fun σ' => σ'.complete W) +
      targetMass (μ.map fun σ' => σ'.complete W) (σ.complete W).withProbe n ≤ gammaPE σ.probes := by
    rw [badMass_add_targetMass_map]
    refine (expect_le_apply_add (g := fun s => lossInd (σ.complete W).withProbe n (s.complete W)) hsup (σ.withProbe.addSkH t) (σ.withProbe.addPre t) ?_ (lossInd_le_one _ _ _)
      (lossInd_le_one _ _ _)).trans ?_
    · rintro s (rfl | rfl | rfl) h1 h2
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
      · exact hstay
    · exact (add_le_add_right hrate _).trans (twoHazard_le hpS hX)
  refine row_probe _ _ n hτ hb hloss fun hU => ⟨fun s hs => ?_, ?_⟩
  · rw [PMF.support_map] at hs
    obtain ⟨s0, hs0, rfl⟩ := hs
    rcases hsup hs0 with rfl | rfl | rfl
    · exact Or.inr (Or.inr (LDc_complete hH hk ha σ W t n hU hb _ (Set.mem_insert _ _)
        (HState.not_isBad_addSkH_of_inU hU.1 t)))
    · by_cases hpre : ((σ.withProbe.addPre t).complete W).IsBad
      · exact Or.inl hpre
      · exact Or.inr (Or.inr (LDc_complete hH hk ha σ W t n hU hb _
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hpre))
    · exact Or.inr (Or.inl le_rfl)
  · rw [badMass_map]
    refine ((expect_le_apply (g := fun s => badInd (s.complete W)) hsup (σ.withProbe.addPre t) ?_ (badInd_le_one _)).trans ?_).trans
      (nuE_le_IIb _ hp1)
    · rintro s (rfl | rfl | rfl) h1
      · exact badInd_of_not_isBad (HState.not_isBad_addSkH_of_inU hU.1 t)
      · exact (h1 rfl).elim
      · exact badInd_of_not_isBad hτ
    · exact hrate.trans ((mul_le_mul_left tsub_le_self _).trans (one_mul _).le)

/-- `HState.not_isBad_addLabH_of_inU` at `σ ⊕ W` for a held label of `σ⁺`. -/
theorem not_isBad_addLabH_complete {σ : HState} {W : Multiset Addition} (hU : (σ.complete W).InU) (t : LeafAt) :
    ¬ ((σ.withProbe.addLabH t).complete W).IsBad :=
  HState.not_isBad_addLabH_of_inU hU t

open Classical in
/-- **The pushed hazard laws**: for a local step at a non-bad `σ` and any completion `W`, the pushed law satisfies
(Row) at `σ ⊕ W`. The proof goes through the step classes: free steps by `psi0_succ_le`; probes with one bad
outcome by `row_twoPt`; probes with a contact target by `row_threePt` (the target is class C by `LK`, or a flag
by `LDc`); ticket rows by `LT_use`, `LT_create`, `LT_deep`; encodings by `row_I` or the step ratios. The budget
hypothesis is `p + n + 1 ≤ S/2`. The key's shape (`H = 28`, `k = 16`, `a = 10`) enters through `LDc` (one flag
raises `C` by at most `5ν`). -/
theorem hpush (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (σ : HState) (s : StepClass) (μ : PMF HState) (hσ : ¬ σ.IsBad) (hs : s.IsLocal)
    (hK : KernelRow σ s μ) (W : Multiset Addition) (n : ℕ)
    (hb : (σ.probes + n + 1 : ℝ) ≤ spaceReal / 2) :
    psi0 (σ.complete W) (n + s.cost) ≤ expect (μ.map fun σ' => σ'.complete W) fun τ => psi0 τ n := by
  have hSp := Security.HiddenDebt.spaceReal_pos
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hS : (σ.probes + n + 1 : ℝ) < spaceReal := by linarith
  have hp1 : (σ.probes : ℝ) + 1 ≤ spaceReal / 2 := by linarith
  have hpS : (σ.probes : ℝ) + 1 ≤ spaceReal := by linarith
  by_cases hτ : (σ.complete W).IsBad
  · rw [psi0_of_bad hτ]
    exact zero_le
  cases s with
  | noop | signRepeat =>
      rw [show μ = PMF.pure σ from hK, PMF.pure_map, expect_pure]
      exact le_rfl
  | free =>
      rw [show μ = PMF.pure σ from hK, PMF.pure_map, expect_pure]
      exact psi0_succ_le _ n hS
  | digest m R => exact hs.elim
  | sign m => exact hs.elim
  | hitOnly =>
      obtain ⟨hsup, hrate⟩ := hK
      exact row_twoPt σ W μ n nuE hτ hS hsup hrate (nuE_le_gammaPE hpS) fun _ => nuE_le_IIb _ hp1
  | chainFrontier ℓ i =>
      -- the contact sets `D_ℓ := e_i`, a class-C target in class U (`LK`)
      obtain ⟨hD, hsup, hX, hrate⟩ := hK
      exact row_threePt σ W μ n _ hτ hS hp1 hsup hX hrate fun hU =>
        ⟨HState.not_isBad_setDepth_of_inU hU.1 hD i,
          LK _ ℓ i n hU hD (HState.not_isBad_setDepth_of_inU hU.1 hD i)⟩
  | chainTicket ℓ i =>
      -- a frontier probe with a ticket uses it (`LT_use`)
      obtain ⟨-, ht, hsup, hrate⟩ := hK
      refine row_stay _ _ ((σ.complete W).withProbe.useTicket ℓ i) n (gammaPE σ.probes) (fun s hs => ?_) ?_ ?_
      · rw [PMF.support_map] at hs
        obtain ⟨s0, hs0, rfl⟩ := hs
        rcases hsup hs0 with rfl | rfl
        · exact Or.inl (HState.isBad_of_bad rfl)
        · exact Or.inr le_rfl
      · rw [badMass_map]
        refine (expect_le_apply (g := fun s => badInd (s.complete W)) hsup σ.withProbe.setBad ?_ (badInd_le_one _)).trans hrate
        rintro s (rfl | rfl) h
        · exact (h rfl).elim
        · exact badInd_of_not_isBad hτ
      · rw [one_sub_gammaPE _ hpS]
        exact LT_use _ ℓ i n hτ ht hS
  | chainDeep ℓ i b =>
      -- a deep probe: a ticket is created at `x − 2` (`LT_create`), the plain probe ratio `1 − a_p` otherwise
      obtain ⟨hD, hsup, hrate⟩ := hK
      have hbad : ∀ τ' : HState, SupportedOn μ {σ.withProbe.setBad, τ'} → ¬ (τ'.complete W).IsBad →
          badMass (μ.map fun σ' => σ'.complete W) ≤ aPE σ.probes := fun τ' hsup' hτ' => by
        rw [badMass_map]
        refine (expect_le_apply (g := fun s => badInd (s.complete W)) hsup' σ.withProbe.setBad ?_ (badInd_le_one _)).trans hrate
        rintro s (rfl | rfl) h
        · exact (h rfl).elim
        · exact badInd_of_not_isBad hτ'
      have hout : ∀ τ' : HState, SupportedOn μ {σ.withProbe.setBad, τ'} →
          ∀ s ∈ (μ.map fun σ' => σ'.complete W).support, s.IsBad ∨ psi0 (τ'.complete W) n ≤ psi0 s n :=
        fun τ' hsup' s hs => by
          rw [PMF.support_map] at hs
          obtain ⟨s0, hs0, rfl⟩ := hs
          rcases hsup' hs0 with rfl | rfl
          · exact Or.inl (HState.isBad_of_bad rfl)
          · exact Or.inr le_rfl
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsup
        exact row_stay _ _ _ n _ (hout _ hsup) (hbad _ hsup hτ) (LT_deep _ n hτ hS)
      · simp only [↓reduceIte] at hsup
        exact row_stay _ _ _ n _ (hout _ hsup) (hbad _ hsup hτ) (LT_create _ ℓ i n hτ hD hS)
  | chainContact ℓ =>
      -- a key with `D_ℓ = e_i`: class C, a probe without the bonus
      obtain ⟨hD, hsup, hrate⟩ := hK
      have hC : (σ.complete W).InC := ⟨hτ, ℓ, (σ.depth ℓ).get hD, (Option.some_get hD).symm⟩
      exact row_twoPt σ W μ n (gammaPE σ.probes) hτ hS hsup hrate le_rfl fun hU => absurd hC hU.1.2.2
  | encoding ℓ x =>
      -- an encoding at a key with `D_ℓ = 0` (bad or a new marker) or `D_ℓ = e_i` (bad with probability `≤ 36ν`)
      obtain ⟨-, hK⟩ := hK
      have hν := nu_pos
      have hν1 := nu_le_small
      cases hd : σ.depth ℓ with
      | some j =>
          rw [hd] at hK
          simp only at hK
          obtain ⟨hsup, hrate⟩ := hK
          have hC : (σ.complete W).InC := ⟨hτ, ℓ, j, hd⟩
          have hM : ¬ BonusOn (σ.complete W) := fun hU => hU.1.2.2 hC
          refine row_stay _ _ (σ.complete W) n (ENNReal.ofReal (36 * nu)) (fun s hs => ?_) ?_ ?_
          · rw [PMF.support_map] at hs
            obtain ⟨s0, hs0, rfl⟩ := hs
            rcases hsup hs0 with rfl | rfl
            · exact Or.inl (HState.isBad_of_bad rfl)
            · exact Or.inr le_rfl
          · rw [badMass_map]
            refine (expect_le_apply (g := fun s => badInd (s.complete W)) hsup σ.setBad ?_ (badInd_le_one _)).trans (hrate.trans (le_of_eq ?_))
            · rintro s (rfl | rfl) h
              · exact (h rfl).elim
              · exact badInd_of_not_isBad hτ
            · rw [nuE, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          · have h := ratio_other _ n hM hτ hS
            simp only [hC, ↓reduceIte] at h
            rwa [one_sub_ofReal (by linarith)]
      | none =>
          rw [hd] at hK
          simp only at hK
          obtain ⟨hsup, hrate, hmark⟩ := hK
          have hD : (σ.complete W).depth ℓ = none := hd
          have hnb : ∀ j, ¬ ((σ.complete W).addMark ℓ j).IsBad := HState.not_isBad_addMark hτ hD
          have hbad : badMass (μ.map fun σ' => σ'.complete W) ≤ nuE := by
            rw [badMass_map]
            refine (expect_le_apply (g := fun s => badInd (s.complete W)) hsup σ.setBad ?_ (badInd_le_one _)).trans hrate
            rintro s ((rfl | rfl) | ⟨j, rfl⟩) h
            · exact (h rfl).elim
            · exact badInd_of_not_isBad hτ
            · exact badInd_of_not_isBad (hnb j)
          by_cases hM : BonusOn (σ.complete W)
          · -- `D_ℓ = 0` in class U with `m > 0`: `row_I` with `w = 1`, `w + α = 1261`
            have hk0 := (mPar_pos_iff _ _).1 hM.2
            refine row_I _ _ n 1 1260 zero_le_one hM hS (fun s hs => ?_) (by rwa [one_mul]) ?_ ?_ ?_
            · rw [PMF.support_map] at hs
              obtain ⟨s0, hs0, rfl⟩ := hs
              rcases hsup hs0 with (rfl | rfl) | ⟨j, rfl⟩
              · exact Or.inl (HState.isBad_of_bad rfl)
              · exact Or.inr (Or.inl le_rfl)
              · exact Or.inr (Or.inr (psi0_armed_of_bonus hM (hnb j) (HState.inA_addMark hτ hD j)
                  (HState.inC_addMark_iff hτ hD j) rfl rfl rfl n).ge)
            · -- `π_w + π_tr ≤ ν + Σ_i N_x(e_i) ν ≤ 1261ν`
              rw [badMass_add_targetMass_map]
              have hstay : lossInd (σ.complete W) n (σ.complete W) = 0 := lossInd_of_le hτ le_rfl
              calc expect μ (fun s => lossInd (σ.complete W) n (s.complete W))
                  ≤ expect μ (fun s => (if s = σ.setBad then 1 else 0) +
                      ∑ j ∈ Finset.univ.filter (· ∉ σ.mark ℓ), if s = σ.addMark ℓ j then 1 else 0) := by
                    refine expect_mono_support μ fun s hs => ?_
                    rcases hsup hs with (rfl | rfl) | ⟨j, rfl⟩
                    · exact (lossInd_le_one _ _ _).trans (by simp)
                    · exact hstay.le.trans zero_le
                    · by_cases hj : j ∈ σ.mark ℓ
                      · rw [HState.addMark_of_mem hj]
                        exact hstay.le.trans zero_le
                      · refine (lossInd_le_one _ _ _).trans (le_add_left ?_)
                        calc (1 : ℝ≥0∞) = if σ.addMark ℓ j = σ.addMark ℓ j then 1 else 0 := by simp
                          _ ≤ _ := Finset.single_le_sum
                              (f := fun j' => if σ.addMark ℓ j = σ.addMark ℓ j' then (1 : ℝ≥0∞) else 0)
                              (fun _ _ => zero_le) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
                _ = μ σ.setBad + ∑ j ∈ Finset.univ.filter (· ∉ σ.mark ℓ), μ (σ.addMark ℓ j) := by
                    rw [expect_add, expect_finset_sum, expect_ite_eq]
                    simp only [expect_ite_eq]
                _ ≤ nuE + ∑ j, (unitCount x j : ℝ≥0∞) * nuE :=
                    add_le_add hrate ((Finset.sum_le_sum fun j hj => hmark j (Finset.mem_filter.1 hj).2).trans
                      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)))
                _ ≤ nuE + 1260 * nuE := by
                    rw [← Finset.sum_mul]
                    refine add_le_add_right (mul_le_mul_left ?_ _) _
                    exact_mod_cast sum_unitCount_le x
                _ = ENNReal.ofReal ((1 + 1260) * nu) := by
                    rw [nuE, ← ENNReal.ofReal_ofNat 1260, ← ENNReal.ofReal_mul (by norm_num),
                      ← ENNReal.ofReal_add hν.le (by positivity)]
                    ring_nf
            · -- (I-1): `(1 − ν)² κν ≤ κν ≤ (½ − ν)ν ≤ γ⋆ − ν`
              rw [one_sub_gammaStar, gammaStar]
              have h1 : (1 - nu) ^ 2 * (kappa (σ.complete W).cR * nu) ≤ 1 * (kappa (σ.complete W).cR * nu) :=
                mul_le_mul_of_nonneg_right (by nlinarith [nu_le_half]) (mul_pos hk0 hν).le
              have h2 : kappa (σ.complete W).cR * nu ≤ (1 / 2 - nu) * nu :=
                mul_le_mul_of_nonneg_right (kappa_le_half_sub _) hν.le
              nlinarith
            · -- (I-0): `1260 m ν ≤ (ν − ν²)(1 + m)` from `m ≤ 1/1261`
              have hm0 := mPar_nonneg (σ.complete W).cR (σ.complete W).cHat
              have hm1 : mPar (σ.complete W).cR (σ.complete W).cHat ≤ 1 / 1261 := by
                rw [mPar_of_kappa_pos _ hk0]
                exact min_le_left _ _
              have hbr : 0 ≤ 1 - nu - 1259 * mPar (σ.complete W).cR (σ.complete W).cHat -
                  mPar (σ.complete W).cR (σ.complete W).cHat * nu := by nlinarith
              unfold gammaStar
              nlinarith [mul_nonneg hν.le hbr]
          · -- `D_ℓ = 0` otherwise: the step ratio `ratio_other`, every non-bad outcome a stay
            refine row_stay _ _ (σ.complete W) n
              (ENNReal.ofReal (if (σ.complete W).InC then 36 * nu else gammaStar)) (fun s hs => ?_)
              (hbad.trans ?_) ?_
            · rw [PMF.support_map] at hs
              obtain ⟨s0, hs0, rfl⟩ := hs
              rcases hsup hs0 with (rfl | rfl) | ⟨j, rfl⟩
              · exact Or.inl (HState.isBad_of_bad rfl)
              · exact Or.inr le_rfl
              · exact Or.inr (psi0_armed_of_not_bonus hτ hM (hnb j) (HState.inA_addMark hτ hD j)
                  (HState.inC_addMark_iff hτ hD j) rfl rfl rfl n).ge
            · refine ENNReal.ofReal_le_ofReal ?_
              split_ifs
              · linarith
              · unfold gammaStar
                nlinarith
            · have h := ratio_other _ n hM hτ hS
              by_cases hC : (σ.complete W).InC
              · simp only [hC, ↓reduceIte] at h ⊢
                rwa [one_sub_ofReal (by linarith)]
              · simp only [hC, ↓reduceIte] at h ⊢
                rwa [one_sub_ofReal (by unfold gammaStar; nlinarith)]
  | leafProbe t =>
      -- leaf probes: at an opened leaf, at a leaf with a known label, at a hidden leaf
      simp only [KernelRow] at hK
      split_ifs at hK
      · obtain ⟨hsup, hrate⟩ := hK
        exact row_twoPt σ W μ n nuE hτ hS hsup hrate (nuE_le_gammaPE hpS) fun _ => nuE_le_IIb _ hp1
      · obtain ⟨hsup, hX, hrate⟩ := hK
        exact row_threePt σ W μ n _ hτ hS hp1 hsup hX hrate fun hU =>
          ⟨HState.not_isBad_addSkH_of_inU hU.1 t, LDc_complete hH hk ha σ W t n hU hS _ (Set.mem_insert _ _)
            (HState.not_isBad_addSkH_of_inU hU.1 t)⟩
      · obtain ⟨hsup, hX, hrate⟩ := hK
        exact row_leafHidden hH hk ha σ W μ n t hτ hS hp1 hsup hX hrate
  | pairProbe t =>
      -- pair probes: both labels known or held, one hidden label, both hidden
      simp only [KernelRow] at hK
      split_ifs at hK
      · obtain ⟨hsup, hrate⟩ := hK
        exact row_twoPt σ W μ n nuE hτ hS hsup hrate (nuE_le_gammaPE hpS) fun _ => nuE_le_IIb _ hp1
      -- (the hidden label is `t⊕1` or `t`)
      iterate 2
        · obtain ⟨hsup, hX, hrate⟩ := hK
          exact row_threePt σ W μ n _ hτ hS hp1 hsup hX hrate fun hU =>
            ⟨not_isBad_addLabH_complete hU.1 _, LDc_complete hH hk ha σ W _ n hU hS _
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) (not_isBad_addLabH_complete hU.1 _)⟩
      · obtain ⟨hsup, hrate⟩ := hK
        have ha0 : 0 ≤ aP σ.probes := by unfold aP; exact div_nonneg zero_le_one (by linarith)
        have ha1 : aP σ.probes ≤ 1 := by unfold aP; rw [div_le_one (by linarith)]; linarith
        refine row_twoPt σ W μ n _ hτ hS hsup hrate ?_ fun _ => ?_
        · rw [pairSq_eq _ ha0, gammaPE]
          refine ENNReal.ofReal_le_ofReal ((IIb_instances σ.probes 0 hp1).2.2.trans ?_)
          have hκ : 0 ≤ kappa 0 := by
            unfold kappa
            rw [min_eq_right (by norm_num)]
            linarith [nu_le_half]
          have hf : 0 ≤ 1 - gammaP σ.probes := by unfold gammaP; linarith [fP_nonneg ha1]
          nlinarith [mul_nonneg (mul_nonneg hf hκ) nu_pos.le]
        · rw [pairSq_eq _ ha0]
          exact ENNReal.ofReal_le_ofReal (IIb_instances σ.probes _ hp1).2.2

/-! ## The base digest row -/

namespace HState

variable (Z : HState) (m : Message) (R : Randomness) (v : View)

/-- `Z + e_v` is bad exactly when `Z` is bad or the new element `e_v` is Covered. -/
theorem isBad_landDigest_iff :
    (Z.landDigest m R v).IsBad ↔ Z.IsBad ∨ Z.Covered ⟨.real m R, v⟩ := by
  change Z.bad = true ∨ (∃ e ∈ (⟨.real m R, v⟩ : PendingElt) ::ₘ Z.pending, Z.Covered e) ∨ Z.Revealed ∨
      Z.Compatible ↔ _
  simp only [Multiset.mem_cons, exists_eq_or_imp]
  unfold IsBad
  constructor
  · rintro (h | (h | h) | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · rintro ((h | h | h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl (Or.inl h))

theorem inC_landDigest_iff (h : ¬ (Z.landDigest m R v).IsBad) : (Z.landDigest m R v).InC ↔ Z.InC := by
  have hZ : ¬ Z.IsBad := fun hb => h ((Z.isBad_landDigest_iff m R v).2 (Or.inl hb))
  exact ⟨fun hC => ⟨hZ, hC.2⟩, fun hC => ⟨h, hC.2⟩⟩

theorem inA_landDigest_iff (h : ¬ (Z.landDigest m R v).IsBad) :
    (Z.landDigest m R v).InA ↔ Z.InA ∨ Z.Near ⟨.real m R, v⟩ := by
  have hZ : ¬ Z.IsBad := fun hb => h ((Z.isBad_landDigest_iff m R v).2 (Or.inl hb))
  change (¬ (Z.landDigest m R v).IsBad ∧ ((∃ e ∈ (⟨.real m R, v⟩ : PendingElt) ::ₘ Z.pending, Z.Near e) ∨
      ∃ ℓ, Z.depth ℓ = none ∧ (Z.mark ℓ).Nonempty)) ↔ _
  simp only [Multiset.mem_cons, exists_eq_or_imp]
  unfold InA
  constructor
  · rintro ⟨-, (h1 | h1) | h1⟩
    · exact Or.inr h1
    · exact Or.inl ⟨hZ, Or.inl h1⟩
    · exact Or.inl ⟨hZ, Or.inr h1⟩
  · rintro (⟨-, h1 | h1⟩ | h1)
    · exact ⟨h, Or.inl (Or.inr h1)⟩
    · exact ⟨h, Or.inr h1⟩
    · exact ⟨h, Or.inl (Or.inl h1)⟩

variable {Z m R v}

/-- A Covered pending element has a Covered view at the global disclosures (the shield only removes views). -/
theorem Covered.coveredView {e : PendingElt} (h : Z.Covered e) : Z.CoveredView e.view := fun c =>
  availIn_mono subset_rfl subset_rfl subset_rfl (Multiset.erase_le _ _) _ _ (h c)

/-- A near pending element has a Covered or near view at the global disclosures. -/
theorem Near.coveredView_or_nearView {e : PendingElt} (h : Z.Near e) : Z.CoveredView e.view ∨ Z.NearView e.view := by
  obtain ⟨c, ⟨-, hopc⟩, hrest⟩ := h
  have hle := Multiset.erase_le ⟨e.view, Tag.sel e⟩ Z.views
  have hav : ∀ c', c' ≠ c → e.view.2 c' ∈ Z.availIn Z.views e.view.1 c' := fun c' hc' =>
    availIn_mono subset_rfl subset_rfl subset_rfl hle _ _ (hrest c' hc')
  by_cases hc : e.view.2 c ∈ Z.availIn Z.views e.view.1 c
  · left
    intro c'
    by_cases hc' : c' = c
    · subst hc'; exact hc
    · exact hav c' hc'
  · right
    exact ⟨c, ⟨hc, hopc.imp (labIn_mono subset_rfl hle) id⟩, hav⟩

end HState

variable {Z : HState} {m : Message} {R : Randomness} {v : View}

/-- `Z + e_v` has the cover, probes and tickets of `Z`, so its `Ψ₀` differs from `Z`'s only through the class
factor. -/
theorem psi0_landDigest (h : ¬ (Z.landDigest m R v).IsBad) (n : ℕ) :
    psi0 (Z.landDigest m R v) n = armedA (ENNReal.ofReal Z.coverC) Z.probes n *
      ENNReal.ofReal (classFactor (Z.landDigest m R v) n * zeta ^ Z.ticketCount) := by
  rw [psi0_of_not_bad h]
  rfl

/-- An inert landed view (not near) keeps the class of `Z`. -/
theorem classFactor_landDigest_of_not_near (h : ¬ (Z.landDigest m R v).IsBad) (hN : ¬ Z.Near ⟨.real m R, v⟩)
    (n : ℕ) : classFactor (Z.landDigest m R v) n = classFactor Z n := by
  have hZ : ¬ Z.IsBad := fun hb => h ((Z.isBad_landDigest_iff m R v).2 (Or.inl hb))
  have hC := Z.inC_landDigest_iff m R v h
  have hA := Z.inA_landDigest_iff m R v h
  have hU : (Z.landDigest m R v).InU ↔ Z.InU := by
    unfold HState.InU
    rw [hA, hC]
    simp [h, hZ, hN]
  by_cases hu : Z.InU
  · rw [classFactor_of_InU hu, classFactor_of_InU (hU.2 hu)]
    rfl
  · rw [classFactor_of_not_InU hu, classFactor_of_not_InU (mt hU.1 hu)]
    by_cases hc : Z.InC
    · simp [hc, hC.2 hc]
    · simp [hc, mt hC.1 hc]

/-- Without the class-U bonus every non-bad `Z + e_v` has the `Ψ₀` of `Z`. -/
theorem psi0_landDigest_of_not_bonus (hM : ¬ BonusOn Z) (h : ¬ (Z.landDigest m R v).IsBad) (n : ℕ) :
    psi0 (Z.landDigest m R v) n = psi0 Z n := by
  have hZ : ¬ Z.IsBad := fun hb => h ((Z.isBad_landDigest_iff m R v).2 (Or.inl hb))
  by_cases hN : Z.Near ⟨.real m R, v⟩
  · exact psi0_armed_of_not_bonus hZ hM h ((Z.inA_landDigest_iff m R v h).2 (Or.inr hN))
      (Z.inC_landDigest_iff m R v h) rfl rfl rfl n
  · rw [psi0_landDigest h, psi0_of_not_bad hZ, classFactor_landDigest_of_not_near h hN]

/-- An inert landed view is a stay. -/
theorem psi0_landDigest_of_not_near (h : ¬ (Z.landDigest m R v).IsBad) (hN : ¬ Z.Near ⟨.real m R, v⟩) (n : ℕ) :
    psi0 (Z.landDigest m R v) n = psi0 Z n := by
  have hZ : ¬ Z.IsBad := fun hb => h ((Z.isBad_landDigest_iff m R v).2 (Or.inl hb))
  rw [psi0_landDigest h, psi0_of_not_bad hZ, classFactor_landDigest_of_not_near h hN]

/-- With the class-U bonus a near landed view is a class-A target worth exactly `A_C(p, n) ζ^T` (`t̃ = 1`). -/
theorem psi0_landDigest_of_near_bonus (hM : BonusOn Z) (h : ¬ (Z.landDigest m R v).IsBad)
    (hN : Z.Near ⟨.real m R, v⟩) (n : ℕ) : psi0 (Z.landDigest m R v) n = baseValue Z Z.probes n :=
  psi0_armed_of_bonus hM h ((Z.inA_landDigest_iff m R v h).2 (Or.inr hN)) (Z.inC_landDigest_iff m R v h) rfl rfl
    rfl n

/-- The base digest law at `Z`: with probability `λ` the digest lands with a uniform view, otherwise `Z` stays. -/
noncomputable def baseDigestLaw (Z : HState) (m : Message) (R : Randomness) : PMF HState :=
  (bern landE landE_le_one).bind fun b => if b then (unif View).map (Z.landDigest m R) else PMF.pure Z

theorem expect_bern (p : ℝ≥0∞) (hp : p ≤ 1) (f : Bool → ℝ≥0∞) :
    expect (bern p hp) f = p * f true + (1 - p) * f false := by
  unfold expect bern
  rw [tsum_fintype, Fintype.sum_bool]
  simp [PMF.ofFintype_apply]

theorem expect_baseDigestLaw (Z : HState) (m : Message) (R : Randomness) (f : HState → ℝ≥0∞) :
    expect (baseDigestLaw Z m R) f =
      landE * expect (unif View) (fun v => f (Z.landDigest m R v)) + (1 - landE) * f Z := by
  rw [baseDigestLaw, expect_bind, expect_bern]
  simp only [ite_true, ite_false, expect_map, expect_pure, Bool.false_eq_true]

theorem mem_support_baseDigestLaw {Z s : HState} {m : Message} {R : Randomness}
    (h : s ∈ (baseDigestLaw Z m R).support) : s = Z ∨ ∃ v, s = Z.landDigest m R v := by
  rw [baseDigestLaw, PMF.mem_support_bind_iff] at h
  obtain ⟨b, -, hb⟩ := h
  cases b
  · exact Or.inl ((PMF.mem_support_pure_iff _ _).1 hb)
  · simp only [ite_true, PMF.support_map, Set.mem_image] at hb
    obtain ⟨v, -, rfl⟩ := hb
    exact Or.inr ⟨v, rfl⟩

/-- `λ` in `ℝ≥0∞` is the real `λ`. -/
theorem landE_eq_ofReal : landE = ENNReal.ofReal landR := by
  rw [landE, landR, ← ENNReal.ofReal_coe_nnreal, landNN]
  push_cast
  rfl

open Classical in
/-- The uniform probability of a view event, as a real ratio of counts. -/
theorem expect_unif_view_le {f : View → ℝ≥0∞} (P : View → Prop) (hf : ∀ v, f v ≤ if P v then 1 else 0) :
    expect (unif View) f ≤ ENNReal.ofReal (({v : View | P v}.ncard : ℝ) / Fintype.card View) := by
  have hc : (0 : ℝ) < Fintype.card View := by exact_mod_cast Fintype.card_pos
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  calc expect (unif View) f ≤ expect (unif View) fun v => if P v then 1 else 0 := expect_mono _ hf
    _ = ((Finset.univ.filter P).card : ℝ≥0∞) / Fintype.card View := by
        unfold expect unif
        simp only [PMF.ofFintype_apply, tsum_fintype, mul_ite]
        simp only [mul_one, mul_zero]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ = _ := by
        congr 2
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

open Classical in
/-- A law at `Z` charged only on landed views satisfying `P` has mass at most `λ · |P| / |View|`. -/
theorem expect_baseDigestLaw_le {Z : HState} {m : Message} {R : Randomness} {f : HState → ℝ≥0∞} (P : View → Prop)
    (hZ : f Z = 0) (hf : ∀ v, f (Z.landDigest m R v) ≤ if P v then 1 else 0) :
    expect (baseDigestLaw Z m R) f ≤
      ENNReal.ofReal (landR * (({v : View | P v}.ncard : ℝ) / Fintype.card View)) := by
  rw [expect_baseDigestLaw, hZ, mul_zero, add_zero, landE_eq_ofReal,
    ENNReal.ofReal_mul (by unfold landR; positivity)]
  exact mul_le_mul_right (expect_unif_view_le P hf) _

open Classical in
/-- **The base digest row**: at every completed state `Z` (phantoms allowed),
`λ E_v[g(Z + e_v, n)] + (1 − λ) g(Z, n) ≤ g(Z, n+1)` for a fresh digest `(m, R)`; `Z + e_v` is bad when `e_v` is
Covered at `Z`. The bad mass is at most `C(Z)` and the bad-or-target mass at most `Ĉ(Z)`
(`landing_covered_le`, `landing_coveredNear_le`); then `row_I` in class U with `m > 0`, and the digest step ratio
(`ratio_digest`) otherwise. -/
theorem base_digest_row (Z : HState) (m : Message) (R : Randomness) (n : ℕ)
    (hb : (Z.probes + n + 1 : ℝ) ≤ spaceReal / 2) :
    landE * expect (unif View) (fun v => gfun (Z.landDigest m R v) n) + (1 - landE) * gfun Z n ≤
      gfun Z (n + 1) := by
  have hSp := Security.HiddenDebt.spaceReal_pos
  have hS : (Z.probes + n + 1 : ℝ) < spaceReal := hb.trans_lt (by linarith)
  have hS' : (Z.probes + n : ℝ) < spaceReal := by linarith
  set μ := baseDigestLaw Z m R with hμ
  have hψ1 : ∀ v, psi0 (Z.landDigest m R v) n ≤ 1 := fun v => psi0_le_one _ n hS'
  have hZ1 : psi0 Z n ≤ 1 := psi0_le_one _ n hS'
  -- (Row) for the base law at `Z`
  have hrow : Row μ Z n := by
    by_cases hZ : Z.IsBad
    · simp [Row, psi0_of_bad hZ]
    -- the bad mass is at most `C(Z)`
    have hbad : badMass μ ≤ ENNReal.ofReal Z.coverC := by
      rw [badMass, toOuterMeasure_eq_expect]
      refine (expect_baseDigestLaw_le Z.CoveredView (by simp [hZ]) fun v => ?_).trans
        (ENNReal.ofReal_le_ofReal (landing_covered_le Z))
      by_cases hv : (Z.landDigest m R v).IsBad
      · rcases (Z.isBad_landDigest_iff m R v).1 hv with h | h
        · exact absurd h hZ
        · refine (Set.indicator_le_self' (fun _ _ => zero_le) _).trans ?_
          simp [show Z.CoveredView v from h.coveredView]
      · simp [hv]
    by_cases hM : BonusOn Z
    · -- class U with `m > 0`: `row_I` with `w = c`, `w + α = ĉ`
      have hout : Outcomes μ Z n fun s => baseValue Z Z.probes n ≤ psi0 s n := fun s hs => by
        rcases mem_support_baseDigestLaw hs with rfl | ⟨v, rfl⟩
        · exact Or.inr (Or.inl le_rfl)
        by_cases hv : (Z.landDigest m R v).IsBad
        · exact Or.inl hv
        by_cases hN : Z.Near ⟨.real m R, v⟩
        · exact Or.inr (Or.inr (psi0_landDigest_of_near_bonus hM hv hN n).ge)
        · exact Or.inr (Or.inl (psi0_landDigest_of_not_near hv hN n).ge)
      have hwα : badMass μ + targetMass μ Z n ≤ ENNReal.ofReal Z.coverHat := by
        rw [badMass, targetMass, toOuterMeasure_eq_expect, toOuterMeasure_eq_expect, ← expect_add]
        refine (expect_baseDigestLaw_le (fun v => Z.CoveredView v ∨ Z.NearView v) (by simp [hZ])
          fun v => ?_).trans (ENNReal.ofReal_le_ofReal (landing_coveredNear_le Z))
        by_cases hv : (Z.landDigest m R v).IsBad
        · rcases (Z.isBad_landDigest_iff m R v).1 hv with h | h
          · exact absurd h hZ
          · simp [hv, show Z.CoveredView v from h.coveredView]
        by_cases hN : Z.Near ⟨.real m R, v⟩
        · have hCN : Z.CoveredView v ∨ Z.NearView v := hN.coveredView_or_nearView
          simp only [hCN, ite_true, Set.indicator_apply, Set.mem_ofPred_eq, hv, ite_false, zero_add]
          split_ifs <;> simp
        · simp [hv, psi0_landDigest_of_not_near hv hN n]
      obtain ⟨hC0, hCC, -⟩ := coverC_le_coverHat Z
      have hν := nu_pos
      have hc0 : 0 ≤ Z.cR := div_nonneg hC0 hν.le
      have hcc : Z.cR ≤ Z.cHat := div_le_div_of_nonneg_right hCC hν.le
      have hk := (mPar_pos_iff _ _).1 hM.2
      have hκ := kappa_le_two_sub Z.cR
      have hcν : Z.cR * nu = Z.coverC := div_mul_cancel₀ _ hν.ne'
      have hĉν : Z.cHat * nu = Z.coverHat := div_mul_cancel₀ _ hν.ne'
      refine row_I μ Z n Z.cR (Z.cHat - Z.cR) hc0 hM hS hout (by rwa [hcν]) (by rwa [add_sub_cancel, hĉν])
        ?_ ?_
      · -- (I-1): `(1 − ν)² κν ≤ κν ≤ (2 − c − ν)ν = γ⋆ − cν`
        rw [one_sub_gammaStar, gammaStar]
        have h1 : (1 - nu) ^ 2 * (kappa Z.cR * nu) ≤ 1 * (kappa Z.cR * nu) :=
          mul_le_mul_of_nonneg_right (by nlinarith [nu_le_half]) (mul_pos hk hν).le
        have h2 : kappa Z.cR * nu ≤ (2 - Z.cR - nu) * nu := mul_le_mul_of_nonneg_right hκ hν.le
        nlinarith
      · -- (I-0): `m(ĉ − c)ν ≤ mĉν ≤ (2 − c − ν)ν ≤ (γ⋆ − cν)(1 + m)`
        have hm0 := mPar_nonneg Z.cR Z.cHat
        have hmc : mPar Z.cR Z.cHat * Z.cHat ≤ 2 - Z.cR - nu := by
          by_cases hpos : 0 < Z.cHat
          · have hle : mPar Z.cR Z.cHat ≤ mBranch Z.cR Z.cHat := by
              rw [mPar_of_kappa_pos _ hk]
              exact (min_le_right _ _).trans (min_le_left _ _)
            simp only [mBranch, hpos, ↓reduceIte] at hle
            calc mPar Z.cR Z.cHat * Z.cHat ≤ (2 - Z.cR - nu) / Z.cHat * Z.cHat :=
                  mul_le_mul_of_nonneg_right hle hpos.le
              _ = 2 - Z.cR - nu := div_mul_cancel₀ _ hpos.ne'
          · rw [le_antisymm (not_lt.1 hpos) (hc0.trans hcc), mul_zero]
            linarith
        have h1 : mPar Z.cR Z.cHat * Z.cHat * nu ≤ (2 - Z.cR - nu) * nu := mul_le_mul_of_nonneg_right hmc hν.le
        have h2 : 0 ≤ mPar Z.cR Z.cHat * Z.cR * nu := mul_nonneg (mul_nonneg hm0 hc0) hν.le
        have h3 : 0 ≤ mPar Z.cR Z.cHat * nu * (2 - nu - Z.cR) := mul_nonneg (mul_nonneg hm0 hν.le) (by linarith)
        unfold gammaStar
        nlinarith
    · -- without the bonus, the digest step ratio: `π_w ≤ C`, every non-bad outcome is a stay
      refine row_stay μ Z Z n (ENNReal.ofReal Z.coverC) (fun s hs => ?_) hbad (ratio_digest Z n hM hZ hS)
      rcases mem_support_baseDigestLaw hs with rfl | ⟨v, rfl⟩
      · exact Or.inr le_rfl
      by_cases hv : (Z.landDigest m R v).IsBad
      · exact Or.inl hv
      · exact Or.inr (psi0_landDigest_of_not_bonus hM hv n).ge
  -- from (Row) for the base law to the base digest row
  rw [Row, expect_baseDigestLaw] at hrow
  have hE1 : expect (unif View) (fun v => psi0 (Z.landDigest m R v) n) ≤ 1 := expect_le_const _ hψ1
  unfold gfun
  rw [expect_one_sub (unif View) hψ1]
  refine ENNReal.le_sub_of_add_le_right (psi0_ne_top Z (n + 1)) ?_
  calc landE * (1 - expect (unif View) fun v => psi0 (Z.landDigest m R v) n) + (1 - landE) * (1 - psi0 Z n) +
        psi0 Z (n + 1)
      ≤ landE * (1 - expect (unif View) fun v => psi0 (Z.landDigest m R v) n) + (1 - landE) * (1 - psi0 Z n) +
        (landE * expect (unif View) (fun v => psi0 (Z.landDigest m R v) n) + (1 - landE) * psi0 Z n) :=
        add_le_add_right hrow _
    _ = landE * ((1 - expect (unif View) fun v => psi0 (Z.landDigest m R v) n) +
          expect (unif View) fun v => psi0 (Z.landDigest m R v) n) + (1 - landE) * ((1 - psi0 Z n) + psi0 Z n) := by
        ring
    _ = 1 := by
        rw [tsub_add_cancel_of_le hE1, tsub_add_cancel_of_le hZ1, mul_one, mul_one,
          add_tsub_cancel_of_le landE_le_one]

end leanSphincs.Rom
