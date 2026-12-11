module

public import Proof.Rom.Potential.Risk
public import Proof.Rom.Potential.Push
public import Proof.Rom.Potential.Ops

@[expose] public section

/-!
# The lift: `R` is a supersolution

For every non-bad `σ` and every step class:
- local steps (neither a fresh digest nor a signature): `E[R(σ', n, k)] ≤ R(σ, n + cost, k + signs)`. A local step
  does not change the law of the completion, so Fubini moves the step inside it; at each completion the pushed
  one-step law satisfies the row (`hpush`); and one more paid step only adds a possible phantom;
- signatures: `E[R(σ', n, k)] ≤ R(σ, n, k+1)`, from the coupling of the real scan with `T_m` through the same
  start;
- fresh digests: on the automated key (`λ = 1`, `p_Y = 2ν`) by mass transfer in `m`'s group (`auto_row`); on the
  standard key on `P = min(1, R + Λ)`, by the group row (`std_row`) and the identity-mass bound under the cap
  (`idMass_ge_N0min`). Both come from the digest row at one completion of the other groups (`digest_point`): the
  payment coin's phantom, worth at least `N₀ (H(ph) − H(∅))` on `T_m = none`, pays the cost of the new digest.

The rows hold for the key's shape (`totalHeight = 28`, `forsTrees = 16`, `forsHeight = 10`; the standard rows also
`subtreeHeight = 20`): the flag bound `LDc` and the numeric constants of `N0min_ge` are specific to it.

`supersolutionAuto` and `supersolutionStd` assemble the `Supersolution` structures from these rows. The budget is
`x + 1 ≤ S/2` (`Budget`), so `p + n + 1 ≤ S/2` along the run.
-/

open ENNReal

namespace leanSphincs.Rom

open LoopWalk Base.Domination

variable [Params]

open Security.HiddenDebt (spaceReal)

/-! ## The budget -/

/-- The budget hypothesis `x + 1 ≤ S/2`. -/
def Budget (x : ℕ) : Prop := (x : ℝ) + 1 ≤ spaceReal / 2

/-- `x < 2^143` is within budget at `S = 2^144`. -/
theorem budget_of_lt {x : ℕ} (hx : x < 2 ^ 143) : Budget x := by
  unfold Budget Security.HiddenDebt.spaceReal
  rw [digestBits_eq]
  have h : x + 1 ≤ 2 ^ 143 := hx
  have h' : (x : ℝ) + 1 ≤ 2 ^ 143 := by exact_mod_cast h
  calc (x : ℝ) + 1 ≤ 2 ^ 143 := h'
    _ = 2 ^ 144 / 2 := by norm_num

/-- Within the invariant at budget `x`, `p + n + 1 ≤ S/2`. -/
theorem Inv.probes_real {x : ℕ} (hx : Budget x) {σ : HState} {n : ℕ} (h : Inv x σ n) :
    (σ.probes + n + 1 : ℝ) ≤ spaceReal / 2 := by
  have h1 : ((σ.probes + n : ℕ) : ℝ) ≤ x := by exact_mod_cast h.1
  unfold Budget at hx
  push_cast at h1
  linarith

/-- Within the invariant at `n + 1`, `p + n + 1 < S`. -/
theorem Inv.probes_lt {x : ℕ} (hx : Budget x) {σ : HState} {n : ℕ} (h : Inv x σ (n + 1)) :
    (σ.probes + n + 1 : ℝ) < spaceReal := by
  have h1 := Inv.probes_real hx h
  push_cast at h1
  linarith [Security.HiddenDebt.spaceReal_pos]

theorem StepClass.cost_eq_zero_or_one (s : StepClass) : s.cost = 0 ∨ s.cost = 1 := by
  cases s <;> simp [StepClass.cost]

/-- `2ν ≤ 1`. -/
theorem pAuto_le_one : pAuto ≤ 1 := by
  have h : 2 * nu ≤ 1 := by linarith [nu_le_half]
  unfold pAuto nuE
  calc 2 * ENNReal.ofReal nu = ENNReal.ofReal (2 * nu) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h
    _ = 1 := ENNReal.ofReal_one

/-- `p_std(x) ≤ 1` on the range of the theorem, for the standard key:
`p_std ≤ (2 − λ)ν/((1 − λ)·0.18277)`, by `N0min_ge`. -/
theorem pStd_le_one (hH : totalHeight = 28) (hb : subtreeHeight = 20) (x : ℕ) (hx : 812 ≤ x) (hx' : x < 2 ^ 143) :
    pStd x ≤ 1 := by
  have hl : (landNN : ℝ) = 1 / 256 := by
    unfold landNN
    rw [hH, hb]
    norm_num
  have hN := N0min_ge hH hb x hx hx'
  have hν := nu_le_small
  rw [pStd, ENNReal.ofReal_le_one, hl]
  exact div_le_one_of_le₀ (by nlinarith) (by positivity)

theorem risk_mono_k_le (pY : ℝ≥0∞) (σ : HState) (n : ℕ) {k k' : ℕ} (h : k ≤ k') :
    risk pY σ n k ≤ risk pY σ n k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (risk_mono_k pY σ n _)

/-! ## Local steps -/

/-- **The lift for local steps**. A local step changes no `Q_m` and no pending element
(`KernelRow.local_frozen`), so the law of the completion is unchanged (`compOp_congr`); Fubini
(`expect_compOp`) moves the step's expectation inside; for each completion `W` the pushed law gives
`E[g(σ' ⊕ W, n)] ≤ g(σ ⊕ W, n + cost)` (`hpush`); and `compOp_le_succ` moves the completion from `n` to
`n + cost`. -/
theorem lift_local (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (pY : ℝ≥0∞) (hp : pY ≤ 1) {x : ℕ}
    (hx : Budget x) (σ : HState) (s : StepClass)
    (μ : PMF HState) (n k : ℕ) (hσ : ¬ σ.IsBad) (hs : s.IsLocal) (hK : KernelRow σ s μ)
    (hI : Inv x σ (n + s.cost)) :
    expect μ (fun σ' => risk pY σ' n k) ≤ risk pY σ (n + s.cost) k := by
  have hc1 : (s.cost : ℝ) ≤ 1 := by
    rcases s.cost_eq_zero_or_one with h | h <;> simp [h]
  have hb : (σ.probes + n + 1 : ℝ) ≤ spaceReal / 2 := by
    have h := Inv.probes_real hx hI
    push_cast at h
    have : (0 : ℝ) ≤ s.cost := Nat.cast_nonneg _
    linarith
  have h1 : expect μ (fun σ' => risk pY σ' n k) =
      expect μ (fun σ' => compOp pY σ n k fun W => gfun (σ'.complete W) n) :=
    expect_congr_support μ fun σ' hσ' => by
      obtain ⟨hc, hm, hsg, -⟩ := hK.local_frozen hs σ' hσ'
      exact compOp_congr pY hc hm hsg n k _
  rw [h1, expect_compOp]
  have hW : ∀ W, expect μ (fun σ' => gfun (σ'.complete W) n) ≤ gfun (σ.complete W) (n + s.cost) := by
    intro W
    have hle : ∀ σ' ∈ μ.support, psi0 (σ'.complete W) n ≤ 1 := fun σ' hσ' => by
      apply psi0_le_one
      have h := hK.probes_le σ' hσ'
      have h' : (σ'.probes : ℝ) ≤ σ.probes + s.cost := by exact_mod_cast h
      show (σ'.probes + n : ℝ) < spaceReal
      linarith [Security.HiddenDebt.spaceReal_pos]
    calc expect μ (fun σ' => gfun (σ'.complete W) n)
        = 1 - expect μ (fun σ' => psi0 (σ'.complete W) n) := expect_one_sub_support μ hle
      _ ≤ 1 - psi0 (σ.complete W) (n + s.cost) := by
          refine tsub_le_tsub_left ?_ 1
          have h := hpush hH hk ha σ s μ hσ hs hK W n hb
          rwa [expect_map] at h
      _ = gfun (σ.complete W) (n + s.cost) := rfl
  calc compOp pY σ n k (fun W => expect μ fun σ' => gfun (σ'.complete W) n)
      ≤ compOp pY σ n k (fun W => gfun (σ.complete W) (n + s.cost)) := compOp_mono pY σ n k hW
    _ ≤ compOp pY σ (n + s.cost) k (fun W => gfun (σ.complete W) (n + s.cost)) := by
        rcases s.cost_eq_zero_or_one with h0 | h1
        · rw [h0]; exact le_rfl
        · rw [h1]
          exact compOp_le_succ pY hp σ n k _ fun W W' h => gfun_complete_mono σ W W' h (n + 1)
    _ = risk pY σ (n + s.cost) k := rfl

/-! ## Signatures -/

/-- **Sign row**, coupling the real scan and `T_m` through the same start: `E[R(σ', n, k)] ≤ R(σ, n, k+1)`.
Signing `m` leaves the other groups, the views and the phantoms as they are and removes `T_m`; the extra uniform view
of `R(σ, n, k+1)` is placed inside `T_m` (`risk_succ_k_eq`), and the scan is coupled with `T_m`
(`expect_signLaw_le`): a selected hit discloses `sel(m, R)` (the outcome of `T_m` at that start), a fresh landing
discloses a uniform view, and an exhausted scan discloses nothing. -/
theorem lift_sign (pY : ℝ≥0∞) {x : ℕ} (σ : HState) (m : Message) (μ : PMF HState) (n k : ℕ)
    (hK : KernelRow σ (.sign m) μ) (hI : Inv x σ n) :
    expect μ (fun σ' => risk pY σ' n k) ≤ risk pY σ n (k + 1) := by
  obtain ⟨hs, rfl⟩ := hK
  have hσ : σ.WF := hI.2.2
  have hG : Monotone' fun W => gfun (σ.complete W) n := fun W W' h => gfun_complete_mono σ W W' h n
  have hsucc : ∀ σ' ∈ (signLaw σ m).support,
      risk pY σ' n k = outerOp pY σ m n k (fun W => gfun (σ'.complete W) n) := by
    intro σ' hσ'
    have key : ∀ F, tExp σ' F = tRest σ m F := by
      rcases mem_support_signLaw hσ' with ⟨d, rfl⟩ | rfl
      · exact tExp_of_signed_succ rfl rfl rfl
      · exact tExp_of_signed_succ rfl rfl rfl
    unfold risk compOp outerOp
    simp only [key]
  rw [expect_congr_support _ hsucc, expect_outerOp, risk_succ_k_eq hσ hs]
  refine outerOp_mono _ _ _ _ _ fun W =>
    expect_signLaw_le σ m (fun σ' => gfun (σ'.complete W) n) _ W ?_ ?_ ?_ ?_
  · intro R v _
    rw [gfun_disclose_complete σ m (.tagged ⟨.real m R, v⟩) ⟨v, .sel ⟨.real m R, v⟩⟩ rfl rfl]
    exact le_addAvg _ hG _
  · have h : ∀ v, gfun (((σ.disclose ⟨v, .uniform⟩).markSigned m).complete W) n =
        gfun (σ.complete (W + {Addition.uniform v})) n := fun v =>
      gfun_disclose_complete σ m (.uniform v) _ rfl rfl W n
    simp only [h]
    rw [expect_unif_eq_freshAvg]
    exact le_rfl
  · exact (Base.Domination.freshAvg_const phantomSet phantomSet_nonempty _).symm.le.trans
      (Base.Domination.freshAvg_mono _ fun a _ => addAvg_monotone _ hG W _ (Multiset.le_add_right _ _))
  · rw [gfun_markSigned_complete]
    exact le_addAvg _ hG W

/-- Signing does not change the landed-pair counter `L`. -/
theorem KernelRow.sign_landed {σ : HState} {m : Message} {μ : PMF HState} (h : KernelRow σ (.sign m) μ) :
    ∀ σ' ∈ μ.support, σ'.landedLive = σ.landedLive := by
  intro σ' hσ'
  rcases mem_support_signLaw (h.2 ▸ hσ') with ⟨d, rfl⟩ | rfl <;> rfl

/-! ## The digest row around one completion

Fix the rest of the completion `d` (views, phantoms, `T_{−m}`) and a fresh digest at `(m, y)`. The base functions on
`T_m`'s outcomes `Z` are `F¹_v(Z) = g(σ + e_v ⊕ (Z + d), n)` (landed with view `v`), `F⁰(Z) = g(σ ⊕ (Z + d), n)`
(not landed) and their mixture `H = λ E_v F¹_v + (1 − λ) F⁰`. -/

/-- `F¹_v`: the completed state after landing `(m, y)` with view `v`. -/
noncomputable def landF (σ : HState) (m : Message) (y : Randomness) (n : ℕ) (d : Multiset Addition) (v : View)
    (Z : Multiset Addition) : ℝ≥0∞ :=
  gfun ((σ.landDigest m y v).complete (Z + d)) n

/-- `F⁰`: the completed state without the landing. -/
noncomputable def missF (σ : HState) (n : ℕ) (d : Multiset Addition) (Z : Multiset Addition) : ℝ≥0∞ :=
  gfun (σ.complete (Z + d)) n

/-- `H = λ E_v F¹_v + (1 − λ) F⁰`. -/
noncomputable def mixF (σ : HState) (m : Message) (y : Randomness) (n : ℕ) (d : Multiset Addition)
    (Z : Multiset Addition) : ℝ≥0∞ :=
  landE * expect (unif View) (fun v => landF σ m y n d v Z) + (1 - landE) * missF σ n d Z

theorem landF_eq (σ : HState) (m : Message) (y : Randomness) (n : ℕ) (d : Multiset Addition) (v : View)
    (Z : Multiset Addition) : landF σ m y n d v Z = gfun (((σ.complete d).landDigest m y v).complete Z) n := by
  rw [landF, add_comm, HState.complete_add, landDigest_complete]

theorem missF_eq (σ : HState) (n : ℕ) (d : Multiset Addition) (Z : Multiset Addition) :
    missF σ n d Z = gfun ((σ.complete d).complete Z) n := by
  rw [missF, add_comm, HState.complete_add]

theorem landF_monotone (σ : HState) (m : Message) (y : Randomness) (n : ℕ) (d : Multiset Addition) (v : View) :
    Monotone' (landF σ m y n d v) := fun Z Z' h =>
  gfun_complete_mono (σ.landDigest m y v) (Z + d) (Z' + d) (add_le_add h le_rfl) n

theorem missF_monotone (σ : HState) (n : ℕ) (d : Multiset Addition) : Monotone' (missF σ n d) := fun Z Z' h =>
  gfun_complete_mono σ (Z + d) (Z' + d) (add_le_add h le_rfl) n

theorem mixF_monotone (σ : HState) (m : Message) (y : Randomness) (n : ℕ) (d : Multiset Addition) :
    Monotone' (mixF σ m y n d) := fun Z Z' h => by
  unfold mixF
  gcongr
  · exact expect_mono _ fun v => landF_monotone σ m y n d v Z Z' h
  · exact missF_monotone σ n d Z Z' h

theorem mixF_le_one (σ : HState) (m : Message) (y : Randomness) (n : ℕ) (d Z : Multiset Addition) :
    mixF σ m y n d Z ≤ 1 := by
  unfold mixF
  calc landE * expect (unif View) (fun v => landF σ m y n d v Z) + (1 - landE) * missF σ n d Z
      ≤ landE * 1 + (1 - landE) * 1 :=
        add_le_add (mul_le_mul' le_rfl (expect_le_const _ fun v => gfun_le_one _ _))
          (mul_le_mul' le_rfl (gfun_le_one _ _))
    _ = 1 := by rw [mul_one, mul_one, add_tsub_cancel_of_le landE_le_one]

/-- Adding the pending element `e_v` raises `g`: `F⁰ ≤ F¹_v`. -/
theorem missF_le_landF (σ : HState) (m : Message) (y : Randomness) (n : ℕ) (d : Multiset Addition) (v : View)
    (Z : Multiset Addition) : missF σ n d Z ≤ landF σ m y n d v Z := by
  unfold missF landF
  rw [landDigest_complete]
  exact gfun_mono (τ := σ.complete (Z + d)) (τ' := (σ.complete (Z + d)).landDigest m y v)
    { probes := rfl, views := le_rfl, pending := Multiset.le_cons_self _ _, skH := subset_rfl, pre := subset_rfl,
      labH := subset_rfl, depth := fun _ => Or.inr rfl, mark := fun _ => subset_rfl, tickets := le_rfl,
      bad := id } n

/-- **The base digest row** (`base_digest_row`) at the completed state `σ ⊕ (Z + d)`:
`H(Z) ≤ g(σ ⊕ (Z + d), n + 1)`. -/
theorem mixF_le_succ (σ : HState) (m : Message) (y : Randomness) (n : ℕ) (d Z : Multiset Addition)
    (hb : (σ.probes + n + 1 : ℝ) ≤ Security.HiddenDebt.spaceReal / 2) :
    mixF σ m y n d Z ≤ gfun (σ.complete (Z + d)) (n + 1) := by
  have h := base_digest_row (σ.complete (Z + d)) m y n hb
  unfold mixF landF missF
  simpa only [landDigest_complete] using h

/-- The exact item of the group row: `E_v F¹_v(sel y) ≤ F⁰(ph)`, by label invariance
(`expect_tagged_le_phantom`). -/
theorem landF_tagged_le (σ : HState) (hσ : σ.WF) (m : Message) (y : Randomness) (hy : σ.cache m y = .fresh)
    (n : ℕ) (d : Multiset Addition) :
    expect (unif View) (fun v => landF σ m y n d v {Addition.tagged ⟨.real m y, v⟩}) ≤
      freshAvg phantomSet fun a => missF σ n d {a} := by
  simp only [landF_eq, missF_eq]
  exact expect_tagged_le_phantom (σ.complete d) m y n (hσ.phantomsDisclosed_complete d)
    (hσ.pending_complete_ne hy d)

/-- A group at `d` is the group of the shifted function at `∅`. -/
theorem tGroup_shift (σ : HState) (m : Message) (F : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    tGroup σ m F d = tGroup σ m (fun Z => F (Z + d)) 0 := by
  unfold tGroup
  rw [grp_shift, zero_add]

/-- The real side of a fresh digest at `(m, y)` in `T_m`'s outcomes: `λ E_v G'_m(F¹_v) + (1 − λ) G''_m(F⁰)`,
with `G'_m`, `G''_m` the groups after a landing and after a miss. -/
theorem expect_digestLaw_tGroup (σ : HState) (m : Message) (y : Randomness) (n : ℕ) (d : Multiset Addition) :
    expect (digestLaw σ m y) (fun σ' => tGroup σ' m (fun W => gfun (σ'.complete W) n) d) =
      landE * expect (unif View) (fun v => tGroup (σ.landDigest m y v) m (landF σ m y n d v) 0) +
        (1 - landE) * tGroup (σ.missDigest m y) m (missF σ n d) 0 := by
  have hmiss : (fun Z => gfun ((σ.missDigest m y).complete (Z + d)) n) = missF σ n d :=
    funext fun Z => gfun_missDigest_complete σ m y (Z + d) n
  rw [expect_digestLaw]
  simp only [tGroup_shift _ m _ d]
  rw [hmiss]
  rfl

theorem idMassOf_le_one (σ : HState) (m : Message) : idMassOf σ m ≤ 1 := by
  unfold idMassOf idMass
  calc (Fintype.card Randomness : ℝ≥0∞)⁻¹ * gv succRand landE (stOf σ m) (fun _ => 0) 1 0 digestAttemptLimit
      ≤ (Fintype.card Randomness : ℝ≥0∞)⁻¹ * gv succRand landE (stOf σ m) (fun _ => 1) 1 1 digestAttemptLimit :=
        mul_le_mul' le_rfl (gv_mono _ (fun _ => zero_le) le_rfl zero_le _)
    _ = 1 := by
        rw [gv_const landE_le_one, mul_one,
          ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

/-- Closing a row from its pieces: a cost `κδ` within the payment `p N₀ (H(ph) − H(∅))`. -/
theorem row_close {L G0 Gp N e b p κδ : ℝ≥0∞} (hp : p ≤ 1) (hL : L ≤ G0 + κδ) (hpay : G0 + N * b ≤ Gp + N * e)
    (heb : e ≤ b) (hNe : N * e ≠ ⊤) (hκ : κδ ≤ p * (N * (b - e))) : L ≤ p * Gp + (1 - p) * G0 := by
  have hGp : G0 + N * (b - e) ≤ Gp := by
    refine (ENNReal.add_le_add_iff_right hNe).1 ?_
    rw [add_assoc, ← mul_add, tsub_add_cancel_of_le heb]
    exact hpay
  calc L ≤ G0 + p * (N * (b - e)) := hL.trans (add_le_add le_rfl hκ)
    _ = p * (G0 + N * (b - e)) + (1 - p) * G0 := by
        rw [mul_add, add_right_comm, ← add_mul, add_tsub_cancel_of_le hp, one_mul]
    _ ≤ p * Gp + (1 - p) * G0 := add_le_add (mul_le_mul' le_rfl hGp) le_rfl

/-- **The digest row at one completion**: write `Bin(n + 1) = Bin(n) + B`, so the coin `B`'s phantom is evaluated
at `n`; apply the base digest row at every completed state; and pay on `T_m = none` (`grp_pay`). A cost within
`p N₀ (H(ph) − H(∅))` is then paid. -/
theorem digest_point (pY : ℝ≥0∞) (hp : pY ≤ 1) (σ : HState) (m : Message) (y : Randomness) (n : ℕ)
    (hb : (σ.probes + n + 1 : ℝ) ≤ Security.HiddenDebt.spaceReal / 2) (d : Multiset Addition) (κδ : ℝ≥0∞)
    (hL : expect (digestLaw σ m y) (fun σ' => tGroup σ' m (fun W => gfun (σ'.complete W) n) d) ≤
      tGroup σ m (mixF σ m y n d) 0 + κδ)
    (hκ : κδ ≤ pY * (idMassOf σ m * (addAvg Addition.phantom (mixF σ m y n d) 0 - mixF σ m y n d 0))) :
    expect (digestLaw σ m y) (fun σ' => tGroup σ' m (fun W => gfun (σ'.complete W) n) d) ≤
      pY * tGroup σ m (addAvg Addition.phantom fun W => gfun (σ.complete W) (n + 1)) d +
        (1 - pY) * tGroup σ m (fun W => gfun (σ.complete W) (n + 1)) d := by
  have hmono := mixF_monotone σ m y n d
  have hpay : tGroup σ m (mixF σ m y n d) 0 + idMassOf σ m * addAvg Addition.phantom (mixF σ m y n d) 0 ≤
      tGroup σ m (addAvg Addition.phantom (mixF σ m y n d)) 0 + idMassOf σ m * mixF σ m y n d 0 :=
    grp_pay (stOf σ m) (extOf σ m) (le_addAvg _ hmono) 0
  have hNe : idMassOf σ m * mixF σ m y n d 0 ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top one_ne_top (idMassOf_le_one σ m))
      (ne_top_of_le_ne_top one_ne_top (mixF_le_one σ m y n d 0))
  refine (row_close hp hL hpay (le_addAvg _ hmono 0) hNe hκ).trans (add_le_add (mul_le_mul' le_rfl ?_)
    (mul_le_mul' le_rfl ?_))
  · rw [tGroup_shift σ m _ d]
    refine grp_le_of_le _ _ (fun Z => freshAvg_mono _ fun u _ => ?_) 0
    rw [add_right_comm]
    exact mixF_le_succ σ m y n d _ hb
  · rw [tGroup_shift σ m _ d]
    exact grp_le_of_le _ _ (fun Z => mixF_le_succ σ m y n d Z hb) 0

/-! ## The digest rows -/

/-- The digest row for a signed `m`: `T`'s law is unchanged; the base digest row at every completion, and one more
paid step only adds a possible phantom. -/
theorem risk_digest_signed (pY : ℝ≥0∞) (hp : pY ≤ 1) {x : ℕ} (hx : Budget x) (σ : HState) (m : Message)
    (R : Randomness) (n k : ℕ) (hs : m ∈ σ.signed) (hI : Inv x σ (n + 1)) :
    expect (digestLaw σ m R) (fun σ' => risk pY σ' n k) ≤ risk pY σ (n + 1) k := by
  have hsucc : ∀ σ' ∈ (digestLaw σ m R).support,
      risk pY σ' n k = compOp pY σ n k (fun W => gfun (σ'.complete W) n) := by
    intro σ' hσ'
    have key : ∀ F, tExp σ' F = tExp σ F := by
      rcases mem_support_digestLaw hσ' with ⟨v, rfl⟩ | rfl
      · exact tExp_of_digest_succ_signed (fun m' hm' R' => σ.landDigest_cache_of_ne v (by simp [hm'])) rfl rfl hs
      · exact tExp_of_digest_succ_signed (fun m' hm' R' => σ.missDigest_cache_of_ne (by simp [hm'])) rfl rfl hs
    unfold risk compOp
    simp only [key]
  have hb := Inv.probes_real hx hI
  push_cast at hb
  rw [expect_congr_support _ hsucc, expect_compOp]
  calc compOp pY σ n k (fun W => expect (digestLaw σ m R) fun σ' => gfun (σ'.complete W) n)
      ≤ compOp pY σ n k (fun W => gfun (σ.complete W) (n + 1)) := compOp_mono _ _ _ _ fun W => by
        rw [expect_digestLaw, gfun_missDigest_complete]
        simp only [landDigest_complete]
        exact base_digest_row _ m R n (by change (σ.probes + n + 1 : ℝ) ≤ _; linarith)
    _ ≤ _ := compOp_le_succ pY hp σ n k _ fun W W' h => gfun_complete_mono σ W W' h (n + 1)

/-- The digest row for an unsigned `m`, from its row at every completion of the other groups: Fubini through
`outerOp`, `Bin(n + 1) = Bin(n) + B`. -/
theorem risk_digest_unsigned (pY : ℝ≥0∞) (hp : pY ≤ 1) (σ : HState) (hσ : σ.WF) (m : Message) (R : Randomness)
    (n k : ℕ) (hs : m ∉ σ.signed)
    (hpt : ∀ d, expect (digestLaw σ m R) (fun σ' => tGroup σ' m (fun W => gfun (σ'.complete W) n) d) ≤
      pY * tGroup σ m (addAvg Addition.phantom fun W => gfun (σ.complete W) (n + 1)) d +
        (1 - pY) * tGroup σ m (fun W => gfun (σ.complete W) (n + 1)) d) :
    expect (digestLaw σ m R) (fun σ' => risk pY σ' n k) ≤ risk pY σ (n + 1) k := by
  have hsucc : ∀ σ' ∈ (digestLaw σ m R).support,
      risk pY σ' n k = outerOp pY σ m n k (tGroup σ' m fun W => gfun (σ'.complete W) n) := by
    intro σ' hσ'
    have key : ∀ F, tExp σ' F = tRest σ m (tGroup σ' m F) := by
      rcases mem_support_digestLaw hσ' with ⟨v, rfl⟩ | rfl
      · exact tExp_of_digest_succ (fun m' hm' R' => σ.landDigest_cache_of_ne v (by simp [hm'])) rfl rfl hs
      · exact tExp_of_digest_succ (fun m' hm' R' => σ.missDigest_cache_of_ne (by simp [hm'])) rfl rfl hs
    unfold risk compOp outerOp
    simp only [key]
  rw [expect_congr_support _ hsucc, expect_outerOp, risk_succ_n_eq hσ hs, ← outerOp_mix _ _ _ _ _ hp]
  exact outerOp_mono _ _ _ _ _ hpt

/-! ## Counting cached and fresh randomizers -/

theorem freshCount_add_cachedCount (σ : HState) (m : Message) :
    freshCount σ m + cachedCount σ m = Fintype.card Randomness :=
  Finset.card_filter_add_card_filter_not _

theorem card_randomness_real : (Fintype.card Randomness : ℝ) = spaceReal := by
  rw [Security.HiddenDebt.card_digest, Security.HiddenDebt.spaceReal]
  norm_num

/-- Within the budget, at least `S − x` randomizers of `m` are fresh. -/
theorem sub_le_freshCount {x : ℕ} (σ : HState) (m : Message) (hc : cachedCount σ m ≤ x) :
    spaceReal - x ≤ freshCount σ m := by
  have h1 : (freshCount σ m : ℝ) + cachedCount σ m = spaceReal := by
    rw [← card_randomness_real]
    exact_mod_cast freshCount_add_cachedCount σ m
  have h2 : (cachedCount σ m : ℝ) ≤ x := by exact_mod_cast hc
  linarith

/-- From `L + c e ≤ G + c b` and `e ≤ b`: `L ≤ G + c (b − e)`. -/
theorem le_add_mul_tsub {L G e b c : ℝ≥0∞} (h : L + c * e ≤ G + c * b) (heb : e ≤ b) (hce : c * e ≠ ⊤) :
    L ≤ G + c * (b - e) := by
  have h1 : c * b = c * (b - e) + c * e := by rw [← mul_add, tsub_add_cancel_of_le heb]
  rw [h1, ← add_assoc] at h
  exact (ENNReal.add_le_add_iff_right hce).1 h

theorem mixF_ne_top (σ : HState) (m : Message) (y : Randomness) (n : ℕ) (d Z : Multiset Addition) :
    mixF σ m y n d Z ≠ ⊤ :=
  ne_top_of_le_ne_top one_ne_top (mixF_le_one σ m y n d Z)

/-! ## The automated digest point (`λ = 1`) -/

/-- With `λ = 1` and at most `x` cached randomizers, `N₀ ≥ (S − x)/S ≥ 1/2`, so `ν ≤ 2ν N₀`: the selection mass
of `m` is at most `νx < 1/2`. -/
theorem nuE_le_pAuto_mul_idMassOf (hland : landE = 1) {x : ℕ} (hx : Budget x) (σ : HState) (m : Message)
    (hc : cachedCount σ m ≤ x) : nuE ≤ pAuto * idMassOf σ m := by
  have hN := idMass_one_ge (σ := succRand) (A := digestAttemptLimit) (stOf σ m)
    (by unfold digestAttemptLimit; positivity)
  have hid : idMassOf σ m = idMass succRand 1 digestAttemptLimit (stOf σ m) := by rw [idMassOf, hland]
  have h2 : Fintype.card Randomness ≤ 2 * freshCount σ m := by
    have hb : (x : ℝ) + 1 ≤ spaceReal / 2 := hx
    have h3 : ((2 * x + 2 : ℕ) : ℝ) ≤ Fintype.card Randomness := by
      push_cast
      rw [card_randomness_real]
      linarith
    have h4 : 2 * x + 2 ≤ Fintype.card Randomness := by exact_mod_cast h3
    have h5 := freshCount_add_cachedCount σ m
    omega
  rw [hid, pAuto, nuE_eq_inv_card]
  have hc0 : (Fintype.card Randomness : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hct : (Fintype.card Randomness : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h2' : (Fintype.card Randomness : ℝ≥0∞) ≤ 2 * (freshCount σ m : ℝ≥0∞) := by exact_mod_cast h2
  calc (Fintype.card Randomness : ℝ≥0∞)⁻¹
      = (Fintype.card Randomness : ℝ≥0∞)⁻¹ * ((Fintype.card Randomness : ℝ≥0∞)⁻¹ * Fintype.card Randomness) := by
        rw [ENNReal.inv_mul_cancel hc0 hct, mul_one]
    _ ≤ (Fintype.card Randomness : ℝ≥0∞)⁻¹ * ((Fintype.card Randomness : ℝ≥0∞)⁻¹ * (2 * (freshCount σ m : ℝ≥0∞))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl h2')
    _ = 2 * (Fintype.card Randomness : ℝ≥0∞)⁻¹ * ((Fintype.card Randomness : ℝ≥0∞)⁻¹ * (freshCount σ m : ℝ≥0∞)) := by
        ring
    _ ≤ 2 * (Fintype.card Randomness : ℝ≥0∞)⁻¹ * idMass succRand 1 digestAttemptLimit (stOf σ m) :=
        mul_le_mul' le_rfl hN

/-- **Mass transfer at `λ = 1`** in `m`'s group: the new digest moves mass `ν` from `T_m = none` to the new pair,
so the real side plus `ν H(∅)` is at most `G_m(H) + ν H(ph)`. -/
theorem auto_row (hland : landE = 1) (σ : HState) (hσ : σ.WF) (m : Message) (y : Randomness)
    (hy : σ.cache m y = .fresh) (n : ℕ) (d : Multiset Addition) :
    expect (digestLaw σ m y) (fun σ' => tGroup σ' m (fun W => gfun (σ'.complete W) n) d) +
        nuE * mixF σ m y n d 0 ≤
      tGroup σ m (mixF σ m y n d) 0 + nuE * addAvg Addition.phantom (mixF σ m y n d) 0 := by
  have hy' : stOf σ m y = .fresh := by simp [stOf, hy]
  have hA : ∀ x j, 0 < j → j < digestAttemptLimit → (succRand ^ j) x ≠ x :=
    fun x j h0 hj => Security.GraphView.nextRand_pow_ne x j h0 (lt_trans hj digestAttemptLimit_lt)
  have hmix : mixF σ m y n d = fun Z => expect (unif View) (fun v => landF σ m y n d v Z) := funext fun Z => by
    rw [mixF, hland, one_mul, tsub_self, zero_mul, add_zero]
  have hitem : expect (unif View) (fun w => landF σ m y n d w {Addition.tagged ⟨.real m y, w⟩}) ≤
      freshAvg phantomSet (fun a => expect (unif View) fun w => landF σ m y n d w {a}) :=
    (landF_tagged_le σ hσ m y hy n d).trans (Base.Domination.freshAvg_mono _ fun a _ =>
      (expect_const (unif View) _).symm.le.trans (expect_mono _ fun w => missF_le_landF σ m y n d w {a}))
  have h := gv_probe_one_le (σ := succRand) (U := phantomSet) (by unfold digestAttemptLimit; positivity) hA
    (stOf σ m) y hy' (extOf σ m) (unif View) (fun w => {Addition.tagged ⟨.real m y, w⟩}) (landF σ m y n d)
    (fun w Z => gfun_le_one _ _) hitem
  rw [expect_digestLaw_tGroup, hmix, addAvg_phantom_eq]
  unfold tGroup LoopWalk.grp
  rw [hland]
  simp only [stOf_landDigest, extOf_landDigest, zero_add, one_mul, tsub_self, zero_mul, add_zero]
  rw [expect_const_mul, nuE_eq_inv_card]
  refine le_trans (le_of_eq ?_)
    ((mul_le_mul' (le_refl (Fintype.card Randomness : ℝ≥0∞)⁻¹) h).trans (le_of_eq ?_))
  · ring
  · ring

/-! ## The standard digest point (`λ < 1`) -/

/-- **The group row** at one completion (`gv_probe_le`): the real side is at most `G_m(H) + (2 − λ)ν δ₀`, with
`δ₀ = F⁰(ph) − F⁰(∅)` the marginal harm of one phantom. -/
theorem std_row (σ : HState) (hσ : σ.WF) (m : Message) (y : Randomness) (hy : σ.cache m y = .fresh) (n : ℕ)
    (d : Multiset Addition) :
    expect (digestLaw σ m y) (fun σ' => tGroup σ' m (fun W => gfun (σ'.complete W) n) d) ≤
      tGroup σ m (mixF σ m y n d) 0 +
        (2 - landE) * nuE * (freshAvg phantomSet (fun a => missF σ n d {a}) - missF σ n d 0) :=
  (expect_digestLaw_tGroup σ m y n d).le.trans
    (group_row σ m y hy (landF σ m y n d) (missF σ n d) (fun v Z => missF_le_landF σ m y n d v Z)
      (landF_tagged_le σ hσ m y hy n d))

/-- The raise of `H` on a phantom is at least `(1 − λ)` times the raise of `F⁰`. -/
theorem one_sub_mul_delta_le (σ : HState) (m : Message) (y : Randomness) (n : ℕ) (d : Multiset Addition) :
    (1 - landE) * (freshAvg phantomSet (fun a => missF σ n d {a}) - missF σ n d 0) ≤
      addAvg Addition.phantom (mixF σ m y n d) 0 - mixF σ m y n d 0 := by
  have h01 : missF σ n d 0 ≤ freshAvg phantomSet (fun a => missF σ n d {a}) :=
    (Base.Domination.freshAvg_const phantomSet phantomSet_nonempty _).symm.le.trans
      (Base.Domination.freshAvg_mono _ fun a _ => missF_monotone σ n d 0 {a} (Multiset.zero_le _))
  have hX : expect (unif View) (fun v => landF σ m y n d v 0) ≤
      freshAvg phantomSet (fun a => expect (unif View) fun v => landF σ m y n d v {a}) :=
    (Base.Domination.freshAvg_const phantomSet phantomSet_nonempty _).symm.le.trans
      (Base.Domination.freshAvg_mono _ fun a _ =>
        expect_mono _ fun v => landF_monotone σ m y n d v 0 {a} (Multiset.zero_le _))
  rw [addAvg_phantom_eq]
  simp only [zero_add]
  unfold mixF
  rw [freshAvg_lin]
  refine ENNReal.le_sub_of_add_le_right (mixF_ne_top σ m y n d 0) ?_
  calc (1 - landE) * (freshAvg phantomSet (fun a => missF σ n d {a}) - missF σ n d 0) +
        (landE * expect (unif View) (fun v => landF σ m y n d v 0) + (1 - landE) * missF σ n d 0)
      = landE * expect (unif View) (fun v => landF σ m y n d v 0) +
          (1 - landE) * (freshAvg phantomSet (fun a => missF σ n d {a}) - missF σ n d 0 + missF σ n d 0) := by
        ring
    _ = landE * expect (unif View) (fun v => landF σ m y n d v 0) +
          (1 - landE) * freshAvg phantomSet (fun a => missF σ n d {a}) := by
        rw [tsub_add_cancel_of_le h01]
    _ ≤ landE * freshAvg phantomSet (fun a => expect (unif View) fun v => landF σ m y n d v {a}) +
          (1 - landE) * freshAvg phantomSet (fun a => missF σ n d {a}) := by
        gcongr

/-- The rate of the standard profile: `(2 − λ)ν ≤ p_std(x) N₀ (1 − λ)` when `N₀ ≥ N₀min(x)`; `p_std` is defined
to make this hold. -/
theorem two_sub_mul_nuE_le (hH : totalHeight = 28) (hb : subtreeHeight = 20) {x : ℕ} (h812 : 812 ≤ x)
    (hx' : x < 2 ^ 143) {N : ℝ≥0∞} (hN : ENNReal.ofReal (N0min x) ≤ N) :
    (2 - landE) * nuE ≤ pStd x * N * (1 - landE) := by
  have hl : (landNN : ℝ) = 1 / 256 := by
    unfold landNN
    rw [hH, hb]
    norm_num
  have hN0 := N0min_ge hH hb x h812 hx'
  have hpos : 0 < N0min x := by linarith
  have hν := nu_pos
  have hlE : landE = ENNReal.ofReal (1 / 256) := by rw [landE, ← ENNReal.ofReal_coe_nnreal, hl]
  have h1 : 1 - landE = ENNReal.ofReal (255 / 256) := by
    rw [hlE, one_sub_ofReal (by norm_num)]
    norm_num
  have h2 : 2 - landE = ENNReal.ofReal (511 / 256) := by
    rw [hlE, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  have hp : pStd x = ENNReal.ofReal (511 / 256 * nu / (255 / 256 * N0min x)) := by
    rw [pStd, hl]
    congr 1
    ring
  have e1 : (2 - landE) * nuE = ENNReal.ofReal (511 / 256 * nu) := by
    rw [h2, nuE, ENNReal.ofReal_mul (by norm_num)]
  have e2 : pStd x * ENNReal.ofReal (N0min x) * (1 - landE) =
      ENNReal.ofReal (511 / 256 * nu / (255 / 256 * N0min x) * N0min x * (255 / 256)) := by
    rw [h1, hp, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  have e3 : 511 / 256 * nu / (255 / 256 * N0min x) * N0min x * (255 / 256) = 511 / 256 * nu := by
    field_simp
  calc (2 - landE) * nuE = pStd x * ENNReal.ofReal (N0min x) * (1 - landE) := by rw [e1, e2, e3]
    _ ≤ pStd x * N * (1 - landE) := by gcongr

/-- The cost of the group row is paid by the coin's phantom. -/
theorem std_kappa_le (hH : totalHeight = 28) (hb : subtreeHeight = 20) {x : ℕ} (h812 : 812 ≤ x)
    (hx' : x < 2 ^ 143) (σ : HState) (m : Message) (y : Randomness) (n : ℕ) (d : Multiset Addition)
    (hN : ENNReal.ofReal (N0min x) ≤ idMassOf σ m) :
    (2 - landE) * nuE * (freshAvg phantomSet (fun a => missF σ n d {a}) - missF σ n d 0) ≤
      pStd x * (idMassOf σ m * (addAvg Addition.phantom (mixF σ m y n d) 0 - mixF σ m y n d 0)) :=
  calc (2 - landE) * nuE * (freshAvg phantomSet (fun a => missF σ n d {a}) - missF σ n d 0)
      ≤ pStd x * idMassOf σ m * (1 - landE) *
          (freshAvg phantomSet (fun a => missF σ n d {a}) - missF σ n d 0) :=
        mul_le_mul' (two_sub_mul_nuE_le hH hb h812 hx' hN) le_rfl
    _ = pStd x * (idMassOf σ m *
          ((1 - landE) * (freshAvg phantomSet (fun a => missF σ n d {a}) - missF σ n d 0))) := by ring
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (one_sub_mul_delta_le σ m y n d))

/-- **Digest row, automated profile**: with `λ = 1` and `p_Y = 2ν`, `E[R(σ', n, k)] ≤ R(σ, n+1, k)` for a fresh
digest. For a signed `m`, the base digest row at every completion (`risk_digest_signed`); otherwise Fubini through
the rest of the completion (`risk_digest_unsigned`), mass transfer at `λ = 1` (`auto_row`), the base digest row
(`mixF_le_succ`), the payment on `T_m = none` (`grp_pay`) and `ν ≤ 2ν N₀`, as the selection mass of `m` is at most
`νx < 1/2` (`nuE_le_pAuto_mul_idMassOf`). -/
theorem lift_digest_auto (hland : landE = 1) {x : ℕ} (hx : Budget x) (σ : HState) (m : Message)
    (R : Randomness) (μ : PMF HState) (n k : ℕ) (hK : KernelRow σ (.digest m R) μ)
    (hI : Inv x σ (n + 1)) :
    expect μ (fun σ' => risk pAuto σ' n k) ≤ risk pAuto σ (n + 1) k := by
  obtain ⟨hy, rfl⟩ := hK
  by_cases hs : m ∈ σ.signed
  · exact risk_digest_signed pAuto pAuto_le_one hx σ m R n k hs hI
  have hb : (σ.probes + n + 1 : ℝ) ≤ spaceReal / 2 := by
    have h := Inv.probes_real hx hI
    push_cast at h
    linarith
  have hN := nuE_le_pAuto_mul_idMassOf hland hx σ m (le_trans (Nat.le_add_right _ _) (hI.2.1 m))
  refine risk_digest_unsigned pAuto pAuto_le_one σ hI.2.2 m R n k hs fun d => ?_
  refine digest_point pAuto pAuto_le_one σ m R n hb d
    (nuE * (addAvg Addition.phantom (mixF σ m R n d) 0 - mixF σ m R n d 0)) ?_ ?_
  · exact le_add_mul_tsub (auto_row hland σ hI.2.2 m R hy n d) (le_addAvg _ (mixF_monotone σ m R n d) 0)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mixF_ne_top σ m R n d 0))
  · calc nuE * (addAvg Addition.phantom (mixF σ m R n d) 0 - mixF σ m R n d 0)
        ≤ pAuto * idMassOf σ m * (addAvg Addition.phantom (mixF σ m R n d) 0 - mixF σ m R n d 0) :=
          mul_le_mul' hN le_rfl
      _ = _ := mul_assoc _ _ _

/-! ## The standard potential from the base rows -/

theorem riskStd_le_one (x : ℕ) (σ : HState) (n k : ℕ) : riskStd x σ n k ≤ 1 := by
  unfold riskStd
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- A row of `R` that leaves `L` unchanged gives the row of `P = min(1, R + Λ)`: if `L ≥ Lmax` then `P(σ) = 1`;
otherwise every successor has `P(σ') ≤ R(σ') + Λ(L, n)` (a bad successor has `R = 1`), and `Λ` is
nondecreasing in `n`. -/
theorem riskStd_step_of_risk {x : ℕ} (hp : pStd x ≤ 1) (σ : HState) (μ : PMF HState) (n k n' k' : ℕ)
    (hσ : ¬ σ.IsBad) (hL : ∀ σ' ∈ μ.support, σ'.landedLive = σ.landedLive) (hn : n ≤ n')
    (hbase : expect μ (fun σ' => risk (pStd x) σ' n k) ≤ risk (pStd x) σ n' k') :
    expect μ (fun σ' => riskStd x σ' n k) ≤ riskStd x σ n' k' := by
  by_cases hc : capOf x ≤ σ.landedLive
  · unfold riskStd
    rw [ite_eq_left (Or.inr hc)]
    exact expect_le_const μ fun σ' => riskStd_le_one x σ' n k
  have hpt : ∀ σ' ∈ μ.support,
      riskStd x σ' n k ≤ risk (pStd x) σ' n k + capLam x σ.landedLive n := by
    intro σ' hσ'
    unfold riskStd
    rw [hL σ' hσ']
    split_ifs with h
    · rcases h with h | h
      · rw [risk_of_bad _ hp σ' h]; exact le_self_add
      · exact absurd h hc
    · exact min_le_right _ _
  have hσ' : riskStd x σ n' k' = min 1 (risk (pStd x) σ n' k' + capLam x σ.landedLive n') := by
    unfold riskStd
    rw [ite_eq_right (by tauto)]
  rw [hσ']
  refine le_min (expect_le_const μ fun σ' => riskStd_le_one x σ' n k) ?_
  calc expect μ (fun σ' => riskStd x σ' n k)
      ≤ expect μ (fun σ' => risk (pStd x) σ' n k + capLam x σ.landedLive n) := expect_mono_support μ hpt
    _ = expect μ (fun σ' => risk (pStd x) σ' n k) + capLam x σ.landedLive n := by
        rw [expect_add, expect_const]
    _ ≤ risk (pStd x) σ n' k' + capLam x σ.landedLive n' := add_le_add hbase (capLam_mono le_rfl hn)

/-- **Digest row, standard profile, combined with the cap**: with
`p_Y = p_std(x)`, `E[P(σ', n, k)] ≤ P(σ, n+1, k)` for a fresh digest, `P = min(1, R + Λ)`. For a signed `m`, `L`
is unchanged and the row of `R` is `risk_digest_signed`. For an unsigned `m` below the cap, each successor has
`P ≤ R + Λ(L', n)`, the exact cap step `capLam_step` averages `Λ` to `Λ(L, n+1)`, and the row of `R` comes from
the group row (`std_row`), the base digest row, the payment on `T_m = none` and the identity-mass bound under the
cap (`idMass_ge_N0min`, `two_sub_mul_nuE_le`). -/
theorem lift_digest_std (hH : totalHeight = 28) (hb : subtreeHeight = 20)
    {x : ℕ} (hx : Budget x) (h812 : 812 ≤ x) (hx' : x < 2 ^ 143) (σ : HState)
    (m : Message) (R : Randomness) (μ : PMF HState) (n k : ℕ) (hσ : ¬ σ.IsBad)
    (hK : KernelRow σ (.digest m R) μ) (hI : Inv x σ (n + 1)) :
    expect μ (fun σ' => riskStd x σ' n k) ≤ riskStd x σ (n + 1) k := by
  have hp := pStd_le_one hH hb x h812 hx'
  obtain ⟨hy, rfl⟩ := hK
  by_cases hs : m ∈ σ.signed
  · refine riskStd_step_of_risk hp σ _ n k _ _ hσ (fun σ' h => ?_) (Nat.le_succ n)
      (risk_digest_signed _ hp hx σ m R n k hs hI)
    rcases mem_support_digestLaw h with ⟨v, rfl⟩ | rfl
    · simp [HState.landDigest, hs]
    · rfl
  by_cases hc : capOf x ≤ σ.landedLive
  · unfold riskStd
    rw [ite_eq_left (Or.inr hc)]
    exact expect_le_const _ fun σ' => riskStd_le_one x σ' n k
  have hwf : σ.WF := hI.2.2
  have hb' : (σ.probes + n + 1 : ℝ) ≤ spaceReal / 2 := by
    have h := Inv.probes_real hx hI
    push_cast at h
    linarith
  have hcx : cachedCount σ m ≤ x := le_trans (Nat.le_add_right _ _) (hI.2.1 m)
  have hxS : (x : ℝ) ≤ spaceReal := by
    have h : (x : ℝ) + 1 ≤ spaceReal / 2 := hx
    linarith [Security.HiddenDebt.spaceReal_pos]
  have hN : ENNReal.ofReal (N0min x) ≤ idMassOf σ m :=
    idMass_ge_N0min σ m x (lt_of_not_ge hc) (hwf.hits_le_landed m hs) hxS (sub_le_freshCount σ m hcx)
  have hbase : expect (digestLaw σ m R) (fun σ' => risk (pStd x) σ' n k) ≤ risk (pStd x) σ (n + 1) k :=
    risk_digest_unsigned (pStd x) hp σ hwf m R n k hs fun d =>
      digest_point (pStd x) hp σ m R n hb' d _ (std_row σ hwf m R hy n d) (std_kappa_le hH hb h812 hx' σ m R n d hN)
  have hpt : ∀ σ' ∈ (digestLaw σ m R).support,
      riskStd x σ' n k ≤ risk (pStd x) σ' n k + capLam x σ'.landedLive n := by
    intro σ' _
    unfold riskStd
    split_ifs with h
    · rcases h with h | h
      · rw [risk_of_bad _ hp σ' h]
        exact le_self_add
      · exact (one_le_capLam x _ n h).trans le_add_self
    · exact min_le_right _ _
  have hland' : ∀ v, (σ.landDigest m R v).landedLive = σ.landedLive + 1 := fun v => by
    simp [HState.landDigest, hs]
  have hcap : expect (digestLaw σ m R) (fun σ' => capLam x σ'.landedLive n) = capLam x σ.landedLive (n + 1) := by
    rw [expect_digestLaw]
    simp only [hland', expect_const]
    exact capLam_step x _ n
  have hR : riskStd x σ (n + 1) k = min 1 (risk (pStd x) σ (n + 1) k + capLam x σ.landedLive (n + 1)) := by
    unfold riskStd
    rw [ite_eq_right (by tauto)]
  rw [hR]
  refine le_min (expect_le_const _ fun σ' => riskStd_le_one x σ' n k) ?_
  calc expect (digestLaw σ m R) (fun σ' => riskStd x σ' n k)
      ≤ expect (digestLaw σ m R) (fun σ' => risk (pStd x) σ' n k + capLam x σ'.landedLive n) :=
        expect_mono_support _ hpt
    _ = expect (digestLaw σ m R) (fun σ' => risk (pStd x) σ' n k) +
          expect (digestLaw σ m R) (fun σ' => capLam x σ'.landedLive n) := expect_add _ _ _
    _ ≤ risk (pStd x) σ (n + 1) k + capLam x σ.landedLive (n + 1) := by
        rw [hcap]
        exact add_le_add hbase le_rfl

/-! ## The two supersolutions -/

/-- The automated supersolution: `R` with `p_Y = 2ν` (`λ = 1`). -/
noncomputable def supersolutionAuto (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (hland : landE = 1)
    {x : ℕ} (hx : Budget x) : Supersolution x where
  R := risk pAuto
  le_one σ n k := risk_le_one pAuto pAuto_le_one σ n k
  of_bad σ n k h := risk_of_bad pAuto pAuto_le_one σ h n k
  mono_n σ n k hI := risk_mono_n pAuto pAuto_le_one σ n k (Inv.probes_lt hx hI)
  mono_k σ n k := risk_mono_k pAuto σ n k
  step σ s μ n k hσ hK hI := by
    by_cases hs : s.IsLocal
    · exact (lift_local hH hk ha pAuto pAuto_le_one hx σ s μ n k hσ hs hK hI).trans
        (risk_mono_k_le pAuto σ _ (Nat.le_add_right k s.signs))
    · cases s with
      | digest m R => exact lift_digest_auto hland hx σ m R μ n k hK hI
      | sign m => exact lift_sign pAuto σ m μ n k hK hI
      | _ => exact absurd trivial hs

/-- The standard supersolution: `P = min(1, R + Λ)` with `p_Y = p_std(x)`. -/
noncomputable def supersolutionStd (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (hb : subtreeHeight = 20)
    {x : ℕ} (hx : Budget x) (h812 : 812 ≤ x) (hx' : x < 2 ^ 143) : Supersolution x where
  R := riskStd x
  le_one := riskStd_le_one x
  of_bad σ n k h := by unfold riskStd; rw [ite_eq_left (Or.inl h)]
  mono_n σ n k hI := by
    have hp := pStd_le_one hH hb x h812 hx'
    have hr := risk_mono_n (pStd x) hp σ n k (Inv.probes_lt hx hI)
    unfold riskStd
    split_ifs
    · exact le_rfl
    · exact min_le_min le_rfl (add_le_add hr (capLam_mono le_rfl (Nat.le_succ n)))
  mono_k σ n k := by
    unfold riskStd
    split_ifs
    · exact le_rfl
    · exact min_le_min le_rfl (add_le_add (risk_mono_k _ σ n k) le_rfl)
  step σ s μ n k hσ hK hI := by
    have hp := pStd_le_one hH hb x h812 hx'
    by_cases hs : s.IsLocal
    · refine riskStd_step_of_risk hp σ μ n k _ _ hσ
        (fun σ' h => (hK.local_frozen hs σ' h).2.2.2.2.2) (Nat.le_add_right n s.cost) ?_
      exact (lift_local hH hk ha (pStd x) hp hx σ s μ n k hσ hs hK hI).trans
        (risk_mono_k_le _ σ _ (Nat.le_add_right k s.signs))
    · cases s with
      | digest m R => exact lift_digest_std hH hb hx h812 hx' σ m R μ n k hσ hK hI
      | sign m =>
          exact riskStd_step_of_risk hp σ μ n k _ _ hσ hK.sign_landed le_rfl
            (lift_sign (pStd x) σ m μ n k hK hI)
      | _ => exact absurd trivial hs

end leanSphincs.Rom
