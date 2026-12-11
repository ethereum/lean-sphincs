module

public import Proof.V2.Cert.LawInst
public import Proof.V2.Core.Risk
public import Proof.V2.Core.Functionals

@[expose] public section

/-!
# Poisson splitting and the coverage bridge (PHASE2-v2 §2.2; PHASE1B-v2 §1.4)

- **The coverage bridge** (`cR_complete_eq`): for a completion of the initial state by uniform views only,
  `c = C/ν = Σ_I V_I`, the sum over the kept instances of `instValue` of the instance's leaf tuples (`fiber`),
  at `H = 28`, `a = 10`, `k = 16`, `ν = 2^-144` (an untouched instance has value `0`, a touched one has
  `a_κ = d_κ ≥ 1`).
- **Poisson splitting** (`poisViews_split`): `T ∼ Pois(Λ)` uniform kept views split into independent instances,
  each with `Pois(Λ/L)` uniform leaf tuples (`instData`); so for any per-instance functional `f`, the law of
  `Σ_I f(W_I)` is `iidSum L ((instData (Λ/L)).map f)`.
-/

open ENNReal NNReal

namespace leanSphincs.V2

variable [Params]

/-- The leaf tuples of the uniform views of instance `I` in a completion. -/
def fiber (I : Inst) (W : Multiset Addition) : Multiset (FTree → FLeaf) :=
  W.filterMap fun a => match a with
    | .uniform v => if v.1 = I then some v.2 else none
    | _ => none

/-- A completion made of uniform views only. -/
def AllUniform (W : Multiset Addition) : Prop := ∀ a ∈ W, ∃ v, a = Addition.uniform v

/-! ## Uniform views and their averages -/

omit [Params] in
theorem expect_unif {β : Type} [Fintype β] [Nonempty β] (g : β → ℝ≥0∞) :
    expect (unif β) g = (Fintype.card β : ℝ≥0∞)⁻¹ * ∑ b, g b := by
  unfold expect unif
  rw [tsum_fintype, Finset.mul_sum]
  simp [PMF.ofFintype_apply]

/-- `viewsAvg n G d` is the expectation of `G (d + W)` over `n` independent uniform views `W`. -/
theorem viewsAvg_eq_expect (n : ℕ) (G : Multiset Addition → ℝ≥0∞) (d : Multiset Addition) :
    viewsAvg n G d =
      expect (iidSum n ((unif View).map fun v => {Addition.uniform v})) fun W => G (d + W) := by
  induction n generalizing d with
  | zero => simp [viewsAvg, iidSum_zero, expect_pure]
  | succ n ih =>
    rw [viewsAvg, iidSum_succ, expect_conv, expect_map]
    simp only [ih, add_assoc]
    rw [Base.Domination.freshAvg, expect_unif, Finset.card_univ]

theorem allUniform_add_uniform {d : Multiset Addition} (hd : AllUniform d) (v : View) :
    AllUniform (d + {Addition.uniform v}) := by
  intro a ha
  rcases Multiset.mem_add.1 ha with ha | ha
  · exact hd a ha
  · exact ⟨v, Multiset.mem_singleton.1 ha⟩

theorem viewsAvg_congr_of_allUniform (n : ℕ) {F G : Multiset Addition → ℝ≥0∞}
    (h : ∀ W, AllUniform W → F W = G W) : ∀ d, AllUniform d → viewsAvg n F d = viewsAvg n G d := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro d hd
    simp only [viewsAvg]
    exact congrArg (Base.Domination.freshAvg _) (funext fun v => ih _ (allUniform_add_uniform hd v))

/-- `viewsAvg` from the empty completion only evaluates its function at completions of uniform views. -/
theorem viewsAvg_congr_allUniform (n : ℕ) {F G : Multiset Addition → ℝ≥0∞}
    (h : ∀ W, AllUniform W → F W = G W) : viewsAvg n F 0 = viewsAvg n G 0 :=
  viewsAvg_congr_of_allUniform n h 0 fun _ ha => absurd ha (Multiset.notMem_zero _)

/-! ## The coverage bridge -/

theorem allUniform_exists {W : Multiset Addition} (hW : AllUniform W) :
    ∃ W' : Multiset View, W = W'.map Addition.uniform := by
  induction W using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons a W ih =>
    obtain ⟨v, rfl⟩ := hW a (Multiset.mem_cons_self a W)
    obtain ⟨W', rfl⟩ := ih fun b hb => hW b (Multiset.mem_cons_of_mem hb)
    exact ⟨v ::ₘ W', by simp⟩

theorem fiber_map_uniform (I : Inst) (W : Multiset View) :
    fiber I (W.map Addition.uniform) = W.filterMap fun v => if v.1 = I then some v.2 else none := by
  rw [fiber, Multiset.filterMap_map]
  rfl

theorem mem_fiber_map_uniform {I : Inst} {W : Multiset View} {c : FTree} {t : FLeaf} :
    t ∈ ((fiber I (W.map Addition.uniform)).map fun x => x c).toFinset ↔ ∃ v ∈ W, v.1 = I ∧ v.2 c = t := by
  rw [fiber_map_uniform]
  simp only [Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_filterMap]
  constructor
  · rintro ⟨x, ⟨v, hv, hx⟩, rfl⟩
    split_ifs at hx with h
    · cases hx; exact ⟨v, hv, h, rfl⟩
  · rintro ⟨v, hv, h, rfl⟩
    exact ⟨v.2, ⟨v, hv, by simp [h]⟩, rfl⟩

theorem openedIn_complete_init (W : Multiset View) (I : Inst) (c : FTree) :
    (HState.init.complete (W.map Addition.uniform)).availIn
        (HState.init.complete (W.map Addition.uniform)).views I c =
      ↑((fiber I (W.map Addition.uniform)).map fun x => x c).toFinset := by
  ext t
  rw [Finset.mem_coe, mem_fiber_map_uniform]
  simp [HState.availIn, HState.openedIn, HState.complete, HState.init, Multiset.mem_bind, Addition.discs]

theorem mem_touched_complete_init (W : Multiset View) (I : Inst) :
    I ∈ (HState.init.complete (W.map Addition.uniform)).touched ↔ ∃ v ∈ W, v.1 = I := by
  simp [HState.touched, HState.complete, HState.init, Multiset.mem_bind, Addition.discs]

/-- **The coverage bridge** (PHASE1B-v2 §1.4): `c(init ⊕ W) = Σ_I instValue (fiber I W)` for uniform `W`. -/
theorem cR_complete_eq (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10)
    (W : Multiset Addition) (hW : AllUniform W) :
    (HState.init.complete W).cR = ∑ I, instValue (fiber I W) := by
  obtain ⟨W, rfl⟩ := allUniform_exists hW
  set σ := HState.init.complete (W.map Addition.uniform) with hσ
  set d : Inst → FTree → ℕ := fun I c => ((fiber I (W.map Addition.uniform)).map fun x => x c).toFinset.card
    with hd
  have hpad : ∀ I ∈ σ.touched, ∀ c, σ.padA I c = d I c := by
    intro I hI c
    obtain ⟨v, hv, hvI⟩ := (mem_touched_complete_init W I).1 hI
    rw [HState.padA, openedIn_complete_init, Set.ncard_coe_finset]
    refine max_eq_right (Finset.card_pos.2 ⟨v.2 c, mem_fiber_map_uniform.2 ⟨v, hv, hvI, rfl⟩⟩)
  have hzero : ∀ I ∉ σ.touched, ∏ c, (d I c : ℝ) / 2 ^ forsHeight = 0 := by
    intro I hI
    refine Finset.prod_eq_zero (i := ⟨0, by rw [hk]; norm_num⟩) (Finset.mem_univ _) ?_
    have : d I ⟨0, by rw [hk]; norm_num⟩ = 0 := by
      rw [hd, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht
      obtain ⟨v, hv, hvI, -⟩ := mem_fiber_map_uniform.1 ht
      exact hI ((mem_touched_complete_init W I).2 ⟨v, hv, hvI⟩)
    simp [this]
  have hsum : ∑ I ∈ σ.touched, ∏ c, (σ.padA I c : ℝ) / 2 ^ forsHeight =
      ∑ I, ∏ c, (d I c : ℝ) / 2 ^ forsHeight := by
    rw [Finset.sum_congr rfl fun I hI => Finset.prod_congr rfl fun c _ => by rw [hpad I hI c]]
    exact Finset.sum_subset (Finset.subset_univ _) fun I _ hI => hzero I hI
  rw [HState.cR, HState.coverC, hsum, nu, Security.HiddenDebt.spaceReal, digestBits_eq, hH, Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [instValue, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show ((2 : ℝ) ^ forsHeight) ^ forsTrees = 2 ^ 160 by rw [hk, ha]; norm_num]
  show ((2 : ℝ) ^ 28)⁻¹ * ((∏ c, (d I c : ℝ)) / 2 ^ 160) / (1 / 2 ^ 144) = (∏ c, (d I c : ℝ)) / 2 ^ 44
  generalize (∏ c, (d I c : ℝ)) = X
  rw [div_div_eq_mul_div, div_one, mul_div_assoc', div_mul_eq_mul_div, inv_mul_eq_div,
    div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-! ## Compound Poisson laws and their splitting -/

section Compound

omit [Params]

variable {α β : Type} [AddCommMonoid α] [AddCommMonoid β]

/-- The compound Poisson law: the sum of `N ∼ Pois(Λ)` independent copies of `μ`. -/
noncomputable def cpois (Λ : ℝ≥0) (μ : PMF α) : PMF α := (poisPMF Λ).bind fun n => iidSum n μ

theorem expect_cpois (Λ : ℝ≥0) (μ : PMF α) (g : α → ℝ≥0∞) :
    expect (cpois Λ μ) g = ∑' n, poisPMF Λ n * expect (iidSum n μ) g :=
  expect_bind _ _ _

theorem map_cpois (φ : α →+ β) (Λ : ℝ≥0) (μ : PMF α) : (cpois Λ μ).map φ = cpois Λ (μ.map φ) :=
  PMF.ext_expect fun g => by
    rw [expect_map, expect_cpois, expect_cpois]
    refine tsum_congr fun n => ?_
    rw [← map_iidSum, expect_map]

theorem expect_tsum {γ ι : Type} (μ : PMF γ) (f : ι → γ → ℝ≥0∞) :
    expect μ (fun a => ∑' i, f i a) = ∑' i, expect μ (f i) := by
  unfold expect
  simp_rw [← ENNReal.tsum_mul_left]
  exact tsum_comm

/-- **Binomial split**: if one draw from `ν` is a draw from `A` with probability `p` and from `B` with
probability `q`, then `n` independent draws are `i` draws from `A` and `j` from `B` with the binomial weights. -/
theorem expect_iidSum_mix (ν A B : PMF α) (p q : ℝ≥0∞)
    (hν : ∀ h, expect ν h = p * expect A h + q * expect B h) (n : ℕ) (g : α → ℝ≥0∞) :
    expect (iidSum n ν) g = ∑ x ∈ Finset.antidiagonal n, (n.choose x.1 : ℝ≥0∞) * (p ^ x.1 * q ^ x.2 *
      expect (iidSum x.1 A) fun a => expect (iidSum x.2 B) fun b => g (a + b)) := by
  induction n generalizing g with
  | zero => simp [iidSum_zero, expect_pure]
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j => p ^ i * q ^ j *
      expect (iidSum i A) fun a => expect (iidSum j B) fun b => g (a + b)), iidSum_succ, expect_conv, hν]
    simp only [ih, expect_finset_sum, expect_const_mul]
    refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [iidSum_succ, expect_conv]
      rw [expect_comm (iidSum x.1 A) B]
      simp only [add_left_comm]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.1 hx).symm]
      simp only [iidSum_succ, expect_conv, add_assoc]
      ring

/-- The Poisson–binomial identity `Pois(Λ)(i + j) C(i + j, i) p^i q^j = Pois(pΛ)(i) Pois(qΛ)(j)`
for `p + q = 1`. -/
theorem poisPMF_split (Λ p q : ℝ≥0) (hpq : p + q = 1) (i j : ℕ) :
    poisPMF Λ (i + j) * (((i + j).choose i : ℝ≥0∞) * ((p : ℝ≥0∞) ^ i * (q : ℝ≥0∞) ^ j)) =
      poisPMF (p * Λ) i * poisPMF (q * Λ) j := by
  have hpq' : (p : ℝ) + q = 1 := by exact_mod_cast hpq
  have e1 : ((i + j).choose i : ℝ≥0∞) * ((p : ℝ≥0∞) ^ i * (q : ℝ≥0∞) ^ j) =
      ENNReal.ofReal (((i + j).choose i : ℝ) * ((p : ℝ) ^ i * (q : ℝ) ^ j)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal]
  rw [e1, poisPMF_apply, poisPMF_apply, poisPMF_apply, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hC : ((i + j).choose i : ℝ) = (i + j).factorial / (i.factorial * j.factorial) := by
    rw [_root_.eq_div_iff (by positivity), Nat.choose_symm_add, ← mul_assoc]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hexp :
      Real.exp (-(Λ : ℝ)) = Real.exp (-((p * Λ : ℝ≥0) : ℝ)) * Real.exp (-((q * Λ : ℝ≥0) : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    linear_combination (Λ : ℝ) * hpq'
  rw [hC, hexp]
  push_cast
  field_simp
  ring

theorem tsum_antidiagonal_eq (f : ℕ × ℕ → ℝ≥0∞) :
    ∑' n, ∑ x ∈ Finset.antidiagonal n, f x = ∑' i, ∑' j, f (i, j) := by
  rw [← tsum_prod,
    ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq (fun x : ℕ × ℕ => f (x.1, x.2)),
    tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [← Finset.tsum_subtype]
  rfl

/-- **Poisson splitting** of a two-component mixture: `Pois(Λ)` draws from `ν = p A + q B` are independent
`Pois(pΛ)` draws from `A` and `Pois(qΛ)` draws from `B`. -/
theorem cpois_mix (ν A B : PMF α) (Λ p q : ℝ≥0) (hpq : p + q = 1)
    (hν : ∀ h, expect ν h = p * expect A h + q * expect B h) :
    cpois Λ ν = conv (cpois (p * Λ) A) (cpois (q * Λ) B) :=
  PMF.ext_expect fun g => by
    have hL : ∀ n, poisPMF Λ n * expect (iidSum n ν) g = ∑ x ∈ Finset.antidiagonal n,
        poisPMF (p * Λ) x.1 * poisPMF (q * Λ) x.2 *
          expect (iidSum x.1 A) fun a => expect (iidSum x.2 B) fun b => g (a + b) := by
      intro n
      rw [expect_iidSum_mix ν A B p q hν, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain rfl := Finset.mem_antidiagonal.1 hx
      rw [← poisPMF_split Λ p q hpq]
      ring
    have hR : expect (conv (cpois (p * Λ) A) (cpois (q * Λ) B)) g = ∑' i, ∑' j,
        poisPMF (p * Λ) i * poisPMF (q * Λ) j *
          expect (iidSum i A) fun a => expect (iidSum j B) fun b => g (a + b) := by
      rw [expect_conv, expect_cpois]
      refine tsum_congr fun i => ?_
      simp only [expect_cpois, expect_tsum, expect_const_mul]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      ring
    rw [hR, expect_cpois]
    exact (tsum_congr hL).trans (tsum_antidiagonal_eq fun x => poisPMF (p * Λ) x.1 * poisPMF (q * Λ) x.2 *
      expect (iidSum x.1 A) fun a => expect (iidSum x.2 B) fun b => g (a + b))

end Compound

/-! ## Thinning over finitely many instances -/

section Thin

omit [Params]

variable {S : Type} [Fintype S] [Nonempty S]

omit [Nonempty S] in
theorem filterMap_const_none {γ : Type} (s : Multiset γ) : (s.filterMap fun _ => (none : Option S)) = 0 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih => rw [Multiset.filterMap_cons_none _ _ rfl, ih]

omit [Fintype S] [Nonempty S] in
theorem natCast_mul_inv (a b : ℕ) : ((a : ℝ≥0∞) * b)⁻¹ = (a : ℝ≥0∞)⁻¹ * (b : ℝ≥0∞)⁻¹ :=
  ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top b)) (Or.inl (ENNReal.natCast_ne_top a))

omit [Fintype S] [Nonempty S] in
theorem mix_arith (a b c X Y : ℝ≥0∞) (hb0 : b ≠ 0) (hbt : b ≠ ⊤) :
    a * c * (X + Y) = a * (c * X) + b * a * (b⁻¹ * c * Y) := by
  rw [show b * a * (b⁻¹ * c * Y) = (b * b⁻¹) * (a * c * Y) by ring, ENNReal.mul_inv_cancel hb0 hbt, one_mul]
  ring

/-- The part at instance `I` of a multiset of views. -/
def fibAt {m : ℕ} (I : Fin m) (W : Multiset (Fin m × S)) : Multiset S :=
  W.filterMap fun v => if v.1 = I then some v.2 else none

/-- `fibAt I` is additive. -/
def fibHom {m : ℕ} (I : Fin m) : Multiset (Fin m × S) →+ Multiset S where
  toFun := fibAt I
  map_zero' := Multiset.filterMap_zero _
  map_add' := Multiset.filterMap_add _

theorem fibAt_zero_split {k : ℕ} (x : Multiset S) (y : Multiset (Fin (k + 1) × S)) :
    fibAt (0 : Fin (k + 1 + 1)) (x.map (fun s => ((0 : Fin (k + 1 + 1)), s)) + y.map fun v => (v.1.succ, v.2)) =
      x := by
  simp [fibAt, Multiset.filterMap_add, Multiset.filterMap_map, Function.comp_def, Fin.succ_ne_zero,
    filterMap_const_none]

theorem fibAt_succ_split {k : ℕ} (j : Fin (k + 1)) (x : Multiset S) (y : Multiset (Fin (k + 1) × S)) :
    fibAt j.succ (x.map (fun s => ((0 : Fin (k + 1 + 1)), s)) + y.map fun v => (v.1.succ, v.2)) = fibAt j y := by
  simp [fibAt, Multiset.filterMap_add, Multiset.filterMap_map, Function.comp_def, (Fin.succ_ne_zero j).symm,
    filterMap_const_none]

/-- **Thinning**: `Pois(m λ)` uniform views on `m` instances are, instance by instance, independent `Pois(λ)`
uniform leaf tuples; so the law of `Σ_I f(W_I)` is `iidSum m` of the law of `f` of one instance. -/
theorem thin {α : Type} [AddCommMonoid α] (f : Multiset S → α) :
    ∀ (m : ℕ) [NeZero m] (lam : ℝ≥0) (F : α → ℝ≥0∞),
      expect (cpois (m * lam) ((unif (Fin m × S)).map fun v => {v})) (fun W => F (∑ I, f (fibAt I W))) =
        expect (iidSum m ((cpois lam ((unif S).map fun s => {s})).map f)) F := by
  intro m
  induction m with
  | zero => intro h; exact absurd rfl (NeZero.ne (0 : ℕ))
  | succ k ih =>
    intro _ lam F
    rcases k with _ | k
    · have hU : ((unif (Fin 1 × S)).map fun v => ({v} : Multiset _)).map (fibHom 0) =
          (unif S).map fun s => {s} := by
        rw [PMF.map_comp]
        refine PMF.ext_expect fun h => ?_
        rw [expect_map, expect_map, expect_unif, expect_unif, Fintype.sum_prod_type, Fin.sum_univ_one,
          Fintype.card_prod, Fintype.card_fin, one_mul]
        congr 1
      rw [iidSum_succ, iidSum_zero, conv_pure_zero, expect_map, Nat.cast_one, one_mul]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      rw [← hU, ← map_cpois, expect_map]
      rfl
    · have h0 : ((k + 1 + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
      set p : ℝ≥0 := ((k + 1 + 1 : ℕ) : ℝ≥0)⁻¹ with hp
      set q : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) * ((k + 1 + 1 : ℕ) : ℝ≥0)⁻¹ with hq
      have hpq : p + q = 1 := by
        have : 1 + ((k + 1 : ℕ) : ℝ≥0) = ((k + 1 + 1 : ℕ) : ℝ≥0) := by push_cast; ring
        calc p + q = (1 + ((k + 1 : ℕ) : ℝ≥0)) * ((k + 1 + 1 : ℕ) : ℝ≥0)⁻¹ := by rw [hp, hq]; ring
          _ = 1 := by rw [this, mul_inv_cancel₀ h0]
      have hν : ∀ h, expect ((unif (Fin (k + 1 + 1) × S)).map fun v => ({v} : Multiset _)) h =
          p * expect (((unif S).map fun s => ({s} : Multiset S)).map
            (Multiset.mapAddMonoidHom fun s => ((0 : Fin (k + 1 + 1)), s))) h +
          q * expect (((unif (Fin (k + 1) × S)).map fun v => ({v} : Multiset _)).map
            (Multiset.mapAddMonoidHom fun v => (v.1.succ, v.2))) h := by
        intro h
        simp only [expect_map, expect_unif, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin,
          Multiset.coe_mapAddMonoidHom, Multiset.map_singleton]
        rw [Fin.sum_univ_succ (n := k + 1)]
        simp only [Nat.cast_mul, natCast_mul_inv, hp, hq, ENNReal.coe_mul, ENNReal.coe_inv h0, ENNReal.coe_natCast]
        exact mix_arith _ _ _ _ _ (by positivity) (ENNReal.natCast_ne_top _)
      have hrp : p * (((k + 1 + 1 : ℕ) : ℝ≥0) * lam) = lam := inv_mul_cancel_left₀ h0 lam
      have hrq : q * (((k + 1 + 1 : ℕ) : ℝ≥0) * lam) = ((k + 1 : ℕ) : ℝ≥0) * lam := by
        rw [hq, mul_assoc, inv_mul_cancel_left₀ h0]
      rw [cpois_mix _ _ _ _ p q hpq hν, hrp, hrq, ← map_cpois, ← map_cpois, expect_conv, expect_map]
      simp only [expect_map, Multiset.coe_mapAddMonoidHom, Fin.sum_univ_succ (n := k + 1), fibAt_zero_split,
        fibAt_succ_split]
      have key : ∀ x, expect (cpois (((k + 1 : ℕ) : ℝ≥0) * lam) ((unif (Fin (k + 1) × S)).map fun v => {v}))
          (fun W => F (f x + ∑ I, f (fibAt I W))) =
            expect (iidSum (k + 1) ((cpois lam ((unif S).map fun s => {s})).map f)) fun a => F (f x + a) :=
        fun x => ih lam fun a => F (f x + a)
      simp only [key]
      rw [iidSum_succ (k + 1), expect_conv, expect_map]

end Thin

/-- **Poisson splitting** (PHASE2-v2 §2.2): under `T ∼ Pois(Λ)` uniform kept views, the instances are independent,
each with `Pois(Λ/L)` uniform leaf tuples, `L = 2^subtreeHeight`. -/
theorem poisViews_split (Λ : ℝ≥0) {α : Type} [AddCommMonoid α] (f : Multiset (FTree → FLeaf) → α)
    (F : α → ℝ≥0∞) :
    ∑' n, ENNReal.ofReal (Real.exp (-(Λ : ℝ)) * (Λ : ℝ) ^ n / n.factorial) *
        viewsAvg n (fun W => F (∑ I, f (fiber I W))) 0 =
      expect (iidSum (2 ^ subtreeHeight) ((instData (Λ / 2 ^ subtreeHeight)).map f)) F := by
  have hΛ : ((2 ^ subtreeHeight : ℕ) : ℝ≥0) * (Λ / 2 ^ subtreeHeight) = Λ := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hthin := thin (S := FTree → FLeaf) f (2 ^ subtreeHeight) (Λ / 2 ^ subtreeHeight) F
  rw [hΛ] at hthin
  have hU : (unif View).map (fun v => ({Addition.uniform v} : Multiset Addition)) =
      ((unif View).map fun v => ({v} : Multiset View)).map (Multiset.mapAddMonoidHom Addition.uniform) := by
    rw [PMF.map_comp]
    congr 1
  simp only [← poisPMF_apply, viewsAvg_eq_expect, zero_add]
  rw [← expect_cpois, hU, ← map_cpois, expect_map]
  simp only [Multiset.coe_mapAddMonoidHom, fiber_map_uniform]
  exact hthin

end leanSphincs.V2
