module

public import Proof.V2.Front.Eager
public import Proof.V2.Front.CounterFail
public import Proof.LazyRun.PreparedRun
public import Proof.Signing.Searches

@[expose] public section

/-!
# The counter failure bad₀ (PHASE1A-errata Erratum 2; PHASE1B-v2 §8.1; PLAN-FRONTEND §F1, G3–G4)

`prior_bad₀_le`: under `prior`, some key on the path of an index has no valid counter among its `2^32` with
probability at most `ε_ctr = 2^29 (1 − 2^-10.7476)^(2^32)`. It is the union bound over the at most `2^29` keys on
the paths (`card_keyAt_le`) of the per-key failure law `prior_prepared_none_le`: a key's `2^32` encoding inputs are
distinct (`Completeness.encodeInput_inj`) short inputs off the structural cache and the hidden rows, so the sample
answers them from independent uniform cells of the outside table, each rejected with probability `failMass`
(`failMass_le`: at most `1 − 2^-10.7476`).
-/

open ENNReal Finset

namespace leanSphincs.V2

variable [Params]

set_option maxRecDepth 10000

attribute [local instance] Classical.propDecidable

open Security Security.HiddenGraph Security.HiddenBridge Completeness TargetSum

/-! ## The sample's answers at encoding inputs -/

theorem keyMessages_length (data : GraphView.PublicData) (key : Concrete.OtsKey) :
    (keyMessages data key).length = hashBytes := by
  unfold keyMessages GraphView.PublicData.keyMessage
  split <;> exact bytesLE_length _ _

theorem encodeInput_isShort (P : PublicParameter) (key : Concrete.OtsKey) (msg : HashInput)
    (hmsg : msg.length = hashBytes) (t : ℕ) : Short.IsShort (encodeInput P key.1 key.2.1 key.2.2 msg t) := by
  have h := Signing.encodeInput_length P key.1 key.2.1 key.2.2 msg hmsg t
  unfold Short.IsShort Short.bound
  rw [hashBytes_eq, numChains_eq]
  omega

/-- The outside table's answer at an input (`0` at long inputs, which the table does not cover). -/
noncomputable def outsideAt (T : Eager.Table) (y : HashInput) : HashOutput :=
  if h : Short.IsShort y then T ⟨y, h⟩ else 0

/-- An encoding input is no hidden row, no pair row and no structural input: the sample answers it from the outside
table. -/
theorem Sample.answerFn_encodeInput (ω : Sample) (P : PublicParameter) (key : Concrete.OtsKey) (msg : HashInput)
    (t : ℕ) : ω.answerFn (encodeInput P key.1 key.2.1 key.2.2 msg t) =
      outsideAt ω.outside (encodeInput P key.1 key.2.1 key.2.2 msg t) := by
  have hparse : parse ω.parameter candidateActive (encodeInput P key.1 key.2.1 key.2.2 msg t) = none := by
    cases hp : parse ω.parameter candidateActive (encodeInput P key.1 key.2.1 key.2.2 msg t) with
    | none => rfl
    | some query =>
        obtain ⟨heq, -⟩ := (parse_some_iff _ _ _ query).mp hp
        exact (ForsPotential.encoding_not_graph _ _ query.1.position _ _ key.1 key.2.1 key.2.2 heq).elim
  have hpair : pairRow ω.parameter (pairLabel ω.remaining) (encodeInput P key.1 key.2.1 key.2.2 msg t) = none := by
    unfold pairRow
    rw [dite_eq_right]
    rintro ⟨x, hx⟩
    exact ForsPotential.encoding_not_graph _ _ (pairPosition x.1 x.2.1 x.2.2.1) _ _ key.1 key.2.1 key.2.2 hx.symm
  have hcache : structCache (splitMaterial ω.keyOutput ω.highs ω.remaining ω.fixed)
      (splitAnswers ω.highs ω.remaining ω.fixed) (encodeInput P key.1 key.2.1 key.2.2 msg t) = none :=
    programGraphCache_empty_none _ _ _ _ _ _ fun position _ =>
      ForsPotential.encoding_not_graph _ _ position _ _ key.1 key.2.1 key.2.2
  unfold Sample.answerFn HiddenGraph.answer
  rw [hparse]
  simp only [Option.elim]
  rw [HiddenRows.pairAnswer_of_pair_none _ _ _ hpair]
  simp only [Option.getD_none, outsideFn, Eager.extend]
  rw [hcache, Option.getD_none]
  rfl

/-! ## The per-key failure law -/

theorem firstSome_eq_none_iff {β : Type} (g : ℕ → Option β) :
    ∀ (n t : ℕ), firstSome g n t = none ↔ ∀ c, t ≤ c → c < t + n → g c = none
  | 0, t => by simp only [firstSome, true_iff]; intro c h1 h2; omega
  | n + 1, t => by
      simp only [firstSome]
      cases hg : g t with
      | some b =>
          simp only [reduceCtorEq, false_iff, not_forall]
          exact ⟨t, le_rfl, by omega, by rw [hg]; exact Option.some_ne_none b⟩
      | none =>
          rw [firstSome_eq_none_iff g n (t + 1)]
          constructor
          · intro h c h1 h2
            rcases Nat.eq_or_lt_of_le h1 with rfl | h1
            · exact hg
            · exact h c h1 (by omega)
          · intro h c h1 h2
            exact h c (by omega) (by omega)

theorem prepared_eq_none_iff (ω : Sample) (key : Concrete.OtsKey) :
    ω.prepared key = none ↔ ∀ c < encodingAttemptLimit,
      decodeOutput (outsideAt ω.outside
        (encodeInput ω.parameter key.1 key.2.1 key.2.2 (keyMessages ω.data key) c)) = none := by
  unfold Sample.prepared
  rw [Option.map_eq_none_iff, firstSome_eq_none_iff]
  simp only [zero_le, zero_add, true_implies]
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  rw [ω.answerFn_encodeInput]

/-- The expectation of an indicator under the uniform law is the share of the points where it holds. -/
theorem expect_unif_indicator {β : Type} [Fintype β] [Nonempty β] (p : β → Prop) [DecidablePred p] :
    expect (unif β) (fun b => if p b then 1 else 0) =
      ((Finset.univ.filter p).card : ℝ≥0∞) / (Fintype.card β : ℝ≥0∞) := by
  unfold expect unif
  rw [tsum_fintype]
  simp only [PMF.ofFintype_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **Independent cells of a uniform table**: at `n` distinct points, a uniform function avoids a set of answers
everywhere with probability the set's complement share to the power `n`. -/
theorem expect_unif_fun_all_none {α : Type} [Fintype α] [DecidableEq α] (x : ℕ → α) (n : ℕ)
    (hx : ∀ c c', c < n → c' < n → x c = x c' → c = c') :
    expect (unif (α → HashOutput)) (fun T => if ∀ c < n, decodeOutput (T (x c)) = none then 1 else 0) =
      failMass (fun out => decodeOutput out) ^ n := by
  set Rej := Finset.univ.filter fun u : HashOutput => decodeOutput u = none
  set S := (Finset.range n).image x
  have hS : S.card = n := by
    rw [Finset.card_image_of_injOn fun c hc c' hc' h =>
      hx c c' (Finset.mem_range.1 hc) (Finset.mem_range.1 hc') h, Finset.card_range]
  have hfilter : (Finset.univ.filter fun T : α → HashOutput => ∀ c < n, decodeOutput (T (x c)) = none) =
      Fintype.piFinset fun a => if a ∈ S then Rej else Finset.univ := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h a
      split_ifs with ha
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h c (Finset.mem_range.1 hc)⟩
      · exact Finset.mem_univ _
    · intro h c hc
      have := h (x c)
      rw [ite_eq_left (Finset.mem_image.2 ⟨c, Finset.mem_range.2 hc, rfl⟩)] at this
      exact (Finset.mem_filter.1 this).2
  have hK : n ≤ Fintype.card α := hS ▸ Finset.card_le_univ S
  set M := Fintype.card HashOutput
  have hcard : (Fintype.piFinset fun a => if a ∈ S then Rej else Finset.univ).card =
      Rej.card ^ n * M ^ (Fintype.card α - n) := by
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.card_univ]
    have h1 : (Finset.univ.filter fun a : α => a ∈ S) = S := by ext a; simp
    have h2 : (Finset.univ.filter fun a : α => a ∉ S).card = Fintype.card α - n := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), h1, hS, Finset.card_univ]
    rw [h1, hS, h2]
  rw [expect_unif_indicator (β := α → HashOutput) (fun T => ∀ c < n, decodeOutput (T (x c)) = none), hfilter, hcard,
    Fintype.card_fun, failMass]
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hMt : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [show Fintype.card α = n + (Fintype.card α - n) by omega, pow_add]
  push_cast
  rw [Nat.add_sub_cancel_left, ENNReal.mul_div_mul_right _ _ (pow_ne_zero _ hM0) (ENNReal.pow_ne_top hMt),
    div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

/-- `expect_unif_fun_all_none` for the outside table at `n` distinct short inputs. -/
theorem expect_outsideAt_all_none (y : ℕ → HashInput) (n : ℕ) (hy : ∀ c, Short.IsShort (y c))
    (hinj : ∀ c c', c < n → c' < n → y c = y c' → c = c') :
    expect (unif Eager.Table) (fun T => if ∀ c < n, decodeOutput (outsideAt T (y c)) = none then 1 else 0) =
      failMass (fun out => decodeOutput out) ^ n := by
  have h : ∀ (T : Eager.Table) c, outsideAt T (y c) = T ⟨y c, hy c⟩ := fun T c => dite_eq_left (hy c)
  simp only [h]
  have := expect_unif_fun_all_none (fun c => (⟨y c, hy c⟩ : Eager.ShortIn)) n
    fun c c' hc hc' hcc => hinj c c' hc hc' (congrArg Subtype.val hcc)
  convert this using 3

/-- The failure indicator of one key's counter search, as a function of the sample's structural parts and the
outside table. -/
noncomputable def failInd (key : Concrete.OtsKey) (keyOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs) (T : Eager.Table) : ℝ≥0∞ :=
  if ∀ c < encodingAttemptLimit, decodeOutput (outsideAt T (encodeInput (truncateHash keyOutput) key.1 key.2.1
      key.2.2 (keyMessages (GraphView.publicData (Assembly.labelsOf (splitMaterial keyOutput highs remaining fixed)
        (splitAnswers highs remaining fixed))) key) c)) = none then 1 else 0

/-- **The per-key counter failure** (PLAN-FRONTEND G4; the eager form of `ForsPotential.prep_fail_le`): under
`prior`, all `2^32` counters of one key are rejected with probability `failMass ^ 2^32`. The key's encoding
inputs depend on the sample's structural parts only and are answered by distinct cells of the outside table. -/
theorem prior_prepared_none_le (key : Concrete.OtsKey) :
    expect prior (fun ω => if ω.prepared key = none then 1 else 0) ≤
      failMass (fun out => decodeOutput out) ^ encodingAttemptLimit := by
  have hF : ∀ ω : Sample, (if ω.prepared key = none then (1 : ℝ≥0∞) else 0) =
      failInd key ω.keyOutput ω.fixed ω.highs ω.remaining ω.outside :=
    fun ω => if_congr (prepared_eq_none_iff ω key) rfl rfl
  simp_rw [hF]
  unfold prior
  simp only [expect_bind, expect_map, expect_const]
  refine expect_le_const _ fun keyOutput => expect_le_const _ fun fixed => expect_le_const _ fun highs =>
    expect_le_const _ fun remaining => le_of_eq ?_
  unfold failInd
  convert expect_outsideAt_all_none
    (fun c => encodeInput (truncateHash keyOutput) key.1 key.2.1 key.2.2
      (keyMessages (GraphView.publicData (Assembly.labelsOf (splitMaterial keyOutput highs remaining fixed)
        (splitAnswers highs remaining fixed))) key) c) encodingAttemptLimit
    (fun c => encodeInput_isShort _ key _ (keyMessages_length _ _) c)
    (fun c c' hc hc' h => encodeInput_inj _ _ _ _ _ hc hc' h) using 3

private theorem expect_sum_eq_sum_expect {α ι : Type} (μ : PMF α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    expect μ (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expect μ (f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using expect_const μ 0
  | cons i s hi ih => simp only [Finset.sum_cons]; rw [expect_add, ih]

/-- **bad₀ is rare** (PHASE1A-errata Erratum 2; PHASE1B-v2 §8.1; PLAN-FRONTEND G3, G4). -/
theorem prior_bad₀_le (hH : totalHeight = 28) :
    expect prior (fun ω => if ω.virt.Bad₀ then 1 else 0) ≤ ENNReal.ofReal epsCtr := by
  set K := Finset.univ.image fun p : Index × Layer => Concrete.keyAt p.1 p.2
  have hpt : ∀ ω : Sample,
      (if ω.virt.Bad₀ then (1 : ℝ≥0∞) else 0) ≤ ∑ key ∈ K, if ω.prepared key = none then 1 else 0 := by
    intro ω
    split_ifs with h
    · obtain ⟨i, lay, hi⟩ := h
      have hmem : Concrete.keyAt i lay ∈ K := Finset.mem_image.2 ⟨(i, lay), Finset.mem_univ _, rfl⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun key => if ω.prepared key = none then (1 : ℝ≥0∞) else 0)
        (fun _ _ => zero_le) hmem)
      have : ω.prepared (Concrete.keyAt i lay) = none := hi
      simp [this]
    · exact zero_le
  calc expect prior (fun ω => if ω.virt.Bad₀ then 1 else 0)
      ≤ expect prior (fun ω => ∑ key ∈ K, if ω.prepared key = none then 1 else 0) := expect_mono _ hpt
    _ = ∑ key ∈ K, expect prior (fun ω => if ω.prepared key = none then 1 else 0) := expect_sum_eq_sum_expect _ _ _
    _ ≤ ∑ _key ∈ K, ENNReal.ofReal ((1 - ctrRate) ^ (2 ^ 32 : ℕ)) :=
        Finset.sum_le_sum fun key _ => (prior_prepared_none_le key).trans failMass_pow_le
    _ = (K.card : ℝ≥0∞) * ENNReal.ofReal ((1 - ctrRate) ^ (2 ^ 32 : ℕ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ 29 : ℝ≥0∞) * ENNReal.ofReal ((1 - ctrRate) ^ (2 ^ 32 : ℕ)) := by
        gcongr
        exact_mod_cast card_keyAt_le hH
    _ = ENNReal.ofReal epsCtr := by
        rw [epsCtr_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (sub_nonneg.2 ctrRate_le_one),
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2) 29, ENNReal.ofReal_ofNat]

end leanSphincs.V2
