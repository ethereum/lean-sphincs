module

public import Proof.V2.Front.RowDigest

@[expose] public section

/-!
# The sign row (P1A §3.7 with Errata 1 and 2)

A signing query on a fresh message `m` draws a uniform start `R0` and runs the signer's scan from it. Under the
posterior of the front end's game the scan sees, at each randomizer `R` it visits:
- a cached landed digest (`hit v`): the scan stops there and discloses `v` tagged `sel (m, R)`;
- a cached missed digest (`miss`): the scan goes on;
- an uncached digest: its output is an outside cell that the history leaves unread (`DigestPathInv`: no earlier
  query asked it and no earlier signature read it, as `m` is unsigned), so it is uniform given everything the scan
  read before it (`tsum_mul_outside`); it lands with probability `λ` with a uniform view (`unif_map_viewOf`), and
  otherwise the scan goes on.

So the ghost's successor has exactly the law `signLaw` (`kernelRow_sign_of`): the scan law `scanLaw` of the cache
from a uniform start, then the disclosure (`signK`).
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

set_option maxRecDepth 10000

/-! ## The scan's randomizers -/

theorem iterate_succRand (j : ℕ) (R : Randomness) : (succRand^[j]) R = R + (j : Randomness) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih, succRand_apply, Nat.cast_succ]
      ring

/-- The first `2^digestBits` randomizers of a scan are distinct. -/
theorem iterate_succRand_inj {i j : ℕ} (hi : i < 2 ^ digestBits) (hj : j < 2 ^ digestBits) (R : Randomness)
    (h : (succRand^[i]) R = (succRand^[j]) R) : i = j := by
  rw [iterate_succRand, iterate_succRand] at h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · apply walk_add_ne (R + (i : Randomness)) (j - i) (by omega) (by omega)
    rw [Nat.cast_sub hlt.le]
    linear_combination (-1 : Randomness) * h
  · apply walk_add_ne (R + (j : Randomness)) (i - j) (by omega) (by omega)
    rw [Nat.cast_sub hlt.le]
    linear_combination h

theorem digestShort_inj {P : PublicParameter} {root : Digest} {m : Message} {R R' : Randomness}
    (h : digestShort P root m R = digestShort P root m R') : R = R' :=
  (messageDigestInput_injective (congrArg Subtype.val h)).2.2.2

/-! ## Facts on the kept view -/

theorem landsOut_iff (h : HashOutput) : LandsOut h ↔ (viewOf h).isSome := by
  unfold viewOf instOpt LandsOut
  split_ifs with hl <;> simp [hl]

theorem viewOf_of_statusOf_hit {h : HashOutput} {v : View} (hs : statusOf h = .hit v) : viewOf h = some v := by
  unfold statusOf at hs
  cases hv : viewOf h with
  | none => rw [hv] at hs; cases hs
  | some w => rw [hv] at hs; cases hs; rfl

theorem viewOf_of_statusOf_miss {h : HashOutput} (hs : statusOf h = .miss) : viewOf h = none := by
  unfold statusOf at hs
  cases hv : viewOf h with
  | none => rfl
  | some w => rw [hv] at hs; cases hs

theorem expect_bern_eq (p : ℝ≥0∞) (hp : p ≤ 1) (f : Bool → ℝ≥0∞) :
    expect (bern p hp) f = p * f true + (1 - p) * f false := by
  unfold expect
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [bern, PMF.ofFintype_apply, ite_true, Bool.false_eq_true, ite_false]

theorem expect_ite_eq_map {α β : Type} (μ : PMF α) (F : α → β) (b : β) :
    expect μ (fun a => if F a = b then 1 else 0) = (μ.map F) b := by
  unfold expect
  rw [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases h : F a = b
  · simp [h]
  · simp [h, Ne.symm h]

/-- The uniform expectation of a function of the kept view. -/
theorem expect_unif_viewOf (ψ : Option View → ℝ≥0∞) :
    expect (unif HashOutput) (fun h => ψ (viewOf h)) =
      landE * expect (unif View) (fun v => ψ (some v)) + (1 - landE) * ψ none := by
  rw [← expect_map (unif HashOutput) viewOf ψ, unif_map_viewOf, expect_bind, expect_bern_eq]
  rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, expect_map, expect_pure]

/-! ## The signer's ghost along a scan -/

/-- The ghost of a signature on `m` whose scan stops at `R` with the digest output `h`. -/
noncomputable def stopGhost (σ : HState) (m : Message) (R : Randomness) (h : HashOutput) : HState :=
  match σ.cache m R with
  | .hit w => (σ.disclose ⟨w, .sel ⟨.real m R, w⟩⟩).markSigned m
  | _ =>
      match viewOf h with
      | some w => (σ.disclose ⟨w, .uniform⟩).markSigned m
      | none => σ.markSigned m

/-- The ghost of a signature on `m` from the start `R0` whose scan of `A` attempts reads the digest outputs
`out` (`ghostSign` at the sample's outputs). -/
noncomputable def scanGhost (σ : HState) (m : Message) (out : Randomness → HashOutput) (A : ℕ) (R0 : Randomness) :
    HState :=
  match scanFirst (fun R => LandsOut (out R)) A R0 with
  | none => σ.markSigned m
  | some R => stopGhost σ m R (out R)

theorem ghostSign_eq_scanGhost (s : World) (m : Message) (ω : Sample) (R0 : Randomness) :
    ghostSign s m ω R0 = scanGhost s.ghost m (ω.digestAt m) digestAttemptLimit R0 := rfl

theorem scanGhost_zero (σ : HState) (m : Message) (out : Randomness → HashOutput) (R0 : Randomness) :
    scanGhost σ m out 0 R0 = σ.markSigned m := rfl

theorem scanGhost_succ (σ : HState) (m : Message) (out : Randomness → HashOutput) (A : ℕ) (R0 : Randomness) :
    scanGhost σ m out (A + 1) R0 =
      if LandsOut (out R0) then stopGhost σ m R0 (out R0) else scanGhost σ m out A (succRand R0) := by
  unfold scanGhost
  rw [scanFirst]
  by_cases h : LandsOut (out R0)
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The ghost of a signature whose scan stops at an uncached randomizer whose output has the kept view `o`. -/
noncomputable def freshStop (σ : HState) (m : Message) : Option View → HState
  | some v => (σ.disclose ⟨v, .uniform⟩).markSigned m
  | none => σ.markSigned m

theorem stopGhost_of_fresh {σ : HState} {m : Message} {R : Randomness} (hst : σ.cache m R = .fresh)
    (h : HashOutput) : stopGhost σ m R h = freshStop σ m (viewOf h) := by
  unfold stopGhost
  rw [hst]
  cases viewOf h <;> rfl

/-- The disclosure at the end of the scan (the second half of `signLaw`). -/
noncomputable def signK (σ : HState) (m : Message) : ScanEnd → PMF HState
  | .sel R v => PMF.pure ((σ.disclose ⟨v, .sel ⟨.real m R, v⟩⟩).markSigned m)
  | .landed => (unif View).map fun v => (σ.disclose ⟨v, .uniform⟩).markSigned m
  | .exhausted => PMF.pure (σ.markSigned m)

theorem signLaw_eq (σ : HState) (m : Message) :
    signLaw σ m = (unif Randomness).bind fun R0 =>
      (scanLaw (σ.cache m) digestAttemptLimit R0).bind (signK σ m) := by
  unfold signLaw
  rw [PMF.bind_bind]
  congr 1

/-! ## One uncached randomizer of the scan -/

/-- The indicator that a digest output lands and that the scan stopped there gives `g`. -/
noncomputable def stopInd (σ : HState) (m : Message) (g : HState) (h : HashOutput) : ℝ≥0∞ :=
  if (viewOf h).isSome ∧ freshStop σ m (viewOf h) = g then 1 else 0

/-- The indicator that a digest output does not land. -/
noncomputable def missInd (h : HashOutput) : ℝ≥0∞ := if (viewOf h).isSome then 0 else 1

/-- The weight of the samples whose outside cell at `y` does not land. -/
noncomputable def passWeight (w : Sample → ℝ≥0∞) (y : Eager.ShortIn) (ω : Sample) : ℝ≥0∞ :=
  if LandsOut (ω.outside y) then 0 else w ω

theorem expect_stopInd (σ : HState) (m : Message) (g : HState) :
    expect (unif HashOutput) (stopInd σ m g) =
      landE * ((unif View).map fun v => (σ.disclose ⟨v, .uniform⟩).markSigned m) g := by
  have h := expect_unif_viewOf (fun o => if o.isSome ∧ freshStop σ m o = g then 1 else 0)
  show expect (unif HashOutput) (fun h => if (viewOf h).isSome ∧ freshStop σ m (viewOf h) = g then 1 else 0) = _
  rw [h]
  simp only [Option.isSome_some, Option.isSome_none, true_and, Bool.false_eq_true, false_and,
    ite_false, mul_zero, add_zero]
  rw [expect_ite_eq_map]
  rfl

theorem expect_missInd : expect (unif HashOutput) missInd = 1 - landE := by
  have h := expect_unif_viewOf (fun o => if o.isSome then 0 else 1)
  show expect (unif HashOutput) (fun h => if (viewOf h).isSome then 0 else 1) = _
  rw [h]
  simp only [Option.isSome_some, Option.isSome_none, ite_true, Bool.false_eq_true, ite_false,
    expect_const, mul_zero, zero_add, mul_one]

theorem tsum_passWeight (w : Sample → ℝ≥0∞) (y : Eager.ShortIn)
    (hw : ∀ u u' ω, w (ω.swapOutside y u u') = w ω) :
    ∑' ω, passWeight w y ω = (∑' ω, w ω) * (1 - landE) := by
  rw [← expect_missInd, ← tsum_mul_outside w y hw]
  refine tsum_congr fun ω => ?_
  unfold passWeight missInd
  rw [landsOut_iff]
  split_ifs <;> simp

/-! ## The scan under a weight (P1A §3.7) -/

/-- The digest outputs of `m` read from a sample's outside table, under the parameter `P` and the root `root`. -/
noncomputable def digestOuts (P : PublicParameter) (root : Digest) (m : Message) (ω : Sample) (R : Randomness) :
    HashOutput :=
  ω.outside (digestShort P root m R)

theorem tsum_ite_const_eq (w : Sample → ℝ≥0∞) (c g : HState) :
    ∑' ω, (if c = g then w ω else 0) = (∑' ω, w ω) * PMF.pure c g := by
  rw [PMF.pure_apply]
  by_cases hc : c = g
  · simp only [hc, ite_true, mul_one]
  · simp only [hc, ite_false, tsum_zero, Ne.symm hc, mul_zero]

/-- **The scan's law under a weight** (P1A §3.7). Let the weight `w` keep the swaps of the outside cell of every
uncached randomizer the scan may visit, and give every cached randomizer its cached status. Then the scan's ghost
has, under `w`, the law `scanLaw` of the cache followed by the disclosure `signK`. -/
theorem tsum_scanGhost (σ : HState) (m : Message) (P : PublicParameter) (root : Digest) :
    ∀ (A : ℕ) (R0 : Randomness) (w : Sample → ℝ≥0∞),
      (∀ i < A, ∀ j < A, (succRand^[i]) R0 = (succRand^[j]) R0 → i = j) →
      (∀ i < A, σ.cache m ((succRand^[i]) R0) = .fresh → ∀ u u' ω,
        w (ω.swapOutside (digestShort P root m ((succRand^[i]) R0)) u u') = w ω) →
      (∀ i < A, ∀ ω, w ω ≠ 0 → σ.cache m ((succRand^[i]) R0) = .fresh ∨
        σ.cache m ((succRand^[i]) R0) = statusOf (digestOuts P root m ω ((succRand^[i]) R0))) →
      ∀ g, ∑' ω, (if scanGhost σ m (digestOuts P root m ω) A R0 = g then w ω else 0) =
        (∑' ω, w ω) * ((scanLaw (σ.cache m) A R0).bind (signK σ m)) g := by
  intro A
  induction A with
  | zero =>
      intro R0 w _ _ _ g
      rw [show (∑' ω, if scanGhost σ m (digestOuts P root m ω) 0 R0 = g then w ω else 0) =
        ∑' ω, if σ.markSigned m = g then w ω else 0 from rfl, tsum_ite_const_eq, scanLaw, PMF.pure_bind]
      rfl
  | succ A ih =>
      intro R0 w hD hS hC g
      have hshift : ∀ i, (succRand^[i]) (succRand R0) = (succRand^[i + 1]) R0 := fun i =>
        (Function.iterate_succ_apply succRand i R0).symm
      have hD' : ∀ i < A, ∀ j < A, (succRand^[i]) (succRand R0) = (succRand^[j]) (succRand R0) → i = j :=
        fun i hi j hj h => by
          rw [hshift, hshift] at h
          have := hD (i + 1) (by omega) (j + 1) (by omega) h
          omega
      have hC0 := hC 0 (Nat.succ_pos _)
      simp only [Function.iterate_zero_apply] at hC0
      cases hst : σ.cache m R0 with
      | hit v =>
          have hlaw : scanLaw (σ.cache m) (A + 1) R0 = PMF.pure (.sel R0 v) := by rw [scanLaw, hst]
          rw [hlaw, PMF.pure_bind, signK, ← tsum_ite_const_eq]
          refine tsum_congr fun ω => ?_
          by_cases hw : w ω = 0
          · simp only [hw, ite_self]
          · have hs : statusOf (digestOuts P root m ω R0) = .hit v := by
              rcases hC0 ω hw with h | h
              · rw [hst] at h; cases h
              · rw [← h, hst]
            have hv := viewOf_of_statusOf_hit hs
            have hl : LandsOut (digestOuts P root m ω R0) := (landsOut_iff _).2 (by rw [hv]; rfl)
            have hG : scanGhost σ m (digestOuts P root m ω) (A + 1) R0 =
                (σ.disclose ⟨v, .sel ⟨.real m R0, v⟩⟩).markSigned m := by
              rw [scanGhost_succ, ite_eq_left hl]
              unfold stopGhost
              rw [hst]
            rw [hG]
      | miss =>
          have hlaw : scanLaw (σ.cache m) (A + 1) R0 = scanLaw (σ.cache m) A (succRand R0) := by
            rw [scanLaw, hst]
          rw [hlaw, ← ih (succRand R0) w hD' (fun i hi hf u u' ω => by
              rw [hshift] at hf ⊢
              exact hS (i + 1) (by omega) hf u u' ω)
            (fun i hi ω hw => by
              rw [hshift]
              exact hC (i + 1) (by omega) ω hw) g]
          refine tsum_congr fun ω => ?_
          by_cases hw : w ω = 0
          · simp only [hw, ite_self]
          · have hs : statusOf (digestOuts P root m ω R0) = .miss := by
              rcases hC0 ω hw with h | h
              · rw [hst] at h; cases h
              · rw [← h, hst]
            have hl : ¬ LandsOut (digestOuts P root m ω R0) := by
              rw [landsOut_iff, viewOf_of_statusOf_miss hs]
              exact Bool.false_ne_true
            rw [scanGhost_succ, ite_eq_right hl]
      | fresh =>
          have hw0 : ∀ u u' ω, w (ω.swapOutside (digestShort P root m R0) u u') = w ω := hS 0 (Nat.succ_pos _) hst
          have hne : ∀ i < A, digestShort P root m R0 ≠ digestShort P root m ((succRand^[i]) (succRand R0)) :=
            fun i hi h => by
              have h' := digestShort_inj h
              rw [hshift] at h'
              have := hD 0 (Nat.succ_pos _) (i + 1) (by omega) h'
              omega
          have ihw := ih (succRand R0) (passWeight w (digestShort P root m R0)) hD'
            (fun i hi hf u u' ω => by
              unfold passWeight
              rw [Sample.swapOutside_outside_ne _ u u' ω (hne i hi)]
              rw [hshift] at hf ⊢
              rw [hS (i + 1) (by omega) hf u u' ω])
            (fun i hi ω hw => by
              rw [hshift]
              refine hC (i + 1) (by omega) ω fun h => hw ?_
              unfold passWeight
              rw [h, ite_self]) g
          have hsplit : ∀ ω, (if scanGhost σ m (digestOuts P root m ω) (A + 1) R0 = g then w ω else 0) =
              w ω * stopInd σ m g (ω.outside (digestShort P root m R0)) +
                (if scanGhost σ m (digestOuts P root m ω) A (succRand R0) = g
                  then passWeight w (digestShort P root m R0) ω else 0) := by
            intro ω
            rw [scanGhost_succ]
            have hout : digestOuts P root m ω R0 = ω.outside (digestShort P root m R0) := rfl
            rw [hout]
            unfold stopInd passWeight
            by_cases hl : LandsOut (ω.outside (digestShort P root m R0))
            · have hl' := (landsOut_iff _).1 hl
              rw [ite_eq_left hl, ite_eq_left hl, ite_self, add_zero, stopGhost_of_fresh hst]
              by_cases hg : freshStop σ m (viewOf (ω.outside (digestShort P root m R0))) = g
              · have hz : (if (viewOf (ω.outside (digestShort P root m R0))).isSome ∧
                    freshStop σ m (viewOf (ω.outside (digestShort P root m R0))) = g
                    then (1 : ℝ≥0∞) else 0) = 1 :=
                  ite_eq_left ⟨hl', hg⟩
                rw [ite_eq_left hg, hz, mul_one]
              · have hz : (if (viewOf (ω.outside (digestShort P root m R0))).isSome ∧
                    freshStop σ m (viewOf (ω.outside (digestShort P root m R0))) = g
                    then (1 : ℝ≥0∞) else 0) = 0 :=
                  ite_eq_right fun h => hg h.2
                rw [ite_eq_right hg, hz, mul_zero]
            · have hl' : ¬ (viewOf (ω.outside (digestShort P root m R0))).isSome := fun h =>
                hl ((landsOut_iff _).2 h)
              have hz : (if (viewOf (ω.outside (digestShort P root m R0))).isSome ∧
                  freshStop σ m (viewOf (ω.outside (digestShort P root m R0))) = g
                  then (1 : ℝ≥0∞) else 0) = 0 :=
                ite_eq_right fun h => hl' h.1
              rw [ite_eq_right hl, ite_eq_right hl, hz, mul_zero, zero_add]
          have hR : ((scanLaw (σ.cache m) (A + 1) R0).bind (signK σ m)) g =
              landE * ((unif View).map fun v => (σ.disclose ⟨v, .uniform⟩).markSigned m) g +
                (1 - landE) * ((scanLaw (σ.cache m) A (succRand R0)).bind (signK σ m)) g := by
            rw [scanLaw, hst, PMF.bind_bind, bern_bind_apply, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
              PMF.pure_bind]
            rfl
          calc ∑' ω, (if scanGhost σ m (digestOuts P root m ω) (A + 1) R0 = g then w ω else 0)
              = ∑' ω, (w ω * stopInd σ m g (ω.outside (digestShort P root m R0)) +
                  (if scanGhost σ m (digestOuts P root m ω) A (succRand R0) = g
                    then passWeight w (digestShort P root m R0) ω else 0)) := tsum_congr hsplit
            _ = (∑' ω, w ω * stopInd σ m g (ω.outside (digestShort P root m R0))) +
                  ∑' ω, (if scanGhost σ m (digestOuts P root m ω) A (succRand R0) = g
                    then passWeight w (digestShort P root m R0) ω else 0) := tsum_add
            _ = (∑' ω, w ω) * (landE * ((unif View).map fun v => (σ.disclose ⟨v, .uniform⟩).markSigned m) g) +
                  (∑' ω, w ω) * (1 - landE) * ((scanLaw (σ.cache m) A (succRand R0)).bind (signK σ m)) g := by
                rw [tsum_mul_outside w _ hw0, expect_stopInd, ihw, tsum_passWeight w _ hw0]
            _ = _ := by rw [hR]; ring

/-! ## The sign row -/

/-- A fresh sign step is a live signing query on a message neither signed nor asked before, at a key without
counter failure. -/
theorem classify_eq_sign {s : World} {a : Act} {m : Message} (hc : classify s a = .sign m) :
    mass s ≠ 0 ∧ a = .sign m ∧ s.Live (.sign m) ∧ classifyCore s (.sign m) = .sign m ∧
      ∃ v, virtOf s.hist = some v ∧ ¬ v.Bad₀ ∧ m ∉ s.ghost.signed ∧ prevSign m s.hist = none := by
  unfold classify at hc
  by_cases h : mass s = 0 ∨ ¬ s.Live a
  · rw [ite_eq_left h] at hc
    cases a <;> exact absurd hc (by simp [byCost])
  rw [ite_eq_right h] at hc
  push Not at h
  obtain ⟨h0, hL⟩ := h
  cases a with
  | hash y =>
      cases hv : virtOf s.hist with
      | none => simp only [classifyCore, hv] at hc; cases hc
      | some v =>
          simp only [classifyCore, hv] at hc
          by_cases hbad : v.Bad₀ ∨ s.Asked y
          · rw [ite_eq_left hbad] at hc; cases hc
          · rw [ite_eq_right hbad] at hc
            cases hk : classifyHash v s y <;> simp only [hk, HashClass.toStep] at hc <;> cases hc
  | sign m' =>
      have hc' := hc
      cases hv : virtOf s.hist with
      | none => simp only [classifyCore, hv] at hc; cases hc
      | some v =>
          simp only [classifyCore, hv] at hc
          by_cases hbad : v.Bad₀ ∨ m' ∈ s.ghost.signed ∨ (prevSign m' s.hist).isSome
          · rw [ite_eq_left hbad] at hc; cases hc
          · rw [ite_eq_right hbad] at hc
            cases hc
            obtain ⟨hb1, hb2⟩ := not_or.1 hbad
            obtain ⟨hb2, hb3⟩ := not_or.1 hb2
            exact ⟨h0, rfl, hL, hc', v, rfl, hb1, hb2, Option.not_isSome_iff_eq_none.1 hb3⟩
  | keygen => cases hc
  | draw n => cases hc
  | halt b => cases hc

/-- **The posterior law of a signature's ghost from a start** (P1A §3.7): the scan law of the cache, then the
disclosure. -/
theorem post_map_ghostSign (s : World) (h0 : mass s ≠ 0) (m : Message) (v : Virt) (hv : virtOf s.hist = some v)
    (hbad : ¬ v.Bad₀) (hm : m ∉ s.ghost.signed) (R0 : Randomness) :
    (s.post h0).map (fun ω => ghostSign s m ω R0) =
      (scanLaw (s.ghost.cache m) digestAttemptLimit R0).bind (signK s.ghost m) := by
  have hfacts : ∀ ω, weight s ω ≠ 0 → ω.parameter = v.parameter ∧ ω.data = v.data ∧ DigestPathInv ω s :=
    fun ω hw => by
      have hvirt := virt_eq_of_weight_ne_zero hv hw
      exact ⟨by rw [← hvirt]; rfl, by rw [← hvirt]; rfl, DigestPathInv.of_weight hw (by rw [hvirt]; exact hbad)⟩
  have hdig : ∀ ω, weight s ω ≠ 0 → ∀ R,
      ω.digestAt m R = ω.outside (digestShort v.parameter v.data.root m R) :=
    fun ω hw R => by
      obtain ⟨hP, hD, -⟩ := hfacts ω hw
      unfold Sample.digestAt
      rw [hP, hD, Sample.answerFn_digestInput]
  have hU : ∀ R, s.ghost.cache m R = .fresh → ∀ ω, weight s ω ≠ 0 →
      OutsideUnread ω s.hist (digestShort v.parameter v.data.root m R).1 := fun R hf ω hw => by
    obtain ⟨hP, hD, hI⟩ := hfacts ω hw
    refine ⟨fun key c => encodeInput_ne_digestInput _ _ _ _ _ _ _ _, fun e he => ?_⟩
    obtain ⟨a, x⟩ := e
    cases a with
    | hash z =>
        intro hz
        have hask : s.Asked (messageDigestInput ω.parameter ω.data.root m R) := by
          rw [hP, hD]
          exact ⟨_, he, by rw [hz]; rfl⟩
        rcases hI.asked m R hask with h | h
        · exact hm h
        · exact h hf
    | sign m' =>
        obtain ⟨R0', sig⟩ := x
        intro R' _ heq
        rw [hP, hD] at heq
        obtain ⟨-, -, hmm, -⟩ := messageDigestInput_injective heq
        exact hm (hmm ▸ hI.signed m' (R0', sig) he)
    | _ => trivial
  refine post_map_eq_of_tsum s h0 _ _ fun g => ?_
  have hsum : ∑' ω, (if ghostSign s m ω R0 = g then weight s ω else 0) =
      ∑' ω, (if scanGhost s.ghost m (digestOuts v.parameter v.data.root m ω)
        digestAttemptLimit R0 = g then weight s ω else 0) := by
    refine tsum_congr fun ω => ?_
    by_cases hw : weight s ω = 0
    · simp only [hw, ite_self]
    · rw [ghostSign_eq_scanGhost]
      have hf : ω.digestAt m = digestOuts v.parameter v.data.root m ω := funext (hdig ω hw)
      rw [hf]
  rw [hsum, mass]
  refine tsum_scanGhost s.ghost m v.parameter v.data.root digestAttemptLimit R0 (weight s)
    (fun i hi j hj h => iterate_succRand_inj (hi.trans digestAttemptLimit_lt) (hj.trans digestAttemptLimit_lt) R0 h)
    (fun i _ hf u u' ω => weight_swapOutside_of s _ (hU _ hf) u u' ω)
    (fun i _ ω hw => ?_) g
  have h := (DigestPathInv.of_weight hw (by rw [virt_eq_of_weight_ne_zero hv hw]; exact hbad)).cache m
    ((succRand^[i]) R0)
  rw [hdig ω hw] at h
  exact h

/-- **Sign row** (P1A §3.7 with Errata 1 and 2): at a signing query on a fresh message the projected kernel is
exactly `signLaw`. -/
theorem kernelRow_sign_of (s : World) (a : Act) (m : Message) (hc : classify s a = .sign m) :
    KernelRow s.ghost (.sign m) ((s.step a).map World.ghost) := by
  obtain ⟨h0, rfl, hL, hcore, v, hv, hbad, hm, hprev⟩ := classify_eq_sign hc
  refine ⟨hm, ?_⟩
  have hnt : ¬ (classifyCore s (.sign m)).Trivial := by
    rw [hcore]
    simp [StepClass.Trivial]
  have hinner : ∀ ω, ((s.ansAt ω (.sign m)).map (s.extend (.sign m) ω)).map World.ghost =
      (unif Randomness).bind fun R0 => PMF.pure (ghostSign s m ω R0) := by
    intro ω
    rw [PMF.map_comp]
    have hans : s.ansAt ω (.sign m) = ω.signAns m := by
      simp only [World.ansAt, hprev]
      rfl
    rw [hans]
    unfold Sample.signAns
    refine (PMF.map_bind ..).trans (congrArg (PMF.bind (unif Randomness)) (funext fun R0 => ?_))
    have hfun : (World.ghost ∘ s.extend (.sign m) ω) ∘ (fun sig => (R0, sig)) = fun _ => ghostSign s m ω R0 := by
      funext sig
      change ghostNext s (.sign m) ω (R0, sig) = ghostSign s m ω R0
      unfold ghostNext
      rw [ite_eq_right hnt]
    exact (PMF.map_comp ..).trans ((congrArg (fun f => PMF.map f (ω.signAt m R0)) hfun).trans (PMF.map_const _ _))
  unfold World.step
  rw [dite_eq_right h0, ite_eq_left hL, PMF.map_bind]
  simp only [hinner]
  rw [PMF.bind_comm, signLaw_eq]
  congr 1
  funext R0
  exact post_map_ghostSign s h0 m v hv hbad hm R0

end leanSphincs.V2
