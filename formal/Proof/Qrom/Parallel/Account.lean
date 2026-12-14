module

public import Proof.Qrom.Assembly.RequestStep
public import Proof.Qrom.Assembly.ReservePlay

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Parallel

open Assembly Assembly.Staged
open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Graph TargetAssignment _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid leanSphincs.Quantum.Fibers
open leanSphincs.Quantum.Selection (xorTable)
open scoped ENNReal Classical

attribute [local instance] storeDec

variable (p : Profile) (P : Word) (w : @World p.params) (H : Digests)
  (v step : ℝ≥0∞) {A E : QReg} (e : A ≃ U × E) (ρ : SubState (A × (@Trial.Rt p.params).D))
  (j j' : @Journal p.params) (r : @Page p.params) (q s : ℕ)

/-- The scalar account with an arbitrary verifier coefficient `v` and per-request
allowance `step`. The bank, rate, validity and the fixed amplitude are unchanged. -/
noncomputable def accountWith : Cut.Account (@Trial.Rt p.params).D (@Journal p.params) :=
  letI := p.params
  { valid := fun j l t _ _ ρ ↦
      Journal.Fits (pageValid p P w H) (pageReply p P w) j l t ∧ Stable p P w H j ρ
    bank := fun j s ρ ↦ Cut.predicted (event p P w H j) j.seen s ρ
    rate := fun j s ↦ Cut.forecast (fun d ↦ 6 * rateH d) j.seen s
    verify := v
    fixed := (2^44)⁻¹
    step := step }

/-- The original scalar account is the instance at its original parameters. -/
theorem account_eq : account p P w H = accountWith p P w H (2^12) (2^57)⁻¹ := rfl

theorem bound_with {B : QReg} (h : @Journal p.params) (σ : SubState (B × (@Trial.Rt p.params).D)) :
    (accountWith p P w H v step).bound h q s σ =
      letI := p.params
      Cut.reserve (Cut.predicted (event p P w H h) h.seen s σ)
        (Cut.forecast (fun d ↦ 6 * rateH d) h.seen s * Cut.wt σ) (Cut.wt σ) (v + q)
        ((2^44)⁻¹ + s * step) := rfl

/-- Raising the verifier coefficient raises the bound. -/
theorem bound_with_mono {v' : ℝ≥0∞} (hv : v ≤ v') {B : QReg} (h : @Journal p.params)
    (σ : SubState (B × (@Trial.Rt p.params).D)) :
    (accountWith p P w H v step).bound h q s σ ≤ (accountWith p P w H v' step).bound h q s σ :=
  Cut.reserve_mono le_rfl le_rfl le_rfl (add_le_add hv le_rfl) le_rfl

variable (m : Req) (u : Word)
  (k : Resp → SubState ((U × E) × (@Trial.Rt p.params).D) → ℝ≥0∞) (hk : ∀ a, Cut.Payoff (k a))

include hk in
/-- `RequestReserve.fresh_reserve` for every verifier coefficient and allowance. -/
theorem fresh_with (hc : letI := p.params; Commit.Committed (parameter p P w)
      (trialData p P w) (xorTable H))
    (hf : Trial.readyScan p P w m u ρ)
    (h : letI := p.params; ∀ r : Page, r.msg = m → r.word = u → pageValid p P w H r →
      residual p P w e m u ρ k r.scan ^ (2⁻¹ : ℝ) ≤
        (accountWith p P w H v step).bound (j.push r) q s (Trial.scanned p P w m u ρ r.scan)) :
    letI := p.params
    (∑' a, k a ((Cut.request Trial.Rt w (issue p P w) m E e u).post ρ a)) ^ (2⁻¹ : ℝ) ≤
      (accountWith p P w H v step).bound j q (s+1) ρ := by
  let _ := p.params
  rw [residual_sum _ _ _ _ _ _ _ _ hk]
  have hn := List.Nodup.of_map _ (Trial.cells_nodup p P w m u)
  refine Cut.reserve_trajectory (hit := digestLands) (view := outputKept) fibers_landedHit hn
    (monotone_bank p P w H ρ j) monotone_rate (d := j.seen) (n := s) ?_
  intro tr
  by_cases ht : Trial.prob p u tr = 0
  · have hz := residual_le p P w e m u ρ k hk tr
    rw [Trial.scan_weight _ _ _ _ _ _ hf, ht, zero_mul] at hz
    rw [nonpos_iff_eq_zero.mp hz, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le
  obtain ⟨b,hb⟩ := make_page p P w H hc m u tr (prob_support p u tr ht)
  let r : Page := ⟨m,u,tr,b⟩
  refine (h r rfl rfl hb).trans ?_
  change Cut.reserve (Cut.predicted (event p P w H (j.push r)) (j.push r).seen s _)
    (Cut.forecast (fun d ↦ 6 * rateH d) (j.push r).seen s * _) _ _ _ ≤ _
  rw [Journal.seen_push]
  have hw := Trial.scan_weight p P w m u ρ hf tr
  refine Cut.reserve_mono (scanned_fresh p P w H j r ρ _ _ hf) ?_ hw.le le_rfl ?_
  · rw [hw, mul_left_comm]
    exact le_rfl
  · exact add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.mpr (Nat.le_succ s)) _)

include hk in
/-- `RequestReserve.repeat_reserve` for every verifier coefficient and allowance. -/
theorem repeat_with (hr : letI := p.params; r ∈ j.pages)
    (hs : letI := p.params; r.Sound (limit p)) (hi : Stable p P w H j ρ)
    (h : letI := p.params; residual p P w e r.msg r.word ρ k r.scan ^ (2⁻¹ : ℝ) ≤
      (accountWith p P w H v step).bound j q s (Trial.scanned p P w r.msg r.word ρ r.scan)) :
    letI := p.params
    (∑' a, k a ((Cut.request Trial.Rt w (issue p P w) r.msg E e r.word).post ρ a)) ^ (2⁻¹ : ℝ) ≤
      (accountWith p P w H v step).bound j q (s+1) ρ := by
  let _ := p.params
  obtain ⟨g,hg⟩ := hs.1
  have hrep := hi.reads r hr
  rw [hg] at hrep
  have ho (tr) (ht : tr ≠ r.scan) : residual p P w e r.msg r.word ρ k tr = 0 := by
    rw [hg] at ht
    have he := Trial.scanned_fixed p P w r.msg r.word ρ g hrep tr ht
    refine nonpos_iff_eq_zero.mp ((residual_le p P w e r.msg r.word ρ k hk tr).trans ?_)
    simp only [Cut.wt, he, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero, le_refl]
  rw [residual_sum _ _ _ _ _ _ _ _ hk, tsum_eq_single r.scan ho]
  have hw := Trial.wt_scanned_fixed p P w r.msg r.word ρ g hrep
  rw [← hg] at hw
  refine h.trans (Cut.reserve_mono ?_ ?_ hw.le le_rfl ?_)
  · exact (scanned_repeat p P w H j r ρ j.seen s hr).trans
      (Cut.forecast_weaken (monotone_bank p P w H ρ j))
  · exact mul_le_mul' (Cut.forecast_weaken monotone_rate) hw.le
  · exact add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.mpr (Nat.le_succ s)) _)

include hk in
/-- `RequestStep.final_reserve` for every verifier coefficient and allowance. -/
theorem final_with (hf : FinalState p P w H e ρ j' r)
    (hh : ∀ σ, Stable (A := QReg.of (U × E)) p P w H j' σ →
      k (pageReply p P w r) σ ^ (2⁻¹ : ℝ) ≤
        (accountWith p P w H v step).bound (A := QReg.of (U × E)) j' q s σ) :
    letI := p.params
    residual p P w e r.msg r.word ρ k r.scan ^ (2⁻¹ : ℝ) ≤
      (accountWith p P w H v step).bound j' q s (scannedPage p P w ρ r) := by
  let _ := p.params
  let a := pageReply p P w r
  have ho (b) (hb : b ≠ a) : k b (lastState p P w e ρ r b) = 0 := by
    refine nonpos_iff_eq_zero.mp (((hk b).le _).trans ?_)
    simp only [Cut.wt, hf.unique b hb, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero,
      le_refl]
  have hw : Cut.wt (lastState p P w e ρ r a) ≤ Cut.wt (scannedPage p P w ρ r) :=
    le_trans (le_tsum (f := fun b ↦ Cut.wt ((Trial.tailRun p P w e r.scan).post
      (scannedPage p P w ρ r) b)) a) (Cut.sumPost _ _)
  change (∑' b, k b (lastState p P w e ρ r b)) ^ (2⁻¹ : ℝ) ≤ _
  rw [tsum_eq_single a ho]
  exact (hh _ hf.holds).trans (Cut.reserve_mono (avg_mono fun _ ↦ hf.move _)
    (mul_le_mul_right hw _) hw le_rfl le_rfl)

/-- `RequestStep.bound_retain` for every verifier coefficient and allowance. -/
theorem retain_with (G : Set (A × (@Trial.Rt p.params).D)) :
    (accountWith p P w H v step).bound j q s (Cut.retain G ρ) ≤
      (accountWith p P w H v step).bound j q s ρ :=
  Cut.reserve_mono (Cut.predicted_drop ρ _ _ _ G)
    (mul_le_mul_right (Cut.retain_le G ρ) _) (Cut.retain_le G ρ) le_rfl le_rfl

/-- **The signer's rule is independent of the verifier coefficient.** No request,
fresh or repeated, uses `v`; it is carried unchanged into the continuation. -/
theorem request_with (hc : letI := p.params; Commit.Committed (parameter p P w)
      (trialData p P w) (xorTable H)) :
    letI := p.params
    Cut.IssueRule oracle w (issue p P w) (openings p P w) (accountWith p P w H v step) := by
  let _ := p.params
  intro A m E e j l t q n ρ hn hi k hk hh
  obtain ⟨hl,hs⟩ := hi
  cases n with
  | zero => exact (Nat.not_succ_le_zero _ hn).elim
  | succ s =>
    change Journal.Fits (pageValid p P w H) (pageReply p P w) j l t at hl
    unfold Cut.issue
    cases hm : t m with
    | none =>
      refine le_trans (Compare.root_mono (avg_le
        (c := ((accountWith p P w H v step).bound j q (s+1) ρ)^2) ?_))
        (Stopped.Grades.rpow_inv_two_sq _).le
      intro u
      let σ := @Cut.retain (A × Trial.Rt.D) _ _ (openings p P w A m u) ρ
      have hf : Trial.readyScan p P w m u σ := fun b hb ↦ Trial.fresh_clear p P w m u ρ b hb
      have hi' := stable_retain p P w H j m u (fun x hx he ↦ by
        have hx' := hl.word x hx
        rw [he, hm] at hx'
        cases hx') ρ hs
      have hstep := fresh_with p P w H v step e σ j q s m u (k (Function.update t m (some u)))
        (hk _) hc hf
      refine (Stopped.Grades.sq_rpow_inv_two _).symm.le.trans
        (pow_le_pow_left' ((hstep ?_).trans (retain_with p P w H v step ρ j q (s+1)
          (openings p P w A m u))) 2)
      intro r he hw hv
      subst m u
      have hf' := page_complete p P w H e σ r hi' (j' := j.push r) (fun _ ↦ List.mem_cons) hv
      refine final_with p P w H v step e σ (j.push r) r q s _ (hk _) hf' ?_
      exact fun τ ht ↦ hh _ _ (j.push r) τ ⟨hl.push r hv hm,ht⟩
    | some u =>
      obtain ⟨r,hr,he,hw⟩ := hl.used m u hm
      subst m u
      have hrep : Extension p j j r := fun x ↦ ⟨Or.inr, fun h ↦ h.elim (fun he ↦ he.symm ▸ hr) id⟩
      have hfin := page_complete p P w H e ρ r hs hrep (hl.pages r hr)
      refine repeat_with p P w H v step e ρ j r q s (k t) (hk _) hr (hl.pages r hr).1 hs ?_
      exact final_with p P w H v step e ρ j r q s (k t) (hk _) hfin fun τ ht ↦
        hh t _ j τ ⟨hl.reuse hr,ht⟩

end leanSphincs.QuantumGame.Qrom.Parallel
