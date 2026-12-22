module

public import Proof.Qrpm.Multi.Meter
public import Proof.Quantum.Multi.Backward
public import Proof.Quantum.Multi.Budgets
public import Proof.Quantum.Multi.Wide.Basic
public import Proof.Qrpm.Wide.Backward

@[expose] public section

/-!
# Physical request meter and forecast residuals

Every signing command spends a physical attempt, even a repeat or failure. The pooled forecast
has that many views left. The separate forecast instead tracks `s + 1 - used u` for every user:
`1` means still eligible with no views left, `0` means permanently ineligible. No residual
prevents an actual signing call. At a returning leaf only the selected user must be eligible.

For rounds of any width (`WideMeterRules`, `wide_metered_backward`) validity counts the slots
left, a round of `w` slots grows the bank by `κ √w`, and the verifier coefficient still to pay with
`k` rounds and `h` slots left is the potential `κ √(k h)`: a round moves `κ √w` of it into the bank
(`Cut.potential_step`), and a signing request is paid at the coefficient `κ √(k h) / h` per slot.
At the root this is `κ √(d W)` (`wide_metered_pooled`, `wide_metered_separate`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open IPFunctor _root_.Quantum StaticWave.Cut
open scoped ENNReal

variable {n : ℕ} {J : Type} {T : J → QReg} {D : QReg} {C H Q : Type}

section induction

variable (val : ∀ {A : QReg}, SourceTree n T (QuantumComp₂.Leaf U (Forgery n)) A → C → SubState (A × D) → ℝ≥0∞)
  (layer : LayerMap T D) (iss : IssueMap n D C) (book : MeterBook D C H Q) (c : ℝ≥0∞)
  (cost : Q → TaggedPort n J → ℕ) (eligible allows : (Q → ℕ) → Fin n → Prop)

/-- The compositional laws of the metered induction: terminal, local, whole layer and one
attempt. -/
structure MeterRules : Prop where
  leaf : ∀ {A : QReg} (x : QuantumComp₂.Leaf U (Forgery n) A) g (cl : C) h r cap (ρ : SubState (A × D)),
    eligible cap x.2.1 → book.valid g cl h r cap ρ → val (.pure x) cl ρ ^ (2⁻¹ : ℝ) ≤ book.bound c g 0 r cap ρ
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) g (cl : C) h r cap
    (ρ : SubState (A × D)), book.valid g cl h r cap ρ →
    let d := (LocalSig.Interp.instruments o).frame D
    (∀ b, book.valid (A := LocalSig.instruments.next o b) g cl h r cap (d.post ρ b)) ∧
    (∑' b, book.bank (A := LocalSig.instruments.next o b) g cap (d.post ρ b)) ≤ book.bank g cap ρ
  layer : ∀ {A : QReg} (b : J) (E : QReg) (e : A ≃ T b × E) g (cl : C) h r cap
    (ρ : SubState (A × D)), book.valid g cl (h+1) r cap ρ →
    book.valid g cl h r cap (layer b E e ρ) ∧ book.Grows c g cap ρ (layer b E e ρ)
  request : ∀ {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) g (cl : C) h r cap
    (ρ : SubState (A × D)), allows cap u → book.valid g cl h (r+1) cap ρ →
    ∀ f : C → Resp → SubState (QReg.of (U × E) × D) → ℝ≥0∞, (∀ c' r', Payoff (f c' r')) →
      (∀ c' r' g' τ, book.valid g' c' h r (ReserveBook.after cost cap (.sign u m)) τ →
        f c' r' τ ^ (2⁻¹ : ℝ) ≤ book.bound c g' h r (ReserveBook.after cost cap (.sign u m)) τ) →
      iss u m E e cl ρ f ^ (2⁻¹ : ℝ) ≤ book.bound c g h (r+1) cap ρ

variable {val layer iss book c cost eligible allows}

/-- **Metered backward induction.** With `h` layers, `r` attempts and capacities `cap` left, the
root of the value is at most `√bank + (verify + h c) √(rate wt) + (fixed + r fee) √wt`. -/
theorem metered_backward (hv : Unfolds val layer iss)
    (rules : MeterRules val layer iss book c cost eligible allows)
    {s : ℕ} (ok : (Fin n → ℕ) → ℕ → (Q → ℕ) → Prop)
    (finish : ∀ {used r cap u}, ok used r cap → used u ≤ s → eligible cap u)
    (next : ∀ {used r cap}, ok used (r+1) cap → ∀ u m, allows cap u ∧
      ok (fun i ↦ used i + atUser i (.sign (J := J) u m)) r
        (ReserveBook.after cost cap (.sign u m)))
    {A : QReg} (x : SourceTree n T (QuantumComp₂.Leaf U (Forgery n)) A) {h r : ℕ}
    {cap : Q → ℕ} (hh : x.IsChargeBound (charge direct) h)
    (hr : x.IsChargeBound (charge signing) r) {used : Fin n → ℕ}
    (hs : TargetBound s used x) (hok : ok used r cap)
    (g : H) (cl : C) (ρ : SubState (A × D)) (hi : book.valid g cl h r cap ρ) :
    val x cl ρ ^ (2⁻¹ : ℝ) ≤ book.bound c g h r cap ρ := by
  induction x using IFreeM.inductionOn generalizing h r cap used g cl with
  | pure A x =>
    rw [TargetBound] at hs
    exact (rules.leaf x g cl h r cap ρ (finish hok hs) hi).trans (book.bound_mono c g (Nat.zero_le h) le_rfl cap ρ)
  | liftBind A cmd k' ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hh hr
    rw [TargetBound] at hs
    rcases cmd with ⟨o⟩ | ⟨i,E,e⟩
    · obtain ⟨keep,contract⟩ := rules.prim o g cl h r cap ρ hi
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (hv.prim o k' cl ρ)).trans_le ?_
      refine book.local_step (Y := LocalSig.instruments.next o) c
        ((LocalSig.Interp.instruments o).frame D) contract fun b ↦ ?_
      exact ih (ULift.up b) (hh.2 _) (hr.2 _) (hs _) hok g cl _ (keep b)
    cases i with
    | direct b =>
      obtain ⟨h₀, rfl⟩ : ∃ h₀, h = h₀ + 1 := ⟨h - 1, by have : 1 ≤ h := hh.1; omega⟩
      obtain ⟨keep,grow⟩ := rules.layer b E e g cl h₀ r cap ρ hi
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (hv.direct b E e k' cl ρ)).trans_le ?_
      have hh' := hh.2 (ULift.up ())
      have hr' := hr.2 (ULift.up ())
      change IFreeM.IsChargeBound _ _ (h₀ + 1 - 1) at hh'
      change IFreeM.IsChargeBound _ _ (r - 0) at hr'
      rw [Nat.add_sub_cancel] at hh'
      rw [Nat.sub_zero] at hr'
      exact (ih (ULift.up ()) hh' hr' (hs _) hok g cl _ keep).trans (book.layer_step c grow)
    | sign u m =>
      obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by have : 1 ≤ r := hr.1; omega⟩
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (hv.sign u m E e k' cl ρ)).trans_le ?_
      obtain ⟨permit, hok'⟩ := next hok u m
      refine rules.request u m E e g cl h r₀ cap ρ permit hi _
        (fun c' _ ↦ hv.payoff _ c') fun c' r' g' τ hτ ↦ ?_
      have hh' := hh.2 (ULift.up r')
      have hr' := hr.2 (ULift.up r')
      change IFreeM.IsChargeBound _ _ (h - 0) at hh'
      change IFreeM.IsChargeBound _ _ (r₀ + 1 - 1) at hr'
      rw [Nat.sub_zero] at hh'
      rw [Nat.add_sub_cancel] at hr'
      exact ih (ULift.up r') hh' hr' (hs _) hok' g' c' τ hτ

end induction

/-! ## Rounds of any width -/

section wide

variable {I : Type} {R : I → QReg} (W : ℕ)
  (val : ∀ {A : QReg}, SourceTree n (QuantumGame.Wide.reg R) (QuantumComp₂.Leaf U (Forgery n)) A →
    C → SubState (A × D) → ℝ≥0∞)
  (layer : LayerMap (QuantumGame.Wide.reg R) D) (iss : IssueMap n D C) (book : MeterBook D C H Q)
  (κ : ℝ≥0∞) (cost : Q → TaggedPort n (QuantumGame.Wide.Port I) → ℕ)
  (eligible allows : (Q → ℕ) → Fin n → Prop)

/-- The one-step equations of a valuation of wide source trees, the direct one for the rounds of
at most `W` slots only: no other round occurs below a slot budget `W`. -/
structure WideUnfolds : Prop where
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A)
    (k : (b : (primCmd n (QuantumGame.Wide.reg R) o).Resp) →
      SourceTree n (QuantumGame.Wide.reg R) (QuantumComp₂.Leaf U (Forgery n))
        ((primCmd n (QuantumGame.Wide.reg R) o).next b)) (c : C) (ρ : SubState (A × D)),
    val (.liftBind (primCmd n (QuantumGame.Wide.reg R) o) k) c ρ =
      ∑' b, val (k (ULift.up b)) c (((LocalSig.Interp.instruments o).frame D).post ρ b)
  direct : ∀ {A : QReg} (b : QuantumGame.Wide.Port I), b.1 ≤ W → ∀ (E : QReg)
    (e : A ≃ QuantumGame.Wide.reg R b × E)
    (k : (r : (directCmd n b E e).Resp) →
      SourceTree n (QuantumGame.Wide.reg R) (QuantumComp₂.Leaf U (Forgery n))
        ((directCmd n b E e).next r)) (c : C) (ρ : SubState (A × D)),
    val (.liftBind (directCmd n b E e) k) c ρ = val (k (ULift.up ())) c (layer b E e ρ)
  sign : ∀ {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E)
    (k : (r : (signCmd (QuantumGame.Wide.reg R) u m E e).Resp) →
      SourceTree n (QuantumGame.Wide.reg R) (QuantumComp₂.Leaf U (Forgery n))
        ((signCmd (QuantumGame.Wide.reg R) u m E e).next r)) (c : C) (ρ : SubState (A × D)),
    val (.liftBind (signCmd (QuantumGame.Wide.reg R) u m E e) k) c ρ =
      iss u m E e c ρ fun c' r τ ↦ val (k (ULift.up r)) c' τ
  payoff : ∀ {A : QReg} (x : SourceTree n (QuantumGame.Wide.reg R)
    (QuantumComp₂.Leaf U (Forgery n)) A) (c : C), Payoff (val x c)

/-- `Unfolds` gives `WideUnfolds` at every slot budget. -/
theorem Unfolds.wide {val layer iss} (hv : Unfolds (n := n) (T := QuantumGame.Wide.reg R)
    (X := QuantumComp₂.Leaf U (Forgery n)) (D := D) (C := C) val layer iss) :
    WideUnfolds W val layer iss where
  prim := hv.prim
  direct b _ := hv.direct b
  sign := hv.sign
  payoff := hv.payoff

/-- The compositional laws of the metered induction on wide source trees. Validity is indexed by
the **slots** `h` left: a round of `w ≤ W` slots moves it from `h + w` to `h` and grows the bank by
`κ √w`. The signing law holds at every coefficient `c`. -/
structure WideMeterRules : Prop where
  leaf : ∀ {A : QReg} (x : QuantumComp₂.Leaf U (Forgery n) A) g (cl : C) h r cap
    (ρ : SubState (A × D)), eligible cap x.2.1 → book.valid g cl h r cap ρ →
    val (.pure x) cl ρ ^ (2⁻¹ : ℝ) ≤ book.boundAt 0 g r cap ρ
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) g (cl : C) h r cap
    (ρ : SubState (A × D)), book.valid g cl h r cap ρ →
    let d := (LocalSig.Interp.instruments o).frame D
    (∀ b, book.valid (A := LocalSig.instruments.next o b) g cl h r cap (d.post ρ b)) ∧
    (∑' b, book.bank (A := LocalSig.instruments.next o b) g cap (d.post ρ b)) ≤ book.bank g cap ρ
  layer : ∀ {A : QReg} (b : QuantumGame.Wide.Port I), b.1 ≤ W → ∀ (E : QReg)
    (e : A ≃ QuantumGame.Wide.reg R b × E) g (cl : C) h r cap (ρ : SubState (A × D)),
    book.valid g cl (h + b.1) r cap ρ →
    book.valid g cl h r cap (layer b E e ρ) ∧
      book.Grows (κ * ((b.1 : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ)) g cap ρ (layer b E e ρ)
  request : ∀ (c : ℝ≥0∞) {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) g (cl : C)
    h r cap (ρ : SubState (A × D)), allows cap u → book.valid g cl h (r+1) cap ρ →
    ∀ f : C → Resp → SubState (QReg.of (U × E) × D) → ℝ≥0∞, (∀ c' r', Payoff (f c' r')) →
      (∀ c' r' g' τ, book.valid g' c' h r (ReserveBook.after cost cap (.sign u m)) τ →
        f c' r' τ ^ (2⁻¹ : ℝ) ≤ book.bound c g' h r (ReserveBook.after cost cap (.sign u m)) τ) →
      iss u m E e cl ρ f ^ (2⁻¹ : ℝ) ≤ book.bound c g h (r+1) cap ρ

variable {W val layer iss book κ cost eligible allows}

/-- The potential with `h` slots left is `h` times its share per slot. -/
theorem potential_eq_mul (κ : ℝ≥0∞) (k h : ℕ) :
    StaticWave.Cut.potential κ k h = (h : ℝ≥0∞) * (StaticWave.Cut.potential κ k h / h) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp [StaticWave.Cut.potential, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  · exact (ENNReal.mul_div_cancel (Nat.cast_ne_zero.2 hh.ne') (ENNReal.natCast_ne_top h)).symm

/-- **Metered backward induction on wide source trees.** With `k` rounds, `h ≤ W` slots, `r`
attempts and capacities `cap` left, the root of the value is at most the metered reserve at the
coefficient `κ √(k h)`. -/
theorem wide_metered_backward (hv : WideUnfolds W val layer iss)
    (rules : WideMeterRules W val layer iss book κ cost eligible allows)
    {s : ℕ} (ok : (Fin n → ℕ) → ℕ → (Q → ℕ) → Prop)
    (finish : ∀ {used r cap u}, ok used r cap → used u ≤ s → eligible cap u)
    (next : ∀ {used r cap}, ok used (r+1) cap → ∀ u m, allows cap u ∧
      ok (fun i ↦ used i + atUser i (.sign (J := QuantumGame.Wide.Port I) u m)) r
        (ReserveBook.after cost cap (.sign u m)))
    {A : QReg} (x : SourceTree n (QuantumGame.Wide.reg R) (QuantumComp₂.Leaf U (Forgery n)) A)
    {k h r : ℕ} {cap : Q → ℕ} (hk : x.IsChargeBound (charge direct) k)
    (hh : x.IsChargeBound (charge Wide.slots) h) (hW : h ≤ W)
    (hr : x.IsChargeBound (charge signing) r) {used : Fin n → ℕ}
    (hs : TargetBound s used x) (hok : ok used r cap)
    (g : H) (cl : C) (ρ : SubState (A × D)) (hi : book.valid g cl h r cap ρ) :
    val x cl ρ ^ (2⁻¹ : ℝ) ≤ book.boundAt (StaticWave.Cut.potential κ k h) g r cap ρ := by
  induction x using IFreeM.inductionOn generalizing k h r cap used g cl with
  | pure A x =>
    rw [TargetBound] at hs
    exact (rules.leaf x g cl h r cap ρ (finish hok hs) hi).trans
      (book.boundAt_mono zero_le g le_rfl cap ρ)
  | liftBind A cmd k' ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hk hh hr
    rw [TargetBound] at hs
    rcases cmd with ⟨o⟩ | ⟨i,E,e⟩
    · obtain ⟨keep,contract⟩ := rules.prim o g cl h r cap ρ hi
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (hv.prim o k' cl ρ)).trans_le ?_
      rw [MeterBook.boundAt_eq_bound]
      refine book.local_step (Y := LocalSig.instruments.next o) _
        ((LocalSig.Interp.instruments o).frame D) contract fun b ↦ ?_
      rw [← MeterBook.boundAt_eq_bound]
      exact ih (ULift.up b) (hk.2 _) (hh.2 _) hW (hr.2 _) (hs _) hok g cl _ (keep b)
    cases i with
    | direct b =>
      have hw : b.1 ≤ h := hh.1
      have hk1 : 1 ≤ k := hk.1
      obtain ⟨h₀, rfl⟩ : ∃ h₀, h = h₀ + b.1 := ⟨h - b.1, by omega⟩
      obtain ⟨keep,grow⟩ := rules.layer b (by omega) E e g cl h₀ r cap ρ hi
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (hv.direct b (by omega) E e k' cl ρ)).trans_le ?_
      have hk' := hk.2 (ULift.up ())
      have hh' := hh.2 (ULift.up ())
      have hr' := hr.2 (ULift.up ())
      change IFreeM.IsChargeBound _ _ (k - 1) at hk'
      change IFreeM.IsChargeBound _ _ (h₀ + b.1 - b.1) at hh'
      change IFreeM.IsChargeBound _ _ (r - 0) at hr'
      rw [Nat.add_sub_cancel] at hh'
      rw [Nat.sub_zero] at hr'
      refine (ih (ULift.up ()) hk' hh' (by omega) hr' (hs _) hok g cl _ keep).trans
        ((book.boundAt_step grow).trans (book.boundAt_mono ?_ g le_rfl cap ρ))
      have := StaticWave.Cut.potential_step κ hk1 (Nat.le_add_left b.1 h₀)
      rwa [Nat.add_sub_cancel] at this
    | sign u m =>
      obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by have : 1 ≤ r := hr.1; omega⟩
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (hv.sign u m E e k' cl ρ)).trans_le ?_
      obtain ⟨permit, hok'⟩ := next hok u m
      rw [potential_eq_mul κ k h, ← MeterBook.bound_eq_boundAt]
      refine rules.request _ u m E e g cl h r₀ cap ρ permit hi _
        (fun c' _ ↦ hv.payoff _ c') fun c' r' g' τ hτ ↦ ?_
      have hk' := hk.2 (ULift.up r')
      have hh' := hh.2 (ULift.up r')
      have hr' := hr.2 (ULift.up r')
      change IFreeM.IsChargeBound _ _ (k - 0) at hk'
      change IFreeM.IsChargeBound _ _ (h - 0) at hh'
      change IFreeM.IsChargeBound _ _ (r₀ + 1 - 1) at hr'
      rw [Nat.sub_zero] at hk' hh'
      rw [Nat.add_sub_cancel] at hr'
      rw [MeterBook.bound_eq_boundAt, ← potential_eq_mul]
      exact ih (ULift.up r') hk' hh' hW hr' (hs _) hok' g' c' τ hτ

/-- **Pooled capacity, any widths.** A capped wide adversary with `d` rounds and `W` slots at the
attempt meter and pooled capacity `t = min B (n * 2^27)`: the coefficient `κ √(d W)`. -/
theorem wide_metered_pooled (hv : WideUnfolds W val layer iss)
    {pool : MeterBook D C H Unit} (rules : WideMeterRules W val layer iss pool κ pooledCost
      (fun _ _ ↦ True) (fun cap _ ↦ 0 < cap ()))
    {a : Wide.Adversary n R} {d B s : ℕ} (ha : Wide.Capped a d W B s) (pk : Fin n → PK) (g : H)
    (cl : C) (ρ : SubState (U × D))
    (hi : pool.valid g cl W (min B (n * 2^27)) (fun _ ↦ min B (n * 2^27)) ρ) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤ pool.boundAt (StaticWave.Cut.potential κ d W) g
      (min B (n * 2^27)) (fun _ ↦ min B (n * 2^27)) ρ :=
  have ht := ha.tighten pk
  wide_metered_backward hv rules (s := s) (fun _ r cap ↦ cap () = r)
    (fun _ _ ↦ trivial) (fun hc _ _ ↦ ⟨by omega, by
      simp only [ReserveBook.after, pooledCost, signing]
      omega⟩) (a pk) ht.1 ht.2.1 le_rfl ht.2.2.1 ht.2.2.2 rfl g cl ρ hi

/-- **Separate capacities, any widths.** -/
theorem wide_metered_separate (hv : WideUnfolds W val layer iss)
    {sep : MeterBook D C H (Fin n)} (rules : WideMeterRules W val layer iss sep κ separateCost
      (fun cap u ↦ 0 < cap u) (fun _ _ ↦ True))
    {a : Wide.Adversary n R} {d B s : ℕ} (ha : Wide.Capped a d W B s) (pk : Fin n → PK) (g : H)
    (cl : C) (ρ : SubState (U × D)) (hi : sep.valid g cl W (min B (n * 2^27)) (fun _ ↦ s + 1) ρ) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤ sep.boundAt (StaticWave.Cut.potential κ d W) g
      (min B (n * 2^27)) (fun _ ↦ s + 1) ρ :=
  have ht := ha.tighten pk
  wide_metered_backward hv rules (s := s) (fun used _ cap ↦ ∀ i, cap i = s + 1 - used i)
    (fun {used r cap u} hk hu ↦ by rw [hk]; omega)
    (fun hk u m ↦ ⟨trivial, fun i ↦ by
      simp only [ReserveBook.after, separateCost, hk, Nat.sub_sub]⟩) (a pk) ht.1 ht.2.1 le_rfl
    ht.2.2.1 ht.2.2.2 (fun _ ↦ rfl) g cl ρ hi

end wide

/-- The square of a root bound: `√v ≤ e √w` gives `v ≤ e² w`. -/
theorem le_sq_of_root {v e w : ℝ≥0∞} (h : v ^ (2⁻¹ : ℝ) ≤ e * w ^ (2⁻¹ : ℝ)) : v ≤ e ^ 2 * w := by
  rw [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_two] at h
  exact h

/-! ## Bounded adversaries -/

variable {P : ℕ} {I : Type} {R : I → QReg}
  {val : ∀ {A : QReg}, SourceTree n (Parallel.reg P R) (QuantumComp₂.Leaf U (Forgery n)) A → C →
    SubState (A × D) → ℝ≥0∞} {layer : LayerMap (Parallel.reg P R) D} {iss : IssueMap n D C}
  {c : ℝ≥0∞}

/-- **Pooled capacity.** A bounded adversary with `q` layers at the attempt meter and pooled
capacity `t = min B (n * 2^27)`. -/
theorem metered_pooled (hv : Unfolds val layer iss)
    {pool : MeterBook D C H Unit} (rules : MeterRules val layer iss pool c pooledCost
      (fun _ _ ↦ True) (fun cap _ ↦ 0 < cap ()))
    {a : Adversary n P R} {q B s : ℕ} (ha : Capped a q B s) (pk : Fin n → PK) (g : H) (cl : C)
    (ρ : SubState (U × D)) (hi : pool.valid g cl q (min B (n * 2^27)) (fun _ ↦ min B (n * 2^27)) ρ) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤ pool.bound c g q (min B (n * 2^27)) (fun _ ↦ min B (n * 2^27)) ρ :=
  have ht := ha.tighten pk
  metered_backward hv rules (s := s) (fun _ r cap ↦ cap () = r)
    (fun _ _ ↦ trivial) (fun hc _ _ ↦ ⟨by omega, by
      simp only [ReserveBook.after, pooledCost, signing]
      omega⟩) (a pk) ht.1 ht.2.1 ht.2.2 rfl g cl ρ hi

/-- **Separate capacities.** A bounded adversary with `q` layers at the attempt meter
`t = min B (n * 2^27)` and residual `s+1` encoding eligibility and `s` available views. -/
theorem metered_separate (hv : Unfolds val layer iss)
    {sep : MeterBook D C H (Fin n)} (rules : MeterRules val layer iss sep c separateCost
      (fun cap u ↦ 0 < cap u) (fun _ _ ↦ True))
    {a : Adversary n P R} {q B s : ℕ} (ha : Capped a q B s) (pk : Fin n → PK) (g : H) (cl : C)
    (ρ : SubState (U × D)) (hi : sep.valid g cl q (min B (n * 2^27)) (fun _ ↦ s + 1) ρ) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤ sep.bound c g q (min B (n * 2^27)) (fun _ ↦ s + 1) ρ :=
  have ht := ha.tighten pk
  metered_backward hv rules (s := s) (fun used _ cap ↦ ∀ i, cap i = s + 1 - used i)
    (fun {used r cap u} hk hu ↦ by rw [hk]; omega)
    (fun hk u m ↦ ⟨trivial, fun i ↦ by
      simp only [ReserveBook.after, separateCost, hk, Nat.sub_sub]⟩) (a pk) ht.1 ht.2.1 ht.2.2 (fun _ ↦ rfl) g cl ρ hi

end leanSphincs.QuantumGame.Multi.Qrpm
