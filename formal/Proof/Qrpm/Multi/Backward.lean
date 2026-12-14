module

public import Proof.Qrpm.Multi.Meter
public import Proof.Quantum.Multi.Backward
public import Proof.Quantum.Multi.Budgets

@[expose] public section

/-!
# Metered backward induction on the tagged source tree

The grouped induction of `Multi.tagged_backward` with a physical meter. Three residuals run on
every path of the tagged source tree, each by its `IsChargeBound`:

* `h`, the direct layers left: a direct command is one whole layer, reduced by the map equality
  of `Unfolds` to its state map `layer` (for the compiled six-sublayer macro, the composite map),
  validity moves from `h + 1` to `h` and the layer is paid by one `c` (`6 √m` for the macro);
* `r`, the signing attempts left: every request (fresh, repeated or failed) moves validity from
  `r + 1` to `r` and may spend `fee` once in the additive amplitude;
* `cap : Q → ℕ`, the residual capacities against `cost` (pooled total or per user), which index
  the forecast.

The valuation is never inspected: it enters by its one-step equations, and the leaf, local, layer
and request rules are abstract.

* `MeterRules`, `metered_backward`, `metered_initial`, `metered_min`.
* `metered_pooled`, `metered_separate`: a bounded adversary with `q` layers at the attempt meter
  `min B (n s)` (`Bounded.tighten`), with the pooled capacity `min B (n s)` or the per-user
  capacities `s`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open IPFunctor _root_.Quantum StaticWave.Cut
open scoped ENNReal

variable {n : ℕ} {J : Type} {T : J → QReg} {X : QReg → Type} {D : QReg} {C H Q : Type}

section induction

variable (val : ∀ {A : QReg}, SourceTree n T X A → C → SubState (A × D) → ℝ≥0∞)
  (layer : LayerMap T D) (iss : IssueMap n D C) (book : MeterBook D C H Q) (c : ℝ≥0∞)
  (cost : Q → TaggedPort n J → ℕ)

/-- The compositional laws of the metered induction: terminal, local, whole layer and one
attempt. -/
structure MeterRules : Prop where
  leaf : ∀ {A : QReg} (x : X A) g (cl : C) h r cap (ρ : SubState (A × D)),
    book.valid g cl h r cap ρ → val (.pure x) cl ρ ^ (2⁻¹ : ℝ) ≤ book.bound c g 0 r cap ρ
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) g (cl : C) h r cap
    (ρ : SubState (A × D)), book.valid g cl h r cap ρ →
    let d := (LocalSig.Interp.instruments o).frame D
    (∀ b, book.valid (A := LocalSig.instruments.next o b) g cl h r cap (d.post ρ b)) ∧
    (∑' b, book.bank (A := LocalSig.instruments.next o b) g cap (d.post ρ b)) ≤ book.bank g cap ρ
  layer : ∀ {A : QReg} (b : J) (E : QReg) (e : A ≃ T b × E) g (cl : C) h r cap
    (ρ : SubState (A × D)), book.valid g cl (h+1) r cap ρ →
    book.valid g cl h r cap (layer b E e ρ) ∧ book.Grows c g cap ρ (layer b E e ρ)
  request : ∀ {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) g (cl : C) h r cap
    (ρ : SubState (A × D)), (∀ j, cost j (.sign u m) ≤ cap j) → book.valid g cl h (r+1) cap ρ →
    ∀ f : C → Resp → SubState (QReg.of (U × E) × D) → ℝ≥0∞, (∀ c' r', Payoff (f c' r')) →
      (∀ c' r' g' τ, book.valid g' c' h r (ReserveBook.after cost cap (.sign u m)) τ →
        f c' r' τ ^ (2⁻¹ : ℝ) ≤ book.bound c g' h r (ReserveBook.after cost cap (.sign u m)) τ) →
      iss u m E e cl ρ f ^ (2⁻¹ : ℝ) ≤ book.bound c g h (r+1) cap ρ

variable {val layer iss book c cost}

/-- **Metered backward induction.** With `h` layers, `r` attempts and capacities `cap` left, the
root of the value is at most `√bank + (verify + h c) √(rate wt) + (fixed + r fee) √wt`. -/
theorem metered_backward (hv : Unfolds val layer iss) (rules : MeterRules val layer iss book c cost)
    (hcost : ∀ j b, cost j (.direct b) = 0) {A : QReg} (x : SourceTree n T X A) {h r : ℕ}
    {cap : Q → ℕ} (hh : x.IsChargeBound (charge direct) h)
    (hr : x.IsChargeBound (charge signing) r) (hs : ∀ j, x.IsChargeBound (charge (cost j)) (cap j))
    (g : H) (cl : C) (ρ : SubState (A × D)) (hi : book.valid g cl h r cap ρ) :
    val x cl ρ ^ (2⁻¹ : ℝ) ≤ book.bound c g h r cap ρ := by
  induction x using IFreeM.inductionOn generalizing h r cap g cl with
  | pure A x =>
    exact (rules.leaf x g cl h r cap ρ hi).trans (book.bound_mono c g (Nat.zero_le h) le_rfl cap ρ)
  | liftBind A cmd k' ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hh hr
    have hs' := fun j ↦ (IFreeM.isChargeBound_liftBind_iff _ _ _).1 (hs j)
    rcases cmd with ⟨o⟩ | ⟨i,E,e⟩
    · obtain ⟨keep,contract⟩ := rules.prim o g cl h r cap ρ hi
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (hv.prim o k' cl ρ)).trans_le ?_
      refine book.local_step (Y := LocalSig.instruments.next o) c
        ((LocalSig.Interp.instruments o).frame D) contract fun b ↦ ?_
      exact ih (ULift.up b) (hh.2 _) (hr.2 _) (fun j ↦ ((hs' j).2 _).mono (Nat.sub_le _ _)) g cl
        _ (keep b)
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
      refine (ih (ULift.up ()) hh' hr' (fun j ↦ ?_) g cl _ keep).trans (book.layer_step c grow)
      have := (hs' j).2 (ULift.up ())
      change IFreeM.IsChargeBound _ _ (cap j - cost j (.direct b)) at this
      rwa [hcost, Nat.sub_zero] at this
    | sign u m =>
      obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by have : 1 ≤ r := hr.1; omega⟩
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (hv.sign u m E e k' cl ρ)).trans_le ?_
      refine rules.request u m E e g cl h r₀ cap ρ (fun j ↦ (hs' j).1) hi _
        (fun c' _ ↦ hv.payoff _ c') fun c' r' g' τ hτ ↦ ?_
      have hh' := hh.2 (ULift.up r')
      have hr' := hr.2 (ULift.up r')
      change IFreeM.IsChargeBound _ _ (h - 0) at hh'
      change IFreeM.IsChargeBound _ _ (r₀ + 1 - 1) at hr'
      rw [Nat.sub_zero] at hh'
      rw [Nat.add_sub_cancel] at hr'
      exact ih (ULift.up r') hh' hr' (fun j ↦ (hs' j).2 _) g' c' τ hτ

/-- **The initial reserve.** At zero initial bank only the coefficients remain:
`(verify + h c) √(rate wt) + (fixed + r fee) √wt`. -/
theorem metered_initial (hv : Unfolds val layer iss) (rules : MeterRules val layer iss book c cost)
    (hcost : ∀ j b, cost j (.direct b) = 0) {A : QReg} (x : SourceTree n T X A) {h r : ℕ}
    {cap : Q → ℕ} (hh : x.IsChargeBound (charge direct) h)
    (hr : x.IsChargeBound (charge signing) r) (hs : ∀ j, x.IsChargeBound (charge (cost j)) (cap j))
    (g : H) (cl : C) (ρ : SubState (A × D)) (hi : book.valid g cl h r cap ρ)
    (h0 : book.bank g cap ρ = 0) :
    val x cl ρ ^ (2⁻¹ : ℝ) ≤
      (book.verify + h * c) * (book.rate g cap * wt ρ) ^ (2⁻¹ : ℝ) +
        (book.fixed + r * book.fee) * wt ρ ^ (2⁻¹ : ℝ) :=
  (metered_backward hv rules hcost x hh hr hs g cl ρ hi).trans_eq (book.bound_zero_bank c h r h0)

/-- **Two analyses of the same process.** Two metered books (e.g. the pooled and the separate
forecast) for the **same** valuation bound it by the minimum of their reserves. -/
theorem metered_min {Q' H' : Type} {book' : MeterBook D C H' Q'} {c' : ℝ≥0∞}
    {cost' : Q' → TaggedPort n J → ℕ} (hv : Unfolds val layer iss)
    (rules : MeterRules val layer iss book c cost) (rules' : MeterRules val layer iss book' c' cost')
    (hcost : ∀ j b, cost j (.direct b) = 0) (hcost' : ∀ j b, cost' j (.direct b) = 0)
    {A : QReg} (x : SourceTree n T X A) {h r : ℕ} {cap : Q → ℕ} {cap' : Q' → ℕ}
    (hh : x.IsChargeBound (charge direct) h) (hr : x.IsChargeBound (charge signing) r)
    (hs : ∀ j, x.IsChargeBound (charge (cost j)) (cap j))
    (hs' : ∀ j, x.IsChargeBound (charge (cost' j)) (cap' j))
    (g : H) (g' : H') (cl : C) (ρ : SubState (A × D)) (hi : book.valid g cl h r cap ρ)
    (hi' : book'.valid g' cl h r cap' ρ) :
    val x cl ρ ^ (2⁻¹ : ℝ) ≤ min (book.bound c g h r cap ρ) (book'.bound c' g' h r cap' ρ) :=
  le_min (metered_backward hv rules hcost x hh hr hs g cl ρ hi)
    (metered_backward hv rules' hcost' x hh hr hs' g' cl ρ hi')

end induction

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
capacity `t = min B (n s)`. -/
theorem metered_pooled (hv : Unfolds val layer iss)
    {pool : MeterBook D C H Unit} (rules : MeterRules val layer iss pool c pooledCost)
    {a : Adversary n P R} {q B s : ℕ} (ha : Bounded a q B s) (pk : Fin n → PK) (g : H) (cl : C)
    (ρ : SubState (U × D)) (hi : pool.valid g cl q (min B (n*s)) (fun _ ↦ min B (n*s)) ρ) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤ pool.bound c g q (min B (n*s)) (fun _ ↦ min B (n*s)) ρ :=
  have ht := ha.tighten pk
  metered_backward hv rules pooledCost_direct (a pk) ht.1 ht.2.1 (fun _ ↦ ht.2.1) g cl ρ hi

/-- **Separate capacities.** A bounded adversary with `q` layers at the attempt meter
`t = min B (n s)` and per-user capacities `s`. -/
theorem metered_separate (hv : Unfolds val layer iss)
    {sep : MeterBook D C H (Fin n)} (rules : MeterRules val layer iss sep c separateCost)
    {a : Adversary n P R} {q B s : ℕ} (ha : Bounded a q B s) (pk : Fin n → PK) (g : H) (cl : C)
    (ρ : SubState (U × D)) (hi : sep.valid g cl q (min B (n*s)) (fun _ ↦ s) ρ) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤ sep.bound c g q (min B (n*s)) (fun _ ↦ s) ρ :=
  have ht := ha.tighten pk
  metered_backward hv rules separateCost_direct (a pk) ht.1 ht.2.1 (fun u ↦ ht.2.2 u) g cl ρ hi

end leanSphincs.QuantumGame.Multi.Qrpm
