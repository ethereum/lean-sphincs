module

public import Proof.Qrpm.Parallel.Backward
public import Proof.Quantum.Wide.Basic

@[expose] public section

/-!
# The backward account of a wide adversary

The grouped induction of `Cut.block_backward` for a source whose rounds have any width. A round of
`w` slots is the compiled layer of width `w` (`compiledMacro`); it consumes `m * w` units of
physical room and pays `c √w` of the verifier coefficient. With `k` rounds and `r` slots left the
coefficient is raised by the **potential** `c √(k r)` (`potential`): a round of `w ≤ r` slots
leaves `c √((k - 1) (r - w))`, and

  `√w + √((k - 1) (r - w)) ≤ √(k r)`

is Cauchy-Schwarz for the vectors `(1, √(k - 1))` and `(√w, √(r - w))` (`potential_step`). At the
root, `q` rounds of width `P` would give `c q √P`; any widths with `W` slots in all and `d` rounds
give `c √(d W)`.

* `WideBlockRules`, `wide_backward`, `wide_table`: the rules and the induction on the source tree.
* `wide_award`, `sim_wide_award`: the compiled serial expansion of a bounded wide adversary.
-/

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

/-! ## The potential -/

/-- The verifier coefficient still to pay with `k` rounds and `r` slots left: `c √(k r)`. -/
noncomputable def potential (c : ℝ≥0∞) (k r : ℕ) : ℝ≥0∞ :=
  c * ((k * r : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ)

private theorem natRoot (n : ℕ) : ((n : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) = ENNReal.ofReal (Real.sqrt n) := by
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num),
    Real.sqrt_eq_rpow, one_div]

/-- **Cauchy-Schwarz for one round**: `√w + √((k - 1) (r - w)) ≤ √(k r)`. -/
theorem root_step {k r w : ℕ} (hk : 1 ≤ k) (hw : w ≤ r) :
    ((w : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) + (((k - 1) * (r - w) : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤
      ((k * r : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) := by
  rw [natRoot, natRoot, natRoot, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set a := Real.sqrt w
  set b := Real.sqrt ((r - w : ℕ) : ℝ)
  set s := Real.sqrt ((k - 1 : ℕ) : ℝ)
  have ha : a ^ 2 = w := Real.sq_sqrt (Nat.cast_nonneg _)
  have hb : b ^ 2 = ((r - w : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs : s ^ 2 = ((k - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have h2 : Real.sqrt (((k - 1) * (r - w) : ℕ) : ℝ) = s * b := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hkr : (((k * r : ℕ) : ℝ)) = (1 + s ^ 2) * (a ^ 2 + b ^ 2) := by
    rw [ha, hb, hs, Nat.cast_sub hw, Nat.cast_sub hk, Nat.cast_mul]
    ring
  rw [h2, hkr]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (a * s - b)]

/-- One round of `w ≤ r` slots pays `c √w` from the potential. -/
theorem potential_step (c : ℝ≥0∞) {k r w : ℕ} (hk : 1 ≤ k) (hw : w ≤ r) :
    potential c (k - 1) (r - w) + c * ((w : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ potential c k r := by
  unfold potential
  rw [← mul_add, add_comm]
  exact mul_le_mul' le_rfl (root_step hk hw)

/-- At the root: rounds of width `P` would pay `c q √P`, here `c √(d W)`. -/
theorem potential_eq (c : ℝ≥0∞) (d W : ℕ) :
    potential c d W = c * ((d * W : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) :=
  rfl

/-! ## One round -/

section account

variable {J : QReg} {H : Type} (a : Account J H)

/-- **A round.** A bank increment `c' √(rate wt)` is paid from the raised coefficient, whatever
the number of scalar calls of the round. -/
theorem Account.round_step {A B : QReg} {x' x c' : ℝ≥0∞} (hx : x' + c' ≤ x) (h : H) (s : ℕ)
    {ρ : SubState (A × J)} {σ : SubState (B × J)} (hm : wt σ ≤ wt ρ)
    (hd : a.bank h s σ ^ (2⁻¹ : ℝ) ≤
      a.bank h s ρ ^ (2⁻¹ : ℝ) + c' * (a.rate h s * wt ρ) ^ (2⁻¹ : ℝ)) :
    (a.shift x').bound h 0 s σ ≤ (a.shift x).bound h 0 s ρ := by
  change reserve _ _ _ (a.verify + x' + ((0 : ℕ) : ℝ≥0∞)) _ ≤
    reserve _ _ _ (a.verify + x + ((0 : ℕ) : ℝ≥0∞)) _
  refine (reserve_mono le_rfl (mul_le_mul_right hm _) hm le_rfl le_rfl).trans
    ((reserve_spend_mul _ _ _ hd).trans (reserve_mono le_rfl le_rfl le_rfl ?_ le_rfl))
  rw [Nat.cast_zero, add_zero, add_zero, add_assoc]
  exact add_le_add le_rfl hx

end account

/-! ## The induction -/

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M H : Type} {good : LazyProg X Z S D → Prop} {I : Type}
  {A : QReg} (ports : I → SpongePort) (R : QuantumRuntime (recHwSpec X Z S M))
  (v : (s : S) → D s) (sg : Word → Answer (tmplSpec X Z S D M good))
  (G : ∀ A : QReg, Req → Word → Set (A × R.D)) (book : Account R.D H)
  (Pay : Output → SubState (U × R.D) → ℝ≥0∞)
  {I' : Type} {Rs : I' → QReg} {n : ℕ} (C : Compiler Rs (wires ports X Z) n) (W m : ℕ)
  (c : ℝ≥0∞)

/-- The rules of the compiled induction for rounds of any width. Validity is at physical room
`m * r` (`r` slots left) and a round of `w` slots consumes `m * w` of it; the bound is that of
`book.shift (potential c k r)` at scalar argument `0`, and a round of `w` slots moves `c √w`
from the coefficient into the bank. Only rounds of at most `W` slots occur. -/
structure WideBlockRules : Prop where
  payoff : ∀ o, Payoff (Pay o)
  leaf : ∀ (o : Output) h t (k r s : ℕ) (ρ : SubState (U × R.D)),
    book.valid h o.2 t (m * r) s ρ →
    Pay o ρ ^ (2⁻¹ : ℝ) ≤ (book.shift (potential c k r)).bound h 0 s ρ
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) h l t q s (ρ : SubState (A × R.D)),
    book.valid h l t q s ρ → let d := (LocalSig.Interp.instruments o).frame R.D
    (∀ b, book.valid (A := LocalSig.instruments.next o b) h l t q s (d.post ρ b)) ∧
    (∑' b, book.bank (A := LocalSig.instruments.next o b) h s (d.post ρ b)) ≤ book.bank h s ρ
  layer : ∀ {A : QReg} {w : ℕ}, w ≤ W → ∀ (i : Fin w → I') (E : QReg)
    (e : A ≃ Parallel.reg w Rs i × E) h l t q s (ρ : SubState (A × R.D)),
    book.valid h l t (q + m * w) s ρ →
    let σ := flow ports R (compiledMacro ports C i E e) ρ ()
    book.valid h l t q s σ ∧
      book.bank h s σ ^ (2⁻¹ : ℝ) ≤ book.bank h s ρ ^ (2⁻¹ : ℝ) +
        c * ((w : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (book.rate h s * wt ρ) ^ (2⁻¹ : ℝ)
  request : ∀ k r : ℕ, IssueAt R v sg G (book.shift (potential c k r)) (m * r)

variable {ports R v sg G book Pay C W m c}

/-- A compiled round of at most `W` slots, followed by its continuation. -/
theorem translate_expand_wide {w : ℕ} (hw : w ≤ W) (i : Fin w → I') (E : QReg) {A B : QReg}
    {α : Type} (e : A ≃ Parallel.reg w Rs i × E)
    (k : Unit → QComp (QuantumGame.spec (Wide.reg Rs)) (QReg.of (Parallel.reg w Rs i × E)) B α) :
    C.translate (Wide.expand W
      (QuantumComp₂.queryBind (spec := QuantumGame.spec (Wide.reg Rs))
        (.direct (⟨w, i⟩ : Wide.Port I')) E e k)) =
      (compiledMacro ports C i E e).bind fun _ ↦ C.translate (Wide.expand W (k ())) := by
  rw [Wide.expand_queryBind_direct W hw]
  exact translate_bind ports C _ _

/-- **Compiled backward induction for rounds of any width.** With `k` rounds, `r ≤ W` slots and
`s` requests left and validity at room `m * r`, the award value of the compiled serial expansion
is at most `√bank + (verify + c √(k r)) √(rate wt) + (fixed + s step) √wt`. -/
theorem wide_backward (rules : WideBlockRules ports R v sg G book Pay C W m c)
    (x : QComp (QuantumGame.spec (Wide.reg Rs)) A U F) {k r s : ℕ}
    (hk : IFreeM.IsChargeBound x (charge direct) k)
    (hr : IFreeM.IsChargeBound x (charge Wide.slots) r) (hrW : r ≤ W)
    (hs : IFreeM.IsChargeBound x (charge signing) s)
    (h : H) (l : Log) (t : Memo) (ρ : SubState (A × R.D)) (hi : book.valid h l t (m * r) s ρ) :
    award ports R v sg G Pay (logSigns logLeaf (C.translate (Wide.expand W x)) l) t ρ ^
      (2⁻¹ : ℝ) ≤ (book.shift (potential c k r)).bound h 0 s ρ := by
  induction x using IFreeM.inductionOn generalizing k r s h l t with
  | pure A a =>
    obtain ⟨rfl,y⟩ := a
    exact rules.leaf (y,l) h t k r s ρ hi
  | liftBind A cmd k' ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hk hr hs
    rcases cmd with ⟨o⟩ | ⟨i,E,e⟩
    · obtain ⟨keep,cost⟩ := rules.prim o h l t (m * r) s ρ hi
      refine (book.shift (potential c k r)).local_step (Y := LocalSig.instruments.next o)
        (h := h) (ρ := ρ) ((LocalSig.Interp.instruments o).frame R.D) cost
        (f := fun b ↦ award ports R v sg G Pay
          (logSigns logLeaf (C.translate (Wide.expand W (k' (ULift.up b)))) l) t
          (((LocalSig.Interp.instruments o).frame R.D).post ρ b)) ?_
      intro b
      exact ih (ULift.up b) (hk.2 _) (hr.2 _) hrW (hs.2 _) h l t _ (keep b)
    cases i with
    | direct x =>
      obtain ⟨w, i⟩ := x
      have hk1 : 1 ≤ k := hk.1
      have hwr : w ≤ r := hr.1
      have hwW : w ≤ W := hwr.trans hrW
      have hx := translate_expand_wide (ports := ports) (C := C) hwW i E e
        (fun r ↦ k' (ULift.up r))
      change award ports R v sg G Pay (logSigns logLeaf (C.translate (Wide.expand W
        (QuantumComp₂.queryBind (spec := QuantumGame.spec (Wide.reg Rs))
          (.direct (⟨w, i⟩ : Wide.Port I')) E e fun r ↦ k' (ULift.up r)))) l) t ρ ^
          (2⁻¹ : ℝ) ≤ _
      rw [hx]
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (award_flow ports R v sg G Pay rules.payoff
        (compiledMacro ports C i E e) (compiledMacro_charge_signing ports C i E e)
        (fun _ ↦ C.translate (Wide.expand W (k' (ULift.up ())))) l t ρ)).trans_le ?_
      have hroom : m * r = m * (r - w) + m * w := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hwr]
      rw [hroom] at hi
      obtain ⟨keep,cost⟩ := rules.layer hwW i E e h l t (m * (r - w)) s ρ hi
      have hrec := ih (ULift.up ()) (k := k - 1) (r := r - w) (s := s) (hk.2 _) (hr.2 _)
        ((Nat.sub_le r w).trans hrW) (hs.2 _) h l t _ keep
      refine hrec.trans ?_
      exact book.round_step (potential_step c hk1 hwr) h s (wt_flow ports R _ ρ ())
        cost
    | sign m' =>
      have hs' : 1 ≤ s := hs.1
      let follow (t' : Memo) (rr : Resp) := award ports R v sg G Pay
        (logSigns logLeaf (C.translate (Wide.expand W (k' (ULift.up rr))))
          (l ++ [(m',rr)])) t'
      have pay (t' : Memo) (rr : Resp) : Payoff (follow t' rr) :=
        award_payoff ports R v sg G Pay rules.payoff _ _
      have recStep (t' : Memo) (rr : Resp) (h' : H) (τ : SubState ((U × E) × R.D))
          (hv : (book.shift (potential c k r)).valid (A := QReg.of (U × E)) h' (l ++ [(m',rr)])
            t' (m * r) (s-1) τ) :
          follow t' rr τ ^ (2⁻¹ : ℝ) ≤
            (book.shift (potential c k r)).bound (A := QReg.of (U × E)) h' 0 (s-1) τ :=
        ih (ULift.up rr) (hk.2 _) (hr.2 _) hrW (hs.2 _) h' _ t' τ hv
      have step := rules.request k r m' E e h l t s ρ hs' hi follow pay recStep
      unfold issue at step
      erw [award.eq_4 ports R v sg G Pay A t ρ m' E e
        (fun b ↦ logSigns logLeaf (C.translate (Wide.expand W (k' b))) (l ++ [(m',b.down)]))]
      cases ht : t m' <;> rw [ht] at step <;> exact step

/-- **The compiled serial expansion of a bounded wide adversary.** At `d` rounds, `W` slots in all
and `s` requests, from a state valid at room `m * W`, the logged compiled program has award at
most `e² * wt` whenever the initial bound raised by `c √(d W)` is at most `e * √wt`. -/
theorem wide_award (rules : WideBlockRules ports R v sg G book Pay C W m c)
    {a : Wide.Adversary Rs} {d s : ℕ} (ha : Wide.Bounded a d W s) (pk : PK) (h : H)
    (t : Memo) (ρ : SubState (U × R.D)) (hi : book.valid h [] t (m * W) s ρ)
    {e : ℝ≥0∞} (he : (book.shift (potential c d W)).bound h 0 s ρ ≤ e * wt ρ ^ (2⁻¹ : ℝ)) :
    award ports R v sg G Pay (logged (C.compile (Wide.serial W a) pk)) t ρ ≤ e ^ 2 * wt ρ := by
  have hb := (wide_backward rules (a pk) (ha pk).1 (ha pk).2.1 le_rfl (ha pk).2.2 h [] t ρ
    hi).trans he
  rw [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_two] at hb
  exact hb

end leanSphincs.QuantumGame.StaticWave.Cut
