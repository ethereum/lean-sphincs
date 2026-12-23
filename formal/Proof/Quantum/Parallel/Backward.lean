module

public import Proof.Quantum.Parallel.Serial
public import Proof.Quantum.StaticWave.Backward

@[expose] public section

/-!
# The backward account of a serial expansion, graded by layers

`Cut.backward` charges one verifier unit per scalar direct call. On the serial expansion of a
width-`P` adversary that would charge `P` units per layer. Here the induction runs on the
**source** tree instead: a direct layer is its whole `callMacro`, run as one state map `flow`, and
is paid by one increment `c` of the verifier coefficient (`c = √P` for the frozen-target estimate).
Local operations and signing requests are those of the expansion, at the same log and memo.

* `flow`: the post-state of a program without signing requests, against the direct steps of the
  runtime. `pruned_flow`: the pruned game passes through such a prefix at its post-state.
* `Account.shift`: the account with its verifier coefficient raised.
* `GroupedRules`: the local, layer and request laws of the grouped induction.
-/

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

/-! ## Raising the verifier coefficient -/

section account

variable {J : QReg} {H : Type} (a : Account J H)

/-- The same account, with verifier coefficient `verify + x`. -/
def Account.shift (x : ℝ≥0∞) : Account J H := { a with verify := a.verify + x }

theorem Account.bound_le_shift {A : QReg} (x : ℝ≥0∞) (h : H) (q s : ℕ) (ρ : SubState (A × J)) :
    a.bound h q s ρ ≤ (a.shift x).bound h q s ρ :=
  reserve_mono le_rfl le_rfl le_rfl (add_le_add le_self_add le_rfl) le_rfl

/-- One unit `c` of the coefficient pays an increment `c √(rate wt)` of the bank root. -/
theorem reserve_spend_mul {p p' r w : ℝ≥0∞} (k c e : ℝ≥0∞)
    (h : p' ^ (2⁻¹ : ℝ) ≤ p ^ (2⁻¹ : ℝ) + c * r ^ (2⁻¹ : ℝ)) :
    reserve p' r w k e ≤ reserve p r w (k + c) e := by
  unfold reserve
  rw [add_mul, add_comm (k * _), ← add_assoc]
  exact add_le_add (add_le_add h le_rfl) le_rfl

end account

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M β H : Type} {good : LazyProg X Z S D → Prop} {I : Type}
  {A B C : QReg} (ports : I → SpongePort) (R : QuantumRuntime (recHwSpec X Z S M))

/-! ## Programs without signing requests -/

/-- The direct steps of the runtime, as a runtime of the scalar direct interface. -/
noncomputable def directOf : QuantumRuntime (directSpec (wires ports X Z)) where
  D := R.D
  init := R.init
  step i := R.step (.inl (.inl (.inl (ports i))))

/-- The post-state of a program on the scalar interface, run against the direct steps of `R`.
The signing answer is never used by the programs to which it is applied (`pruned_flow`). -/
noncomputable def flow {α : Type} (y : QComp (QuantumGame.spec (wires ports X Z)) A B α)
    (ρ : SubState (A × R.D)) (a : α) : SubState (B × R.D) :=
  ((runtimeOf (directOf ports R) fun _ ↦ none).run₂ .instruments y).post ρ a

theorem wt_flow {α : Type} (y : QComp (QuantumGame.spec (wires ports X Z)) A B α)
    (ρ : SubState (A × R.D)) (a : α) : wt (flow ports R y ρ a) ≤ wt ρ :=
  ENNReal.ofReal_le_ofReal (DSubInstrument.trace_re_branch_apply_le _ _ ρ.posSemidef)

theorem flow_matrix_pure (ρ : SubState (A × R.D)) :
    (flow ports R (QuantumComp₂.pure () : QComp (QuantumGame.spec (wires ports X Z)) A A Unit)
      ρ ()).matrix = ρ.matrix := by
  unfold flow
  erw [run₂_pure, DSubInstrument.matrix_post]
  erw [SubInstrument.branch_pure_self]
  rfl

theorem flow_matrix_prim {α : Type} (o : LocalSig.instruments.{0}.Op A)
    (k : (b : LocalSig.instruments.Outcome o) →
      QComp (QuantumGame.spec (wires ports X Z)) (LocalSig.instruments.next o b) B α)
    (ρ : SubState (A × R.D)) (a : α) :
    (flow ports R (QuantumComp₂.primBind o k) ρ a).matrix =
      ∑' b, (flow ports R (k b) (((LocalSig.Interp.instruments o).frame R.D).post ρ b) a).matrix := by
  unfold flow
  erw [run₂_primBind, DSubInstrument.matrix_post]
  erw [DSubInstrument.branch_bind_apply]
  rfl

theorem flow_matrix_direct {α : Type} (i : I) (E : QReg) (e : A ≃ wires ports X Z i × E)
    (k : Unit → QComp (QuantumGame.spec (wires ports X Z)) (QReg.of (wires ports X Z i × E)) B α)
    (ρ : SubState (A × R.D)) (a : α) :
    (flow ports R (QuantumComp₂.queryBind (spec := QuantumGame.spec (wires ports X Z))
      (.direct i) E e k) ρ a).matrix =
      ∑' r, (flow ports R (k r)
        ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r) a).matrix := by
  unfold flow
  erw [run₂_queryBind, DSubInstrument.matrix_post]
  erw [DSubInstrument.branch_bind_apply]
  rfl

/-- **Support through a layer.** A property of matrices stable under sums, framed local
operations and direct calls holds after any program without signing requests. -/
theorem flow_preserve (Q : ∀ {A : QReg}, Matrix (A × R.D) (A × R.D) ℂ → Prop)
    (hsum : ∀ {A : QReg} {ι : Type} (f : ι → Matrix (A × R.D) (A × R.D) ℂ),
      (∀ i, Q (f i)) → Q (∑' i, f i))
    (hprim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) (b) (ρ : SubState (A × R.D)),
      Q ρ.matrix → Q (((LocalSig.Interp.instruments o).frame R.D).post ρ b).matrix)
    (hdir : ∀ {A : QReg} (i : I) (E : QReg) (e : A ≃ wires ports X Z i × E)
      (ρ : SubState (A × R.D)), Q ρ.matrix →
        Q (A := QReg.of ((recHwSpec X Z S M).Out (.inl (.inl (.inl (ports i)))) × E))
          ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ ()).matrix)
    (y : QComp (QuantumGame.spec (wires ports X Z)) A B Unit)
    (hy : IFreeM.IsChargeBound y (charge signing) 0) (ρ : SubState (A × R.D))
    (hρ : Q ρ.matrix) : Q (flow ports R y ρ ()).matrix := by
  induction y using QuantumComp₂.inductionOn with
  | pure A a =>
    cases a
    rw [flow_matrix_pure]
    exact hρ
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hy
    rw [flow_matrix_prim]
    exact hsum _ fun b ↦ ih b (hy.2 _) _ (hprim o b ρ hρ)
  | queryBind A B i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hy
    cases i with
    | sign m => exact (Nat.not_succ_le_zero 0 hy.1).elim
    | direct i =>
      rw [flow_matrix_direct]
      exact hsum _ fun r ↦ ih r (hy.2 _) _ (hdir i E e ρ hρ)

variable (v : (s : S) → D s) (sg : Word → Answer (tmplSpec X Z S D M good))
  (suffix : Output → QComp (recHwSpec X Z S M) U C β)
  [MeasurableSpace β] (W : Set β) (G : ∀ A : QReg, Req → Word → Set (A × R.D))
  (hW : MeasurableSet W)

include hW in
/-- **The pruned game through a prefix without signing requests**: the same log and memo,
the continuation at the post-state of the prefix. -/
theorem pruned_flow (y : QComp (QuantumGame.spec (wires ports X Z)) A B Unit)
    (hy : IFreeM.IsChargeBound y (charge signing) 0)
    (g : Unit → QComp (QuantumGame.spec (wires ports X Z)) B U F) (l : Log) (t : Memo)
    (ρ : SubState (A × R.D)) :
    pruned ports R v sg suffix W G (logSigns logLeaf (y.bind g) l) t ρ =
      pruned ports R v sg suffix W G (logSigns logLeaf (g ()) l) t (flow ports R y ρ ()) := by
  have pay := pruned_payoff ports R v sg suffix W G hW (logSigns logLeaf (g ()) l) t
  induction y using QuantumComp₂.inductionOn with
  | pure A a =>
    cases a
    exact congrArg _ (SubState.ext (flow_matrix_pure ports R ρ).symm)
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hy
    change (∑' b, pruned ports R v sg suffix W G (logSigns logLeaf ((k b).bind g) l) t
      (((LocalSig.Interp.instruments o).frame R.D).post ρ b)) = _
    refine (tsum_congr fun b ↦ ih b (hy.2 _) g _ pay).trans ?_
    refine (pay.weight.bind ((LocalSig.Interp.instruments o).frame R.D)
      (fun b ↦ (runtimeOf (directOf ports R) fun _ ↦ none).run₂ .instruments (k b)) () ρ).symm.trans
      ?_
    refine congrArg _ (SubState.ext ?_)
    unfold flow
    rw [run₂_primBind]
    rfl
  | queryBind A B i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hy
    cases i with
    | sign m => exact (Nat.not_succ_le_zero 0 hy.1).elim
    | direct i =>
      change (∑' r, pruned ports R v sg suffix W G (logSigns logLeaf ((k r).bind g) l) t
        ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r)) = _
      refine (tsum_congr fun r ↦ ih r (hy.2 _) g _ pay).trans ?_
      refine (pay.weight.bind (R.queryStep (.inl (.inl (.inl (ports i)))) E e)
        (fun r ↦ (runtimeOf (directOf ports R) fun _ ↦ none).run₂ .instruments (k r)) ()
        ρ).symm.trans ?_
      refine congrArg _ (SubState.ext ?_)
      unfold flow
      rw [run₂_queryBind]
      rfl

/-! ## The grouped induction -/

variable (N : ℕ) {H : Type} (book : Account R.D H) (c : ℝ≥0∞)

/-- The rules of the grouped induction. Validity and the bank are evaluated at direct
counter `0`; a layer is one whole `callMacro`. -/
structure GroupedRules : Prop where
  leaf : ∀ (o : Output) h t s (ρ : SubState (U × R.D)), book.valid h o.2 t 0 s ρ →
    (R.run₂ .instruments (suffix o)).outcomeMeasure ρ W ^ (2⁻¹ : ℝ) ≤ book.bound h 0 s ρ
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) h l t s (ρ : SubState (A × R.D)),
    book.valid h l t 0 s ρ → let d := (LocalSig.Interp.instruments o).frame R.D
    (∀ b, book.valid (A := LocalSig.instruments.next o b) h l t 0 s (d.post ρ b)) ∧
    (∑' b, book.bank (A := LocalSig.instruments.next o b) h s (d.post ρ b)) ≤ book.bank h s ρ
  layer : ∀ {A : QReg} (i : Fin N → I) (E : QReg) (e : A ≃ Parallel.reg N (wires ports X Z) i × E)
    h l t s (ρ : SubState (A × R.D)), book.valid h l t 0 s ρ →
    let σ := flow ports R (Parallel.callMacro i E e) ρ ()
    book.valid h l t 0 s σ ∧
      book.bank h s σ ^ (2⁻¹ : ℝ) ≤ book.bank h s ρ ^ (2⁻¹ : ℝ) + c * (book.rate h s * wt ρ) ^ (2⁻¹ : ℝ)
  request : ∀ k : ℕ, IssueRule R v sg G (book.shift (k * c))

end leanSphincs.QuantumGame.StaticWave.Cut
