module

public import Proof.Quantum.Multi.Compile
public import Proof.Quantum.Multi.Stop
public import Proof.Quantum.Chunk.Layer

/-!
# Runtimes agreeing on cheap ports, logging and direct calls beyond a budget

* `Chunk.run_withStep_congr`: two runtimes on the same register that agree on every port of cost at
  most `W` run a program of cost at most `W` alike.
* `Multi.logSigns_stopFrom`: logging the signing requests commutes with stopping.
* `Multi.countLawOf_directCount_gt`: a program with at most `q` direct calls on every path has no
  counted mass beyond `q` direct calls.
* `Chunk.work`: the slots of a round; a signing request has none.
-/

@[expose] public section

namespace leanSphincs.QuantumGame

open _root_.Quantum IPFunctor MeasureTheory

namespace Chunk

variable {spec : QuantumOracleSpec.{0, 0}}

/-- The runtime `R` with the steps `step` on the same register. -/
def withStep (R : QuantumRuntime spec)
    (step : ∀ i, SubInstrument (spec.In i × R.D) (spec.Out i × R.D) (spec.Result i)) :
    QuantumRuntime spec := ⟨R.D, R.init, step⟩

theorem queryStep_withStep (R : QuantumRuntime spec)
    (s₁ s₂ : ∀ i, SubInstrument (spec.In i × R.D) (spec.Out i × R.D) (spec.Result i)) {A : QReg}
    (i : spec.Port) (E : QReg) (ℓ : A ≃ spec.In i × E) (e : s₁ i = s₂ i) :
    (withStep R s₁).queryStep i E ℓ = (withStep R s₂).queryStep i E ℓ := by
  unfold QuantumRuntime.queryStep
  exact congrArg (fun st : SubInstrument (spec.In i × R.D) (spec.Out i × R.D) (spec.Result i) ↦
    (SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ R.D)).bind fun _ ↦ (st.frame E).bind fun r ↦
    (SubInstrument.relabel (QuantumRuntime.queryEquivOut (spec.Out i) R.D E)).bind fun _ ↦
      SubInstrument.pure r) e

theorem run_liftBind_prim (Rt : QuantumRuntime spec) {X : QReg → Type} {A : QReg}
    (o : LocalSig.instruments.{0}.Op A)
    (k : (b : (QuantumComp.Cmd.prim (spec := spec) o).Resp) → IFreeM (Cmds spec) X
      ((QuantumComp.Cmd.prim (spec := spec) o).next b)) :
    Rt.run .instruments (IFreeM.liftBind (QuantumComp.Cmd.prim o) k) =
      ((LocalSig.Interp.instruments o).frame Rt.D).bind fun b ↦
        Rt.run .instruments (k (ULift.up b)) :=
  rfl

theorem run_liftBind_query (Rt : QuantumRuntime spec) {X : QReg → Type} {A : QReg}
    (i : spec.Port) (E : QReg) (ℓ : A ≃ spec.In i × E)
    (k : (b : (QuantumComp.Cmd.query (L := LocalSig.instruments.{0}) i E ℓ).Resp) →
      IFreeM (Cmds spec) X ((QuantumComp.Cmd.query (L := LocalSig.instruments.{0}) i E ℓ).next b)) :
    Rt.run .instruments (IFreeM.liftBind (QuantumComp.Cmd.query i E ℓ) k) =
      DSubInstrument.bind (Rt.queryStep i E ℓ) fun r ↦ Rt.run .instruments (k (ULift.up r)) :=
  rfl

theorem run_ipure (Rt : QuantumRuntime spec) {X : QReg → Type} {A : QReg} (x : X A) :
    Rt.run .instruments (IFreeM.pure (P := Cmds spec) x) =
      DSubInstrument.ret (fun p : Σ u, X u ↦ p.1 × Rt.D) ⟨A, x⟩ :=
  rfl

/-- Two runtimes on the same register, whose steps agree on every port of cost at most `W`, run
every program of cost at most `W` alike. -/
theorem run_withStep_congr (R : QuantumRuntime spec)
    (s₁ s₂ : ∀ i, SubInstrument (spec.In i × R.D) (spec.Out i × R.D) (spec.Result i))
    (c : Charge spec) (cost : spec.Port → ℕ)
    (hc : ∀ (A : QReg) i (E : QReg) (ℓ : A ≃ spec.In i × E), c A (.query i E ℓ) = cost i) {W : ℕ}
    (hs : ∀ i, cost i ≤ W → s₁ i = s₂ i) {X : QReg → Type} {A : QReg}
    {x : IFreeM (Cmds spec) X A} (hx : IFreeM.IsChargeBound x c W) :
    (withStep R s₁).run .instruments x = (withStep R s₂).run .instruments x := by
  induction x using IFreeM.inductionOn generalizing W with
  | pure _ x => exact (run_ipure (withStep R s₁) x).trans (run_ipure (withStep R s₂) x).symm
  | liftBind _ a k ih =>
      replace hx := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hx
      have hs' : ∀ i, cost i ≤ W - c _ a → s₁ i = s₂ i :=
        fun i hi ↦ hs i (hi.trans (Nat.sub_le _ _))
      cases a with
      | prim o =>
          refine (run_liftBind_prim (withStep R s₁) o k).trans
            (Eq.trans ?_ (run_liftBind_prim (withStep R s₂) o k).symm)
          exact congrArg _ (funext fun b ↦ ih _ hs' (hx.2 _))
      | query i E ℓ =>
          refine (run_liftBind_query (withStep R s₁) i E ℓ k).trans
            (Eq.trans ?_ (run_liftBind_query (withStep R s₂) i E ℓ k).symm)
          rw [queryStep_withStep R s₁ s₂ i E ℓ (hs i ((hc _ i E ℓ).symm.le.trans hx.1))]
          exact congrArg _ (funext fun r ↦ ih _ hs' (hx.2 _))

/-- A runtime whose steps on ports of cost at most `W` are replaced by equal ones runs every
program of cost at most `W` as the original. -/
theorem run_withStep_eq (R : QuantumRuntime spec)
    (s : ∀ i, SubInstrument (spec.In i × R.D) (spec.Out i × R.D) (spec.Result i))
    (c : Charge spec) (cost : spec.Port → ℕ)
    (hc : ∀ (A : QReg) i (E : QReg) (ℓ : A ≃ spec.In i × E), c A (.query i E ℓ) = cost i) {W : ℕ}
    (hs : ∀ i, cost i ≤ W → s i = R.step i) {X : QReg → Type} {A : QReg}
    {x : IFreeM (Cmds spec) X A} (hx : IFreeM.IsChargeBound x c W) :
    (withStep R s).run .instruments x = R.run .instruments x :=
  run_withStep_congr R s R.step c cost hc hs hx

end Chunk

namespace Multi

variable {J : Type} {T : J → QReg} {n : ℕ}

theorem isChargeBound_logSigns {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u)
    (c : Charge (taggedSpec n T)) {A : QReg}
    {x : IFreeM (Cmds (taggedSpec n T)) X A} {W : ℕ} (hx : IFreeM.IsChargeBound x c W)
    (log : Log n) : IFreeM.IsChargeBound (logSigns leaf x log) c W := by
  induction x using IFreeM.inductionOn generalizing W log with
  | pure _ _ => trivial
  | liftBind _ a k ih =>
      replace hx := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hx
      exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨hx.1, fun b ↦ ih b (hx.2 b) _⟩

/-- Logging the signing requests commutes with stopping. -/
theorem logSigns_stopFrom {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u)
    (c d : Charge (taggedSpec n T)) {A : QReg} (x : IFreeM (Cmds (taggedSpec n T)) X A)
    (q s : ℕ) (log : Log n) :
    logSigns leaf (QuantumGame.stopFrom c d q s x) log =
      QuantumGame.stopFrom c d q s (logSigns leaf x log) := by
  induction x using IFreeM.inductionOn generalizing q s log with
  | pure _ _ => rfl
  | liftBind _ a k ih =>
      by_cases h : c _ a ≤ q ∧ d _ a ≤ s
      · rw [stopFrom_liftBind_of_le h, logSigns, logSigns, stopFrom_liftBind_of_le h]
        exact congrArg (IFreeM.liftBind a) (funext fun b ↦ ih b _ _ _)
      · rw [stopFrom_liftBind_of_not h, logSigns_abort, logSigns, stopFrom_liftBind_of_not h]

/-! ## Direct calls beyond a path budget -/

/-- A program with at most `q` direct calls on every path, counted from `d`, has no branch with
more than `d + q` direct calls. -/
theorem branch_run_countFrom_direct_gt (Rt : QuantumRuntime (taggedSpec n T))
    (c₂ : Charge (taggedSpec n T)) {B : QReg} {α : Type} {A : QReg}
    {x : IFreeM (Cmds (taggedSpec n T)) (QuantumComp₂.Leaf B α) A} {q : ℕ}
    (hx : IFreeM.IsChargeBound x (charge direct) q) (d b : ℕ)
    (p : Σ u, QuantumComp₂.Leaf B (α × ℕ × ℕ) u) (hp : d + q < p.2.2.2.1) :
    (Rt.run .instruments (countFrom (charge direct) c₂ countLeaf x (d, b))).branch p = 0 := by
  induction x using IFreeM.inductionOn generalizing q d b with
  | pure _ l =>
      refine DSubInstrument.branch_ret_of_ne _ fun e ↦ ?_
      subst e
      exact (Nat.not_lt.2 (Nat.le_add_right d q)) hp
  | liftBind _ a k ih =>
      replace hx := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hx
      exact branch_run_liftBind_eq_zero Rt a _ p fun r ↦ ih r (hx.2 r) _ _ (by
        have := hx.1
        dsimp only
        omega)

/-- A program with at most `q` direct calls on every path has no counted mass beyond `q`. -/
theorem countLawOf_directCount_gt (O : QuantumRuntime (directSpec T)) (h : Honest n)
    (a : TaggedAdversary n T) {q : ℕ}
    (ha : IFreeM.IsChargeBound (a fun u ↦ (h u).pk) (charge direct) q) :
    countLawOf O h a {z | q < directCount z} = 0 := by
  let : MeasurableSpace (GameResult n) := ⊤
  change ((runtimeOf O (fun u => (h u).sign)).run₂ .instruments _).outcomeMeasure _ _ = 0
  rw [DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top]
  refine tsum_eq_zero_iff.2 fun z ↦ ?_
  by_cases hz : q < directCount z
  · have h0 : ((runtimeOf O (fun u => (h u).sign)).run₂ .instruments
        (counted (logged (a (fun u => (h u).pk))))).branch z = 0 :=
      branch_run_countFrom_direct_gt _ _ (isChargeBound_logSigns _ _ ha []) 0 0 _
        (by simpa [directCount] using hz)
    rw [h0]
    simp
  · rw [Set.indicator_of_notMem hz, mul_zero]

end Multi

/-! ## The slots of a round -/

namespace Chunk

open Multi

variable {n : ℕ}

/-- The slots of a round; a signing request has none. -/
def work : TaggedPort n ℕ → ℕ
  | .direct w => w
  | .sign .. => 0

end Chunk

end leanSphincs.QuantumGame
