module

public import Proof.Quantum.Multi.Compile
public import Proof.Quantum.Multi.Stop
public import Proof.Quantum.Chunk.Layer

/-!
# Counting the calls of split rounds

* `IFreeM.IsChargeBound.substitute₂`: a substitution whose replacement trees cost at most a
  given function of the command, under two path budgets of the source, has the budget `g d W`
  if `g` absorbs the cost of each command.
* `Chunk.isChargeBound_split_direct`: a tagged program with at most `d` rounds and `W` slots in
  all becomes, by `split hP W`, a program with at most `chunkBudget P d W ≤ 2 * d` direct calls
  when `W < P * d`.
* `Chunk.run_withStep_congr`: two runtimes on the same register that agree on every port of cost at
  most `W` run a program of cost at most `W` alike.
* `Multi.logSigns_stopFrom`: logging the signing requests commutes with stopping.
* `Multi.countLawOf_directCount_gt`: a program with at most `q` direct calls on every path has no
  counted mass beyond `q` direct calls.
-/

@[expose] public section

universe uI uA uB uC uD uX

namespace IPFunctor.IFreeM

variable {I : Type uI} {P : Endo.{uI, uA, uB} I} {Q : Endo.{uI, uC, uD} I}
  {X : I → Type uX} {c₁ c₂ : (s : I) → P.A s → ℕ} {c' : (s : I) → Q.A s → ℕ}

/-- Two path budgets of the source bound the target when the budget function `g` absorbs the
cost of the replacement tree of each command. -/
theorem IsChargeBound.substitute₂ (h : CommandSubstitution P Q) (cost : (s : I) → P.A s → ℕ)
    (hh : ∀ s a, (h s a).IsChargeBound c' (cost s a)) (g : ℕ → ℕ → ℕ)
    (hg : ∀ s a d W, c₁ s a ≤ d → c₂ s a ≤ W → cost s a + g (d - c₁ s a) (W - c₂ s a) ≤ g d W)
    {s : I} {x : IFreeM P X s} {d W : ℕ} (h₁ : x.IsChargeBound c₁ d)
    (h₂ : x.IsChargeBound c₂ W) : (x.substitute h).IsChargeBound c' (g d W) := by
  induction x using IFreeM.inductionOn generalizing d W with
  | pure _ _ => simp only [substitute_pure, isChargeBound_pure]
  | liftBind s a next ih =>
      rw [substitute_liftBind]
      refine IsChargeBound.mono (isChargeBound_bind (hh s a) ?_) (hg s a d W h₁.1 h₂.1)
      intro t ⟨b, e⟩
      cases e
      exact ih b (h₁.2 b) (h₂.2 b)

end IPFunctor.IFreeM

namespace leanSphincs.QuantumGame

open _root_.Quantum IPFunctor MeasureTheory

/-! ## Runtimes that agree on cheap ports -/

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

/-! ## Logging and stopping -/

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

theorem isChargeBound_logged (c : Charge (taggedSpec n T)) {A B : QReg} {α : Type}
    {x : QComp (taggedSpec n T) A B α} {W : ℕ} (hx : IFreeM.IsChargeBound x c W) :
    IFreeM.IsChargeBound (logged x) c W :=
  isChargeBound_logSigns _ c hx []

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

/-! ## The direct calls of split rounds -/

namespace Chunk

open Multi

variable {n : ℕ} {C : QReg} {P : ℕ}

/-- The slots of a round; a signing request has none. -/
def work : TaggedPort n ℕ → ℕ
  | .direct w => w
  | .sign .. => 0

/-- The calls of the block of a round. -/
def chunkCost (P : ℕ) : TaggedPort n ℕ → ℕ
  | .direct w => chunks P w
  | .sign .. => 0

/-- The direct calls after splitting at most `d` rounds of at most `W` slots in all. -/
def chunkBudget (P d W : ℕ) : ℕ := if d = 0 then 0 else d + W / P

theorem chunkBudget_step (P d W w : ℕ) (hd : 1 ≤ d) (hw : w ≤ W) :
    chunks P w + chunkBudget P (d - 1) (W - w) ≤ chunkBudget P d W := by
  have h : w / P + (W - w) / P ≤ (w + (W - w)) / P := Nat.div_add_div_le_add_div
  rw [Nat.add_sub_cancel' hw] at h
  have h2 : w / P ≤ W / P := Nat.div_le_div_right hw
  unfold chunkBudget chunks
  generalize w / P = a at *
  generalize (W - w) / P = b at *
  generalize W / P = e at *
  split_ifs <;> omega

theorem chunkBudget_le (hP : 0 < P) {d W : ℕ} (h : W < P * d) : chunkBudget P d W ≤ 2 * d := by
  unfold chunkBudget
  split_ifs with hd
  · exact Nat.zero_le _
  · have : W / P < d := (Nat.div_lt_iff_lt_mul hP).2 (by rw [Nat.mul_comm]; exact h)
    omega

variable (hP : 0 < P)

/-- **Splitting rounds.** At most `d` rounds of at most `W` slots in all become at most
`chunkBudget P d W` direct calls of width `P`. -/
theorem isChargeBound_split_direct {X : QReg → Type} {A : QReg} (W : ℕ)
    {x : QuantumComp LocalSig.instruments.{0} (taggedSpec n (wideReg C)) X A} {d : ℕ}
    (h₁ : IFreeM.IsChargeBound x (Multi.charge Multi.direct) d) (h₂ : IFreeM.IsChargeBound x (Multi.charge work) W) :
    IFreeM.IsChargeBound (Compile.translate (split (C := C) hP W) x) (Multi.charge Multi.direct)
      (chunkBudget P d W) := by
  have := IFreeM.IsChargeBound.substitute₂ (Compile.subst (n := n) (split (C := C) hP W))
    (c' := Multi.charge Multi.direct) (c₁ := Multi.charge Multi.direct) (c₂ := Multi.charge work)
    (Multi.charge (chunkCost P))
    (fun A a ↦ by
      rcases a with o | ⟨w | ⟨u, m⟩, E, ℓ⟩
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩
      · show IFreeM.IsChargeBound _ _ (chunks P w)
        exact (IFreeM.isChargeBound_bind
          (Multi.isChargeBound_embed_direct (isTotalQueryBound_frameBlock
            (show QuantumComp.IsTotalQueryBound ((split (C := C) hP W).blk w) (chunks P w) from
              isTotalQueryBound_splitBlk hP W w) E ℓ))
          fun _ _ ↦ IFreeM.isChargeBound_pure _ 0).mono (Nat.add_zero _).le
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩)
    (chunkBudget P)
    (fun A a d' W' hd hw ↦ by
      rcases a with o | ⟨w | ⟨u, m⟩, E, ℓ⟩
      · change 0 + chunkBudget P (d' - 0) (W' - 0) ≤ _
        simp
      · exact chunkBudget_step P d' W' w hd hw
      · change 0 + chunkBudget P (d' - 0) (W' - 0) ≤ _
        simp)
    h₁ h₂
  exact this

end Chunk

end leanSphincs.QuantumGame
