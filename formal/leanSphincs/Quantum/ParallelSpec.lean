module

public import leanSphincs.Quantum.Rounds
public import leanSphincs.Quantum.MixedEventBound
public import VCVio.Quantum.Oracle.Emulated

@[expose] public section

/-!
# The parallel signature: round ports beside the single ports

Slice T4 of `quantum-security/qrpm-design.md` (§3.7, §5). A program in the parallel-query model
calls an oracle in *rounds*: `Quantum/Rounds.lean` defines a round of `width` calls as the calls
made one after the other (`seqCalls`) and proves that a runtime answers it by the round step
`QuantumRuntime.roundStep`. This file turns rounds into ports of their own, so that a program can
be *charged* by rounds (the depth `attacker_depth` of the design note) and so that the simulation
of §3.7 can replace a round of the permutation by rounds of the decomposed oracle.

* `RoundPort PortName`: the port `.round width calls` of a round of the ports `calls 0, …,
  calls (width - 1)`, named by `PortName`.
* `parallelSpec spec portOf`: the signature with the single ports of `spec` on the left and a
  round port for every tuple of names on the right; `portOf : PortName → spec.Port` says which
  port of `spec` a name stands for.
* `QuantumRuntime.parallel R portOf`: the runtime `R` extended by the round ports, each answered
  by `roundStep`.
* `serializeRounds portOf`: the substitution replacing every round by its calls in order;
  `QuantumRuntime.run_substitute_serializeRounds`: **serialization is exact**, a parallel program
  against `R.parallel portOf` runs as its serialization against `R`.
* `widthCharge portOf c`, `roundCharge portOf c`: the calls a command makes, counted by the
  charge `c` on the ports of `spec`, and whether it makes any; the width and depth budgets of
  the design note. `isChargeBound_substitute_serializeRounds` carries a width budget to the
  serialization.
* `QuantumRuntime.roundKraus`, `QuantumRuntime.branch_roundStep_of_conj`: a round of Kraus
  steps is the Kraus map of the product of the Kraus operators, each beside the identity on the
  components it does not touch.
* `parallelWeight portOf W`, `QuantumRuntime.totalWeight_substitute_serializeRounds`: a summed
  weight (`totalWeight`) that vanishes on the ports a round can call is the same on the parallel
  program and on its serialization.

The permutation oracle of `Quantum/Model.lean` and the parallel SUF-CMA game of
`Quantum/ParallelGame.lean` serialize rounds in the same way (`serialize`); the generic
substitution of this file is what the lockstep simulation (`Quantum/Lockstep.lean`) and the
parallel event bound (`Quantum/ParallelEventBound.lean`) work with.
-/

open IPFunctor Quantum Quantum.SubInstrument
open scoped ENNReal ComplexOrder Kronecker

universe u v w w₁ u₁ v₁

namespace Quantum.QuantumRuntime

open leanSphincs.Quantum.Rounds

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec)

/-! ## Rounds of Kraus steps -/

/-- The Kraus operator of a round whose steps have the Kraus operators `kraus port r` at the
result `r`: the relabellings of `roundStep` around `kraus (calls 0) (results 0)` and the round of
the other calls, each beside the identity on the components it does not touch. -/
noncomputable def roundKraus
    (kraus : ∀ port, spec.Result port → Matrix (spec.Out port × R.D) (spec.In port × R.D) ℂ) :
    {width : ℕ} → (calls : Fin width → spec.Port) → RoundResult spec calls →
      Matrix (roundOut spec calls × R.D) (roundIn spec calls × R.D) ℂ
  | 0, calls, _ => basisMatrix ((roundZeroEquiv calls).prodCongr (Equiv.refl R.D))
  | _ + 1, calls, results =>
    basisMatrix (R.roundJoin calls) *
      (roundKraus kraus (fun i ↦ calls i.succ) (Fin.tail results) ⊗ₖ
        (1 : Matrix (spec.Out (calls 0)) (spec.Out (calls 0)) ℂ)) *
      basisMatrix (R.roundShift calls) *
      (kraus (calls 0) (results 0) ⊗ₖ (1 : Matrix (roundIn spec (fun i ↦ calls i.succ))
        (roundIn spec (fun i ↦ calls i.succ)) ℂ)) *
      basisMatrix (R.roundSplit calls)

/-- Relabelling, then returning a value other than `a`, has no branch at `a`. -/
theorem branch_relabel_bind_pure_of_ne {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T] {α : Type*} (e : S ≃ T) {a b : α} (h : a ≠ b) :
    ((relabel e).bind fun _ ↦ SubInstrument.pure b).branch a = 0 := by
  rw [DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_of_ne h, LinearMap.zero_comp]

/-- **A round of Kraus steps is a Kraus map.** If every step of `R` at the result `r` is the
Kraus map of `kraus port r`, the round step at the results `results` is the Kraus map of
`roundKraus kraus calls results`. -/
theorem branch_roundStep_of_conj
    (kraus : ∀ port, spec.Result port → Matrix (spec.Out port × R.D) (spec.In port × R.D) ℂ)
    (hkraus : ∀ port r, (R.step port).branch r = MatrixMap.conj (kraus port r)) {width : ℕ}
    (calls : Fin width → spec.Port) (results : RoundResult spec calls) :
    (R.roundStep calls).branch results = MatrixMap.conj (R.roundKraus kraus calls results) := by
  induction width with
  | zero =>
    obtain rfl : results = finZeroElim := funext fun i ↦ i.elim0
    rw [roundStep_zero, SubInstrument.map_eq_bind_pure, DSubInstrument.branch_bind_unit,
      SubInstrument.branch_pure_self, LinearMap.id_comp, branch_relabel]
    rfl
  | succ width ih =>
    have hzero : ∀ r results', (r ≠ results 0 ∨ results' ≠ Fin.tail results) →
        ((relabel (R.roundJoin calls)).bind fun _ ↦
          SubInstrument.pure (Fin.cons (α := fun i ↦ spec.Result (calls i)) r results')).branch
            results = 0 := by
      intro r results' h
      refine branch_relabel_bind_pure_of_ne _ fun he ↦ ?_
      rcases h with h | h
      · exact h ((Fin.cons_zero _ _).symm.trans (congrFun he 0).symm)
      · exact h ((Fin.tail_cons _ _).symm.trans (congrArg Fin.tail he).symm)
    refine LinearMap.ext fun ρ ↦ ?_
    rw [roundStep_succ, DSubInstrument.branch_bind_unit, LinearMap.comp_apply,
      DSubInstrument.branch_bind_apply, tsum_eq_single (results 0) fun r hr ↦ ?_]
    · rw [DSubInstrument.branch_bind_unit, LinearMap.comp_apply,
        DSubInstrument.branch_bind_apply, tsum_eq_single (Fin.tail results) fun results' h ↦ ?_]
      · rw [Fin.cons_self_tail, DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self,
          LinearMap.id_comp, DSubInstrument.branch_frame_apply, DSubInstrument.branch_frame_apply,
          hkraus, ih, MatrixMap.amplify_conj, MatrixMap.amplify_conj, branch_relabel,
          branch_relabel, branch_relabel, roundKraus]
        simp only [MatrixMap.conj_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      · rw [hzero _ _ (.inr h), LinearMap.zero_apply]
    · simp only [DSubInstrument.branch_bind_unit, LinearMap.comp_apply,
        DSubInstrument.branch_bind_apply, fun results' ↦ hzero r results' (.inl hr),
        LinearMap.zero_apply, tsum_zero]

end Quantum.QuantumRuntime

namespace leanSphincs.Quantum.Parallel

open _root_.Quantum leanSphincs.Quantum.Rounds

variable {spec : QuantumOracleSpec.{u₁, v₁}}

/-! ## The parallel signature -/

/-- A round of calls of the ports named by `PortName`: its width and the name of the port of
each call. -/
inductive RoundPort (PortName : Type u₁) : Type u₁
  /-- The round of the calls `calls 0, …, calls (width - 1)`. -/
  | round (width : ℕ) (calls : Fin width → PortName)

variable (spec) {PortName : Type u₁} (portOf : PortName → spec.Port)

/-- The round ports alone: a round of the ports named by `PortName` acts on their registers side
by side and reports all their results. -/
@[reducible]
def roundSpec : QuantumOracleSpec.{u₁, v₁} where
  Port := RoundPort PortName
  In | .round _ calls => roundIn spec fun i ↦ portOf (calls i)
  Out | .round _ calls => roundOut spec fun i ↦ portOf (calls i)
  Result | .round _ calls => RoundResult spec fun i ↦ portOf (calls i)

/-- **The parallel signature**: the single ports of `spec` (on the left) and a round port for
every tuple of names (on the right). -/
@[reducible]
def parallelSpec : QuantumOracleSpec.{u₁, v₁} :=
  spec.sum (roundSpec spec portOf)

variable {spec}

/-- The calls a command of the parallel signature makes, counted by the charge `c` on the ports
of `spec`: a single call of `port` costs `c port`, a round the sum over its calls. -/
def widthCharge (c : spec.Port → ℕ) : (parallelSpec spec portOf).Port → ℕ
  | .inl port => c port
  | .inr (.round _ calls) => ∑ i, c (portOf (calls i))

/-- Whether a command of the parallel signature makes a call charged by `c`: one for a single
charged call or a round with a charged call, zero otherwise. The depth `attacker_depth` of the
design note counts the commands with `roundCharge portOf c = 1`. -/
def roundCharge (c : spec.Port → ℕ) (command : (parallelSpec spec portOf).Port) : ℕ :=
  if widthCharge portOf c command = 0 then 0 else 1

/-- A command's round count is at most its width. -/
theorem roundCharge_le_widthCharge (c : spec.Port → ℕ) (command : (parallelSpec spec portOf).Port) :
    roundCharge portOf c command ≤ widthCharge portOf c command := by
  unfold roundCharge
  split_ifs <;> omega

/-- **The parallel runtime**: single calls as in `R`, rounds by `QuantumRuntime.roundStep`. It is
`R` extended by the round ports, so `QuantumRuntime.run_liftOrdinary` applies to it. -/
noncomputable def _root_.Quantum.QuantumRuntime.parallel (R : QuantumRuntime spec) :
    QuantumRuntime (parallelSpec spec portOf) :=
  R.extend fun | .round _ calls => R.roundStep fun i ↦ portOf (calls i)

/-- **A round is its calls, in order**: local operations and single calls stay, a round becomes
`seqCalls`. -/
noncomputable def serializeRounds :
    CommandSubstitution
      (QuantumComp.toIPFunctor LocalSig.instruments.{v₁} (parallelSpec spec portOf))
      (QuantumComp.toIPFunctor LocalSig.instruments.{v₁} spec)
  | _, .prim o => QuantumComp.primBind o fun b ↦ QuantumComp.pure ⟨ULift.up b, rfl⟩
  | _, .query (.inl port) remainder split =>
      QuantumComp.queryBind (spec := spec) port remainder split fun r ↦
        QuantumComp.pure ⟨ULift.up r, rfl⟩
  | _, .query (.inr (.round _ calls)) remainder split =>
      QuantumComp.bind
        (seqCalls (fun i ↦ portOf (calls i)) remainder
          (B := QReg.of (roundOut spec (fun i ↦ portOf (calls i)) × remainder)) split
          (Equiv.refl _)) fun _ leaf ↦ QuantumComp.pure ⟨ULift.up leaf.2, leaf.1.symm⟩

/-- **Budgets of the serialization.** A parallel program within the width budget `n` for the
charge `c` makes calls of charge at most `n` once each round is replaced by its calls. -/
theorem isChargeBound_substitute_serializeRounds (c : spec.Port → ℕ) {W : QReg → Type*}
    {A : QReg} {x : QuantumComp LocalSig.instruments.{v₁} (parallelSpec spec portOf) W A} {n : ℕ}
    (hx : IFreeM.IsChargeBound x (callCharge (widthCharge portOf c)) n) :
    IFreeM.IsChargeBound (IFreeM.substitute (serializeRounds portOf) x) (callCharge c) n := by
  refine IFreeM.IsChargeBound.substitute (serializeRounds portOf) (fun A cmd ↦ ?_) hx
  rcases cmd with o | ⟨port | ⟨width, calls⟩, remainder, split⟩
  · exact ⟨le_rfl, fun _ ↦ trivial⟩
  · exact ⟨le_rfl, fun _ ↦ trivial⟩
  · exact IFreeM.isChargeBound_bind (n₂ := 0)
      (isChargeBound_seqCalls (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ le_rfl) remainder split _)
      fun _ _ ↦ trivial

end leanSphincs.Quantum.Parallel

namespace Quantum.QuantumRuntime

open leanSphincs.Quantum.Rounds leanSphincs.Quantum.Parallel

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {PortName : Type u₁}
  (portOf : PortName → spec.Port)

/-! ## Serialization is exact -/

/-- Sequencing after the run of a fixed-register program sees only its leaves on `B`. -/
theorem bind_run_eq_bind_run₂ {L : LocalSig.{u, v}} (I : L.Interp) {A B : QReg} {α : Type w}
    {Y : QReg → Type w₁} (x : QuantumComp₂ L spec A B α)
    (g : (leaf : Σ u, QuantumComp₂.Leaf B α u) →
      DSubInstrument (leaf.1 × R.D) (Σ u, Y u) fun q ↦ q.1 × R.D) :
    (R.run I x).bind g = DSubInstrument.bind (R.run₂ I x) fun a ↦ g ⟨B, rfl, a⟩ :=
  DSubInstrument.ext <| funext fun q ↦ LinearMap.ext fun ρ ↦ by
    rw [DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply,
      ← (QuantumComp₂.leafEquiv B α).tsum_eq]
    rfl

/-- The call of a round port of `R.parallel portOf` is the run of its calls against `R`. -/
theorem queryStep_parallel_round {width : ℕ} (calls : Fin width → PortName) (remainder : QReg)
    {A : QReg} (split : A ≃ roundIn spec (fun i ↦ portOf (calls i)) × remainder) :
    (R.parallel portOf).queryStep (.inr (.round width calls)) remainder split =
      R.run₂ .instruments (seqCalls (fun i ↦ portOf (calls i)) remainder
        (B := QReg.of (roundOut spec (fun i ↦ portOf (calls i)) × remainder)) split
        (Equiv.refl _)) := by
  rw [run₂_seqCalls]
  rfl

/-- Running a fixed-register program followed by a continuation on its leaves. -/
theorem run_bind_leaf {L : LocalSig.{u, v}} (I : L.Interp) {A B : QReg} {α : Type w}
    {Y : QReg → Type w₁} (x : QuantumComp₂ L spec A B α)
    (g : ∀ u, QuantumComp₂.Leaf B α u → QuantumComp L spec Y u) :
    R.run I (IFreeM.bind x g) =
      DSubInstrument.bind (R.run₂ I x) fun a ↦ R.run I (g B ⟨rfl, a⟩) :=
  (R.run_bind I x g).trans (R.bind_run_eq_bind_run₂ I x _)

/-- **Serialization is exact.** A parallel program run against `R.parallel portOf` runs as the
program with each round replaced by its calls, run against `R`. -/
theorem run_substitute_serializeRounds {W : QReg → Type w} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{v₁} (parallelSpec spec portOf) W A) :
    R.run .instruments (IFreeM.substitute (serializeRounds portOf) x) =
      (R.parallel portOf).run .instruments x := by
  induction x using QuantumComp.inductionOn with
  | pure _ y => exact (R.run_pure _ y).trans ((R.parallel portOf).run_pure _ y).symm
  | primBind _ o k ih =>
    exact congrArg (DSubInstrument.bind ((LocalSig.Interp.instruments o).frame R.D)) (funext ih)
  | queryBind _ command remainder split k ih =>
    rcases command with port | ⟨width, calls⟩
    · exact congrArg (DSubInstrument.bind (R.queryStep port remainder split)) (funext ih)
    · exact (congrArg (R.run .instruments) (IFreeM.bind_assoc _ _ _)).trans
        ((R.run_bind_leaf _ _ _).trans
          ((congrArg (DSubInstrument.bind _) (funext ih)).trans
            (congrArg (fun p ↦ DSubInstrument.bind p fun r ↦
              (R.parallel portOf).run .instruments (k r))
              (R.queryStep_parallel_round portOf calls remainder split).symm)))

/-! ## Weights of the serialization -/

section weight

variable {K : spec.Port → Type*} [∀ port, Fintype (K port)]
  {Φ : ∀ port, MatrixMap (spec.In port × R.D) (K port)}

/-- The calls of a round have no weight when the weight vanishes on their ports. -/
theorem totalWeight_seqCalls_eq_zero (hΦ : ∀ port, (Φ port).IsCP) {width : ℕ}
    (calls : Fin width → spec.Port) (hcalls : ∀ i, Φ (calls i) = 0) (remainder : QReg)
    {A B : QReg} (split : A ≃ roundIn spec calls × remainder)
    (post : roundOut spec calls × remainder ≃ B) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : ρ.PosSemidef) :
    R.totalWeight .instruments (fun port σ ↦ ENNReal.ofReal (Φ port σ).trace.re)
      (seqCalls calls remainder split post) ρ = 0 := by
  induction width generalizing remainder A B ρ with
  | zero =>
    exact (R.totalWeight_primBind _ _ _ ρ).trans
      (tsum_eq_zero_iff.mpr fun _ ↦ R.totalWeight_pure _ _ _)
  | succ width ih =>
    refine (R.totalWeight_queryBind _ _ _ _ _ ρ).trans ?_
    rw [hcalls 0, LinearMap.zero_apply, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero,
      zero_add]
    refine tsum_eq_zero_iff.mpr fun r ↦ ?_
    have hb := (R.queryStep (calls 0) _ (seqSplitIn calls remainder split)).posSemidef_branch_apply
      r hρ
    rw [QuantumComp₂.map_eq_bind_pure]
    refine (R.totalWeight_bind _ hΦ
      (seqCalls (fun i ↦ calls i.succ) _ (seqShift calls remainder)
        (seqPost calls remainder post)) _ hb).trans ?_
    rw [ih _ (fun i ↦ hcalls i.succ) _ _ _ hb, zero_add]
    refine tsum_eq_zero_iff.mpr fun ⟨u, h, a⟩ ↦ ?_
    subst h
    exact R.totalWeight_pure _ _ _

/-- The weight of the calls of a round followed by a continuation, when the weight vanishes on
the ports of the round: the weights of the continuations from the branches of the round. -/
theorem totalWeight_bind_seqCalls (hΦ : ∀ port, (Φ port).IsCP) {width : ℕ}
    (calls : Fin width → spec.Port) (hcalls : ∀ i, Φ (calls i) = 0) (remainder : QReg)
    {A B : QReg} (split : A ≃ roundIn spec calls × remainder)
    (post : roundOut spec calls × remainder ≃ B) {W : QReg → Type w₁}
    (g : ∀ u, QuantumComp₂.Leaf B (RoundResult spec calls) u →
      QuantumComp LocalSig.instruments.{v₁} spec W u)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.totalWeight .instruments (fun port σ ↦ ENNReal.ofReal (Φ port σ).trace.re)
      (IFreeM.bind (seqCalls calls remainder split post) g) ρ =
      ∑' results, R.totalWeight .instruments (fun port σ ↦ ENNReal.ofReal (Φ port σ).trace.re)
        (g B ⟨rfl, results⟩)
        ((R.run₂ .instruments (seqCalls calls remainder split post)).branch results ρ) := by
  refine (R.totalWeight_bind _ hΦ _ g hρ).trans ?_
  rw [R.totalWeight_seqCalls_eq_zero hΦ calls hcalls remainder split post hρ, zero_add]
  exact ((QuantumComp₂.leafEquiv B _).tsum_eq _).symm

/-- A weight on the calls of `spec` as a weight on the calls of the parallel signature: single
calls keep their weight, rounds have none. -/
def _root_.leanSphincs.Quantum.Parallel.parallelWeight {D : Type*}
    (weight : ∀ port, Matrix (spec.In port × D) (spec.In port × D) ℂ → ℝ≥0∞) :
    ∀ command, Matrix ((parallelSpec spec portOf).In command × D)
      ((parallelSpec spec portOf).In command × D) ℂ → ℝ≥0∞
  | .inl port => weight port
  | .inr _ => fun _ ↦ 0

/-- **Weights of the serialization.** For a weight that vanishes on the ports a round can call,
the summed weight of the serialization is the summed weight of the parallel program on its single
calls. -/
theorem totalWeight_substitute_serializeRounds (hΦ : ∀ port, (Φ port).IsCP)
    (hvanish : ∀ name, Φ (portOf name) = 0) {W : QReg → Type w} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{v₁} (parallelSpec spec portOf) W A)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.totalWeight .instruments (fun port σ ↦ ENNReal.ofReal (Φ port σ).trace.re)
        (IFreeM.substitute (serializeRounds portOf) x) ρ =
      (R.parallel portOf).totalWeight .instruments
        (parallelWeight portOf fun port σ ↦ ENNReal.ofReal (Φ port σ).trace.re) x ρ := by
  induction x using QuantumComp.inductionOn with
  | pure _ y =>
    exact (R.totalWeight_pure _ y ρ).trans ((R.parallel portOf).totalWeight_pure _ y ρ).symm
  | primBind _ o k ih =>
    exact (R.totalWeight_primBind _ o
      (fun b ↦ IFreeM.substitute (serializeRounds portOf) (k b)) ρ).trans
      ((tsum_congr fun b ↦ ih b
        (((LocalSig.Interp.instruments o).frame R.D).posSemidef_branch_apply b hρ)).trans
        ((R.parallel portOf).totalWeight_primBind _ o k ρ).symm)
  | queryBind _ command remainder split k ih =>
    rcases command with port | ⟨width, calls⟩
    · exact (R.totalWeight_queryBind _ port remainder split
        (fun r ↦ IFreeM.substitute (serializeRounds portOf) (k r)) ρ).trans
        ((congrArg (_ + ·) (tsum_congr fun r ↦ ih r
          ((R.queryStep port remainder split).posSemidef_branch_apply r hρ))).trans
          ((R.parallel portOf).totalWeight_queryBind _ (w := parallelWeight portOf fun port σ ↦
            ENNReal.ofReal (Φ port σ).trace.re) (.inl port) remainder split k ρ).symm)
    · have hq := R.queryStep_parallel_round portOf calls remainder split
      have hb : ∀ r, ((R.parallel portOf).queryStep (.inr (.round width calls)) remainder
            split).branch r ρ =
          (R.run₂ .instruments (seqCalls (fun i ↦ portOf (calls i)) remainder
            (B := QReg.of (roundOut spec (fun i ↦ portOf (calls i)) × remainder)) split
            (Equiv.refl _))).branch r ρ :=
        fun r ↦ congrArg (fun S ↦ DSubInstrument.branch S r ρ) hq
      exact (congrArg (fun y ↦ R.totalWeight .instruments
          (fun port σ ↦ ENNReal.ofReal (Φ port σ).trace.re) y ρ) (IFreeM.bind_assoc _ _ _)).trans
        ((R.totalWeight_bind_seqCalls hΦ _ (fun i ↦ hvanish (calls i)) remainder split _ _
          hρ).trans
          ((tsum_congr fun r ↦
            (ih r ((R.run₂ .instruments _).posSemidef_branch_apply r hρ)).trans
            (congrArg ((R.parallel portOf).totalWeight .instruments _ (k r)) (hb r).symm)).trans
            ((zero_add _).symm.trans
              ((R.parallel portOf).totalWeight_queryBind _ (w := parallelWeight portOf
                fun port σ ↦ ENNReal.ofReal (Φ port σ).trace.re) (.inr (.round width calls))
                remainder split k ρ).symm)))

end weight

end Quantum.QuantumRuntime

end
