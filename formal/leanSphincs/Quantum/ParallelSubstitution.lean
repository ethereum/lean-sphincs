module

public import leanSphincs.Quantum.ParallelSpec

@[expose] public section

/-!
# Substitutions and the serialization of rounds

Slice T4 of `quantum-security/qrpm-design.md` (§3.7). The games translate the adversary's
commands by command substitutions before running them (the challenger of
`Quantum/Game.lean`, the simulation of `Quantum/SpongeSimulation.lean`). A substitution from
`spec` to `spec'` that *passes the quantum ports through*, answering a call of `portOf name` by
one call of `portOf' name` up to relabellings of its registers (`PassesPortsThrough`), commutes
with the serialization of rounds: the translated serialization runs as the serialization of the
translated parallel program. This is what lets a parallel program against the permutation be
simulated, round by round, against the decomposed oracle.

* `frame_eq_relabel_frame`: framing is natural in the spectator register.
* `QuantumRuntime.run₂_seqCalls_remainder`, `QuantumRuntime.queryStep_remainder`: the remainder
  of a round or of a call can be relabelled.
* `KeepsLocalOperations subst`, `PassesPortsThrough portOf portOf' inputEquiv outputEquiv
  readResult subst R'`: the two properties of a substitution the result needs.
* `run₂_substitute_seqCalls`: under such a substitution, the calls of a round of `spec` run as
  the calls of the corresponding round of `spec'`.
* `parallelLift`: the substitution of parallel programs that translates single calls by `subst`
  and rounds by the corresponding round; `run_substitute_parallelLift`: **substitution commutes
  with serialization**, the translated serialization runs as the parallel translation against
  `R'.parallel portOf'`.
-/

open IPFunctor Quantum Quantum.SubInstrument

universe u v w w₁ u₁ v₁

namespace leanSphincs.Quantum.Parallel

open _root_.Quantum leanSphincs.Quantum.Rounds

/-! ## Naturality of framing -/

section frame

variable {S T F F' : Type*} [Fintype S] [Fintype T] [Fintype F] [Fintype F'] [DecidableEq S]
  [DecidableEq T] [DecidableEq F] [DecidableEq F'] {α : Type*}

/-- **Framing is natural in the spectator**: framing by `F` is relabelling the spectator along
`g : F ≃ F'`, framing by `F'`, and relabelling back. -/
theorem frame_eq_relabel_frame (p : SubInstrument S T α) (g : F ≃ F') :
    p.frame F = (relabel ((Equiv.refl S).prodCongr g)).bind fun _ ↦ (p.frame F').bind fun a ↦
      (relabel ((Equiv.refl T).prodCongr g.symm)).bind fun _ ↦ SubInstrument.pure a :=
  DSubInstrument.ext <| funext fun a ↦ LinearMap.ext fun ρ ↦ by
    rw [DSubInstrument.branch_bind_unit, DSubInstrument.branch_bind_bind_unit_ret]
    ext x y
    simp only [LinearMap.comp_apply, relabel_branch_apply, DSubInstrument.branch_frame_apply,
      MatrixMap.amplify_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
      Equiv.symm_symm, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      Matrix.submatrix_submatrix, Function.comp_def, Equiv.symm_apply_apply]

/-- Framing a relabelling with relabelled outcomes, before a continuation. -/
theorem bind_frame_map_relabel {D : Type*} [Fintype D] [DecidableEq D] (e : S ≃ T)
    {β : Type*} (g : Unit → β) {ι : Type*} {C : ι → Type*} [∀ i, Fintype (C i)]
    (Y : β → DSubInstrument (T × D) ι C) :
    DSubInstrument.bind (((relabel e).map g).frame D) Y =
      DSubInstrument.bind (relabel (e.prodCongr (Equiv.refl D))) fun u ↦ Y (g u) := by
  rw [SubInstrument.frame_map, frame_relabel, SubInstrument.map_eq_bind_pure, SubInstrument.bind,
    DSubInstrument.bind_assoc]
  exact congrArg _ (funext fun _ ↦ DSubInstrument.ret_bind _ _)

end frame

/-! ## Substitution and the value of a program -/

/-- A substitution keeps the relabelling of the value. -/
theorem substitute_map {L : LocalSig.{u, v}} {spec spec' : QuantumOracleSpec.{u₁, v₁}}
    (subst : CommandSubstitution (QuantumComp.toIPFunctor L spec)
      (QuantumComp.toIPFunctor L spec'))
    {A B : QReg} {α β : Type w} (x : QuantumComp₂ L spec A B α) (g : α → β) :
    IFreeM.substitute subst (x.map g) =
      QuantumComp₂.map (L := L) (spec := spec') g (IFreeM.substitute subst x) :=
  (congrArg (IFreeM.substitute subst) (QuantumComp₂.map_eq_bind_pure g x)).trans
    (((IFreeM.substitute_bind subst x _).trans
      (congrArg _ (funext fun _ ↦ funext fun ⟨h, _⟩ ↦ by subst h; rfl))).trans
      (QuantumComp₂.map_eq_bind_pure (L := L) (spec := spec') g _).symm)

end leanSphincs.Quantum.Parallel

namespace Quantum.QuantumRuntime

open leanSphincs.Quantum.Rounds leanSphincs.Quantum.Parallel

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec)

/-! ## Relabelling the remainder -/

/-- The remainder of a call can be relabelled along `g : remainder ≃ remainder'`. -/
theorem queryStep_remainder (port : spec.Port) {remainder remainder' : QReg}
    (g : remainder ≃ remainder') {A : QReg} (split : A ≃ spec.In port × remainder) :
    R.queryStep port remainder split =
      (R.queryStep port remainder' (split.trans ((Equiv.refl _).prodCongr g))).bind fun r ↦
        (relabel (((Equiv.refl _).prodCongr g.symm).prodCongr (Equiv.refl R.D))).bind fun _ ↦
          SubInstrument.pure r := by
  rw [queryStep, queryStep, frame_eq_relabel_frame (R.step port) g]
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind, relabel_bind_relabel_bind]
  rfl

/-- The remainder of a round can be relabelled along `g : remainder ≃ remainder'`. -/
theorem run₂_seqCalls_remainder {width : ℕ} (calls : Fin width → spec.Port)
    {remainder remainder' : QReg} (g : remainder ≃ remainder') {A B : QReg}
    (split : A ≃ roundIn spec calls × remainder) (post : roundOut spec calls × remainder ≃ B) :
    R.run₂ .instruments (seqCalls calls remainder split post) =
      R.run₂ .instruments (seqCalls calls remainder' (split.trans ((Equiv.refl _).prodCongr g))
        (((Equiv.refl _).prodCongr g.symm).trans post)) := by
  rw [run₂_seqCalls, run₂_seqCalls, frame_eq_relabel_frame (R.roundStep calls) g]
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind, relabel_bind_relabel_bind]
  rfl

/-- A relabelling before a round is absorbed into its input. -/
theorem relabel_bind_run₂_seqCalls {width : ℕ} (calls : Fin width → spec.Port)
    (remainder : QReg) {A' A B : QReg} (e : A' ≃ A) (split : A ≃ roundIn spec calls × remainder)
    (post : roundOut spec calls × remainder ≃ B) :
    ((relabel (e.prodCongr (Equiv.refl R.D))).bind fun _ ↦
      R.run₂ .instruments (seqCalls calls remainder split post)) =
      R.run₂ .instruments (seqCalls calls remainder (e.trans split) post) := by
  rw [run₂_seqCalls, run₂_seqCalls, relabel_bind_relabel_bind]
  rfl

/-- A relabelling before a round, with a continuation, is absorbed into its input. -/
theorem relabel_bind_run₂_seqCalls_bind {width : ℕ} (calls : Fin width → spec.Port)
    (remainder : QReg) {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {B C : QReg} (e : S ≃ T) (split : T ≃ roundIn spec calls × remainder)
    (post : roundOut spec calls × remainder ≃ B) {β : Type*}
    (k : RoundResult spec calls → SubInstrument (B × R.D) (C × R.D) β) :
    ((relabel (e.prodCongr (Equiv.refl R.D))).bind fun _ ↦
      (R.run₂ .instruments (seqCalls calls remainder (A := QReg.of T) split post)).bind k) =
      (R.run₂ .instruments (seqCalls calls remainder (A := QReg.of S) (e.trans split) post)).bind
        k := by
  rw [← R.relabel_bind_run₂_seqCalls calls remainder (A' := QReg.of S) (A := QReg.of T) e split
    post, SubInstrument.bind_assoc]

/-- The final relabelling of a round, split off after the round. -/
theorem run₂_seqCalls_post {width : ℕ} (calls : Fin width → spec.Port) (remainder : QReg)
    {A B : QReg} (split : A ≃ roundIn spec calls × remainder)
    (post : roundOut spec calls × remainder ≃ B) :
    R.run₂ .instruments (seqCalls calls remainder split post) =
      (R.run₂ .instruments (seqCalls calls remainder
        (B := QReg.of (roundOut spec calls × remainder)) split (Equiv.refl _))).bind
        fun results ↦
        (relabel (post.prodCongr (Equiv.refl R.D))).bind fun _ ↦ SubInstrument.pure results := by
  rw [run₂_seqCalls, run₂_seqCalls]
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind, relabel_bind_relabel_bind]
  rfl

/-- A program lifted to the single ports of `R.parallel portOf`, followed by a continuation. -/
theorem run_parallel_mapLens_bind {PortName : Type u₁} (portOf : PortName → spec.Port) {A : QReg}
    {W : QReg → Type w₁} {Y : QReg → Type w}
    (x : QuantumComp LocalSig.instruments.{v₁} spec W A)
    (g : ∀ u, W u → QuantumComp LocalSig.instruments.{v₁} (parallelSpec spec portOf) Y u) :
    (R.parallel portOf).run .instruments
        (IFreeM.bind (IFreeM.mapLens QuantumComp.ordinaryLens x) g) =
      (R.run .instruments x).bind fun leaf ↦ (R.parallel portOf).run .instruments
        (g leaf.1 leaf.2) :=
  ((R.parallel portOf).run_bind _ (QuantumComp.liftOrdinary x) g).trans
    (congrArg (fun P ↦ DSubInstrument.bind P _) (R.run_liftOrdinary _ _ x))

end Quantum.QuantumRuntime

namespace leanSphincs.Quantum.Parallel

open _root_.Quantum leanSphincs.Quantum.Rounds

/-! ## Substitutions that pass the quantum ports through -/

section pass

variable {spec spec' : QuantumOracleSpec.{u₁, v₁}} {PortName : Type u₁}
  (portOf : PortName → spec.Port) (portOf' : PortName → spec'.Port)
  (inputEquiv : ∀ name, spec.In (portOf name) ≃ spec'.In (portOf' name))
  (outputEquiv : ∀ name, spec'.Out (portOf' name) ≃ spec.Out (portOf name))
  (readResult : ∀ name, spec'.Result (portOf' name) → spec.Result (portOf name))
  (subst : CommandSubstitution (QuantumComp.toIPFunctor LocalSig.instruments.{v₁} spec)
    (QuantumComp.toIPFunctor LocalSig.instruments.{v₁} spec'))
  (R' : QuantumRuntime spec')

/-- The substitution keeps every local operation. -/
def KeepsLocalOperations : Prop :=
  ∀ A (o : LocalSig.instruments.{v₁}.Op A),
    subst A (.prim o) = QuantumComp.primBind o fun b ↦ QuantumComp.pure ⟨ULift.up b, rfl⟩

/-- **The substitution passes the quantum ports through**: against `R'`, a call of `portOf name`
runs as a call of `portOf' name` with its input relabelled along `inputEquiv name`, its output
along `outputEquiv name`, and its result read through `readResult name`. -/
def PassesPortsThrough : Prop :=
  ∀ name (A remainder : QReg) (split : A ≃ spec.In (portOf name) × remainder),
    R'.run .instruments (subst A (.query (portOf name) remainder split)) =
      DSubInstrument.bind (R'.queryStep (portOf' name) remainder
        (split.trans ((inputEquiv name).prodCongr (Equiv.refl remainder))))
        fun r ↦ DSubInstrument.bind
          (relabel (((outputEquiv name).prodCongr (Equiv.refl remainder)).prodCongr
            (Equiv.refl R'.D))) fun _ ↦
            DSubInstrument.ret (fun leaf : (Σ u : QReg,
                {_b : ULift.{v₁} (spec.Result (portOf name)) //
                  QReg.of (spec.Out (portOf name) × remainder) = u}) ↦ leaf.1 × R'.D)
              ⟨QReg.of (spec.Out (portOf name) × remainder), ⟨ULift.up (readResult name r), rfl⟩⟩

variable {portOf portOf' inputEquiv outputEquiv readResult subst R'}

/-- A call of a quantum port, translated by a substitution that passes it through. -/
theorem run_substitute_queryBind_of_passesPortsThrough
    (hsubst : PassesPortsThrough portOf portOf' inputEquiv outputEquiv readResult subst R')
    (name : PortName) (remainder : QReg) {A : QReg}
    (split : A ≃ spec.In (portOf name) × remainder) {W : QReg → Type w}
    (k : spec.Result (portOf name) → QuantumComp LocalSig.instruments.{v₁} spec W
      (QReg.of (spec.Out (portOf name) × remainder))) :
    R'.run .instruments
        (IFreeM.substitute subst (QuantumComp.queryBind (portOf name) remainder split k)) =
      DSubInstrument.bind (R'.queryStep (portOf' name) remainder
        (split.trans ((inputEquiv name).prodCongr (Equiv.refl remainder))))
        fun r ↦ DSubInstrument.bind
          (relabel (((outputEquiv name).prodCongr (Equiv.refl remainder)).prodCongr
            (Equiv.refl R'.D))) fun _ ↦
            R'.run .instruments (IFreeM.substitute subst (k (readResult name r))) := by
  refine (R'.run_bind _ (subst A (.query (portOf name) remainder split)) _).trans ?_
  refine (congrFun (congrArg DSubInstrument.bind (hsubst name A remainder split)) _).trans ?_
  exact (DSubInstrument.bind_assoc _ _ _).trans (congrArg _ (funext fun _ ↦
    (DSubInstrument.bind_assoc _ _ _).trans
      (congrArg _ (funext fun _ ↦ DSubInstrument.ret_bind _ _))))

/-- The fixed-register form of `run_substitute_queryBind_of_passesPortsThrough`. -/
theorem run₂_substitute_queryBind_of_passesPortsThrough
    (hsubst : PassesPortsThrough portOf portOf' inputEquiv outputEquiv readResult subst R')
    (name : PortName) (remainder : QReg) {A B : QReg}
    (split : A ≃ spec.In (portOf name) × remainder) {α : Type v₁}
    (k : spec.Result (portOf name) →
      QComp spec (QReg.of (spec.Out (portOf name) × remainder)) B α) :
    R'.run₂ .instruments
        (IFreeM.substitute subst (QuantumComp₂.queryBind (portOf name) remainder split k)) =
      (R'.queryStep (portOf' name) remainder
        (split.trans ((inputEquiv name).prodCongr (Equiv.refl remainder)))).bind fun r ↦
        (relabel (((outputEquiv name).prodCongr (Equiv.refl remainder)).prodCongr
          (Equiv.refl R'.D))).bind fun _ ↦
          R'.run₂ .instruments (IFreeM.substitute subst (k (readResult name r))) := by
  refine DSubInstrument.ext (funext fun a ↦ LinearMap.ext fun ρ ↦ ?_)
  refine (congrArg (fun P ↦ DSubInstrument.branch P ⟨B, rfl, a⟩ ρ)
    (run_substitute_queryBind_of_passesPortsThrough hsubst name remainder split k)).trans ?_
  rw [DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply]
  rfl

/-- A substitution that keeps local operations keeps a local subinstrument. -/
theorem substitute_act_of_keepsLocalOperations (hlocal : KeepsLocalOperations subst)
    {A B : QReg} {α : Type v₁} (p : SubInstrument A B α) :
    (IFreeM.substitute subst (QComp.act (spec := spec) p) : QComp spec' A B α) = QComp.act p := by
  change IFreeM.bind (subst A (.prim _)) _ = _
  rw [hlocal]
  rfl

/-- A substitution keeps the relabelling of the value, in the run. -/
theorem run₂_substitute_map {A B : QReg} {α β : Type v₁} (x : QComp spec A B α) (g : α → β) :
    R'.run₂ .instruments (IFreeM.substitute subst (x.map g)) =
      (R'.run₂ .instruments (IFreeM.substitute subst x)).map g :=
  (congrArg (R'.run₂ .instruments) (substitute_map subst x g)).trans (R'.run₂_map _ g _)

/-- **A round of quantum ports under a substitution that passes them through** runs as the
corresponding round of `spec'`, with its inputs relabelled along `inputEquiv`, its outputs along
`outputEquiv` and its results read through `readResult`. -/
theorem run₂_substitute_seqCalls (hlocal : KeepsLocalOperations subst)
    (hsubst : PassesPortsThrough portOf portOf' inputEquiv outputEquiv readResult subst R')
    {width : ℕ} (calls : Fin width → PortName) (remainder : QReg) {A B : QReg}
    (split : A ≃ roundIn spec (fun i ↦ portOf (calls i)) × remainder)
    (post : roundOut spec (fun i ↦ portOf (calls i)) × remainder ≃ B) :
    R'.run₂ .instruments
        (IFreeM.substitute subst (seqCalls (fun i ↦ portOf (calls i)) remainder split post)) =
      (R'.run₂ .instruments (seqCalls (fun i ↦ portOf' (calls i)) remainder
        (split.trans ((Equiv.piCongrRight fun i ↦ inputEquiv (calls i)).prodCongr
          (Equiv.refl remainder)))
        (((Equiv.piCongrRight fun i ↦ outputEquiv (calls i)).prodCongr
          (Equiv.refl remainder)).trans post))).map
        fun results i ↦ readResult (calls i) (results i) := by
  induction width generalizing remainder A B with
  | zero =>
    rw [seqCalls_zero, seqCalls_zero, substitute_act_of_keepsLocalOperations hlocal, R'.run₂_act,
      R'.run₂_act]
    simp only [SubInstrument.map_eq_bind_pure, SubInstrument.frame_bind, frame_relabel,
      SubInstrument.frame_pure, SubInstrument.bind_assoc, SubInstrument.pure_bind]
    congr 1
    · exact congrArg relabel (Equiv.ext fun x ↦
        Prod.ext (congrArg post (Prod.ext (funext fun i ↦ Fin.elim0 i) rfl)) rfl)
    · refine funext fun _ ↦ ?_
      congr 1
      exact funext fun i ↦ Fin.elim0 i
  | succ width ih =>
    simp only [seqCalls_succ]
    rw [run₂_substitute_queryBind_of_passesPortsThrough hsubst, R'.run₂_queryBind]
    simp only [run₂_substitute_map, ih]
    rw [R'.queryStep_remainder _
        (remainder' := QReg.of (roundIn spec' (fun i ↦ portOf' (calls i.succ)) × remainder))
        ((Equiv.piCongrRight fun i : Fin width ↦ inputEquiv (calls i.succ)).prodCongr
          (Equiv.refl remainder)),
      R'.run₂_seqCalls_remainder _ (remainder' := QReg.of (spec'.Out (portOf' (calls 0)) ×
        remainder)) ((outputEquiv (calls 0)).symm.prodCongr (Equiv.refl remainder))]
    simp only [SubInstrument.map_eq_bind_pure, SubInstrument.bind_assoc, SubInstrument.pure_bind,
      QuantumRuntime.relabel_bind_run₂_seqCalls_bind, R'.run₂_map]
    congr 1
    refine funext fun a ↦ congrArg₂ DSubInstrument.bind ?_
      (funext fun results ↦ congrArg SubInstrument.pure (funext fun i ↦ ?_))
    · congr 2
      · exact Equiv.ext fun x ↦ Prod.ext
          (funext fun i ↦ (inputEquiv (calls i.succ)).apply_symm_apply _)
          (Prod.ext ((outputEquiv (calls 0)).symm_apply_apply _) rfl)
      · exact Equiv.ext fun y ↦
          congrArg post (Prod.ext (funext fun i ↦ by cases i using Fin.cases <;> rfl) rfl)
    · cases i using Fin.cases <;> rfl

/-- A substitution that keeps local operations, run after a local operation. -/
theorem run_substitute_primBind_of_keepsLocalOperations (hlocal : KeepsLocalOperations subst)
    {A : QReg} (o : LocalSig.instruments.{v₁}.Op A) {W : QReg → Type w}
    (k : (b : LocalSig.instruments.{v₁}.Outcome o) →
      QuantumComp LocalSig.instruments.{v₁} spec W (LocalSig.instruments.{v₁}.next o b)) :
    R'.run .instruments (IFreeM.substitute subst (QuantumComp.primBind o k)) =
      ((LocalSig.Interp.instruments o).frame R'.D).bind fun b ↦
        R'.run .instruments (IFreeM.substitute subst (k b)) := by
  refine (R'.run_bind _ (subst A (.prim o)) _).trans ?_
  rw [hlocal, R'.run_primBind, DSubInstrument.bind_assoc]
  exact congrArg _ (funext fun _ ↦ DSubInstrument.ret_bind _ _)

/-- A round of quantum ports followed by a continuation, under a substitution that passes them
through. -/
theorem run_substitute_seqCalls_bind (hlocal : KeepsLocalOperations subst)
    (hsubst : PassesPortsThrough portOf portOf' inputEquiv outputEquiv readResult subst R')
    {width : ℕ} (calls : Fin width → PortName) (remainder : QReg) {A B : QReg}
    (split : A ≃ roundIn spec (fun i ↦ portOf (calls i)) × remainder)
    (post : roundOut spec (fun i ↦ portOf (calls i)) × remainder ≃ B) {W : QReg → Type w}
    (g : ∀ u, QuantumComp₂.Leaf B (RoundResult spec fun i ↦ portOf (calls i)) u →
      QuantumComp LocalSig.instruments.{v₁} spec W u) :
    R'.run .instruments (IFreeM.substitute subst
        (IFreeM.bind (seqCalls (fun i ↦ portOf (calls i)) remainder split post) g)) =
      DSubInstrument.bind (R'.run₂ .instruments (seqCalls (fun i ↦ portOf' (calls i)) remainder
        (split.trans ((Equiv.piCongrRight fun i ↦ inputEquiv (calls i)).prodCongr
          (Equiv.refl remainder)))
        (((Equiv.piCongrRight fun i ↦ outputEquiv (calls i)).prodCongr
          (Equiv.refl remainder)).trans post)))
        fun results ↦ R'.run .instruments
          (IFreeM.substitute subst (g B ⟨rfl, fun i ↦ readResult (calls i) (results i)⟩)) := by
  refine (congrArg (R'.run .instruments) (IFreeM.substitute_bind subst _ g)).trans ?_
  refine (R'.run_bind_leaf _ _ _).trans ?_
  rw [run₂_substitute_seqCalls hlocal hsubst, SubInstrument.map_eq_bind_pure, SubInstrument.bind,
    DSubInstrument.bind_assoc]
  exact congrArg _ (funext fun _ ↦ DSubInstrument.ret_bind _ _)

variable (portOf portOf' inputEquiv outputEquiv readResult subst)

/-- **The parallel translation**: local operations and single calls are translated by `subst`
(on the single ports of `parallelSpec spec' portOf'`), and a round of `portOf ∘ calls` becomes
the round of `portOf' ∘ calls`, its registers relabelled along `inputEquiv` and `outputEquiv` and
its results read through `readResult`. -/
noncomputable def parallelLift :
    CommandSubstitution
      (QuantumComp.toIPFunctor LocalSig.instruments.{v₁} (parallelSpec spec portOf))
      (QuantumComp.toIPFunctor LocalSig.instruments.{v₁} (parallelSpec spec' portOf'))
  | A, .prim o => IFreeM.mapLens QuantumComp.ordinaryLens (subst A (.prim o))
  | A, .query (.inl port) remainder split =>
      IFreeM.mapLens QuantumComp.ordinaryLens (subst A (.query port remainder split))
  | _, .query (.inr (.round _ calls)) remainder split =>
      QuantumComp.queryBind (spec := parallelSpec spec' portOf') (.inr (.round _ calls)) remainder
        (split.trans ((Equiv.piCongrRight fun i ↦ inputEquiv (calls i)).prodCongr
          (Equiv.refl remainder))) fun results ↦
        QuantumComp.primBind (L := LocalSig.instruments.{v₁})
          ⟨PUnit, fun _ ↦ QReg.of (roundOut spec (fun i ↦ portOf (calls i)) × remainder),
            (relabel ((Equiv.piCongrRight fun i ↦ outputEquiv (calls i)).prodCongr
              (Equiv.refl remainder))).map fun _ ↦ PUnit.unit⟩ fun _ ↦
          QuantumComp.pure ⟨ULift.up fun i ↦ readResult (calls i) (results i), rfl⟩

variable {portOf portOf' inputEquiv outputEquiv readResult subst}

/-- The parallel translation of a round, run against `R'.parallel portOf'`. -/
theorem run_parallel_substitute_parallelLift_round {width : ℕ} (calls : Fin width → PortName)
    (remainder : QReg) {A : QReg}
    (split : A ≃ roundIn spec (fun i ↦ portOf (calls i)) × remainder) {W : QReg → Type w₁}
    (k : RoundResult spec (fun i ↦ portOf (calls i)) → QuantumComp LocalSig.instruments.{v₁}
      (parallelSpec spec portOf) W
      (QReg.of (roundOut spec (fun i ↦ portOf (calls i)) × remainder))) :
    (R'.parallel portOf').run .instruments
        (IFreeM.substitute (parallelLift portOf portOf' inputEquiv outputEquiv readResult subst)
          (QuantumComp.queryBind (spec := parallelSpec spec portOf) (.inr (.round width calls))
            remainder split k)) =
      DSubInstrument.bind ((R'.parallel portOf').queryStep (.inr (.round width calls)) remainder
        (split.trans ((Equiv.piCongrRight fun i ↦ inputEquiv (calls i)).prodCongr
          (Equiv.refl remainder)))) fun results ↦
        DSubInstrument.bind
          (((relabel ((Equiv.piCongrRight fun i ↦ outputEquiv (calls i)).prodCongr
            (Equiv.refl remainder))).map fun _ ↦ PUnit.unit.{v₁ + 1}).frame R'.D) fun _ ↦
          (R'.parallel portOf').run .instruments
            (IFreeM.substitute (parallelLift portOf portOf' inputEquiv outputEquiv readResult
              subst) (k fun i ↦ readResult (calls i) (results i))) :=
  rfl

/-- **Substitution commutes with serialization.** For a substitution `subst` that keeps local
operations and passes the quantum ports through, translating the serialization of a parallel
program by `subst` runs, against `R'`, as the parallel translation `parallelLift` against
`R'.parallel portOf'`. -/
theorem run_substitute_parallelLift (hlocal : KeepsLocalOperations subst)
    (hsubst : PassesPortsThrough portOf portOf' inputEquiv outputEquiv readResult subst R')
    {W : QReg → Type w} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{v₁} (parallelSpec spec portOf) W A) :
    R'.run .instruments
        (IFreeM.substitute subst (IFreeM.substitute (serializeRounds portOf) x)) =
      (R'.parallel portOf').run .instruments
        (IFreeM.substitute (parallelLift portOf portOf' inputEquiv outputEquiv readResult subst)
          x) := by
  induction x using QuantumComp.inductionOn with
  | pure _ y => rfl
  | primBind _ o k ih =>
    refine (run_substitute_primBind_of_keepsLocalOperations hlocal o
      fun b ↦ IFreeM.substitute (serializeRounds portOf) (k b)).trans ?_
    refine Eq.trans ?_ (R'.run_parallel_mapLens_bind portOf' (subst _ (.prim o)) _).symm
    rw [hlocal, R'.run_primBind]
    refine Eq.trans ?_ (DSubInstrument.bind_assoc _ _ _).symm
    refine congrArg _ (funext fun b ↦ (ih b).trans ?_)
    simp only [R'.run_pure]
    symm
    exact DSubInstrument.ret_bind _ _
  | queryBind _ command remainder split k ih =>
    rcases command with port | ⟨width, calls⟩
    · refine (R'.run_bind _ (subst _ (.query port remainder split)) _).trans ?_
      refine Eq.trans ?_
        (R'.run_parallel_mapLens_bind portOf' (subst _ (.query port remainder split)) _).symm
      refine congrArg _ (funext fun ⟨_, b, h⟩ ↦ ?_)
      subst h
      exact ih b.down
    · refine (congrArg (fun t ↦ R'.run .instruments (IFreeM.substitute subst t))
        (IFreeM.bind_assoc (seqCalls (fun i ↦ portOf (calls i)) remainder
          (B := QReg.of (roundOut spec (fun i ↦ portOf (calls i)) × remainder)) split
          (Equiv.refl _)) _ _)).trans ?_
      refine (run_substitute_seqCalls_bind hlocal hsubst calls remainder split _ _).trans ?_
      refine (congrArg (fun P ↦ DSubInstrument.bind P _)
        (R'.run₂_seqCalls_post (fun i ↦ portOf' (calls i)) remainder _ _)).trans ?_
      refine (DSubInstrument.bind_assoc _ _ _).trans ?_
      refine Eq.trans ?_ (run_parallel_substitute_parallelLift_round calls remainder split k).symm
      refine Eq.trans ?_ (congrArg (fun P ↦ DSubInstrument.bind P _)
        (R'.queryStep_parallel_round portOf' calls remainder _)).symm
      refine congrArg _ (funext fun results ↦ ?_)
      refine (DSubInstrument.bind_assoc _ _ _).trans ?_
      refine Eq.trans ?_ (bind_frame_map_relabel _ _ _).symm
      refine congrArg _ (funext fun _ ↦ ?_)
      refine (DSubInstrument.ret_bind _ _).trans ?_
      exact ih _

end pass

end leanSphincs.Quantum.Parallel

end
