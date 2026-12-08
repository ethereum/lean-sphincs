module

public import VCVio.Quantum.Comp.Runtime
public import VCVio.Quantum.Comp.TotalQueryBound

@[expose] public section

/-!
# Rounds of oracle calls on disjoint registers

The parallel-query model of `quantum-security/qrpm-design.md`, §2 and §3.7, generic in the oracle
signature. A *round* of width `width` calls the ports `ports 0, …, ports (width - 1)` of a
signature at once, each on its own component of the register `Π i, In (ports i)`. Its meaning is
*defined* as the `width` calls made one after the other, with no operation of the program in
between (`seqCalls`): this is the parallel-query model of Zalka (1999) and of Chung, Fehr, Huang
and Liao (2021), and it introduces no new oracle semantics. For an oracle whose ports are
bijections of basis states, such as the permutation oracle, the calls of a round act on disjoint
registers and commute, so a round is the product of the `width` single calls
(`QuantumRuntime.run₂_seqCalls_eq_relabel`).

* `seqCalls ports remainder split post`: the program of the `width` calls on the components of
  the register that `split` exposes, the rest `remainder` of the program's register carried
  through every call, and one relabelling along `post` at the end. It returns the classical
  results of the calls.
* `QuantumRuntime.roundStep R ports`: the subinstrument of a round on `Π i, In (ports i)` beside
  the runtime's private register, the steps of the ports framed one after the other.
* `QuantumRuntime.run₂_seqCalls`: **exactness**: running the calls of a round is the round step
  framed by the remainder, between the relabellings of a call.
* `QuantumRuntime.roundStep_eq_relabel`, `QuantumRuntime.run₂_seqCalls_eq_relabel`: when every
  port's step relabels the basis along a bijection, the round relabels along the product of the
  bijections.
* `isChargeBound_seqCalls`: the calls of a round cost the charges of their ports, and local
  operations are free, so a round of width `width` makes `width` calls.

The adversary of the parallel SUF-CMA game (`Quantum/ParallelGame.lean`) has a round port of
every width and direction pattern, serialized by `seqCalls`.
-/

open IPFunctor Quantum Quantum.SubInstrument
open scoped ENNReal

universe u v w w₁ u₁ v₁

namespace leanSphincs.Quantum.Rounds

/-! ## Relabelling and framing -/

section frame

variable {S T U V : Type*} [Fintype S] [Fintype T] [Fintype U] [Fintype V] [DecidableEq S]
  [DecidableEq T] [DecidableEq U] [DecidableEq V] {α : Type*}

omit [DecidableEq V] in
/-- Relabelling twice before a continuation is relabelling along the composite bijection. -/
theorem relabel_bind_relabel_bind (e : S ≃ T) (e' : T ≃ U) (k : Unit → SubInstrument U V α) :
    ((relabel e).bind fun _ ↦ (relabel e').bind k) = (relabel (e.trans e')).bind k := by
  rw [← SubInstrument.bind_assoc, relabel_bind_relabel]

variable {F G : Type*} [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G]

omit [Fintype S] [Fintype V] [DecidableEq S] [DecidableEq V] in
/-- Framing by `F` and then by `G` is framing by `F × G`, up to reassociating the register. -/
theorem frame_frame (p : SubInstrument T U α) :
    (p.frame F).frame G = (relabel (Equiv.prodAssoc T F G)).bind fun _ ↦
      (p.frame (F × G)).bind fun r ↦
        (relabel (Equiv.prodAssoc U F G).symm).bind fun _ ↦ SubInstrument.pure r :=
  DSubInstrument.ext <| funext fun r ↦ LinearMap.ext fun ρ ↦ by
    rw [DSubInstrument.branch_bind_unit, DSubInstrument.branch_bind_bind_unit_ret]
    ext x y
    simp only [LinearMap.comp_apply, relabel_branch_apply, DSubInstrument.branch_frame_apply,
      MatrixMap.amplify_amplify_apply, Matrix.submatrix_apply]
    rfl

end frame

/-! ## The register and the calls of a round -/

variable (spec : QuantumOracleSpec.{u₁, v₁})

/-- The input register of a round: the input registers of its ports, side by side. -/
abbrev roundIn {width : ℕ} (ports : Fin width → spec.Port) : QReg :=
  QReg.of (∀ i, spec.In (ports i))

/-- The output register of a round: the output registers of its ports, side by side. -/
abbrev roundOut {width : ℕ} (ports : Fin width → spec.Port) : QReg :=
  QReg.of (∀ i, spec.Out (ports i))

/-- The classical result of a round: the results of its calls. -/
abbrev RoundResult {width : ℕ} (ports : Fin width → spec.Port) : Type v₁ :=
  ∀ i, spec.Result (ports i)

variable {spec}

/-- A round of width zero has nothing to call: its input and output registers are both trivial. -/
def roundZeroEquiv (ports : Fin 0 → spec.Port) : roundIn spec ports ≃ roundOut spec ports where
  toFun _ := finZeroElim
  invFun _ := finZeroElim
  left_inv _ := funext finZeroElim
  right_inv _ := funext finZeroElim

/-- Before the first call of a round: expose the input of `ports 0`, with the other inputs and
the remainder beside it. -/
def seqSplitIn {width : ℕ} (ports : Fin (width + 1) → spec.Port) (remainder : QReg) {A : QReg}
    (split : A ≃ roundIn spec ports × remainder) :
    A ≃ spec.In (ports 0) × QReg.of (roundIn spec (fun i ↦ ports i.succ) × remainder) :=
  split.trans (((Fin.consEquiv fun i ↦ (spec.In (ports i) : Type)).symm.prodCongr
    (Equiv.refl remainder)).trans (Equiv.prodAssoc _ _ _))

/-- After the first call of a round: the other inputs, with the output of `ports 0` moved into
the remainder. -/
def seqShift {width : ℕ} (ports : Fin (width + 1) → spec.Port) (remainder : QReg) :
    QReg.of (spec.Out (ports 0) × QReg.of (roundIn spec (fun i ↦ ports i.succ) × remainder)) ≃
      roundIn spec (fun i ↦ ports i.succ) × QReg.of (spec.Out (ports 0) × remainder) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (((Equiv.prodComm _ _).prodCongr (Equiv.refl remainder)).trans (Equiv.prodAssoc _ _ _))

/-- At the end of a round: put the output of `ports 0` back in front of the other outputs. -/
def seqPost {width : ℕ} (ports : Fin (width + 1) → spec.Port) (remainder : QReg) {B : QReg}
    (post : roundOut spec ports × remainder ≃ B) :
    roundOut spec (fun i ↦ ports i.succ) × QReg.of (spec.Out (ports 0) × remainder) ≃ B :=
  (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).prodCongr (Equiv.refl remainder)).trans
    (((Fin.consEquiv fun i ↦ (spec.Out (ports i) : Type)).prodCongr (Equiv.refl remainder)).trans
      post))

/-- **The calls of a round, in order.** Call `ports 0`, …, `ports (width - 1)` on the components
of the register that `split` exposes, the remainder carried through every call, and relabel the
outputs and the remainder along `post` at the end. Returns the results of the calls. -/
noncomputable def seqCalls {width : ℕ} (ports : Fin width → spec.Port) (remainder : QReg)
    {A B : QReg} (split : A ≃ roundIn spec ports × remainder)
    (post : roundOut spec ports × remainder ≃ B) :
    QComp spec A B (RoundResult spec ports) :=
  match width, ports, split, post with
  | 0, ports, split, post =>
    QComp.act ((relabel (split.trans (((roundZeroEquiv ports).prodCongr
      (Equiv.refl remainder)).trans post))).map fun _ ↦ (finZeroElim : RoundResult spec ports))
  | _ + 1, ports, split, post =>
    QuantumComp₂.queryBind (ports 0) (QReg.of (roundIn spec (fun i ↦ ports i.succ) × remainder))
      (seqSplitIn ports remainder split) fun r ↦
        (seqCalls (fun i ↦ ports i.succ) (QReg.of (spec.Out (ports 0) × remainder))
          (seqShift ports remainder) (seqPost ports remainder post)).map (Fin.cons r)

theorem seqCalls_zero (ports : Fin 0 → spec.Port) (remainder : QReg) {A B : QReg}
    (split : A ≃ roundIn spec ports × remainder) (post : roundOut spec ports × remainder ≃ B) :
    seqCalls ports remainder split post =
      QComp.act ((relabel (split.trans (((roundZeroEquiv ports).prodCongr
        (Equiv.refl remainder)).trans post))).map fun _ ↦
          (finZeroElim : RoundResult spec ports)) :=
  rfl

theorem seqCalls_succ {width : ℕ} (ports : Fin (width + 1) → spec.Port) (remainder : QReg)
    {A B : QReg} (split : A ≃ roundIn spec ports × remainder)
    (post : roundOut spec ports × remainder ≃ B) :
    seqCalls ports remainder split post =
      QuantumComp₂.queryBind (ports 0) (QReg.of (roundIn spec (fun i ↦ ports i.succ) × remainder))
        (seqSplitIn ports remainder split) fun r ↦
          (seqCalls (fun i ↦ ports i.succ) (QReg.of (spec.Out (ports 0) × remainder))
            (seqShift ports remainder) (seqPost ports remainder post)).map (Fin.cons r) :=
  rfl

/-! ## Budgets of the calls of a round -/

/-- A charge on ports as a charge on commands: a call of port `p` costs `c p`, a local operation
nothing. -/
def callCharge {L : LocalSig.{u, v}} (c : spec.Port → ℕ) (A : QReg) :
    QuantumComp.Cmd L spec A → ℕ
  | .prim _ => 0
  | .query p _ _ => c p

/-- Relabelling the return value keeps every charge bound: the commands are the same. -/
theorem isChargeBound_map {L : LocalSig.{u, v}} {A B : QReg} {α β : Type*}
    {c : (A : QReg) → QuantumComp.Cmd L spec A → ℕ} {x : QuantumComp₂ L spec A B α} {n : ℕ}
    (hx : IFreeM.IsChargeBound x c n) (g : α → β) : IFreeM.IsChargeBound (x.map g) c n := by
  rw [QuantumComp₂.map_eq_bind_pure]
  exact FreeM₂.isChargeBound_bind (n₂ := 0) hx fun _ ↦ trivial

/-- **The calls of a round cost the charges of their ports**: when `k i` bounds the charge of a
call of `ports i` and local operations are free, the round is within the budget `∑ i, k i`. -/
theorem isChargeBound_seqCalls {width : ℕ} {ports : Fin width → spec.Port}
    {c : (A : QReg) → QuantumComp.Cmd LocalSig.instruments.{v₁} spec A → ℕ}
    (hprim : ∀ A o, c A (.prim o) = 0) {k : Fin width → ℕ}
    (hq : ∀ i A E ℓ, c A (.query (ports i) E ℓ) ≤ k i) (remainder : QReg) {A B : QReg}
    (split : A ≃ roundIn spec ports × remainder) (post : roundOut spec ports × remainder ≃ B) :
    IFreeM.IsChargeBound (seqCalls ports remainder split post) c (∑ i, k i) := by
  induction width generalizing remainder A B with
  | zero =>
    rw [seqCalls_zero]
    exact ⟨(hprim _ _).trans_le (Nat.zero_le _), fun _ ↦ trivial⟩
  | succ width ih =>
    rw [seqCalls_succ]
    refine ⟨(hq 0 _ _ _).trans (Fin.sum_univ_succ k ▸ Nat.le_add_right _ _), fun r ↦ ?_⟩
    refine isChargeBound_map (IFreeM.IsChargeBound.mono
      (ih (fun i A E ℓ ↦ hq i.succ A E ℓ) _ _ _) ?_) _
    rw [Fin.sum_univ_succ]
    exact Nat.le_sub_of_add_le ((Nat.add_comm _ _).trans_le
      (Nat.add_le_add_right (hq 0 A _ (seqSplitIn ports remainder split)) _))

end leanSphincs.Quantum.Rounds

namespace Quantum.QuantumRuntime

open leanSphincs.Quantum.Rounds

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec)

/-! ## The step of a round -/

/-- Before the step of `ports 0` in a round step: its input and the runtime's private register,
the other inputs beside them. -/
def roundSplit {width : ℕ} (ports : Fin (width + 1) → spec.Port) :
    roundIn spec ports × R.D ≃
      (spec.In (ports 0) × R.D) × roundIn spec (fun i ↦ ports i.succ) :=
  queryEquivIn (Fin.consEquiv fun i ↦ (spec.In (ports i) : Type)).symm R.D

/-- After the step of `ports 0`: the other inputs and the private register, the output of
`ports 0` beside them. -/
def roundShift {width : ℕ} (ports : Fin (width + 1) → spec.Port) :
    (spec.Out (ports 0) × R.D) × roundIn spec (fun i ↦ ports i.succ) ≃
      (roundIn spec (fun i ↦ ports i.succ) × R.D) × spec.Out (ports 0) :=
  (queryEquivOut (spec.Out (ports 0)) R.D (roundIn spec (fun i ↦ ports i.succ))).trans
    (queryEquivIn (Equiv.prodComm _ _) R.D)

/-- At the end of a round step: the outputs in order, beside the private register. -/
def roundJoin {width : ℕ} (ports : Fin (width + 1) → spec.Port) :
    (roundOut spec (fun i ↦ ports i.succ) × R.D) × spec.Out (ports 0) ≃
      roundOut spec ports × R.D :=
  (queryEquivOut _ R.D (spec.Out (ports 0))).trans
    ((((Equiv.prodComm _ _).trans (Fin.consEquiv fun i ↦ (spec.Out (ports i) : Type))).prodCongr
      (Equiv.refl R.D)))

/-- **The step of a round**: the steps of `ports 0`, …, `ports (width - 1)` in order, each on its
own input register and the private register, framed by the other components. -/
noncomputable def roundStep {width : ℕ} (ports : Fin width → spec.Port) :
    SubInstrument (roundIn spec ports × R.D) (roundOut spec ports × R.D)
      (RoundResult spec ports) :=
  match width, ports with
  | 0, ports => (relabel ((roundZeroEquiv ports).prodCongr (Equiv.refl R.D))).map
      fun _ ↦ (finZeroElim : RoundResult spec ports)
  | _ + 1, ports =>
    (relabel (R.roundSplit ports)).bind fun _ ↦
      ((R.step (ports 0)).frame (roundIn spec (fun i ↦ ports i.succ))).bind fun r ↦
        (relabel (R.roundShift ports)).bind fun _ ↦
          ((roundStep (fun i ↦ ports i.succ)).frame (spec.Out (ports 0))).bind fun rs ↦
            (relabel (R.roundJoin ports)).bind fun _ ↦
              SubInstrument.pure (Fin.cons (α := fun i ↦ spec.Result (ports i)) r rs)

theorem roundStep_zero (ports : Fin 0 → spec.Port) :
    R.roundStep ports = (relabel ((roundZeroEquiv ports).prodCongr (Equiv.refl R.D))).map
      fun _ ↦ (finZeroElim : RoundResult spec ports) :=
  rfl

theorem roundStep_succ {width : ℕ} (ports : Fin (width + 1) → spec.Port) :
    R.roundStep ports =
      (relabel (R.roundSplit ports)).bind fun _ ↦
        ((R.step (ports 0)).frame (roundIn spec (fun i ↦ ports i.succ))).bind fun r ↦
          (relabel (R.roundShift ports)).bind fun _ ↦
            ((R.roundStep (fun i ↦ ports i.succ)).frame (spec.Out (ports 0))).bind fun rs ↦
              (relabel (R.roundJoin ports)).bind fun _ ↦
                SubInstrument.pure (Fin.cons (α := fun i ↦ spec.Result (ports i)) r rs) :=
  rfl

/-- **Exactness of a round.** Running the `width` calls of a round in order is the round step,
framed by the remainder, between the relabellings of a call. -/
theorem run₂_seqCalls {width : ℕ} (ports : Fin width → spec.Port) (remainder : QReg)
    {A B : QReg} (split : A ≃ roundIn spec ports × remainder)
    (post : roundOut spec ports × remainder ≃ B) :
    R.run₂ .instruments (seqCalls ports remainder split post) =
      (relabel (queryEquivIn split R.D)).bind fun _ ↦
        ((R.roundStep ports).frame remainder).bind fun rs ↦
          (relabel ((queryEquivOut (roundOut spec ports) R.D remainder).trans
            (post.prodCongr (Equiv.refl R.D)))).bind fun _ ↦ SubInstrument.pure rs := by
  induction width generalizing remainder A B with
  | zero =>
    rw [seqCalls_zero, run₂_act, roundStep_zero]
    simp only [SubInstrument.map_eq_bind_pure, SubInstrument.frame_bind, frame_relabel,
      SubInstrument.frame_pure, SubInstrument.bind_assoc, SubInstrument.pure_bind,
      relabel_bind_relabel_bind]
    rfl
  | succ width ih =>
    rw [seqCalls_succ, run₂_queryBind, roundStep_succ]
    simp only [run₂_map, ih, queryStep, SubInstrument.map_eq_bind_pure, SubInstrument.frame_bind,
      frame_relabel, frame_frame, SubInstrument.frame_pure, SubInstrument.bind_assoc,
      SubInstrument.pure_bind, relabel_bind_relabel_bind]
    rfl

/-! ## Rounds of basis relabellings -/

/-- **A round of relabelling steps.** When the step of every port `ports i` relabels its
register along the bijection `g i` and reports `r0 i`, the round step relabels along the product
of the `g i` and reports `r0`. -/
theorem roundStep_eq_relabel {width : ℕ} (ports : Fin width → spec.Port)
    (g : ∀ i, spec.In (ports i) ≃ spec.Out (ports i)) (r0 : RoundResult spec ports)
    (hR : ∀ i, R.step (ports i) =
      (relabel ((g i).prodCongr (Equiv.refl R.D))).map fun _ ↦ r0 i) :
    R.roundStep ports =
      (relabel ((Equiv.piCongrRight g).prodCongr (Equiv.refl R.D))).map fun _ ↦ r0 := by
  induction width with
  | zero =>
    have h1 : (roundZeroEquiv ports).prodCongr (Equiv.refl R.D) =
        (Equiv.piCongrRight g).prodCongr (Equiv.refl R.D) :=
      Equiv.ext fun _ ↦ Prod.ext (funext fun i ↦ i.elim0) rfl
    have h2 : (fun _ : Unit ↦ (finZeroElim : RoundResult spec ports)) = fun _ ↦ r0 :=
      funext fun _ ↦ funext fun i ↦ i.elim0
    rw [roundStep_zero, h1, h2]
  | succ width ih =>
    rw [roundStep_succ, hR 0, ih (fun i ↦ ports i.succ) (fun i ↦ g i.succ) (Fin.tail r0)
      fun i ↦ hR i.succ]
    simp only [SubInstrument.map_eq_bind_pure, SubInstrument.frame_bind, frame_relabel,
      SubInstrument.frame_pure, SubInstrument.bind_assoc, SubInstrument.pure_bind,
      relabel_bind_relabel_bind, Fin.cons_self_tail]
    refine congrArg (fun e ↦ (relabel e).bind fun _ : Unit ↦ SubInstrument.pure r0)
      (Equiv.ext fun x ↦ Prod.ext (funext fun i ↦ ?_) rfl)
    cases i using Fin.cases <;> rfl

/-- **A round of relabelling steps, run**: the calls of the round relabel the exposed register
along the product of the `g i`, then along `post`. For the permutation oracle this says that a
round is the product unitary `|x_i, y_i⟩ ↦ |x_i, y_i + π_{dir i} x_i⟩` over its slots
(`Quantum/ParallelGame.lean`). -/
theorem run₂_seqCalls_eq_relabel {width : ℕ} (ports : Fin width → spec.Port)
    (g : ∀ i, spec.In (ports i) ≃ spec.Out (ports i)) (r0 : RoundResult spec ports)
    (hR : ∀ i, R.step (ports i) =
      (relabel ((g i).prodCongr (Equiv.refl R.D))).map fun _ ↦ r0 i)
    (remainder : QReg) {A B : QReg} (split : A ≃ roundIn spec ports × remainder)
    (post : roundOut spec ports × remainder ≃ B) :
    R.run₂ .instruments (seqCalls ports remainder split post) =
      (relabel (((split.trans ((Equiv.piCongrRight g).prodCongr (Equiv.refl remainder))).trans
        post).prodCongr (Equiv.refl R.D))).map fun _ ↦ r0 := by
  rw [run₂_seqCalls, R.roundStep_eq_relabel ports g r0 hR]
  simp only [SubInstrument.map_eq_bind_pure, SubInstrument.frame_bind, frame_relabel,
    SubInstrument.frame_pure, SubInstrument.bind_assoc, SubInstrument.pure_bind,
    relabel_bind_relabel_bind]
  exact congrArg (fun e ↦ (relabel e).bind fun _ : Unit ↦ SubInstrument.pure r0)
    (Equiv.ext fun _ ↦ rfl)

end Quantum.QuantumRuntime

end
