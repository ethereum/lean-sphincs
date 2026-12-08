module

public import Quantum.Game
public import Quantum.Rounds

@[expose] public section

/-!
# The SUF-CMA game against a parallel quantum adversary in the QRPM

The game of `quantum-security/qrpm-design.md`, §2, with the resources of §0: `queries`
permutation calls arranged in `attacker_depth` sequential rounds of at most `attacker_parallelism`
calls each, and `num_signatures` signing requests.

A *parallel adversary* calls the permutation in rounds: one call of the port `.round width
directions` acts on the register `Fin width → PermutationState × PermutationState`, the slot `i`
calling `π` or `π⁻¹` as `directions i` says, all `width` calls at once on disjoint registers. Its
signing requests stay single classical calls (`.signing r`). The meaning of a round is, by
definition, its `width` calls one after the other on the components, in the order `0, …, width - 1`
(`serialize`, through `Rounds.seqCalls`): for a fixed permutation these are bijections of basis
states on disjoint registers, so a round is the product unitary `|x_i, y_i⟩ ↦ |x_i, y_i +
π_{directions i} x_i⟩` over its slots (`run₂_challenged_round`), the parallel-query model of Zalka
and of Chung, Fehr, Huang and Liao. The game of a parallel adversary is the game of
`Quantum/Game.lean` on its serialization (`winProb`).

**Budgets**, worst-case over every path of the adversary's program:

* `CallsAtMost A queries`: the widths of all rounds add up to at most `queries`;
* `DepthAtMost A attacker_depth`: at most `attacker_depth` rounds;
* `WidthAtMost A attacker_parallelism`: every round has width at most `attacker_parallelism`;
* `SigningRequestsAtMost A num_signatures`: at most `num_signatures` signing requests.

`callsAtMost_of_widthAtMost_of_depthAtMost`: `queries ≤ attacker_parallelism · attacker_depth`.

`QuantumStronglyUnforgeable sch e num_signatures bound`: every parallel adversary making at most
`queries` calls in at most `attacker_depth` rounds and at most `num_signatures` signing requests
wins with probability at most `bound queries attacker_depth`.

## Main statements

* `isChargeBound_serialize_calls`, `isChargeBound_serialize_signing`: the serialized adversary
  makes at most `queries` permutation calls when the parallel one has total width at most
  `queries`, and the same signing requests.
* `SufCma.QuantumStronglyUnforgeable.parallel`: a bound for sequential adversaries gives one for
  parallel adversaries that ignores the depth, `fun queries _ ↦ bound queries`. The sequential
  statement is the parallel one at `attacker_depth = queries`.
* `run₂_challenged_round`: fidelity of a round of the game against each permutation.
-/

open IPFunctor Quantum Quantum.SubInstrument
open scoped ENNReal

universe u v

namespace leanSphincs.Quantum.SufCma.Parallel

open leanSphincs.Model
open leanSphincs.Transfer (SchemeWithWin forgeryGameWithWin)
open leanSphincs.Quantum.Rounds (roundIn roundOut seqCalls seqCalls_succ isChargeBound_seqCalls)
open leanSphincs.Model (KeccakState)

/-! ## The parallel adversary -/

/-- The parallel adversary's ports: a round of `width` permutation calls with the directions
`directions`, and one classical signing port per request. -/
inductive AdversaryPort (SigningRequest : Type) where
  /-- A round of `width` calls at once, the slot `i` calling `π` or `π⁻¹` as `directions i`
  says. -/
  | round (width : ℕ) (directions : Fin width → PermutationPort)
  /-- The signing request `r`, a classical message. -/
  | signing (r : SigningRequest)

variable (PublicKey SigningRequest SigningResponse Forgery : Type) (PermutationState : Type)
    [Fintype PermutationState]
  [DecidableEq PermutationState]

/-- **The parallel adversary's signature**: a round of width `width` acts on `Fin width →
PermutationState × PermutationState` (the `width` query registers, each the query input then the
response register) and reports nothing; a signing port acts on no register and reports the signer's
answer. -/
@[reducible]
def adversarySpec : QuantumOracleSpec.{0, 0} where
  Port := AdversaryPort SigningRequest
  In
    | .round width _ => QReg.of (Fin width → PermutationState × PermutationState)
    | .signing _ => QReg.of Unit
  Out
    | .round width _ => QReg.of (Fin width → PermutationState × PermutationState)
    | .signing _ => QReg.of Unit
  Result
    | .round _ _ => Unit
    | .signing _ => SigningResponse

/-- **A parallel quantum SUF-CMA adversary**: from the public key, a program over
`Parallel.adversarySpec` that starts and ends on the trivial register and returns a claimed
forgery. -/
abbrev Adversary :=
  PublicKey → QComp (adversarySpec SigningRequest SigningResponse PermutationState)
    (QReg.of Unit) (QReg.of Unit)
    Forgery

variable {PublicKey SigningRequest SigningResponse Forgery PermutationState}

/-- A round costs its width, a signing request nothing: the charge that counts `queries`. -/
def widthCharge : AdversaryPort SigningRequest → ℕ
  | .round width _ => width
  | .signing _ => 0

/-- A round costs one, a signing request nothing: the charge that counts `attacker_depth`. -/
def roundCharge : AdversaryPort SigningRequest → ℕ
  | .round _ _ => 1
  | .signing _ => 0

/-- A signing request costs one, a round nothing: the charge that counts `num_signatures`. -/
def signingCharge : AdversaryPort SigningRequest → ℕ
  | .round _ _ => 0
  | .signing _ => 1

/-- A charge on the parallel ports as a charge on the commands of a program: a call of port `p`
costs `c p`, a local operation nothing. -/
def cmdCharge {L : LocalSig.{u, v}} (c : AdversaryPort SigningRequest → ℕ) (A : QReg) :
    QuantumComp.Cmd L (adversarySpec SigningRequest SigningResponse PermutationState) A → ℕ
  | .prim _ => 0
  | .query p _ _ => c p

variable {L : LocalSig.{u, v}} {X : QReg → Type*} {A : QReg}

/-- **At most `queries` permutation calls**: on every path, the widths of the rounds add up to at
most `queries`. -/
def CallsAtMost (x : QuantumComp L
    (adversarySpec SigningRequest SigningResponse PermutationState) X A)
    (queries : ℕ) : Prop :=
  IFreeM.IsChargeBound x (cmdCharge widthCharge) queries

/-- **At most `attacker_depth` rounds** on every path: the sequential depth of the adversary's
permutation calls. -/
def DepthAtMost (x : QuantumComp L
    (adversarySpec SigningRequest SigningResponse PermutationState) X A)
    (attacker_depth : ℕ) : Prop :=
  IFreeM.IsChargeBound x (cmdCharge roundCharge) attacker_depth

/-- **Every round has width at most `attacker_parallelism`**: the number of permutation calls
the adversary can make at once. -/
def WidthAtMost (x : QuantumComp L
    (adversarySpec SigningRequest SigningResponse PermutationState) X A)
    (attacker_parallelism : ℕ) : Prop :=
  IFreeM.IsRollBound x ()
    (fun _ c _ ↦ match c with
      | .query (.round width _) _ _ => width ≤ attacker_parallelism
      | _ => True)
    (fun _ _ b ↦ b)

/-- **At most `num_signatures` signing requests** on every path. -/
def SigningRequestsAtMost
    (x : QuantumComp L (adversarySpec SigningRequest SigningResponse PermutationState) X A)
    (num_signatures : ℕ) : Prop :=
  IFreeM.IsChargeBound x (cmdCharge signingCharge) num_signatures

/-- **Calls are at most parallelism times depth**: an adversary whose rounds have width at most
`attacker_parallelism` and that makes at most `attacker_depth` rounds makes at most
`attacker_parallelism · attacker_depth` permutation calls. -/
theorem callsAtMost_of_widthAtMost_of_depthAtMost
    {x : QuantumComp L (adversarySpec SigningRequest SigningResponse PermutationState) X A}
    {attacker_parallelism attacker_depth : ℕ} (hw : WidthAtMost x attacker_parallelism)
    (hd : DepthAtMost x attacker_depth) :
    CallsAtMost x (attacker_parallelism * attacker_depth) := by
  induction x using IFreeM.inductionOn generalizing attacker_depth with
  | pure _ _ => trivial
  | liftBind A c next ih =>
    obtain ⟨hw1, hw2⟩ := hw
    obtain ⟨hd1, hd2⟩ := hd
    rcases c with o | ⟨⟨width, directions⟩ | r, E, ℓ⟩
    · refine ⟨Nat.zero_le _, fun b ↦ IFreeM.IsChargeBound.mono (ih b (hw2 b) (hd2 b)) ?_⟩
      simp [cmdCharge]
    · have h1 : (1 : ℕ) ≤ attacker_depth := hd1
      have hwp : width ≤ attacker_parallelism := hw1
      have hle : attacker_parallelism * (attacker_depth - 1) + width ≤
          attacker_parallelism * attacker_depth := by
        calc attacker_parallelism * (attacker_depth - 1) + width
            ≤ attacker_parallelism * (attacker_depth - 1) + attacker_parallelism :=
              Nat.add_le_add_left hwp _
          _ = attacker_parallelism * attacker_depth := by
              rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      refine ⟨le_trans (Nat.le_add_left _ _) hle, fun b ↦ ?_⟩
      refine IFreeM.IsChargeBound.mono (ih b (hw2 b) (hd2 b)) ?_
      simp only [cmdCharge, roundCharge, widthCharge]
      exact Nat.le_sub_of_add_le hle
    · refine ⟨Nat.zero_le _, fun b ↦ IFreeM.IsChargeBound.mono (ih b (hw2 b) (hd2 b)) ?_⟩
      simp [cmdCharge, roundCharge, widthCharge]

/-! ## Serialization -/

/-- **A round of width `width`** with the adversary's register `A ≃ (Fin width → PermutationState ×
PermutationState) × E`: its `width` permutation calls on the components, in order, slot `i` calling
the port `.permutation (directions i)` of the sequential adversary, ending on the register of the
round's output. -/
noncomputable def round {width : ℕ} (directions : Fin width → PermutationPort) (E : QReg)
    {A : QReg}
    (ℓ : A ≃ (adversarySpec SigningRequest SigningResponse PermutationState).In
      (.round width directions) × E) :
    QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState) A
      (QReg.of ((adversarySpec SigningRequest SigningResponse PermutationState).Out
        (.round width directions) × E))
      (Fin width → Unit) :=
  seqCalls (spec := SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
    (fun i ↦ SufCma.AdversaryPort.permutation (directions i)) E ℓ (Equiv.refl _)

/-- **Serialization**, as a substitution of the parallel adversary's commands: a local operation
stays, a round becomes its calls in order (`round`), and a signing request stays. -/
noncomputable def toSequential :
    CommandSubstitution
      (QuantumComp.toIPFunctor LocalSig.instruments.{0}
        (adversarySpec SigningRequest SigningResponse PermutationState))
      (QuantumComp.toIPFunctor LocalSig.instruments.{0}
        (SufCma.adversarySpec SigningRequest SigningResponse PermutationState))
  | _, .prim o => QuantumComp.primBind o fun b ↦ QuantumComp.pure ⟨ULift.up b, rfl⟩
  | _, .query (.round _ directions) E ℓ =>
      QuantumComp.bind (round directions E ℓ) fun _ l ↦ QuantumComp.pure ⟨ULift.up (), l.1.symm⟩
  | _, .query (.signing r) E ℓ =>
      QuantumComp.queryBind (spec
        := SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
        (.signing r) E ℓ fun b ↦ QuantumComp.pure ⟨ULift.up b, rfl⟩

/-- **The serialized adversary**: every round replaced by its calls in order. -/
noncomputable def serialize
    (A : Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState) :
    SufCma.Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState :=
  fun pk ↦ IFreeM.substitute toSequential (A pk)

/-! ## Budgets of the serialized adversary -/

/-- **Calls of the serialized adversary**: a parallel adversary of total width at most `queries`
is serialized to one making at most `queries` permutation calls. -/
theorem isChargeBound_serialize_calls {A B : QReg} {α : Type}
    {x : QComp (adversarySpec SigningRequest SigningResponse PermutationState) A B α} {queries : ℕ}
    (hx : CallsAtMost x queries) :
    SufCma.CallsAtMost (IFreeM.substitute toSequential x) queries := by
  refine IFreeM.IsChargeBound.substitute toSequential (fun A c ↦ ?_) hx
  rcases c with o | ⟨⟨width, directions⟩ | r, E, ℓ⟩
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩
  · refine IFreeM.IsChargeBound.mono (IFreeM.isChargeBound_bind
      (isChargeBound_seqCalls (k := fun _ ↦ 1) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ le_rfl) _ _ _)
      fun _ _ ↦ IFreeM.isChargeBound_pure _ 0) ?_
    simp [cmdCharge, widthCharge]
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨Nat.zero_le _, fun _ ↦ trivial⟩

/-- **Signing requests of the serialized adversary**: the same as the parallel adversary's. -/
theorem isChargeBound_serialize_signing {A B : QReg} {α : Type}
    {x : QComp (adversarySpec SigningRequest SigningResponse PermutationState) A B α}
      {num_signatures : ℕ}
    (hx : SigningRequestsAtMost x num_signatures) :
    SufCma.SigningRequestsAtMost (IFreeM.substitute toSequential x) num_signatures := by
  refine IFreeM.IsChargeBound.substitute toSequential (fun A c ↦ ?_) hx
  rcases c with o | ⟨⟨width, directions⟩ | r, E, ℓ⟩
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩
  · refine IFreeM.IsChargeBound.mono (IFreeM.isChargeBound_bind
      (isChargeBound_seqCalls (k := fun _ ↦ 0) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ le_rfl) _ _ _)
      fun _ _ ↦ IFreeM.isChargeBound_pure _ 0) ?_
    simp [cmdCharge, signingCharge]
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩

/-! ## The game -/

variable {Seed SecretKey : Type}
  (sch : SchemeWithWin Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    [AddCommGroup PermutationState]
  (e : KeccakState ≃ PermutationState)

/-- **The winning probability of a parallel adversary**: that of its serialization in the game of
`Quantum/Game.lean`. -/
noncomputable def winProb [Fintype Seed]
    (A : Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState) : ℝ≥0∞ :=
  SufCma.winProb sch e (serialize A)

/-- **Parallel SUF-CMA of `sch` against quantum adversaries in the QRPM**: every parallel
adversary that makes at most `queries` permutation calls in at most `attacker_depth` rounds and
at most `num_signatures` signing requests on every path wins with probability at most
`bound queries attacker_depth`. -/
def QuantumStronglyUnforgeable [Fintype Seed] (num_signatures : ℕ)
    (bound : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ queries attacker_depth
    (A : Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState),
    (∀ pk, CallsAtMost (A pk) queries) →
    (∀ pk, DepthAtMost (A pk) attacker_depth) →
    (∀ pk, SigningRequestsAtMost (A pk) num_signatures) →
      winProb sch e A ≤ bound queries attacker_depth

/-- The serialized adversary is an adversary of the sequential game with the same winning
probability. -/
theorem winProb_eq [Fintype Seed]
    (A : Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState) :
    winProb sch e A = SufCma.winProb sch e (serialize A) :=
  rfl

/-- **The sequential theorem gives the parallel one**, with a bound that ignores the depth. -/
theorem _root_.leanSphincs.Quantum.SufCma.QuantumStronglyUnforgeable.parallel [Fintype Seed]
    {num_signatures : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : SufCma.QuantumStronglyUnforgeable sch e num_signatures bound) :
    QuantumStronglyUnforgeable sch e num_signatures fun queries _ ↦ bound queries :=
  fun queries _ A hw _ hs ↦
    h queries (serialize A) (fun pk ↦ isChargeBound_serialize_calls (hw pk))
      fun pk ↦ isChargeBound_serialize_signing (hs pk)

/-! ## Fidelity: a round is the product unitary -/

/-- A subinstrument with one outcome is unchanged by forgetting its outcome. -/
theorem map_const_unit {X Y : Type} [Fintype X] [Fintype Y] (p : SubInstrument X Y Unit) :
    p.map (fun _ ↦ ()) = p :=
  (map_eq_bind_pure _ p).trans (bind_pure p)

/-- The bijection of a round of the oracle of `π`: slot `i` adds `π` or `π⁻¹`, as
`directions i` says, into its response register. -/
def roundEquiv (π : Equiv.Perm PermutationState) {width : ℕ}
    (directions : Fin width → PermutationPort) :
    (Fin width → PermutationState × PermutationState) ≃ (Fin width
      → PermutationState × PermutationState) :=
  Equiv.piCongrRight fun i ↦ oracleEquiv ⇑(portPermutation π (directions i))

/-- The step of the oracle of `π` at the port `p` relabels the basis along the oracle bijection
of `π` or `π⁻¹`. -/
theorem step_permutationRuntime_eq_relabel (π : Equiv.Perm PermutationState) (p : PermutationPort) :
    (permutationRuntime π).step p =
      (relabel ((oracleEquiv ⇑(portPermutation π p)).prodCongr (Equiv.refl Unit))).map
        fun _ ↦ () := by
  rw [map_const_unit]
  cases p <;> exact frame_relabel _ _

/-- **A round against the oracle of `π`**: its calls relabel the exposed register along the
product bijection `roundEquiv π directions`, `|x_i, y_i⟩ ↦ |x_i, y_i + π_{directions i} x_i⟩` in
every slot, then along `post`. -/
theorem run₂_seqCalls_permutationRuntime (π : Equiv.Perm PermutationState) {width : ℕ}
    (directions : Fin width → PermutationPort) (E : QReg) {A B : QReg}
    (ℓ : A ≃ roundIn (qrpmSpec PermutationState) directions × E) (post : roundOut
      (qrpmSpec PermutationState) directions × E ≃ B) :
    (permutationRuntime π).run₂ .instruments (seqCalls directions E ℓ post) =
      (relabel (((ℓ.trans ((roundEquiv π directions).prodCongr (Equiv.refl E))).trans
        post).prodCongr (Equiv.refl Unit))).map fun _ _ ↦ () :=
  (permutationRuntime π).run₂_seqCalls_eq_relabel directions
    (fun i ↦ oracleEquiv ⇑(portPermutation π (directions i))) (fun _ ↦ ())
    (fun i ↦ step_permutationRuntime_eq_relabel π (directions i)) E ℓ post

/-- The challenger passes a permutation call through. -/
theorem challenged_queryBind_permutation (sk : SecretKey) (p : PermutationPort) (E : QReg)
    {A B : QReg} {α : Type}
    (ℓ : A ≃ (SufCma.adversarySpec SigningRequest SigningResponse PermutationState).In
      (.permutation p) × E)
    (k : Unit → QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
      (QReg.of ((SufCma.adversarySpec SigningRequest SigningResponse PermutationState).Out
        (.permutation p) × E))
      B α) :
    challenged sch e sk (QuantumComp₂.queryBind (.permutation p) E ℓ k) =
      QuantumComp₂.queryBind (spec := qrpmSpec PermutationState) p E ℓ fun r
        ↦ challenged sch e sk (k r) :=
  rfl

/-- The challenger commutes with relabelling the return value. -/
theorem challenged_map (sk : SecretKey) {A B : QReg} {α β : Type} (g : α → β)
    (x : QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState) A B α) :
    challenged sch e sk (x.map g) = (challenged sch e sk x).map g := by
  rw [QuantumComp₂.map_eq_bind_pure, QuantumComp₂.map_eq_bind_pure]
  show IFreeM.substitute (challenge sch e sk) (IFreeM.bind x _) =
    IFreeM.bind (IFreeM.substitute (challenge sch e sk) x) _
  refine (IFreeM.substitute_bind _ _ _).trans
    (congrArg (IFreeM.bind _) (funext fun _ ↦ funext fun p ↦ ?_))
  obtain ⟨h, _⟩ := p
  cases h
  rfl

/-- **The challenger keeps a round of permutation calls**: the same calls of the quantum oracle. -/
theorem challenged_seqCalls (sk : SecretKey) :
    ∀ {width : ℕ} (directions : Fin width → PermutationPort) (E : QReg) {A B : QReg}
      (ℓ : A ≃ roundIn (SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
        (fun i ↦ .permutation (directions i)) × E)
      (post : roundOut (SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
        (fun i ↦ .permutation (directions i)) × E ≃ B),
    challenged sch e sk
        (seqCalls (fun i ↦ SufCma.AdversaryPort.permutation (directions i)) E ℓ post) =
      seqCalls (spec := qrpmSpec PermutationState) directions E ℓ post
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, directions, E, _, _, ℓ, post => by
    rw [seqCalls_succ, seqCalls_succ]
    refine (challenged_queryBind_permutation sch e sk _ _ _ _).trans
      (congrArg (QuantumComp₂.queryBind _ _ _) (funext fun r ↦ ?_))
    rw [challenged_map]
    exact congrArg (QuantumComp₂.map _) (challenged_seqCalls sk (fun i ↦ directions i.succ) _ _ _)

/-- **Fidelity of a round in the game.** Against the oracle of `π`, a round of width `width` of
the serialized adversary, as the challenger runs it, is the product unitary
`|x_i, y_i⟩ ↦ |x_i, y_i + π_{directions i} x_i⟩` in every slot of the exposed register: the
`width` calls act on disjoint registers at once. -/
theorem run₂_challenged_round (π : Equiv.Perm PermutationState) (sk : SecretKey) {width : ℕ}
    (directions : Fin width → PermutationPort) (E : QReg) {A : QReg}
    (ℓ : A ≃ (adversarySpec SigningRequest SigningResponse PermutationState).In
      (.round width directions) × E) :
    (permutationRuntime π).run₂ .instruments (challenged sch e sk (round directions E ℓ)) =
      (relabel ((ℓ.trans ((roundEquiv π directions).prodCongr (Equiv.refl E))).prodCongr
        (Equiv.refl Unit))).map fun _ _ ↦ () := by
  rw [round, challenged_seqCalls, run₂_seqCalls_permutationRuntime]
  rfl

end leanSphincs.Quantum.SufCma.Parallel

end
