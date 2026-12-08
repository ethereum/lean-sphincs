module

public import Quantum.ParallelGame

@[expose] public section

/-!
# Sequential adversaries as parallel adversaries of width one

The parallel game of `Quantum/ParallelGame.lean` is the headline game of
`quantum-security/qrpm-design.md`: its adversaries call the permutation in rounds. A sequential
adversary of `Quantum/Game.lean`, one that makes its permutation calls one at a time, is a special
case: every call is a round of width one. This file makes that embedding explicit
(`ofSequential`) and proves that it changes nothing:

* **budgets** (`callsAtMost_ofSequential`, `depthAtMost_ofSequential`,
  `widthAtMost_ofSequential`, `signingRequestsAtMost_ofSequential`): a sequential adversary making
  at most `queries` permutation calls and at most `num_signatures` signing requests becomes a
  parallel adversary making at most `queries` calls in at most `queries` rounds of width at most
  one, with the same signing requests;
* **winning probability** (`winProb_ofSequential`): the embedded adversary wins the parallel game
  with exactly the probability with which the sequential adversary wins the sequential game.

The embedded adversary's round of width one is, by the definition of the parallel game, serialized
back to one call between two relabellings of its register (the single slot of a round of width one
is the call's register, `singleEquiv`). The winning probabilities agree because, against the oracle
of every permutation, the relabellings compose with the oracle's step to the step of the original
call (`run₂_challenged_serialize_ofSequential`, by induction on the adversary's program).

## Main statements

* `SufCma.Parallel.QuantumStronglyUnforgeable.sequential`: a bound `bound queries attacker_depth`
  for parallel adversaries gives the bound `bound queries queries` for sequential adversaries. With
  `SufCma.QuantumStronglyUnforgeable.parallel` of `Quantum/ParallelGame.lean`, the two notions
  agree up to the depth-sensitivity of the bound. The headline statement
  (`Quantum/Statement.lean`) is the parallel one; through this file it applies to the classical
  adversaries of `Quantum/ClassicalAdversary.lean`.
-/

open IPFunctor Quantum Quantum.SubInstrument
open scoped ENNReal

universe u v

namespace leanSphincs.Quantum.SufCma.Parallel

open leanSphincs.Model
open leanSphincs.Transfer (SchemeWithWin forgeryGameWithWin)
open leanSphincs.Model (KeccakState)

variable {PublicKey SigningRequest SigningResponse Forgery : Type} {PermutationState : Type}
    [Fintype PermutationState]
  [DecidableEq PermutationState]

/-! ## The embedding -/

/-- The single slot of a round of width one: the register `PermutationState × PermutationState` of
one permutation call. -/
def singleEquiv (PermutationState : Type) : (PermutationState × PermutationState) ≃ (Fin 1
    → PermutationState × PermutationState) :=
  (Equiv.funUnique (Fin 1) (PermutationState × PermutationState)).symm

/-- The register of a sequential permutation call `A ≃ (PermutationState × PermutationState) × E`,
exposed as the register of a round of width one, `A ≃ (Fin 1 → PermutationState × PermutationState)
× E`. -/
def singleIn (p : PermutationPort) (E : QReg) {A : QReg}
    (ℓ : A ≃ (SufCma.adversarySpec SigningRequest SigningResponse PermutationState).In
      (.permutation p) × E) :
    A ≃ (adversarySpec SigningRequest SigningResponse PermutationState).In
      (.round 1 fun _ ↦ p) × E :=
  ℓ.trans ((singleEquiv PermutationState).prodCongr (Equiv.refl E))

/-- The register of a round of width one after the call, relabelled back to the register of a
sequential permutation call. -/
def singleOut (p : PermutationPort) (E : QReg) :
    QReg.of ((adversarySpec SigningRequest SigningResponse PermutationState).Out
      (.round 1 fun _ ↦ p) × E) ≃
      QReg.of ((SufCma.adversarySpec SigningRequest SigningResponse PermutationState).Out
        (.permutation p) × E) :=
  (singleEquiv PermutationState).symm.prodCongr (Equiv.refl E)

/-- **A sequential adversary as a parallel one**, as a substitution of its commands: a local
operation stays, a permutation call of the port `p` becomes a round of width one with the
direction `p` (`singleIn`) followed by the relabelling of the round's register back to the call's
(`singleOut`), and a signing request stays. -/
noncomputable def ofSequentialSubstitution :
    CommandSubstitution
      (QuantumComp.toIPFunctor LocalSig.instruments.{0}
        (SufCma.adversarySpec SigningRequest SigningResponse PermutationState))
      (QuantumComp.toIPFunctor LocalSig.instruments.{0}
        (adversarySpec SigningRequest SigningResponse PermutationState))
  | _, .prim o => QuantumComp.primBind o fun b ↦ QuantumComp.pure ⟨ULift.up b, rfl⟩
  | _, .query (.permutation p) E ℓ =>
      QuantumComp.queryBind (spec := adversarySpec SigningRequest SigningResponse PermutationState)
        (.round 1 fun _ ↦ p) E (singleIn p E ℓ) fun _ ↦
          QuantumComp.primBind (L := LocalSig.instruments)
            ⟨Unit, fun _ ↦ QReg.of
              ((SufCma.adversarySpec SigningRequest SigningResponse PermutationState).Out
              (.permutation p) × E), SubInstrument.relabel (singleOut p E)⟩ fun _ ↦
              QuantumComp.pure ⟨ULift.up (), rfl⟩
  | _, .query (.signing r) E ℓ =>
      QuantumComp.queryBind (spec := adversarySpec SigningRequest SigningResponse PermutationState)
        (.signing r) E ℓ fun b ↦ QuantumComp.pure ⟨ULift.up b, rfl⟩

variable {A B : QReg} {α : Type}

/-- **A sequential program embedded**: every permutation call made a round of width one. -/
noncomputable def embed (x : QComp
    (SufCma.adversarySpec SigningRequest SigningResponse PermutationState) A B α) :
    QComp (adversarySpec SigningRequest SigningResponse PermutationState) A B α :=
  IFreeM.substitute ofSequentialSubstitution x

/-- **The embedded adversary**: every permutation call made a round of width one. -/
noncomputable def ofSequential
    (A : SufCma.Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState) :
    Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState :=
  fun pk ↦ embed (A pk)

/-- The embedded program serialized back: every permutation call made a round of width one and
that round made its one call between two relabellings. -/
noncomputable def roundTrip
    (x : QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState) A B α) :
    QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState) A B α :=
  IFreeM.substitute toSequential (embed x)

/-- The serialization of the embedded adversary is the round trip of its program. -/
theorem serialize_ofSequential
    (A : SufCma.Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState)
      (pk : PublicKey) :
    serialize (ofSequential A) pk = roundTrip (A pk) :=
  rfl

/-! ## Budgets of the embedded adversary -/

/-- **Calls of the embedded adversary**: at most `queries`, as the sequential adversary's. -/
theorem callsAtMost_ofSequential
    {x : QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState) A B α}
      {queries : ℕ}
    (hx : SufCma.CallsAtMost x queries) :
    CallsAtMost (embed x) queries := by
  refine IFreeM.IsChargeBound.substitute ofSequentialSubstitution (fun A c ↦ ?_) hx
  rcases c with o | ⟨p | r, E, ℓ⟩
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦
      (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨Nat.zero_le _, fun _ ↦ trivial⟩⟩
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩

/-- **Depth of the embedded adversary**: at most `queries` rounds, one per call of the sequential
adversary. -/
theorem depthAtMost_ofSequential
    {x : QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState) A B α}
      {queries : ℕ}
    (hx : SufCma.CallsAtMost x queries) :
    DepthAtMost (embed x) queries := by
  refine IFreeM.IsChargeBound.substitute ofSequentialSubstitution (fun A c ↦ ?_) hx
  rcases c with o | ⟨p | r, E, ℓ⟩
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦
      (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨Nat.zero_le _, fun _ ↦ trivial⟩⟩
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩

/-- **Signing requests of the embedded adversary**: the same as the sequential adversary's. -/
theorem signingRequestsAtMost_ofSequential
    {x : QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState) A B α}
    {num_signatures : ℕ} (hx : SufCma.SigningRequestsAtMost x num_signatures) :
    SigningRequestsAtMost (embed x) num_signatures := by
  refine IFreeM.IsChargeBound.substitute ofSequentialSubstitution (fun A c ↦ ?_) hx
  rcases c with o | ⟨p | r, E, ℓ⟩
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦
      (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨Nat.zero_le _, fun _ ↦ trivial⟩⟩
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩

/-- **Width of the embedded adversary**: every round has width one. -/
theorem widthAtMost_ofSequential
    (x : QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState) A B α) :
    WidthAtMost (embed x) 1 := by
  induction x using IFreeM.inductionOn with
  | pure _ _ => trivial
  | liftBind _ c next ih =>
    rcases c with o | ⟨p | r, E, ℓ⟩
    · exact ⟨trivial, fun b ↦ ih b⟩
    · exact ⟨le_rfl, fun _ ↦ ⟨trivial, fun _ ↦ ih _⟩⟩
    · exact ⟨trivial, fun b ↦ ih b⟩

/-! ## The embedded adversary in the game -/

variable {Seed SecretKey : Type}
  (sch : SchemeWithWin Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    [AddCommGroup PermutationState]
  (e : KeccakState ≃ PermutationState) (sk : SecretKey)

/-- The serialized embedding of a local operation. -/
theorem serialize_ofSequential_primBind (o : LocalSig.instruments.Op A)
    (k : (b : LocalSig.instruments.Outcome o) →
      QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
        (LocalSig.instruments.next o b)
        B α) :
    roundTrip (QuantumComp₂.primBind o k) =
      QuantumComp₂.primBind o fun b ↦ roundTrip (k b) :=
  rfl

/-- The serialized embedding of a signing request. -/
theorem serialize_ofSequential_signing (r : SigningRequest) (E : QReg)
    (ℓ : A ≃ (SufCma.adversarySpec SigningRequest SigningResponse PermutationState).In (.signing r)
      × E)
    (k : SigningResponse → QComp
      (SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
      (QReg.of ((SufCma.adversarySpec SigningRequest SigningResponse PermutationState).Out
        (.signing r) × E))
      B α) :
    roundTrip (QuantumComp₂.queryBind (spec
      := SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
        (.signing r) E ℓ k) =
      QuantumComp₂.queryBind (spec
        := SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
        (.signing r) E ℓ fun b ↦ roundTrip (k b) :=
  rfl

/-- The serialized embedding of a permutation call: the round of width one, relabelled back. -/
theorem serialize_ofSequential_permutation (p : PermutationPort) (E : QReg)
    (ℓ : A ≃ (SufCma.adversarySpec SigningRequest SigningResponse PermutationState).In
      (.permutation p) × E)
    (k : Unit → QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
      (QReg.of ((SufCma.adversarySpec SigningRequest SigningResponse PermutationState).Out
        (.permutation p) × E))
      B α) :
    roundTrip (QuantumComp₂.queryBind (spec
      := SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
        (.permutation p) E ℓ k) =
      (round (fun _ ↦ p) E (singleIn p E ℓ)).bind fun _ ↦
        (QComp.act (SubInstrument.relabel (singleOut p E))).bind fun _ ↦ roundTrip (k ()) := by
  refine (IFreeM.bind_assoc _ _ _).trans (congrArg (IFreeM.bind _) ?_)
  funext u l
  obtain ⟨rfl, a⟩ := l
  rfl

/-- The challenger on a local operation, with the signing transcript kept. -/
theorem challenged_withSigningLogFrom_primBind (log : SigningLog SigningRequest SigningResponse)
    (o : LocalSig.instruments.Op A)
    (k : (b : LocalSig.instruments.Outcome o) →
      QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
        (LocalSig.instruments.next o b)
        B α) :
    challenged sch e sk (withSigningLogFrom log (QuantumComp₂.primBind o k)) =
      QuantumComp₂.primBind o fun b ↦ challenged sch e sk (withSigningLogFrom log (k b)) :=
  rfl

/-- The challenger on a permutation call, with the signing transcript kept: the same call of the
quantum oracle. -/
theorem challenged_withSigningLogFrom_permutation
    (log : SigningLog SigningRequest SigningResponse) (p : PermutationPort) (E : QReg)
    (ℓ : A ≃ (SufCma.adversarySpec SigningRequest SigningResponse PermutationState).In
      (.permutation p) × E)
    (k : Unit → QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
      (QReg.of ((SufCma.adversarySpec SigningRequest SigningResponse PermutationState).Out
        (.permutation p) × E))
      B α) :
    challenged sch e sk (withSigningLogFrom log (QuantumComp₂.queryBind
        (spec := SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
          (.permutation p) E ℓ k)) =
      QuantumComp₂.queryBind (spec := qrpmSpec PermutationState) p E ℓ fun r ↦
        challenged sch e sk (withSigningLogFrom log (k r)) :=
  rfl

/-- The challenger on a signing request, with the signing transcript kept: the signer, and the
request and its answer logged. -/
theorem challenged_withSigningLogFrom_signing (log : SigningLog SigningRequest SigningResponse)
    (r : SigningRequest) (E : QReg)
    (ℓ : A ≃ (SufCma.adversarySpec SigningRequest SigningResponse PermutationState).In (.signing r)
      × E)
    (k : SigningResponse → QComp
      (SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
      (QReg.of ((SufCma.adversarySpec SigningRequest SigningResponse PermutationState).Out
        (.signing r) × E))
      B α) :
    challenged sch e sk (withSigningLogFrom log (QuantumComp₂.queryBind
        (spec := SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
          (.signing r) E ℓ k)) =
      (signingAnswer sch e sk r E ℓ).bind fun b ↦
        challenged sch e sk (withSigningLogFrom (log ++ [⟨r, b⟩]) (k b)) := by
  refine (IFreeM.bind_assoc _ _ _).trans (congrArg (IFreeM.bind _) ?_)
  funext u l
  obtain ⟨rfl, a⟩ := l
  rfl

/-- The challenger on a round of width one, relabelled back, followed by a continuation: no
signing request, so the transcript is unchanged. -/
theorem challenged_withSigningLogFrom_round_bind
    (log : SigningLog SigningRequest SigningResponse) (p : PermutationPort) (E : QReg)
    (ℓ : A ≃ (SufCma.adversarySpec SigningRequest SigningResponse PermutationState).In
      (.permutation p) × E)
    (y : QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState)
      (QReg.of ((SufCma.adversarySpec SigningRequest SigningResponse PermutationState).Out
        (.permutation p) × E))
      B α) :
    challenged sch e sk (withSigningLogFrom log ((round (fun _ ↦ p) E (singleIn p E ℓ)).bind
        fun _ ↦ (QComp.act (SubInstrument.relabel (singleOut p E))).bind fun _ ↦ y)) =
      (challenged sch e sk (round (fun _ ↦ p) E (singleIn p E ℓ))).bind fun _ ↦
        (QComp.act (SubInstrument.relabel (singleOut p E))).bind fun _ ↦
          challenged sch e sk (withSigningLogFrom log y) :=
  rfl

section relabel

variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [DecidableEq X]
  [DecidableEq Y] [DecidableEq Z] {β δ : Type}

/-- Two relabellings that report nothing, before a continuation, are the relabelling along the
composite bijection: the shape of a round of width one, relabelled back, against a permutation. -/
theorem bind_relabel_map_eq (e₁ : X ≃ Y) (e₂ : Y ≃ Z) (e₃ : X ≃ Z) (h : ∀ x, e₂ (e₁ x) = e₃ x)
    (f : Unit → β) (Q : Unit → SubInstrument Z W δ) :
    (((SubInstrument.relabel e₁).map f).bind fun _ ↦ (SubInstrument.relabel e₂).bind fun u ↦ Q u) =
      ((SubInstrument.relabel e₃).map fun _ ↦ ()).bind fun u ↦ Q u := by
  simp only [SubInstrument.map_eq_bind_pure, SubInstrument.bind_assoc, SubInstrument.pure_bind,
    Rounds.relabel_bind_relabel_bind]
  exact congrArg (fun e ↦ (SubInstrument.relabel e).bind fun u ↦ Q u) (Equiv.ext h)

end relabel

/-- One call of the oracle of `π` at the port `p`, with the rest `E` of the register carried
along: the relabelling `|x, y⟩ ↦ |x, y + π_p x⟩` of the exposed register. -/
theorem queryStep_permutationRuntime (π : Equiv.Perm PermutationState)
    (p : PermutationPort) (E : QReg)
    (ℓ : A ≃ (qrpmSpec PermutationState).In p × E) :
    (permutationRuntime π).queryStep p E ℓ =
      (SubInstrument.relabel ((ℓ.trans ((oracleEquiv ⇑(portPermutation π p)).prodCongr
        (Equiv.refl E))).prodCongr (Equiv.refl Unit))).map fun _ ↦ () := by
  rw [QuantumRuntime.queryStep, step_permutationRuntime_eq_relabel]
  change ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ Unit)).bind fun _ ↦
    (((SubInstrument.relabel ((oracleEquiv ⇑(portPermutation π p)).prodCongr
      (Equiv.refl Unit))).map fun _ ↦ ()).frame E).bind fun r ↦
        (SubInstrument.relabel (QuantumRuntime.queryEquivOut (PermutationState
          × PermutationState) Unit E)).bind fun _ ↦
          SubInstrument.pure r) = _
  simp only [SubInstrument.map_eq_bind_pure, SubInstrument.frame_bind, frame_relabel,
    SubInstrument.frame_pure, SubInstrument.bind_assoc, SubInstrument.pure_bind,
    Rounds.relabel_bind_relabel_bind]
  exact congrArg (fun e ↦ (SubInstrument.relabel e).bind fun _ : Unit ↦ SubInstrument.pure ())
    (Equiv.ext fun _ ↦ rfl)

/-- **The embedded adversary runs as the sequential one.** Against the oracle of every `π`, the
challenger's run of the serialized embedding of a program, with its signing transcript kept, is
the challenger's run of the program itself. -/
theorem run₂_challenged_serialize_ofSequential (π : Equiv.Perm PermutationState)
    (x : QComp (SufCma.adversarySpec SigningRequest SigningResponse PermutationState) A B α)
    (log : SigningLog SigningRequest SigningResponse) :
    (permutationRuntime π).run₂ .instruments (challenged sch e sk (withSigningLogFrom log
        (roundTrip x))) =
      (permutationRuntime π).run₂ .instruments (challenged sch e sk
        (withSigningLogFrom log x)) := by
  induction x using QuantumComp₂.inductionOn generalizing log with
  | pure _ _ => rfl
  | primBind _ _ o k ih =>
    rw [serialize_ofSequential_primBind, challenged_withSigningLogFrom_primBind,
      challenged_withSigningLogFrom_primBind, QuantumRuntime.run₂_primBind,
      QuantumRuntime.run₂_primBind]
    exact congrArg _ (funext fun b ↦ ih b log)
  | queryBind _ _ i E ℓ k ih =>
    cases i with
    | signing r =>
      rw [serialize_ofSequential_signing, challenged_withSigningLogFrom_signing,
        challenged_withSigningLogFrom_signing, QuantumRuntime.run₂_bind, QuantumRuntime.run₂_bind]
      exact congrArg _ (funext fun b ↦ ih b _)
    | permutation p =>
      rw [serialize_ofSequential_permutation, challenged_withSigningLogFrom_round_bind,
        challenged_withSigningLogFrom_permutation, QuantumRuntime.run₂_bind,
        run₂_challenged_round, QuantumRuntime.run₂_queryBind, queryStep_permutationRuntime]
      simp only [QuantumRuntime.run₂_act_bind, ih, frame_relabel]
      exact bind_relabel_map_eq _ _ _ (fun _ ↦ rfl) _ _

/-- The observed distribution of two programs with the same run against every permutation. -/
theorem qrpmEvalDistMap_eq_of_run₂_eq [MeasurableSpace α] {x y : QComp
    (qrpmSpec PermutationState) A B α}
    (ρ : SubState A)
    (h : ∀ π : Equiv.Perm PermutationState, (permutationRuntime π).run₂ .instruments x =
      (permutationRuntime π).run₂ .instruments y) :
    qrpmEvalDistMap .instruments x ρ (fun _ p ↦ p.2.2) =
      qrpmEvalDistMap .instruments y ρ (fun _ p ↦ p.2.2) := by
  have key (z : QComp (qrpmSpec PermutationState) A B α) (π : Equiv.Perm PermutationState) :
      (permutationRuntime π).evalDistMap .instruments z ρ (fun p ↦ p.2.2) =
        ((permutationRuntime π).run₂ .instruments z).outcomeMeasure
          (ρ.prod (permutationRuntime π).init) :=
    (QuantumRuntime.evalDist₂_eq_evalDistMap _ _ z ρ).symm
  unfold qrpmEvalDistMap
  refine (sampledEvalDistMap_eq_sum _ _ _ _ _).trans
    (((sampledEvalDistMap_eq_sum _ _ _ _ _).trans ?_).symm)
  simp only [key, h]

/-- **The winning probability of the embedded adversary** is that of the sequential adversary in
the sequential game. -/
theorem winProb_ofSequential [Fintype Seed]
    (A : SufCma.Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState) :
    winProb sch e (ofSequential A) = SufCma.winProb sch e A := by
  unfold winProb SufCma.winProb
  refine Finset.sum_congr rfl fun seed _ ↦ ?_
  have h := qrpmEvalDistMap_eq_of_run₂_eq (x := game sch e seed (serialize (ofSequential A)))
    (y := game sch e seed A) (SubState.basis ()) fun π ↦ ?_
  · rw [h]
  · simp only [game, QuantumRuntime.run₂_bind, serialize_ofSequential]
    refine congrArg _ (funext fun keys ↦ ?_)
    exact congrArg (fun z ↦ SubInstrument.bind z _)
      (run₂_challenged_serialize_ofSequential sch e keys.2 π (A keys.1) [])

/-- **The parallel theorem gives the sequential one**, at `attacker_depth = queries`: a sequential
adversary making at most `queries` permutation calls is a parallel adversary making at most
`queries` calls in at most `queries` rounds. -/
theorem QuantumStronglyUnforgeable.sequential [Fintype Seed] {num_signatures : ℕ}
    {bound : ℕ → ℕ → ℝ≥0∞} (h : QuantumStronglyUnforgeable sch e num_signatures bound) :
    SufCma.QuantumStronglyUnforgeable sch e num_signatures fun queries ↦ bound queries queries :=
  fun queries A hq hs ↦ by
    rw [← winProb_ofSequential sch e A]
    exact h queries queries (ofSequential A) (fun pk ↦ callsAtMost_ofSequential (hq pk))
      (fun pk ↦ depthAtMost_ofSequential (hq pk))
      fun pk ↦ signingRequestsAtMost_ofSequential (hs pk)

end leanSphincs.Quantum.SufCma.Parallel
