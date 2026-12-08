module

public import Quantum.Classical
public import Quantum.Game
public import Proof.Transfer.OnPaths

@[expose] public section

/-!
# The quantum SUF-CMA game on classical adversaries is the classical game

The sanity check of `quantum-security/qrpm-design.md`, §2 and §6: the quantum game of
`Quantum/Game.lean` is the classical game of a scheme with a winning condition
(`forgeryGameWithWin`, `Proof/Transfer/WithWin.lean`, the form of the classical statement's
game) when the adversary asks every query classically.

A classical adversary of the classical game, an `OracleComp` over coins, `π`, `π⁻¹` and the signing
oracle, is a quantum adversary of `Quantum.SufCma.game` that asks every query by a basis-state call
(`classicalAdversary`: coins by uniform coins, `π` and `π⁻¹` by basis calls of the ports
`.permutation`, read back through `e`, a signing request by the call of its port). Its quantum game,
with the challenger substituted, runs against each `π` as the classical game after the seed against
the fixed permutation `e⁻¹ ∘ π ∘ e` (`classicalOn_game`), so by `Quantum/Classical.lean` it wins
with the classical probability: `winProb_classicalAdversary`. Hence any bound on
`Quantum.SufCma.winProb` for quantum adversaries within a budget bounds the classical adversaries
within the same budget (`prEvent_forgeryGame_le_of_quantumStronglyUnforgeable`).
-/

open IPFunctor OracleComp OracleSpec MeasureTheory Quantum
open scoped ENNReal

namespace leanSphincs.Quantum.SufCma

open leanSphincs.Model
open leanSphincs.Transfer (SchemeWithWin forgeryGameWithWin)
open leanSphincs.Model (KeccakState)

variable {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type}
    {PermutationState : Type}
  [Fintype PermutationState] [DecidableEq PermutationState] [AddCommGroup PermutationState]
  (sch : SchemeWithWin Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
  (e : KeccakState ≃ PermutationState)

variable (SigningResponse PermutationState) in
/-- The trivial register split as the signing port's register beside a trivial remainder. -/
def signingSplit (r : SigningRequest) :
    QReg.of Unit ≃ (adversarySpec SigningRequest SigningResponse PermutationState).In
      (.signing r) × QReg.of Unit :=
  (Equiv.prodPUnit Unit).symm

variable (SigningResponse PermutationState) in
/-- A classical signing request `r`: the call of the port `.signing r`, whose classical result
is the signer's answer, then the relabelling back to the trivial register. -/
noncomputable def signingCall (r : SigningRequest) :
    QComp (adversarySpec SigningRequest SigningResponse PermutationState)
      (QReg.of Unit) (QReg.of Unit)
      SigningResponse :=
  (QuantumComp₂.query (L := LocalSig.instruments) (spec
    := adversarySpec SigningRequest SigningResponse PermutationState)
      (.signing r) (QReg.of Unit) (signingSplit SigningResponse PermutationState r)).bind fun b ↦
    (QComp.act (A := QReg.of
      ((adversarySpec SigningRequest SigningResponse PermutationState).Out (.signing r) ×
        QReg.of Unit))
      (B := QReg.of Unit) (SubInstrument.relabel
        (signingSplit SigningResponse PermutationState r).symm)).bind
        fun _ ↦ QuantumComp₂.pure b

variable (SigningRequest SigningResponse) in
/-- **A classical adversary's queries as calls of the quantum adversary's ports**: coins by
uniform coins, `π` and `π⁻¹` by basis-state calls of `.permutation`, read back through `e`, and
a signing request by the call of its port. -/
noncomputable def adversaryImpl :
    QueryImpl (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse))
      (QComp (adversarySpec SigningRequest SigningResponse PermutationState)
        (QReg.of Unit) (QReg.of Unit))
  | .inl (.inl n) => QComp.coinImpl
    (adversarySpec SigningRequest SigningResponse PermutationState) _ n
  | .inl (.inr (.forward s)) =>
      QComp.callBasis (spec := adversarySpec SigningRequest SigningResponse PermutationState)
        (.permutation .forward) _ ((e s, 0) : PermutationState × PermutationState) fun o _ ↦ e.symm
          (o : PermutationState × PermutationState).2
  | .inl (.inr (.inverse s)) =>
      QComp.callBasis (spec := adversarySpec SigningRequest SigningResponse PermutationState)
        (.permutation .inverse) _ ((e s, 0) : PermutationState × PermutationState) fun o _ ↦ e.symm
          (o : PermutationState × PermutationState).2
  | .inr r => signingCall SigningResponse PermutationState r

/-- **The quantum adversary of a classical adversary**: the same algorithm, its queries asked by
basis-state calls of the ports (`adversaryImpl`). -/
noncomputable def classicalAdversary
    (adv : PublicKey →
      OracleComp (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)) Forgery) :
    Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState :=
  fun pk ↦ (adv pk).toQuantumAt (adversaryImpl SigningRequest SigningResponse e)

/-- The challenger's basis-state calls are those of `Quantum/Classical.lean`. -/
theorem permutationImpl_eq_qrpmImpl (B : QReg) : permutationImpl e B = qrpmImpl e B := by
  funext t
  rcases t with n | (s | s) <;> rfl

/-! ## The challenger on a classical adversary -/

variable (sk : SecretKey)

/-- A coin, `π` or `π⁻¹` of the classical adversary becomes the challenger's basis-state call. -/
theorem challenged_withSigningLogFrom_inl_bind {α : Type} (t : RandomPermutationOracles.Domain)
    (g : RandomPermutationOracles.Range t →
      QComp (adversarySpec SigningRequest SigningResponse PermutationState)
        (QReg.of Unit) (QReg.of Unit) α)
    (log : SigningLog SigningRequest SigningResponse) :
    challenged sch e sk (withSigningLogFrom log
        ((adversaryImpl SigningRequest SigningResponse e (.inl t)).bind g)) =
      (qrpmImpl e _ t).bind fun y ↦ challenged sch e sk (withSigningLogFrom log (g y)) := by
  rcases t with n | (s | s) <;> rfl

/-- A signing request of the classical adversary becomes the signer, between the relabellings of
the trivial register, and is logged. -/
theorem challenged_withSigningLogFrom_signingCall_bind {α : Type} (r : SigningRequest)
    (g : SigningResponse →
      QComp (adversarySpec SigningRequest SigningResponse PermutationState)
        (QReg.of Unit) (QReg.of Unit) α)
    (log : SigningLog SigningRequest SigningResponse) :
    challenged sch e sk (withSigningLogFrom log
      ((signingCall SigningResponse PermutationState r).bind g)) =
      (signingAnswer sch e sk r (QReg.of Unit)
        (signingSplit SigningResponse PermutationState r)).bind fun u ↦
        (QComp.act (A := QReg.of
          ((adversarySpec SigningRequest SigningResponse PermutationState).Out (.signing r)
            × QReg.of Unit))
          (B := QReg.of Unit) (SubInstrument.relabel
            (signingSplit SigningResponse PermutationState r).symm)).bind
            fun _ ↦ challenged sch e sk (withSigningLogFrom (log ++ [⟨r, u⟩]) (g u)) := by
  refine (IFreeM.bind_assoc _ _ _).trans (congrArg (IFreeM.bind _) ?_)
  funext u l
  obtain ⟨rfl, a⟩ := l
  rfl

omit [AddCommGroup PermutationState] in
/-- The relabelling of the trivial register onto the signing port's register and back is the
identity. -/
theorem relabel_signingSplit_symm_comp (r : SigningRequest) (D : QReg) :
    ((SubInstrument.relabel
      (signingSplit SigningResponse PermutationState r).symm).frame D).branch () ∘ₗ
        ((SubInstrument.relabel
          (signingSplit SigningResponse PermutationState r)).frame D).branch () =
      LinearMap.id := by
  refine LinearMap.ext fun ρ ↦ ?_
  rw [LinearMap.comp_apply, SubInstrument.frame_relabel, SubInstrument.frame_relabel,
    SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply,
    Matrix.submatrix_submatrix]
  ext x y
  rfl

/-- **The classical adversary's run**, as the classical game runs it: coins, `π` and `π⁻¹`
passed on, each signing request answered by the signer and logged after `log`. -/
noncomputable def adversaryRun (log : SigningLog SigningRequest SigningResponse) {α : Type}
    (oa : OracleComp (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)) α) :
    OracleComp RandomPermutationOracles (α × SigningLog SigningRequest SigningResponse) :=
  (fun p ↦ (p.1, log ++ p.2)) <$> (simulateQ (QueryImpl.ofLift RandomPermutationOracles
      (WriterT (SigningLog SigningRequest SigningResponse) (OracleComp RandomPermutationOracles)) +
    QueryImpl.withLogging (spec := SigningRequest →ₒ SigningResponse) (sch.sign sk)) oa).run

theorem adversaryRun_pure (log : SigningLog SigningRequest SigningResponse) {α : Type} (a : α) :
    adversaryRun sch sk log (pure a) = pure (a, log) := by
  simp [adversaryRun]

theorem adversaryRun_query_bind_inl (log : SigningLog SigningRequest SigningResponse) {α : Type}
    (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t →
      OracleComp (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)) α) :
    adversaryRun sch sk log
        (liftM ((RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)).query (.inl t))
          >>= k) =
      liftM (RandomPermutationOracles.query t) >>= fun u ↦ adversaryRun sch sk log (k u) := by
  have h : (liftM (RandomPermutationOracles.query t) :
      WriterT (SigningLog SigningRequest SigningResponse) (OracleComp RandomPermutationOracles)
        _).run =
        (fun u ↦ (u, ∅)) <$> liftM (RandomPermutationOracles.query t) := rfl
  simp [adversaryRun, h]

theorem adversaryRun_query_bind_inr (log : SigningLog SigningRequest SigningResponse) {α : Type}
    (r : SigningRequest)
    (k : SigningResponse →
      OracleComp (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)) α) :
    adversaryRun sch sk log
        (liftM ((RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)).query (.inr r))
          >>= k) =
      sch.sign sk r >>= fun u ↦ adversaryRun sch sk (log ++ [⟨r, u⟩]) (k u) := by
  simp [adversaryRun]

/-- **The challenged classical adversary runs classically.** Against the oracle of `π`, the
classical adversary `oa` with the challenger substituted and its signing transcript kept after
`log` runs as its classical run `adversaryRun` against the fixed permutation `e⁻¹ ∘ π ∘ e`. -/
theorem classicalOn_challenged (π : Equiv.Perm PermutationState)
    (log : SigningLog SigningRequest SigningResponse)
    {α : Type}
    (oa : OracleComp (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)) α) :
    ClassicalOn (permutationRuntime π)
      (challenged sch e sk (withSigningLogFrom log
        (oa.toQuantumAt (adversaryImpl SigningRequest SigningResponse e))))
      (simulateQ (fixedPermutationOracles (e.symm.permCongr π)) (adversaryRun sch sk log oa))
      LinearMap.id := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure a =>
    rw [adversaryRun_pure, simulateQ_pure]
    exact classicalOn_pure (a, log)
  | query_bind t k ih =>
    rw [toQuantumAt_query_bind]
    rcases t with t | r
    · rw [challenged_withSigningLogFrom_inl_bind, adversaryRun_query_bind_inl, simulateQ_bind,
        simulateQ_spec_query]
      exact (classicalOn_qrpmImpl e _ π t).bind_id fun u ↦ ih u log
    · rw [show adversaryImpl SigningRequest SigningResponse e (.inr r) =
          signingCall SigningResponse PermutationState r from rfl,
        challenged_withSigningLogFrom_signingCall_bind, adversaryRun_query_bind_inr,
        simulateQ_bind, signingAnswer, QuantumComp₂.bind_assoc, permutationImpl_eq_qrpmImpl]
      have h := (classicalOn_act (R := permutationRuntime π) (spec := qrpmSpec PermutationState)
        (A := QReg.of Unit)
        (B := QReg.of ((adversarySpec SigningRequest SigningResponse PermutationState).Out
          (.signing r) ×
          QReg.of Unit))
        (SubInstrument.relabel (signingSplit SigningResponse PermutationState r))).bind fun _ ↦
          (classicalOn_toQuantumAt_qrpmImpl e _ π (sch.sign sk r)).bind fun u ↦
            (classicalOn_act (R := permutationRuntime π) (spec := qrpmSpec PermutationState)
              (A := QReg.of ((adversarySpec SigningRequest SigningResponse PermutationState).Out
                (.signing r) ×
                QReg.of Unit))
              (B := QReg.of Unit)
              (SubInstrument.relabel (signingSplit SigningResponse PermutationState r).symm)).bind
                fun _ ↦ ih u (log ++ [⟨r, u⟩])
      refine h.congr (by simp only [pure_bind]) ?_
      rw [LinearMap.id_comp, LinearMap.comp_id]
      exact relabel_signingSplit_symm_comp (SigningResponse := SigningResponse)
        (PermutationState := PermutationState) r _

/-! ## The quantum game of a classical adversary is the classical game -/

variable (adv : PublicKey →
  OracleComp (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)) Forgery)

/-- The classical forgery game after the seed `seed`: key generation, the adversary with its
signing requests answered and logged, the verification of its forgery. -/
noncomputable def forgeryGameAt (seed : Seed) : OracleComp RandomPermutationOracles Bool := do
  let (pk, secretKey) ← sch.generateKeys seed
  let ((forgery, log) : Forgery × QueryLog (SigningRequest →ₒ SigningResponse)) ←
    (simulateQ
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (SigningRequest →ₒ SigningResponse))
          (OracleComp RandomPermutationOracles)) +
      QueryImpl.withLogging (spec := SigningRequest →ₒ SigningResponse) (sch.sign secretKey))
        (adv pk)).run
  let verified ← sch.verify pk forgery
  return sch.winningCondition log forgery && verified

/-- The classical forgery game draws the seed, then runs `forgeryGameAt`. -/
theorem forgeryGame_eq :
    forgeryGameWithWin sch adv = liftM sch.sampleSeed >>= forgeryGameAt sch adv :=
  rfl

theorem forgeryGameAt_eq (seed : Seed) :
    forgeryGameAt sch adv seed = sch.generateKeys seed >>= fun keys ↦
      adversaryRun sch keys.2 [] (adv keys.1) >>= fun run ↦
        sch.verify keys.1 run.1 >>= fun verified ↦
          pure (sch.winningCondition run.2 run.1 && verified) := by
  simp [forgeryGameAt, adversaryRun]

/-- **The quantum game of a classical adversary runs classically**: against the oracle of `π`,
as the classical game after the seed `seed` against the fixed permutation `e⁻¹ ∘ π ∘ e`. -/
theorem classicalOn_game (π : Equiv.Perm PermutationState) (seed : Seed) :
    ClassicalOn (permutationRuntime π) (game sch e seed (classicalAdversary e adv))
      (simulateQ (fixedPermutationOracles (e.symm.permCongr π)) (forgeryGameAt sch adv seed))
      LinearMap.id := by
  rw [forgeryGameAt_eq]
  simp only [simulateQ_bind, simulateQ_pure]
  have hadv (keys : PublicKey × SecretKey) :
      challenged sch e keys.2 (withSigningLog (classicalAdversary e adv keys.1)) =
        challenged sch e keys.2 (withSigningLogFrom []
          ((adv keys.1).toQuantumAt (adversaryImpl SigningRequest SigningResponse e))) :=
    rfl
  simp only [game, hadv, permutationImpl_eq_qrpmImpl]
  refine (classicalOn_toQuantumAt_qrpmImpl e _ π _).bind_id fun keys ↦ ?_
  refine (classicalOn_challenged sch e keys.2 π [] (adv keys.1)).bind_id fun run ↦ ?_
  exact (classicalOn_toQuantumAt_qrpmImpl e _ π _).bind_id fun _ ↦ classicalOn_pure _

/-- The classical model's lazy oracles are those of `Quantum/Classical.lean` on the Keccak
state. -/
theorem lazyRandomPermutationOracles_eq :
    lazyRandomPermutationOracles = lazyPermutationOracles (PermutationState := KeccakState) := by
  funext t
  rcases t with n | q <;> rfl

/-- At each seed, the quantum game of a classical adversary wins with the probability of the
classical game after that seed. -/
theorem qrpmEvalDistMap_game_classicalAdversary (seed : Seed) :
    qrpmEvalDistMap .instruments (game sch e seed (classicalAdversary e adv))
        (SubState.basis ()) (fun _ p ↦ p.2.2) {true} =
      Pr{let b ← runWithRandomPermutation (forgeryGameAt sch adv seed)}[b = true] := by
  rw [qrpmEvalDistMap_of_classicalOn_singleton e (fun π ↦ classicalOn_game sch e adv π seed)
    true, runWithRandomPermutation, lazyRandomPermutationOracles_eq]

/-- The classical game averages the game after each seed over the seed law. -/
theorem prEvent_runWithRandomPermutation_forgeryGame [Fintype Seed] :
    Pr{let b ← runWithRandomPermutation (forgeryGameWithWin sch adv)}[b = true] =
      ∑ seed : Seed, Pr{let s ← sch.sampleSeed}[s = seed] *
        Pr{let b ← runWithRandomPermutation (forgeryGameAt sch adv seed)}[b = true] := by
  rw [forgeryGame_eq, runWithRandomPermutation, lazyRandomPermutationOracles_eq,
    simulateQ_bind, StateT.run'_eq, StateT.run_bind, run_simulateQ_lazyPermutationOracles_liftM,
    bind_map_left, map_bind, prEvent_bind_eq_sum_fintype]
  refine Finset.sum_congr rfl fun seed _ ↦ ?_
  rw [runWithRandomPermutation, lazyRandomPermutationOracles_eq, StateT.run'_eq]

/-- **The quantum SUF-CMA game on a classical adversary is the classical game.** An adversary
that only asks classical queries, the quantum adversary of a classical adversary `adv`
(`classicalAdversary`), wins the quantum game in the QRPM with the probability that `adv` wins
the classical `forgeryGame` against the lazily sampled random permutation. -/
theorem winProb_classicalAdversary [Fintype Seed] :
    winProb sch e (classicalAdversary e adv) =
      Pr{let b ← runWithRandomPermutation (forgeryGameWithWin sch adv)}[b = true] := by
  rw [winProb, prEvent_runWithRandomPermutation_forgeryGame]
  exact Finset.sum_congr rfl fun seed _ ↦ by rw [qrpmEvalDistMap_game_classicalAdversary]

/-! ## Budgets of a classical adversary -/

/-- A classical query answered by `adversaryImpl` makes as many permutation calls as the
classical model charges for it (`adversaryPermutationCost`). -/
theorem isChargeBound_adversaryImpl_calls
    (t : (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)).Domain) :
    CallsAtMost (adversaryImpl SigningRequest SigningResponse e t)
      (adversaryPermutationCost t) := by
  rcases t with (n | (s | s)) | r
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨Nat.zero_le _, fun _ ↦ trivial⟩
  · unfold adversaryImpl QComp.callBasis
    refine FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 1)
      ((IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩) fun _ ↦
      FreeM₂.isChargeBound_bind (n₁ := 1) (n₂ := 0)
        ((IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩) fun _ ↦
        (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩
  · unfold adversaryImpl QComp.callBasis
    refine FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 1)
      ((IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩) fun _ ↦
      FreeM₂.isChargeBound_bind (n₁ := 1) (n₂ := 0)
        ((IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩) fun _ ↦
        (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩
  · unfold adversaryImpl signingCall
    refine FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
      ((IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩) fun _ ↦
      FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
        ((IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩) fun _ ↦
        trivial

/-- A classical query answered by `adversaryImpl` makes as many signing requests as the
classical model charges for it (`signingRequestCost`). -/
theorem isChargeBound_adversaryImpl_signing
    (t : (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)).Domain) :
    SigningRequestsAtMost (adversaryImpl SigningRequest SigningResponse e t)
      (signingRequestCost t) := by
  rcases t with (n | (s | s)) | r
  · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨Nat.zero_le _, fun _ ↦ trivial⟩
  · unfold adversaryImpl QComp.callBasis
    refine FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
      ((IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩) fun _ ↦
      FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
        ((IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩) fun _ ↦
        (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩
  · unfold adversaryImpl QComp.callBasis
    refine FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
      ((IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩) fun _ ↦
      FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
        ((IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩) fun _ ↦
        (IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩
  · unfold adversaryImpl signingCall
    refine FreeM₂.isChargeBound_bind (n₁ := 1) (n₂ := 0)
      ((IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩) fun _ ↦
      FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
        ((IFreeM.isChargeBound_liftBind_iff _ _ _).mpr ⟨le_rfl, fun _ ↦ trivial⟩) fun _ ↦
        trivial

/-- A classical algorithm within a query budget for a cost `cost`, each query answered by a
program within `cost t` for the charge `c`, runs to a program within the budget for `c`. -/
theorem isChargeBound_toQuantumAt_of_queryCostAtMost {ι : Type} {ospec : OracleSpec.{0, 0} ι}
    {α : Type} {oa : OracleComp ospec α} {cost : ι → ℕ} {n : ℕ}
    (h : QueryCostAtMost oa cost n)
    {q : QueryImpl ospec
      (QComp (adversarySpec SigningRequest SigningResponse PermutationState)
        (QReg.of Unit) (QReg.of Unit))}
    {c : AdversaryPort SigningRequest → ℕ}
    (hq : ∀ t, IFreeM.IsChargeBound (q t) (cmdCharge c) (cost t)) :
    IFreeM.IsChargeBound (oa.toQuantumAt q) (cmdCharge c) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => trivial
  | query_bind t k ih =>
    rw [QueryCostAtMost, isQueryBound_query_bind_iff] at h
    rw [toQuantumAt_query_bind]
    have hb := FreeM₂.isChargeBound_bind (hq t) fun y ↦ ih y (h.2 y)
    rwa [Nat.add_sub_cancel' h.1] at hb

/-- **The quantum adversary of a classical adversary keeps its budgets**: at most `queries`
permutation calls and at most `num_signatures` signing requests. -/
theorem classicalAdversary_budgets {queries num_signatures : ℕ}
    (hq : ∀ pk, QueryCostAtMost (adv pk) adversaryPermutationCost queries)
    (hs : ∀ pk, QueryCostAtMost (adv pk) signingRequestCost num_signatures) :
    (∀ pk, CallsAtMost (classicalAdversary e adv pk) queries) ∧
      ∀ pk, SigningRequestsAtMost (classicalAdversary e adv pk) num_signatures :=
  ⟨fun pk ↦ isChargeBound_toQuantumAt_of_queryCostAtMost (hq pk)
      (isChargeBound_adversaryImpl_calls e),
    fun pk ↦ isChargeBound_toQuantumAt_of_queryCostAtMost (hs pk)
      (isChargeBound_adversaryImpl_signing e)⟩

/-- **A quantum bound bounds the classical adversaries.** If every quantum adversary within the
budgets `(queries, num_signatures)` wins with probability at most `bound queries`, so does every
classical adversary within the same budgets, in the classical game against the lazily sampled
permutation. -/
theorem prEvent_forgeryGame_le_of_quantumStronglyUnforgeable [Fintype Seed]
    {num_signatures : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : QuantumStronglyUnforgeable sch e num_signatures bound) {queries : ℕ}
    (hq : ∀ pk, QueryCostAtMost (adv pk) adversaryPermutationCost queries)
    (hs : ∀ pk, QueryCostAtMost (adv pk) signingRequestCost num_signatures) :
    Pr{let b ← runWithRandomPermutation (forgeryGameWithWin sch adv)}[b = true] ≤
      bound queries := by
  obtain ⟨hq', hs'⟩ := classicalAdversary_budgets e adv hq hs
  rw [← winProb_classicalAdversary sch e adv]
  exact h queries _ hq' hs'

end leanSphincs.Quantum.SufCma

end
