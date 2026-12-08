module

public import Model.SufCma
public import Quantum.Model
public import VCVio.Quantum.Oracle.ClassicalCalls
public import VCVio.Quantum.Comp.TotalQueryBound
public import PolyFun.IPFunctor.Free.Bound.Substitution

@[expose] public section

/-!
# The SUF-CMA game against a quantum adversary in the QRPM

The game of `quantum-security/qrpm-design.md`, §2, for an adversary that makes its permutation
calls one at a time. (`Quantum/ParallelGame.lean` adds rounds of calls at once; its game is this
one on the serialized adversary.)

**The adversary** is a quantum program over two kinds of ports (`adversarySpec`): the permutation
ports `.permutation forward` and `.permutation inverse`, which it may call on superpositions
(`Quantum/Model.lean`), and one classical signing port `.signing r` per signing request `r`. The
request is classical by construction: a port is chosen classically, so an adversary that wants a
signature of a message in superposition must measure the message first. The adversary starts and
ends on the trivial register, keeps its own registers across calls, and returns a claimed forgery.

**The challenger** is classical. It runs the scheme of the classical statement
(`GameScheme`, the shape of `Model/SufCma.lean`'s game: a seed sampler, key generation, the signer,
the verifier and the winning condition; `GameScheme.ofSignatureScheme` puts the classical
statement's scheme in this shape), every
permutation query of these algorithms being a basis-state call of the same oracle the adversary
calls on superpositions (`permutationImpl`). It keeps the signing transcript, the requests and
their answers in order (`withSigningLog`), as the classical game logs them.

**The state type.** The classical algorithms query the permutation on `KeccakState`; the quantum
oracle acts on a finite additive group `PermutationState` (the sponge state of
`Quantum/SpongeState.lean`), through an equivalence `e : KeccakState ≃ PermutationState`. The
permutation the classical algorithms see is `e⁻¹ ∘ π ∘ e` for the oracle's `π`.

* `game sch e seed A`: key generation from the seed, the adversary with every signing request
  answered by the signer (`challenge`), then the verification of the forgery and the winning
  condition on the transcript.
* `winProb sch e A`: the probability that the game returns `true`, averaged over the scheme's
  seed law and over the uniform permutation.
* `CallsAtMost A queries`, `SigningRequestsAtMost A num_signatures`: the adversary's budgets,
  worst-case over every path of its program.
* `QuantumStronglyUnforgeable sch e num_signatures bound`: every adversary within the budgets
  wins with probability at most `bound queries`.

## Main statements

* `lossless_game`: the game of a lossless adversary is lossless.
* `isTotalQueryBound_challenged`, `isTotalQueryBound_game`: the calls of `π` and `π⁻¹` the whole
  game makes: the adversary's `queries`, plus the signer's per signature, plus key generation's
  and verification's. The honest parties' calls are not charged to the adversary in the
  statement; this is where they are counted.
* `winProb_eq_uniform`: for a uniform seed, the winning probability is the uniform average over
  the seeds.

`Quantum/ClassicalAdversary.lean` shows that for an adversary whose calls are all classical this
game has the winning probability of the classical `forgeryGame` under the lazily sampled
permutation.
-/

open IPFunctor OracleComp OracleSpec Quantum
open scoped ENNReal

universe u v w w₁

namespace leanSphincs.Quantum.SufCma

open leanSphincs.Model
open leanSphincs.Model (KeccakState)

/-! ## The adversary -/

/-- The adversary's ports: the permutation in either direction, and one classical signing port
per request. -/
inductive AdversaryPort (SigningRequest : Type) where
  /-- A call of `π` or of `π⁻¹`, on a superposition of states. -/
  | permutation (p : PermutationPort)
  /-- The signing request `r`, a classical message. -/
  | signing (r : SigningRequest)

variable (PublicKey SigningRequest SigningResponse Forgery : Type) (PermutationState : Type)
    [Fintype PermutationState]
  [DecidableEq PermutationState]

/-- **The adversary's signature**: a permutation port acts on the register `PermutationState ×
PermutationState` (the query input, then the response register) and reports nothing; a signing port
acts on no register and reports the signer's answer. -/
@[reducible]
def adversarySpec : QuantumOracleSpec.{0, 0} where
  Port := AdversaryPort SigningRequest
  In
    | .permutation _ => QReg.of (PermutationState × PermutationState)
    | .signing _ => QReg.of Unit
  Out
    | .permutation _ => QReg.of (PermutationState × PermutationState)
    | .signing _ => QReg.of Unit
  Result
    | .permutation _ => Unit
    | .signing _ => SigningResponse

/-- **A quantum SUF-CMA adversary**: from the public key, a program over `adversarySpec` that
starts and ends on the trivial register, keeps its own registers across calls, and returns a
claimed forgery. -/
abbrev Adversary :=
  PublicKey → QComp (adversarySpec SigningRequest SigningResponse PermutationState)
    (QReg.of Unit) (QReg.of Unit)
    Forgery

variable {PublicKey SigningRequest SigningResponse Forgery PermutationState}

/-- A permutation call costs one, a signing request nothing: the charge that counts `queries`. -/
def permutationCharge : AdversaryPort SigningRequest → ℕ
  | .permutation _ => 1
  | .signing _ => 0

/-- A signing request costs one, a permutation call nothing: the charge that counts
`num_signatures`. -/
def signingCharge : AdversaryPort SigningRequest → ℕ
  | .permutation _ => 0
  | .signing _ => 1

/-- A charge on ports as a charge on the commands of a program: a call of port `p` costs `c p`, a
local operation nothing. -/
def cmdCharge {L : LocalSig.{u, v}} (c : AdversaryPort SigningRequest → ℕ) (A : QReg) :
    QuantumComp.Cmd L (adversarySpec SigningRequest SigningResponse PermutationState) A → ℕ
  | .prim _ => 0
  | .query p _ _ => c p

variable {L : LocalSig.{u, v}} {X : QReg → Type w} {A : QReg}

/-- **The adversary makes at most `queries` permutation calls** on every path of its program,
whatever the answers. -/
def CallsAtMost (x : QuantumComp L
    (adversarySpec SigningRequest SigningResponse PermutationState) X A)
    (queries : ℕ) : Prop :=
  IFreeM.IsChargeBound x (cmdCharge permutationCharge) queries

/-- **The adversary makes at most `num_signatures` signing requests** on every path of its
program. -/
def SigningRequestsAtMost (x : QuantumComp L
    (adversarySpec SigningRequest SigningResponse PermutationState) X A)
    (num_signatures : ℕ) : Prop :=
  IFreeM.IsChargeBound x (cmdCharge signingCharge) num_signatures

/-! ## The signing transcript -/

variable (SigningRequest SigningResponse) in
/-- The signing transcript: each request with its answer, in order, as the classical game logs
them (`QueryLog`). -/
abbrev SigningLog := QueryLog (SigningRequest →ₒ SigningResponse)

/-- The transcript after a command answered `b`: a signing request appends itself and its
answer, any other command leaves the transcript as it is. -/
def logAfter {L : LocalSig.{u, v}} {A : QReg} :
    (c : QuantumComp.Cmd L
      (adversarySpec SigningRequest SigningResponse PermutationState) A) → c.Resp →
      SigningLog SigningRequest SigningResponse → SigningLog SigningRequest SigningResponse
  | .query (.signing r) _ _, b, log => log ++ [⟨r, b.down⟩]
  | _, _, log => log

/-- Run a program and keep its signing transcript, starting from `log`: the same commands, the
transcript threaded along each path and handed to the leaf map `leaf` at the end. -/
def logSignings {L : LocalSig.{u, v}} {X : QReg → Type w} {Y : QReg → Type w₁}
    (leaf : ∀ u, X u → SigningLog SigningRequest SigningResponse → Y u) :
    {A : QReg} →
      IFreeM (QuantumComp.toIPFunctor L
        (adversarySpec SigningRequest SigningResponse PermutationState)) X A →
        SigningLog SigningRequest SigningResponse →
          IFreeM (QuantumComp.toIPFunctor L
            (adversarySpec SigningRequest SigningResponse PermutationState)) Y A
  | _, .pure x, log => .pure (leaf _ x log)
  | _, .liftBind c next, log => .liftBind c fun b ↦ logSignings leaf (next b) (logAfter c b log)

/-- The program with its signing transcript kept after `log`: the same commands; the leaf also
returns `log` followed by the signing requests and their answers, in order. -/
def withSigningLogFrom {L : LocalSig.{u, v}} {A B : QReg} {α : Type w}
    (log : SigningLog SigningRequest SigningResponse)
    (x : QuantumComp₂ L (adversarySpec SigningRequest SigningResponse PermutationState) A B α) :
    QuantumComp₂ L (adversarySpec SigningRequest SigningResponse PermutationState) A B
      (α × SigningLog SigningRequest SigningResponse) :=
  logSignings (fun _ l log ↦ ⟨l.1, (l.2, log)⟩) x log

/-- **The program with its signing transcript**: the same commands; the leaf also returns the
signing requests and their answers, in order. -/
def withSigningLog {L : LocalSig.{u, v}} {A B : QReg} {α : Type w}
    (x : QuantumComp₂ L (adversarySpec SigningRequest SigningResponse PermutationState) A B α) :
    QuantumComp₂ L (adversarySpec SigningRequest SigningResponse PermutationState) A B
      (α × SigningLog SigningRequest SigningResponse) :=
  withSigningLogFrom [] x

/-- Keeping the transcript keeps every roll bound: the commands are the same. -/
theorem isRollBound_logSignings {L : LocalSig.{u, v}} {X : QReg → Type w} {Y : QReg → Type w₁}
    {β : Type*}
    {canRoll : (A : QReg) → QuantumComp.Cmd L
      (adversarySpec SigningRequest SigningResponse PermutationState) A →
      β → Prop}
    {cost : (A : QReg) → QuantumComp.Cmd L
      (adversarySpec SigningRequest SigningResponse PermutationState) A →
      β → β}
    (leaf : ∀ u, X u → SigningLog SigningRequest SigningResponse → Y u) {A : QReg}
    (x : IFreeM (QuantumComp.toIPFunctor L
      (adversarySpec SigningRequest SigningResponse PermutationState)) X A)
    (log : SigningLog SigningRequest SigningResponse)
    {b : β} (hx : IFreeM.IsRollBound x b canRoll cost) :
    IFreeM.IsRollBound (logSignings leaf x log) b canRoll cost := by
  induction x using IFreeM.inductionOn generalizing log b with
  | pure _ _ => trivial
  | liftBind _ c next ih => exact ⟨hx.1, fun r ↦ ih r _ (hx.2 r)⟩

/-- Keeping the signing transcript keeps losslessness. -/
theorem lossless_withSigningLog {A B : QReg} {α : Type}
    {x : QComp (adversarySpec SigningRequest SigningResponse PermutationState) A B α}
    (hx : x.Lossless .instruments) : (withSigningLog x).Lossless .instruments :=
  isRollBound_logSignings _ x [] hx

/-- Keeping the signing transcript keeps every charge bound. -/
theorem isChargeBound_withSigningLog {A B : QReg} {α : Type}
    {x : QComp (adversarySpec SigningRequest SigningResponse PermutationState) A B α}
    {c : AdversaryPort SigningRequest → ℕ} {n : ℕ} (hx : IFreeM.IsChargeBound x (cmdCharge c) n) :
    IFreeM.IsChargeBound (withSigningLog x) (cmdCharge c) n :=
  isRollBound_logSignings _ x [] hx

/-! ## The challenger -/

/-- **A scheme with its winning condition**, the shape of the classical statement's game
(`Model/SufCma.lean`): a seed sampler, key generation, the signer and the verifier over the
classical model's oracles, and the winning condition on the signing transcript. The classical
statement fixes the requests, the answers and the forgery (a message, an optional signature, a
message with a signature) and the winning condition (the signing oracle never answered the message
with the signature); the quantum game keeps them generic, and `ofSignatureScheme` is the classical
statement's scheme in this shape. -/
structure GameScheme (Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type) where
  sampleSeed : ProbComp Seed
  generateKeys : Seed → OracleComp RandomPermutationOracles (PublicKey × SecretKey)
  sign : SecretKey → SigningRequest → OracleComp RandomPermutationOracles SigningResponse
  verify : PublicKey → Forgery → OracleComp RandomPermutationOracles Bool
  /-- The transcript and the forgery make a win (when the forgery verifies). -/
  winningCondition : QueryLog (SigningRequest →ₒ SigningResponse) → Forgery → Bool

namespace GameScheme

variable {Seed SecretKey : Type}

/-- **The classical game of a scheme in this shape**: key generation, then the adversary, which
queries coins, `π`, `π⁻¹` and the signing oracle (each request and answer logged), then the
verification of its forgery and the winning condition on the transcript. -/
noncomputable def forgeryGame
    (sch : GameScheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)) Forgery) :
    OracleComp RandomPermutationOracles Bool := do
  let seed ← liftM sch.sampleSeed
  let (pk, secretKey) ← sch.generateKeys seed
  let ((forgery, log) : Forgery × QueryLog (SigningRequest →ₒ SigningResponse)) ←
    (simulateQ
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (SigningRequest →ₒ SigningResponse))
          (OracleComp RandomPermutationOracles)) +
      QueryImpl.withLogging (spec := SigningRequest →ₒ SigningResponse) (sch.sign secretKey))
        (adversary pk)).run
  let verified ← sch.verify pk forgery
  return sch.winningCondition log forgery && verified

/-- **The classical statement's scheme in this shape** (`Model/SignatureScheme.lean`): a request
is a message, an answer an optional signature, a forgery a message with a signature, and the
forgery wins when the signing oracle never answered that message with that signature. -/
def ofSignatureScheme {Message Signature : Type} [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature) :
    GameScheme Seed PublicKey SecretKey Message (Option Signature) (Message × Signature) where
  sampleSeed := scheme.sampleSeed
  generateKeys := scheme.generateKeys
  sign := scheme.sign
  verify pk forgery := scheme.verify pk forgery.1 forgery.2
  winningCondition log forgery :=
    decide (¬∃ entry ∈ log, entry.1 = forgery.1 ∧ entry.2 = some forgery.2)

/-- The classical statement's game (`Model.forgeryGame`) is the game of its scheme in this
shape. -/
theorem forgeryGame_ofSignatureScheme {Message Signature : Type} [DecidableEq Message]
    [DecidableEq Signature] (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) (Message × Signature)) :
    Model.forgeryGame scheme adversary = (ofSignatureScheme scheme).forgeryGame adversary := by
  unfold Model.forgeryGame forgeryGame
  refine bind_congr fun seed ↦ bind_congr fun keys ↦ ?_
  rcases keys with ⟨pk, secretKey⟩
  refine bind_congr fun run ↦ ?_
  rcases run with ⟨⟨message, signature⟩, log⟩
  simp only [ofSignatureScheme, Bool.and_comm]

end GameScheme

variable {Seed SecretKey : Type}
  (sch : GameScheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    [AddCommGroup PermutationState]
  (e : KeccakState ≃ PermutationState)

/-- **The classical model's oracles, by basis-state calls of the quantum oracle**, beside the
held register `B`: a coin by a uniform coin, `π s` by a basis call of the forward port at
`(e s, 0)`, its answer `e s ↦ (e s, π (e s))` read back through `e`, and `π⁻¹ s` likewise at the
inverse port. The basis call prepares the port's register, calls, measures it and discards it
(`QComp.callBasis`). -/
noncomputable def permutationImpl (B : QReg) :
    QueryImpl RandomPermutationOracles (QComp (qrpmSpec PermutationState) B B)
  | .inl n => QComp.coinImpl (qrpmSpec PermutationState) B n
  | .inr (.forward s) => QComp.callBasis (spec
    := qrpmSpec PermutationState) PermutationPort.forward B
      ((e s, 0) : PermutationState × PermutationState) fun o _ ↦ e.symm
        (o : PermutationState × PermutationState).2
  | .inr (.inverse s) => QComp.callBasis (spec
    := qrpmSpec PermutationState) PermutationPort.inverse B
      ((e s, 0) : PermutationState × PermutationState) fun o _ ↦ e.symm
        (o : PermutationState × PermutationState).2

/-- The answer to the signing request `r` with the adversary's register `A ≃ Unit × E` held:
relabel the register, then run the scheme's signer by basis calls (`permutationImpl`). -/
noncomputable def signingAnswer (sk : SecretKey) (r : SigningRequest) (E : QReg) {A : QReg}
    (ℓ : A ≃ (adversarySpec SigningRequest SigningResponse PermutationState).In (.signing r) × E) :
    QComp (qrpmSpec PermutationState) A
      (QReg.of ((adversarySpec SigningRequest SigningResponse PermutationState).Out (.signing r)
        × E))
      SigningResponse :=
  (QComp.act (B := QReg.of
    ((adversarySpec SigningRequest SigningResponse PermutationState).Out (.signing r) × E))
    (SubInstrument.relabel ℓ)).bind fun _ ↦ (sch.sign sk r).toQuantumAt (permutationImpl e _)

/-- **The challenger**, as a substitution of the adversary's commands: a local operation stays, a
permutation call becomes the same call of the quantum oracle, and a signing request is answered
by the signer (`signingAnswer`). -/
noncomputable def challenge (sk : SecretKey) :
    CommandSubstitution
      (QuantumComp.toIPFunctor LocalSig.instruments.{0}
        (adversarySpec SigningRequest SigningResponse PermutationState))
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} (qrpmSpec PermutationState))
  | _, .prim o => QuantumComp.primBind o fun b ↦ QuantumComp.pure ⟨ULift.up b, rfl⟩
  | _, .query (.permutation p) E ℓ =>
      QuantumComp.queryBind (spec := qrpmSpec PermutationState) p E ℓ fun r
        ↦ QuantumComp.pure ⟨ULift.up r, rfl⟩
  | _, .query (.signing r) E ℓ =>
      QuantumComp.bind (signingAnswer sch e sk r E ℓ) fun _ l ↦
        QuantumComp.pure ⟨ULift.up l.2, l.1.symm⟩

/-- The adversary's program with the challenger substituted: a program over the quantum oracle
alone. -/
noncomputable def challenged (sk : SecretKey) {A B : QReg} {α : Type}
    (x : QComp (adversarySpec SigningRequest SigningResponse PermutationState) A B α) :
    QComp (qrpmSpec PermutationState) A B α :=
  IFreeM.substitute (challenge sch e sk) x

/-- **The quantum SUF-CMA game** at the seed `seed`, the classical `forgeryGame` of `sch` with a
quantum adversary: key generation, the adversary against the challenger with its signing
transcript kept, the verification of its forgery, and the scheme's winning condition on the
transcript and the forgery. -/
noncomputable def game (seed : Seed)
    (A : Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState) :
    QComp (qrpmSpec PermutationState) (QReg.of Unit) (QReg.of Unit) Bool :=
  ((sch.generateKeys seed).toQuantumAt (permutationImpl e _)).bind fun keys ↦
    (challenged sch e keys.2 (withSigningLog (A keys.1))).bind fun run ↦
      ((sch.verify keys.1 run.1).toQuantumAt (permutationImpl e _)).bind fun verified ↦
        QuantumComp₂.pure (sch.winningCondition run.2 run.1 && verified)

/-- **The winning probability**: the game's probability of returning `true` in the QRPM, from
the trivial register, averaged over the scheme's seed law. -/
noncomputable def winProb [Fintype Seed]
    (A : Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState) : ℝ≥0∞ :=
  ∑ seed : Seed, Pr{let s ← sch.sampleSeed}[s = seed] *
    qrpmEvalDistMap .instruments (game sch e seed A) (SubState.basis ()) (fun _ p ↦ p.2.2) {true}

/-- **SUF-CMA of `sch` against quantum adversaries in the QRPM**: every adversary that makes at
most `queries` calls of `π` and `π⁻¹` and at most `num_signatures` signing requests on every path
wins with probability at most `bound queries`. The signer's, key generation's and verification's
calls are not charged to the adversary. -/
def QuantumStronglyUnforgeable [Fintype Seed] (num_signatures : ℕ) (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ queries (A : Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState),
    (∀ pk, CallsAtMost (A pk) queries) →
    (∀ pk, SigningRequestsAtMost (A pk) num_signatures) →
      winProb sch e A ≤ bound queries

/-- **A uniform seed**: the winning probability is the uniform average over the seeds of the
game's winning probability. -/
theorem winProb_eq_uniform [Fintype Seed] {c : ℝ≥0∞}
    (hseed : ∀ seed, Pr{let s ← sch.sampleSeed}[s = seed] = c)
    (A : Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState) :
    winProb sch e A = c * ∑ seed : Seed,
      qrpmEvalDistMap .instruments (game sch e seed A) (SubState.basis ()) (fun _ p ↦ p.2.2)
        {true} := by
  rw [winProb, Finset.mul_sum]
  exact Finset.sum_congr rfl fun seed _ ↦ by rw [hseed]

/-! ## Losslessness -/

/-- The classical model's oracles are answered by lossless programs. -/
theorem lossless_permutationImpl (B : QReg) (t : RandomPermutationOracles.Domain) :
    (permutationImpl e B t).Lossless .instruments := by
  rcases t with n | (s | s)
  exacts [QComp.lossless_coinImpl n, QComp.lossless_callBasis _ _ _ _,
    QComp.lossless_callBasis _ _ _ _]

/-- The signer's answer is lossless. -/
theorem lossless_signingAnswer (sk : SecretKey) (r : SigningRequest) (E : QReg) {A : QReg}
    (ℓ : A ≃ (adversarySpec SigningRequest SigningResponse PermutationState).In (.signing r) × E) :
    (signingAnswer sch e sk r E ℓ).Lossless .instruments :=
  QuantumComp₂.lossless_bind (QComp.lossless_act (SubInstrument.lossless_relabel _)) fun _ ↦
    lossless_toQuantumAt (lossless_permutationImpl e _) _

/-- The challenger keeps losslessness. -/
theorem lossless_substitute_challenge (sk : SecretKey) {X : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0}
      (adversarySpec SigningRequest SigningResponse PermutationState) X A)
    (hx : x.Lossless .instruments) :
    QuantumComp.Lossless (spec := qrpmSpec PermutationState) LocalSig.Interp.instruments
      (IFreeM.substitute (challenge sch e sk) x) := by
  induction x using IFreeM.inductionOn with
  | pure _ _ => trivial
  | liftBind A c next ih =>
    rw [IFreeM.substitute_liftBind]
    refine QuantumComp.Lossless.bind ?_ fun u ⟨b, h⟩ ↦ ?_
    · rcases c with o | ⟨p | r, E, ℓ⟩
      · exact (QuantumComp.lossless_primBind_iff _ _).mpr ⟨hx.1, fun _ ↦ trivial⟩
      · exact (QuantumComp.lossless_queryBind_iff _ _ _ _).mpr fun _ ↦ trivial
      · exact QuantumComp.Lossless.bind (lossless_signingAnswer sch e sk r E ℓ) fun _ _ ↦ trivial
    · subst h
      exact ih b (hx.2 b)

/-- **The game of a lossless adversary is lossless.** -/
theorem lossless_game (seed : Seed)
    {A : Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState}
    (hA : ∀ pk, (A pk).Lossless .instruments) : (game sch e seed A).Lossless .instruments :=
  QuantumComp₂.lossless_bind (lossless_toQuantumAt (lossless_permutationImpl e _) _) fun keys ↦
    QuantumComp₂.lossless_bind
      (lossless_substitute_challenge sch e keys.2 _ (lossless_withSigningLog (hA keys.1)))
      fun _ ↦ QuantumComp₂.lossless_bind (lossless_toQuantumAt (lossless_permutationImpl e _) _)
        fun _ ↦ QuantumComp₂.lossless_pure _

/-! ## The calls of the whole game -/

section Budget

variable {spec : QuantumOracleSpec.{0, 0}}

/-- A local subinstrument makes no call. -/
theorem isTotalQueryBound_act {A B : QReg} {α : Type} (p : SubInstrument A B α) (n : ℕ) :
    (QComp.act (spec := spec) p).IsTotalQueryBound n :=
  (QuantumComp.isTotalQueryBound_primBind_iff _ _ n).mpr fun _ ↦ trivial

/-- A call makes one call. -/
theorem isTotalQueryBound_query₂ {A : QReg} (i : spec.Port) (E : QReg)
    (ℓ : A ≃ spec.In i × E) :
    (QuantumComp₂.query (L := LocalSig.instruments.{0}) i E ℓ).IsTotalQueryBound 1 :=
  (IFreeM.isChargeBound_liftBind_iff _ _ 1).mpr ⟨Nat.le_refl 1, fun _ ↦ trivial⟩

/-- A basis call makes one call. -/
theorem isTotalQueryBound_callBasis {β : Type} (p : spec.Port) (B : QReg) (a : spec.In p)
    (read : spec.Out p → spec.Result p → β) :
    (QComp.callBasis p B a read).IsTotalQueryBound 1 := by
  unfold QComp.callBasis
  exact FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 1) (isTotalQueryBound_act _ 0) fun _ ↦
    FreeM₂.isChargeBound_bind (n₁ := 1) (n₂ := 0) (isTotalQueryBound_query₂ _ _ _)
      fun _ ↦ isTotalQueryBound_act _ 0

end Budget

/-- Answering one of the classical model's queries makes as many calls as it costs there: none
for a coin, one for `π` or `π⁻¹` (`permutationCallCost`). -/
theorem isTotalQueryBound_permutationImpl (B : QReg) (t : RandomPermutationOracles.Domain) :
    (permutationImpl e B t).IsTotalQueryBound (permutationCallCost t) := by
  rcases t with n | (s | s)
  · exact isTotalQueryBound_act _ _
  · exact isTotalQueryBound_callBasis _ _ _ _
  · exact isTotalQueryBound_callBasis _ _ _ _

/-- **A classical algorithm making at most `n` permutation calls** on every path
(`QueryCostAtMost`, coins free) runs to a quantum program making at most `n` calls of the
oracle. -/
theorem isTotalQueryBound_toQuantumAt_permutationImpl (B : QReg) {α : Type}
    {oa : OracleComp RandomPermutationOracles α} {n : ℕ}
    (h : QueryCostAtMost oa permutationCallCost n) :
    (oa.toQuantumAt (permutationImpl e B)).IsTotalQueryBound n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => trivial
  | query_bind t k ih =>
    rw [QueryCostAtMost, isQueryBound_query_bind_iff] at h
    rw [toQuantumAt_query_bind]
    have hb := FreeM₂.isChargeBound_bind (isTotalQueryBound_permutationImpl e B t)
      fun y ↦ ih y (h.2 y)
    rwa [Nat.add_sub_cancel' h.1] at hb

/-- Two charge bounds add: a program within `n₁` for `c₁` and within `n₂` for `c₂` is within
`n₁ + n₂` for `c₁ + c₂`. -/
theorem _root_.IPFunctor.IFreeM.IsChargeBound.add {I : Type*} {P : IPFunctor.Endo I}
    {X : I → Type*} {c₁ c₂ : (s : I) → P.A s → ℕ} {s : I} {x : IFreeM P X s} {n₁ n₂ : ℕ}
    (h₁ : x.IsChargeBound c₁ n₁) (h₂ : x.IsChargeBound c₂ n₂) :
    x.IsChargeBound (fun s a ↦ c₁ s a + c₂ s a) (n₁ + n₂) := by
  induction x using IFreeM.inductionOn generalizing n₁ n₂ with
  | pure _ _ => trivial
  | liftBind s a next ih =>
    rw [IFreeM.isChargeBound_liftBind_iff] at h₁ h₂ ⊢
    refine ⟨Nat.add_le_add h₁.1 h₂.1, fun b ↦ ?_⟩
    have hb := ih b (h₁.2 b) (h₂.2 b)
    have h1 := h₁.1
    have h2 := h₂.1
    rwa [show n₁ - c₁ s a + (n₂ - c₂ s a) = n₁ + n₂ - (c₁ s a + c₂ s a) by omega] at hb

/-- **The challenged adversary's calls.** An adversary making at most `queries` permutation
calls and at most `num_signatures` signing requests on every path, against a signer making at
most `signCost` permutation calls per signature, makes at most
`queries + signCost · num_signatures` calls of `π` and `π⁻¹` on every path. -/
theorem isTotalQueryBound_challenged (sk : SecretKey) {queries num_signatures signCost : ℕ}
    (hsign : ∀ r, QueryCostAtMost (sch.sign sk r) permutationCallCost signCost)
    {A B : QReg} {α : Type} {x : QComp
      (adversarySpec SigningRequest SigningResponse PermutationState) A B α}
    (hperm : CallsAtMost x queries) (hsignq : SigningRequestsAtMost x num_signatures) :
    (challenged sch e sk x).IsTotalQueryBound (queries + signCost * num_signatures) := by
  refine IFreeM.IsChargeBound.substitute (challenge sch e sk) (fun A c ↦ ?_)
    (hperm.add (hsignq.mul signCost))
  rcases c with o | ⟨p | r, E, ℓ⟩
  · exact (QuantumComp.isTotalQueryBound_primBind_iff _ _ _).mpr fun _ ↦ trivial
  · exact (QuantumComp.isTotalQueryBound_queryBind_iff _ _ _ _ _).mpr
      ⟨by simp [cmdCharge, permutationCharge, signingCharge], fun _ ↦ trivial⟩
  · have ht : (signingAnswer sch e sk r E ℓ).IsTotalQueryBound (0 + signCost) :=
      FreeM₂.isChargeBound_bind (isTotalQueryBound_act _ 0) fun _ ↦
        isTotalQueryBound_toQuantumAt_permutationImpl e _ (hsign r)
    refine IFreeM.IsChargeBound.mono (n₁ := 0 + signCost + 0) ?_
      (by simp [cmdCharge, permutationCharge, signingCharge])
    exact IFreeM.isChargeBound_bind ht fun _ _ ↦ IFreeM.isChargeBound_pure _ _

/-- **The whole game's calls**: key generation's `keygenCost`, the challenged adversary's
`queries + signCost · num_signatures`, and verification's `verifyCost`. -/
theorem isTotalQueryBound_game (seed : Seed)
    {A : Adversary PublicKey SigningRequest SigningResponse Forgery PermutationState}
    {queries num_signatures keygenCost signCost verifyCost : ℕ}
    (hkeygen : QueryCostAtMost (sch.generateKeys seed) permutationCallCost keygenCost)
    (hsign : ∀ sk r, QueryCostAtMost (sch.sign sk r) permutationCallCost signCost)
    (hverify : ∀ pk f, QueryCostAtMost (sch.verify pk f) permutationCallCost verifyCost)
    (hperm : ∀ pk, CallsAtMost (A pk) queries)
    (hsignq : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) :
    (game sch e seed A).IsTotalQueryBound
      (keygenCost + (queries + signCost * num_signatures) + verifyCost) := by
  refine QuantumComp.IsTotalQueryBound.mono
    (n := keygenCost + ((queries + signCost * num_signatures) + (verifyCost + 0))) ?_ (by omega)
  unfold game
  refine FreeM₂.isChargeBound_bind (isTotalQueryBound_toQuantumAt_permutationImpl e _ hkeygen)
    fun keys ↦ ?_
  refine FreeM₂.isChargeBound_bind (isTotalQueryBound_challenged sch e keys.2 (hsign keys.2)
    (isChargeBound_withSigningLog (hperm keys.1)) (isChargeBound_withSigningLog (hsignq keys.1)))
    fun run ↦ ?_
  exact FreeM₂.isChargeBound_bind
    (isTotalQueryBound_toQuantumAt_permutationImpl e _ (hverify keys.1 run.1))
    fun _ ↦ IFreeM.isChargeBound_pure _ _

end leanSphincs.Quantum.SufCma

end
