module

public import Proof.V2.Front.H5.Path
public import Proof.Classification.Verifier

@[expose] public section

/-!
# H5, the forgery of a won run (P1A Theorem 5.1, step 0: the run-to-forgery bridge)

A path of `toStrat adversary` that halts with a win carries a forgery `F` and the adversary's signing log `log`:
the halt action's outcome is `Valid log ∧ ¬ Contains log F` and the verifier's verdict, and the verifier's hash
queries are steps of the run (`hashStrat`). `WinWitness` records what the ghost analysis uses:

- the state is the replay of its history at the sample, with nonzero likelihood (every answer is in the support
  of its law, so a hash answer is the sample's oracle `Sample.answerFn`);
- key generation answered the sample's bookkeeping part `ω.virt` (so the public key is `ω.virt.pk`);
- `Valid log`, `¬ Contains log F`, and the verifier accepts `F` on the sample's oracle;
- every input of the verifier's run is a hash step of the history;
- the signing log and the history's signing steps agree.

`won_witness` (`Bridge.lean`) is the bridge from `Reached` to `WinWitness`.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

namespace H5

/-! ## The sample's oracle and the verifier's run -/

/-- The sample's oracle, as a deterministic query implementation. -/
noncomputable def impl (ω : Sample) : QueryImpl HashSpec Id := fun y => ω.answerFn y

/-- The verifier's run on the forgery `F`, under the public key that key generation answers at `ω`. -/
noncomputable def verifyRun (ω : Sample) (F : SignedMessage) : OracleComp HashSpec Bool :=
  Concrete.verify ω.virt.pk F.message F.signature

/-- The index that the verifier reads from the forgery's digest. -/
noncomputable def vIndex (ω : Sample) (F : SignedMessage) : Index :=
  verificationIndex (impl ω) ω.virt.pk F.message F.signature

/-- The verifier's digest of the forgery. -/
noncomputable def vDigest (ω : Sample) (F : SignedMessage) : MessageDigest :=
  verificationDigest (impl ω) ω.virt.pk F.message F.signature

/-- The message the verifier signs at the layer `k` above the bottom: the FORS key at `k = 0`, then the fold of
the layer below. -/
noncomputable def vMessage (ω : Sample) (F : SignedMessage) (k : ℕ) : HashInput :=
  verificationMessage (impl ω) ω.virt.pk F.message F.signature k

/-! ## The witness -/

/-- **The facts of a won run** (P1A Theorem 5.1, step 0). -/
structure WinWitness (ω : Sample) (s : World) (F : SignedMessage) (log : QueryLog SigningSpec) : Prop where
  /-- The state is the replay of its history at the sample. -/
  replay : replay ω s.hist = s
  /-- Every answer of the history is in the support of its law, and every step took effect. -/
  lik : lik ω s.hist ≠ 0
  /-- Key generation answered `ω.virt`. -/
  virt : virtOf s.hist = some ω.virt
  /-- At most `N` signing queries. -/
  valid : SigningTranscript.Valid log
  /-- The forgery is not a logged answer. -/
  notContains : ¬ SigningTranscript.Contains log F
  /-- The verifier accepts the forgery on the sample's oracle. -/
  verified : evalWithAnswerFn (impl ω) (verifyRun ω F) = true
  /-- Every input of the verifier's run is a hash step of the history (with the oracle's answer). -/
  trace : ∀ y ∈ queriedInputs (impl ω) (verifyRun ω F), (⟨.hash y, ω.answerFn y⟩ : Entry) ∈ s.hist
  /-- Every logged answer is the answer of a signing step. -/
  logged : ∀ e ∈ log, ∃ R0, (⟨.sign e.1, (R0, e.2)⟩ : Entry) ∈ s.hist
  /-- Every signing step's answer is logged. -/
  signed : ∀ (m : Message) (R0 : Randomness) (sig : Option Signature),
    (⟨.sign m, (R0, sig)⟩ : Entry) ∈ s.hist → (⟨m, sig⟩ : (_ : Message) × Option Signature) ∈ log

end H5

end leanSphincs.V2
