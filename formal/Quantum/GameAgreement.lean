module

public import Quantum.BatchAgreement

@[expose] public section

/-!
# The agreement of the ideal game under two coins

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. The lazy challenger of
`Quantum/DomainLabel.lean` samples the coins of the ideal data one label at a time; its
obligation is that **the ideal game under two coins agreeing on a disclosed set agrees until a
program port leaves the set** (`AgreeUntil`, `Quantum/LazyAgreement.lean`). This file proves it
for the SUF-CMA game against the hardwired challenger of the ideal data (`hardwiredGame`,
`coinData`).

* **Fixed-register sequencing** keeps agreement (`AgreeUntil.bind₂`), and a batch of program
  calls splits along the list (`programCalls_append`).
* **The calls of a batch** (`agreeUntil_programCalls_flatMap`): the ports of two lists of inputs
  agreeing up to the first uncovered input (`PrefixAgree`, `Quantum/BatchAgreement.lean`) agree
  until that input's first port, which programs its head block's `capacityKeyIn` cell and leaves
  the label under both coins (`leavesLabel_coinLabel_iff`); when every input is covered the
  continuations are compared.
* **The signer's digest** reads the same cells under both coins (`digestReads_coinData_eq`): the
  digest phase looks at `SK.prf`, the parameter and the root alone (`digestPhase_congr`), all
  derived from the base coins.
* **The challenger** (`agreeUntil_hardwiredChallenged_logRequests`): by induction over the
  adversary's program with the transcript (`logRequests₂`), under the invariant that the public
  inputs of the transcript are covered (`InputsCovered`); a signing request agrees through its
  digest reads and its batch, and when the batch is covered the answer is the same under both
  coins (`signAnswerOf_coinData_eq_of_batch_covered`) and the invariant passes to the extended
  transcript (`inputsCovered_of_batch`).
* **The game** (`agreeUntil_hardwiredGame`): the public key, the verification and the winning
  condition are the same under both coins, and the empty transcript's only public position is
  the root. The lazy sampling of the coins follows
  (`lazilySampledOn_hardwiredGame_coinData`, from `lazilySampledOn_programmedRuntime_domain`).

Status: no security theorem is proved here; the file supplies the agreement hypothesis of the
lazy challenger for the ideal game.
-/

open IPFunctor OracleComp OracleSpec Finset Quantum
open leanSphincs.Concrete (treeIndexAt leafIndexAt digestIndex digestLeaves)

universe u v u₁ v₁ w

namespace leanSphincs.Quantum

open _root_.Quantum SufCma

/-! ## Fixed-register sequencing -/

section bind

variable {L : LocalSig.{u, v}} {spec : QuantumOracleSpec.{u₁, v₁}} {leaving : spec.Port → Prop}

/-- Agreeing fixed-register programs followed by continuations agreeing at every value agree. -/
theorem AgreeUntil.bind₂ {A B C : QReg} {α β : Type w}
    {x x' : QuantumComp₂ L spec A B α} (h : AgreeUntil leaving x x')
    {k k' : α → QuantumComp₂ L spec B C β} (hk : ∀ a, AgreeUntil leaving (k a) (k' a)) :
    AgreeUntil leaving (x.bind k) (x'.bind k') := by
  show AgreeUntil leaving (QuantumComp.bind x _) (QuantumComp.bind x' _)
  refine AgreeUntil.bind h fun _ y ↦ ?_
  obtain ⟨rfl, a⟩ := y
  exact hk a

end bind

variable [Params]

/-! ## The program calls of a batch -/

/-- A batch of program calls splits along the list. -/
theorem programCalls_append {B : QReg} :
    ∀ l₁ l₂ : List (ProgramPort RateBits CapacityBits),
      programCalls (B := B) (l₁ ++ l₂) = (programCalls l₁).bind fun _ ↦ programCalls l₂
  | [], l₂ => by
    rw [List.nil_append]
    show _ = (QuantumComp₂.pure ()).bind fun _ ↦ programCalls l₂
    rw [QuantumComp₂.pure_bind]
  | port :: rest, l₂ => by
    rw [List.cons_append]
    show (programCall port).bind (fun _ ↦ programCalls (rest ++ l₂)) =
      ((programCall port).bind fun _ ↦ programCalls rest).bind fun _ ↦ programCalls l₂
    rw [QuantumComp₂.bind_assoc]
    exact congrArg _ (funext fun _ ↦ programCalls_append rest l₂)

/-- A program call followed by a continuation is the call command, the relabelling of the
register and the continuation. -/
theorem programCall_bind {B C : QReg} {α : Type} (port : ProgramPort RateBits CapacityBits)
    (k : Unit → QComp HardwiredSpec B C α) :
    (programCall port).bind k =
      QuantumComp₂.queryBind (L := LocalSig.instruments) (spec := HardwiredSpec) (.inr port) B
        (unitSplit B port) fun _ ↦
          (QComp.act (A := QReg.of (HardwiredSpec.Out (.inr port) × B)) (B := B)
            (SubInstrument.relabel (unitSplit B port).symm)).bind fun _ ↦ k () := by
  unfold programCall
  simp only [QuantumComp₂.bind_assoc, QuantumComp₂.pure_bind]
  exact QuantumComp₂.query_bind _ _ _ _

/-- Two program calls of leaving ports followed by anything agree. -/
theorem agreeUntil_programCall_bind {leaving : HardwiredSpec.Port → Prop} {B C : QReg}
    {α : Type} {port port' : ProgramPort RateBits CapacityBits} (hport : leaving (.inr port))
    (hport' : leaving (.inr port')) (k k' : Unit → QComp HardwiredSpec B C α) :
    AgreeUntil leaving ((programCall port).bind k) ((programCall port').bind k') := by
  rw [programCall_bind, programCall_bind]
  exact AgreeUntil.leave (leaving := leaving) (.inr port) (.inr port') B B (unitSplit B port)
    (unitSplit B port') _ _ hport hport'

section calls

variable {disclosed : Finset CoinName} (hbase : base ⊆ disclosed) (π : Equiv.Perm SpongeState)
  {coins coins' : Coins} (hagree : AgreeOn disclosed coins coins')
include hbase hagree

/-- **The program calls of two lists of inputs agreeing up to the first uncovered input agree
until that input's first port**: a covered input has the same ports under both coins (its own
coins are in its label), an uncovered input's first port programs its head block's
`capacityKeyIn` cell and leaves the label under both coins; when every input is covered the
continuations are compared. -/
theorem agreeUntil_programCalls_flatMap {B C : QReg} {α : Type} {inputs inputs' : List HashInput}
    (hprefix : PrefixAgree inputLabel disclosed inputs inputs')
    (hown : ∀ input ∈ inputs, ownCoins (slotFields input) (occurrenceOf input) ⊆ inputLabel input)
    (k k' : Unit → QComp HardwiredSpec B C α)
    (hk : (∀ input ∈ inputs, inputLabel input ⊆ disclosed) →
      AgreeUntil (LeavesLabel coinLabel disclosed) (k ()) (k' ())) :
    AgreeUntil (LeavesLabel coinLabel disclosed)
      ((programCalls (inputs.flatMap (idealPorts π coins))).bind k)
      ((programCalls (inputs'.flatMap (idealPorts π coins'))).bind k') := by
  induction hprefix with
  | nil =>
    rw [List.flatMap_nil]
    show AgreeUntil (LeavesLabel coinLabel disclosed) ((QuantumComp₂.pure ()).bind k)
      ((QuantumComp₂.pure ()).bind k')
    rw [QuantumComp₂.pure_bind, QuantumComp₂.pure_bind]
    exact hk fun _ hx ↦ (List.not_mem_nil hx).elim
  | cons x x' rest rest' hlabel heq h ih =>
    rw [List.flatMap_cons, List.flatMap_cons, programCalls_append, programCalls_append,
      QuantumComp₂.bind_assoc, QuantumComp₂.bind_assoc]
    by_cases hx : inputLabel x ⊆ disclosed
    · obtain rfl := heq hx
      rw [idealPorts_eq_of_agreeOn π x
        (hagree.mono ((hown x (List.mem_cons_self ..)).trans hx))]
      refine (agreeUntil_refl _ _).bind₂ fun _ ↦ ?_
      refine ih hx (fun z hz ↦ hown z (List.mem_cons_of_mem _ hz)) fun hrest ↦ hk fun z hz ↦ ?_
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hx
      · exact hrest z hz
    · obtain ⟨rest₁, hx₁⟩ := idealPorts_eq_cons π coins x
      obtain ⟨rest₁', hx₁'⟩ := idealPorts_eq_cons π coins' x'
      rw [hx₁, hx₁']
      show AgreeUntil (LeavesLabel coinLabel disclosed)
        (((programCall _).bind fun _ ↦ programCalls rest₁).bind _)
        (((programCall _).bind fun _ ↦ programCalls rest₁').bind _)
      rw [QuantumComp₂.bind_assoc, QuantumComp₂.bind_assoc]
      refine agreeUntil_programCall_bind ?_ ?_ _ _
      · exact (leavesLabel_coinLabel_iff hbase _).2 ⟨_, _, rfl, hx⟩
      · refine (leavesLabel_coinLabel_iff hbase _).2 ⟨_, _, rfl, ?_⟩
        show ¬ inputLabel x' ⊆ disclosed
        rwa [← hlabel]

end calls

/-! ## The signer's digest under two coins -/

/-- The walk's attempts look at the parameter and the root alone. -/
theorem signDigestLoop_congr (parameter : PublicParameter) (root : Digest)
    (seed seed' : MasterSeed) (prf prf' : HashOutput) (kept kept' : ℕ → ℕ → Digest)
    (surrogates surrogates' : ℕ → Digest) (message : Message) :
    ∀ (attempts : ℕ) (randomness : Randomness),
      (Seeded.signDigestLoop ⟨seed, parameter, root, prf, kept, surrogates⟩ message attempts
          randomness : OracleComp SchemeHashSpec _) =
        Seeded.signDigestLoop ⟨seed', parameter, root, prf', kept', surrogates'⟩ message
          attempts randomness
  | 0, _ => rfl
  | attempts + 1, randomness => by
    simp only [Seeded.signDigestLoop]
    congr 1
    funext index
    cases index with
    | none =>
      exact signDigestLoop_congr parameter root seed seed' prf prf' kept kept' surrogates
        surrogates' message attempts (randomness + 1)
    | some index => rfl

/-- **The digest phase looks at `SK.prf`, the parameter and the root alone.** -/
theorem digestPhase_congr {secretKey secretKey' : Seeded.SecretKey}
    (hparameter : secretKey.parameter = secretKey'.parameter)
    (hroot : secretKey.root = secretKey'.root) (hprf : secretKey.prf = secretKey'.prf)
    (message : Message) : digestPhase secretKey message = digestPhase secretKey' message := by
  obtain ⟨seed, parameter, root, prf, kept, surrogates⟩ := secretKey
  obtain ⟨seed', parameter', root', prf', kept', surrogates'⟩ := secretKey'
  dsimp only at hparameter hroot hprf
  subst hparameter hroot hprf
  simp only [digestPhase, signDigestLoop_congr parameter root seed seed' prf prf kept kept'
    surrogates surrogates' message]

@[simp] theorem coinData_publicKey (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (coins : Coins) : (coinData π seed coins).publicKey = (coinSeeded seed coins).publicKey :=
  rfl

@[simp] theorem coinData_secretKey (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (coins : Coins) :
    (coinData π seed coins).secretKey = unseeded (coinSeeded seed coins).secretKey :=
  rfl

@[simp] theorem coinData_inner (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (coins : Coins) : (coinData π seed coins).inner = π :=
  rfl

section digest

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) {coins coins' : Coins}
  (hagree : AgreeOn base coins coins')
include hagree

/-- The public keys of the ideal data agree on the base coins. -/
theorem coinData_publicKey_eq_of_agreeOn :
    (coinData π seed coins).publicKey = (coinData π seed coins').publicKey :=
  publicKey_coinSeeded_eq_of_agreeOn seed hagree

/-- **The signer's digest reads the same cells under coins agreeing on the base.** -/
theorem digestReads_coinData_eq {B : QReg} (message : Message) :
    digestReads (B := B) (coinData π seed coins) message =
      digestReads (coinData π seed coins') message := by
  simp only [digestReads, digestComputation, coinData_inner, coinData_secretKey]
  rw [digestPhase_congr (secretKey := unseeded (coinSeeded seed coins).secretKey)
    (secretKey' := unseeded (coinSeeded seed coins').secretKey)
    (parameter_coinSeeded_eq_of_agreeOn seed hagree) (root_coinSeeded_eq_of_agreeOn seed hagree)
    (prf_coinSeeded_eq_of_agreeOn seed hagree) message]

end digest

/-! ## The challenger's steps at any data -/

section challenger

variable {A B : QReg} {α : Type} (Δ : HardwiredData)

theorem hardwiredChallenged_pure_data (a : α) :
    hardwiredChallenged Δ (QuantumComp₂.pure a : QComp LoggedSpec A A α) =
      QuantumComp₂.pure a :=
  rfl

theorem hardwiredChallenged_primBind_data (o : LocalSig.instruments.Op A)
    (k : (b : LocalSig.instruments.Outcome o) →
      QComp LoggedSpec (LocalSig.instruments.next o b) B α) :
    hardwiredChallenged Δ (QuantumComp₂.primBind o k) =
      QuantumComp₂.primBind o fun b ↦ hardwiredChallenged Δ (k b) :=
  rfl

theorem hardwiredChallenged_permutation_data (p : PermutationPort) (E : QReg)
    (ℓ : A ≃ LoggedSpec.In (AdversaryPort.permutation p) × E)
    (k : Unit → QComp LoggedSpec (QReg.of (LoggedSpec.Out (AdversaryPort.permutation p) × E)) B α) :
    hardwiredChallenged Δ (QuantumComp₂.queryBind (AdversaryPort.permutation p) E ℓ k) =
      (IFreeM.mapLens keyLens (simulatedCall.{0} Δ.inner p E ℓ)).bind fun _ leaf ↦
        leaf.1.symm ▸ hardwiredChallenged Δ (k ()) := by
  show QuantumComp.bind (hardwiredPermutationCall Δ.inner p E ℓ) _ = _
  rw [hardwiredPermutationCall_eq]
  exact QuantumComp.bind_assoc _ _ _

theorem hardwiredChallenged_signing_data (lr : LoggedRequest) (E : QReg)
    (ℓ : A ≃ LoggedSpec.In (AdversaryPort.signing lr) × E)
    (k : SigningAnswer →
      QComp LoggedSpec (QReg.of (LoggedSpec.Out (AdversaryPort.signing lr) × E)) B α) :
    hardwiredChallenged Δ (QuantumComp₂.queryBind (AdversaryPort.signing lr) E ℓ k) =
      (hardwiredSigningAnswer Δ lr E ℓ).bind fun a ↦ hardwiredChallenged Δ (k a) := by
  refine (IFreeM.bind_assoc _ _ _).trans (congrArg (IFreeM.bind _) ?_)
  funext u l
  obtain ⟨rfl, a⟩ := l
  rfl

/-! The transcript-carrying program on fixed registers (`logRequests₂`). -/

theorem logRequests₂_pure (a : α) (log : SigningLog Message SigningAnswer) :
    logRequests₂ (QuantumComp₂.pure a : QComp SchemeSpec A A α) log = QuantumComp₂.pure a :=
  rfl

theorem logRequests₂_primBind (o : LocalSig.instruments.Op A)
    (k : (b : LocalSig.instruments.Outcome o) →
      QComp SchemeSpec (LocalSig.instruments.next o b) B α)
    (log : SigningLog Message SigningAnswer) :
    logRequests₂ (QuantumComp₂.primBind o k) log =
      QuantumComp₂.primBind o fun b ↦ logRequests₂ (k b) log :=
  rfl

theorem logRequests₂_permutation (p : PermutationPort) (E : QReg)
    (ℓ : A ≃ SchemeSpec.In (AdversaryPort.permutation p) × E)
    (k : Unit → QComp SchemeSpec (QReg.of (SchemeSpec.Out (AdversaryPort.permutation p) × E)) B α)
    (log : SigningLog Message SigningAnswer) :
    logRequests₂ (QuantumComp₂.queryBind (AdversaryPort.permutation p) E ℓ k) log =
      QuantumComp₂.queryBind (spec := LoggedSpec) (AdversaryPort.permutation p) E ℓ fun u ↦
        (logRequests₂ (k u) log :
          QComp LoggedSpec (QReg.of (LoggedSpec.Out (AdversaryPort.permutation p) × E)) B _) :=
  rfl

theorem logRequests₂_signing (r : Message) (E : QReg)
    (ℓ : A ≃ SchemeSpec.In (AdversaryPort.signing r) × E)
    (k : Option Signature →
      QComp SchemeSpec (QReg.of (SchemeSpec.Out (AdversaryPort.signing r) × E)) B α)
    (log : SigningLog Message SigningAnswer) :
    logRequests₂ (QuantumComp₂.queryBind (AdversaryPort.signing r) E ℓ k) log =
      QuantumComp₂.queryBind (spec := LoggedSpec) (AdversaryPort.signing (log, r)) E ℓ
        fun a : SigningAnswer ↦ logRequests₂ (k a.1) (log ++ [⟨r, a⟩]) :=
  rfl

end challenger

/-! ## The game under two coins -/

section game

variable {disclosed : Finset CoinName} (hbase : base ⊆ disclosed) (π : Equiv.Perm SpongeState)
  (seed : MasterSeed) {coins coins' : Coins} (hagree : AgreeOn disclosed coins coins')
include hbase hagree

/-- **The hardwired challenger of the ideal data agrees under two coins until a program port
leaves the disclosed label**, from any transcript whose public inputs are covered. -/
theorem agreeUntil_hardwiredChallenged_logRequests {α : Type} :
    ∀ {A B : QReg} (x : QComp SchemeSpec A B α) (log : SigningLog Message SigningAnswer),
      InputsCovered (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) log)
        disclosed →
      AgreeUntil (LeavesLabel coinLabel disclosed)
        (hardwiredChallenged (coinData π seed coins) (logRequests₂ x log))
        (hardwiredChallenged (coinData π seed coins') (logRequests₂ x log)) := by
  intro A B x
  induction x using QuantumComp₂.inductionOn with
  | pure A a =>
    intro log _
    rw [logRequests₂_pure, hardwiredChallenged_pure_data, hardwiredChallenged_pure_data]
    exact .pure _
  | primBind A B o k ih =>
    intro log hcov
    rw [logRequests₂_primBind, hardwiredChallenged_primBind_data,
      hardwiredChallenged_primBind_data]
    exact .primBind o _ _ fun b ↦ ih b log hcov
  | queryBind A B i E ℓ k ih =>
    cases i with
    | permutation p =>
      intro log hcov
      rw [logRequests₂_permutation, hardwiredChallenged_permutation_data,
        hardwiredChallenged_permutation_data]
      simp only [coinData_inner]
      refine (agreeUntil_refl _ _).bind fun u leaf ↦ ?_
      obtain ⟨rfl, _⟩ := leaf
      exact ih () log hcov
    | signing r =>
      intro log hcov
      rw [logRequests₂_signing, hardwiredChallenged_signing_data,
        hardwiredChallenged_signing_data]
      unfold hardwiredSigningAnswer
      simp only [QuantumComp₂.bind_assoc, QuantumComp₂.pure_bind, coinData_batch]
      rw [digestReads_coinData_eq π seed (hagree.mono hbase)]
      refine (agreeUntil_refl _ _).bind₂ fun _ ↦ ?_
      refine (agreeUntil_refl _ _).bind₂ fun digest ↦ ?_
      refine agreeUntil_programCalls_flatMap hbase π hagree
        (prefixAgree_batchInputs_coinData π seed hbase hagree log hcov r digest)
        (fun input hin ↦ ownCoins_subset_inputLabel _ hin) _ _ fun hbatch ↦ ?_
      rw [← signAnswerOf_coinData_eq_of_batch_covered π seed hbase hagree log hcov r digest
        hbatch]
      exact ih _ _ (inputsCovered_of_batch _ (disclosedLog_subset_append _ _ _) hcov hbatch)

/-- **The SUF-CMA game against the hardwired challenger of the ideal data agrees under two
coins agreeing on a disclosed set containing the base, until a program port leaves the set.** -/
theorem agreeUntil_hardwiredGame (A : SchemeAdversary) :
    AgreeUntil (LeavesLabel coinLabel disclosed) (hardwiredGame (coinData π seed coins) A)
      (hardwiredGame (coinData π seed coins') A) := by
  have hinit : InputsCovered (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) [])
      disclosed := by
    intro input hin
    rw [disclosedLog_nil] at hin
    exact absurd hin (not_publicInput_rootPosition _ _)
  unfold hardwiredGame
  rw [← coinData_publicKey_eq_of_agreeOn π seed (hagree.mono hbase)]
  simp only [coinData_inner]
  exact (agreeUntil_hardwiredChallenged_logRequests hbase π seed hagree
    (withSigningLog (A (coinData π seed coins).publicKey)) [] hinit).bind₂
    fun run ↦ agreeUntil_refl _ _

end game

/-- **The coins of the ideal game are lazily sampled** by the label of the hardwired cells
(`coinLabel`): the agreement hypothesis of the lazy challenger holds for the game. -/
theorem lazilySampledOn_hardwiredGame_coinData (I : LocalSig.instruments.Interp)
    (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
    (ρ₀ : Matrix (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit))
      (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit)) ℂ) (j : ℕ) :
    LazilySampledOn (programmedRuntime RateBits CapacityBits ()) I (fun port ↦ port.isLeft = true)
      (fun s : HardwiredRegister RateBits CapacityBits Unit ↦ coinLabel s.2.1)
      (fun coins : Coins ↦ hardwiredGame (coinData π seed coins) A) (fun _ ↦ ρ₀) j :=
  lazilySampledOn_programmedRuntime_domain I coinLabel (fun _ _ ↦ coinLabel_mono) base
    base_subset_coinLabel () _ ρ₀
    (fun _ hbase _ _ hagree ↦ agreeUntil_hardwiredGame hbase π seed hagree A) j

end leanSphincs.Quantum
