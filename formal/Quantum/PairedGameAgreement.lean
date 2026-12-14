module

public import Quantum.GameAgreement
public import Quantum.FinalAgreement
public import Quantum.LeavingWeights

@[expose] public section

/-!
# The ideal game under two coins agrees until head calls of the same label

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the program calls of the event bound
(`quantum-security/OPEN-DECISIONS.md` §2). `agreeUntil_hardwiredGame`
(`Quantum/GameAgreement.lean`) shows that the ideal game under two coins agreeing on a disclosed
set agrees until a program port leaves the set. The leaving calls are the head calls of an
uncovered pool input under either coin: they program the head block's `capacityKeyIn` cell of two
inputs with the same label, but the blocks and the values may differ. Charging the program calls
at the head calls needs weights at the two leaving calls that agree; weights depending on the
port only through the label of its cell do.

* **The label of a port** (`portLabel`): the label of the cell of a `capacityKeyIn` program port
  (`cellLabel`), empty for the other ports.
* **Paired leaving ports** (`PairedLeave disclosed port port'`): both leave the label and have
  the same label.
* **The game** (`agreeUntilPaired_hardwiredGame`): the ideal game under two coins agreeing on a
  disclosed set containing the base agrees until paired leaving calls. The proof is that of
  `agreeUntil_hardwiredGame`, with the batch step recording that the two first uncovered inputs
  have the same label (`agreeUntilPaired_programCalls_flatMap`).

Status: no security theorem is proved here; the file supplies the agreement hypothesis of the
lazy challenger with weights at the head calls.
-/

open IPFunctor OracleComp OracleSpec Finset Quantum
open scoped ComplexOrder

universe u v u₁ v₁ w

namespace leanSphincs.Quantum

open _root_.Quantum SufCma

/-! ## Fixed-register sequencing -/

section bind

variable {L : LocalSig.{u, v}} {spec : QuantumOracleSpec.{u₁, v₁}}
  {paired : spec.Port → spec.Port → Prop}

/-- Paired-agreeing fixed-register programs followed by continuations agreeing at every value
agree. -/
theorem AgreeUntilPaired.bind₂ {A B C : QReg} {α β : Type w}
    {x x' : QuantumComp₂ L spec A B α} (h : AgreeUntilPaired paired x x')
    {k k' : α → QuantumComp₂ L spec B C β} (hk : ∀ a, AgreeUntilPaired paired (k a) (k' a)) :
    AgreeUntilPaired paired (x.bind k) (x'.bind k') := by
  show AgreeUntilPaired paired (QuantumComp.bind x _) (QuantumComp.bind x' _)
  refine AgreeUntilPaired.bind h fun _ y ↦ ?_
  obtain ⟨rfl, a⟩ := y
  exact hk a

end bind

variable [Params]

/-! ## Paired leaving ports -/

/-- **The label of a port**: the label of the cell of a `capacityKeyIn` program port, empty for
the other ports. -/
noncomputable def portLabel : HardwiredSpec.Port → Finset CoinName
  | .inr (.programCapacityKeyIn block _) => cellLabel block
  | _ => ∅

@[simp] theorem portLabel_programCapacityKeyIn (block : RateBits) (value : CapacityBits) :
    portLabel (.inr (.programCapacityKeyIn block value)) = cellLabel block :=
  rfl

/-- **Paired leaving ports**: both leave the disclosed label, with the same label. -/
def PairedLeave (disclosed : Finset CoinName) (port port' : HardwiredSpec.Port) : Prop :=
  LeavesLabel coinLabel disclosed port ∧ LeavesLabel coinLabel disclosed port' ∧
    portLabel port = portLabel port'

/-- Two program calls of paired leaving ports followed by anything agree. -/
theorem agreeUntilPaired_programCall_bind {paired : HardwiredSpec.Port → HardwiredSpec.Port → Prop}
    {B C : QReg} {α : Type} {port port' : ProgramPort RateBits CapacityBits}
    (hpaired : paired (.inr port) (.inr port')) (k k' : Unit → QComp HardwiredSpec B C α) :
    AgreeUntilPaired paired ((programCall port).bind k) ((programCall port').bind k') := by
  rw [programCall_bind, programCall_bind]
  exact AgreeUntilPaired.leave (paired := paired) (.inr port) (.inr port') B B (unitSplit B port)
    (unitSplit B port') _ _ hpaired

/-! ## The program calls of a batch -/

section calls

variable {disclosed : Finset CoinName} (hbase : base ⊆ disclosed) (π : Equiv.Perm SpongeState)
  {coins coins' : Coins} (hagree : AgreeOn disclosed coins coins')
include hbase hagree

/-- **The program calls of two lists of inputs agreeing up to the first uncovered input agree
until that input's paired first ports**: as `agreeUntil_programCalls_flatMap`; the first ports of
the two first uncovered inputs program head cells of the inputs' common label. -/
theorem agreeUntilPaired_programCalls_flatMap {B C : QReg} {α : Type}
    {inputs inputs' : List HashInput} (hprefix : PrefixAgree inputLabel disclosed inputs inputs')
    (hown : ∀ input ∈ inputs, ownCoins (slotFields input) (occurrenceOf input) ⊆ inputLabel input)
    (k k' : Unit → QComp HardwiredSpec B C α)
    (hk : (∀ input ∈ inputs, inputLabel input ⊆ disclosed) →
      AgreeUntilPaired (PairedLeave disclosed) (k ()) (k' ())) :
    AgreeUntilPaired (PairedLeave disclosed)
      ((programCalls (inputs.flatMap (idealPorts π coins))).bind k)
      ((programCalls (inputs'.flatMap (idealPorts π coins'))).bind k') := by
  induction hprefix with
  | nil =>
    rw [List.flatMap_nil]
    show AgreeUntilPaired (PairedLeave disclosed) ((QuantumComp₂.pure ()).bind k)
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
      refine (agreeUntilPaired_refl _ _).bind₂ fun _ ↦ ?_
      refine ih hx (fun z hz ↦ hown z (List.mem_cons_of_mem _ hz)) fun hrest ↦ hk fun z hz ↦ ?_
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hx
      · exact hrest z hz
    · obtain ⟨rest₁, hx₁⟩ := idealPorts_eq_cons π coins x
      obtain ⟨rest₁', hx₁'⟩ := idealPorts_eq_cons π coins' x'
      rw [hx₁, hx₁']
      show AgreeUntilPaired (PairedLeave disclosed)
        (((programCall _).bind fun _ ↦ programCalls rest₁).bind _)
        (((programCall _).bind fun _ ↦ programCalls rest₁').bind _)
      rw [QuantumComp₂.bind_assoc, QuantumComp₂.bind_assoc]
      refine agreeUntilPaired_programCall_bind ⟨?_, ?_, ?_⟩ _ _
      · exact (leavesLabel_coinLabel_iff hbase _).2 ⟨_, _, rfl, hx⟩
      · refine (leavesLabel_coinLabel_iff hbase _).2 ⟨_, _, rfl, ?_⟩
        show ¬ inputLabel x' ⊆ disclosed
        rwa [← hlabel]
      · exact hlabel

end calls

/-! ## The game under two coins -/

section game

variable {disclosed : Finset CoinName} (hbase : base ⊆ disclosed) (π : Equiv.Perm SpongeState)
  (seed : MasterSeed) {coins coins' : Coins} (hagree : AgreeOn disclosed coins coins')
include hbase hagree

/-- **The hardwired challenger of the ideal data agrees under two coins until paired leaving
calls**, from any transcript whose public inputs are covered. -/
theorem agreeUntilPaired_hardwiredChallenged_logRequests {α : Type} :
    ∀ {A B : QReg} (x : QComp SchemeSpec A B α) (log : SigningLog Message SigningAnswer),
      InputsCovered (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) log)
        disclosed →
      AgreeUntilPaired (PairedLeave disclosed)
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
      refine (agreeUntilPaired_refl _ _).bind fun u leaf ↦ ?_
      obtain ⟨rfl, _⟩ := leaf
      exact ih () log hcov
    | signing r =>
      intro log hcov
      rw [logRequests₂_signing, hardwiredChallenged_signing_data,
        hardwiredChallenged_signing_data]
      unfold hardwiredSigningAnswer
      simp only [QuantumComp₂.bind_assoc, QuantumComp₂.pure_bind, coinData_batch]
      rw [digestReads_coinData_eq π seed (hagree.mono hbase)]
      refine (agreeUntilPaired_refl _ _).bind₂ fun _ ↦ ?_
      refine (agreeUntilPaired_refl _ _).bind₂ fun digest ↦ ?_
      refine agreeUntilPaired_programCalls_flatMap hbase π hagree
        (prefixAgree_batchInputs_coinData π seed hbase hagree log hcov r digest)
        (fun input hin ↦ ownCoins_subset_inputLabel _ hin) _ _ fun hbatch ↦ ?_
      rw [← signAnswerOf_coinData_eq_of_batch_covered π seed hbase hagree log hcov r digest
        hbatch]
      exact ih _ _ (inputsCovered_of_batch _ (disclosedLog_subset_append _ _ _) hcov hbatch)

/-- **The SUF-CMA game against the hardwired challenger of the ideal data agrees under two
coins agreeing on a disclosed set containing the base, until paired leaving calls**: head calls
of two uncovered inputs with the same label. -/
theorem agreeUntilPaired_hardwiredGame (A : SchemeAdversary) :
    AgreeUntilPaired (PairedLeave disclosed) (hardwiredGame (coinData π seed coins) A)
      (hardwiredGame (coinData π seed coins') A) := by
  have hinit : InputsCovered (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) [])
      disclosed := by
    intro input hin
    rw [disclosedLog_nil] at hin
    exact absurd hin (not_publicInput_rootPosition _ _)
  unfold hardwiredGame
  rw [← coinData_publicKey_eq_of_agreeOn π seed (hagree.mono hbase)]
  simp only [coinData_inner]
  exact (agreeUntilPaired_hardwiredChallenged_logRequests hbase π seed hagree
    (withSigningLog (A (coinData π seed coins).publicKey)) [] hinit).bind₂
    fun run ↦ agreeUntilPaired_refl _ _

/-- **The outcome of the ideal game agrees under two coins until paired leaving calls**, as the
game does (`agreeUntilPaired_hardwiredGame`). -/
theorem agreeUntilPaired_hardwiredGameOutcome (A : SchemeAdversary) :
    AgreeUntilPaired (PairedLeave disclosed) (hardwiredGameOutcome (coinData π seed coins) A)
      (hardwiredGameOutcome (coinData π seed coins') A) := by
  have hinit : InputsCovered (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) [])
      disclosed := by
    intro input hin
    rw [disclosedLog_nil] at hin
    exact absurd hin (not_publicInput_rootPosition _ _)
  unfold hardwiredGameOutcome
  rw [← coinData_publicKey_eq_of_agreeOn π seed (hagree.mono hbase)]
  simp only [coinData_inner]
  exact (agreeUntilPaired_hardwiredChallenged_logRequests hbase π seed hagree
    (withSigningLog (A (coinData π seed coins).publicKey)) [] hinit).bind₂
    fun run ↦ agreeUntilPaired_refl _ _

end game

/-! ## Lazy sampling with weights at the head calls -/

/-- **Families of sets charging the head calls by their label**: the set at a `capacityKeyIn`
program port looks at the runtime state alone, through a set depending on the port only through
the label of its cell; the sets at the other ports are free. -/
def HeadAdmissible
    (C : ∀ port : HardwiredSpec.Port,
      Set (HardwiredSpec.In port × HardwiredRegister RateBits CapacityBits Unit)) : Prop :=
  ∃ S : Finset CoinName → Set (HardwiredRegister RateBits CapacityBits Unit),
    ∀ block value, C (.inr (.programCapacityKeyIn block value)) = {p | p.2 ∈ S (cellLabel block)}

/-- **Programs agreeing until paired leaving calls are lazily sampled for weights charging the
head calls by their label**: the lazy-sampling property of the programmed runtime, from a
positive initial state, for families of sets that also charge the `capacityKeyIn` program ports
through their label (`HeadAdmissible`), for programs under coins agreeing on a disclosed set
containing the base that agree until paired leaving calls. Two such runs make their leaving
calls from the same state at head cells of the same label, so the masses of a set of runtime
states at the two calls agree (`diagonalMass_callInput_runtime`). -/
theorem lazilySampledFor_of_agreeUntilPaired (I : LocalSig.instruments.Interp) {α : Type}
    (x : Coins → QComp HardwiredSpec (QReg.of Unit) (QReg.of Unit) α)
    (hagree : ∀ disclosed, base ⊆ disclosed → ∀ coins coins' : Coins,
      AgreeOn disclosed coins coins' →
        AgreeUntilPaired (PairedLeave disclosed) (x coins) (x coins'))
    (ρ₀ : Matrix (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit))
      (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit)) ℂ)
    (hρ₀ : ρ₀.PosSemidef) (j : ℕ) :
    LazilySampledFor (programmedRuntime RateBits CapacityBits ()) I HeadAdmissible
      (fun s : HardwiredRegister RateBits CapacityBits Unit ↦ coinLabel s.2.1) x (fun _ ↦ ρ₀)
      j := by
  intro disclosed values values' hvalues C hC hadm
  have hzero : ∀ (port : HardwiredSpec.Port)
      (σ : Matrix (HardwiredSpec.In port × QReg.of (HardwiredRegister RateBits CapacityBits Unit))
        (HardwiredSpec.In port × QReg.of (HardwiredRegister RateBits CapacityBits Unit)) ℂ),
      QuerySupportedOn (fun m : HardwiredSpec.In port × HardwiredRegister RateBits CapacityBits Unit
        ↦ m.2) {s | ¬ coinLabel s.2.1 ⊆ disclosed} σ → diagonalMass (C port) σ = 0 :=
    fun port σ hσ ↦ diagonalMass_eq_zero_of_supportedOn
      (S := {s : HardwiredRegister RateBits CapacityBits Unit | ¬ coinLabel s.2.1 ⊆ disclosed})
      (fun p hp hgone ↦ hgone (le_of_eq (hC port p hp))) hσ
  by_cases hbase : base ⊆ disclosed
  · refine queryWeight_eq_of_agreeUntilPaired (programmedRuntime RateBits CapacityBits ()) I
      (fun _ ↦ True) Set.univ Set.univ {s | ¬ coinLabel s.2.1 ⊆ disclosed}
      {s | ¬ coinLabel s.2.1 ⊆ disclosed} (fun _ ↦ True)
      (fun _ _ _ _ _ ↦ querySupportedOn_univ _ _) (fun _ _ _ _ _ ↦ querySupportedOn_univ _ _)
      (fun port _ r σ hσ ↦ querySupportedOn_programmedRuntime_step_domain
        {W | ¬ coinLabel W ⊆ disclosed}
        (fun W W' hWW' hW hW' ↦ hW ((coinLabel_mono hWW').trans hW')) () port r hσ)
      (fun port _ r σ hσ ↦ querySupportedOn_programmedRuntime_step_domain
        {W | ¬ coinLabel W ⊆ disclosed}
        (fun W W' hWW' hW hW' ↦ hW ((coinLabel_mono hWW').trans hW')) () port r hσ)
      (PairedLeave disclosed)
      (fun _ _ hpp _ r σ hσ ↦
        querySupportedOn_programmedRuntime_step_of_leavesLabel_domain coinLabel () disclosed
          hpp.1 r hσ)
      (fun _ _ hpp _ r σ hσ ↦
        querySupportedOn_programmedRuntime_step_of_leavesLabel_domain coinLabel () disclosed
          hpp.2.1 r hσ)
      (fun port ↦ diagonalMass (C port)) hzero hzero ?_
      (hagree disclosed hbase values values' hvalues) (callsOnly_true _) (callsOnly_true _)
      hρ₀ (querySupportedOn_univ _ _) (querySupportedOn_univ _ _) j
    intro B port port' E E' ℓ ℓ' ρ hpp hρ _ _
    obtain ⟨S, hS⟩ := hadm
    rcases port with port | port
    · exact absurd hpp.1 id
    rcases port' with port' | port'
    · exact absurd hpp.2.1 id
    obtain ⟨b, v, rfl, -⟩ := (leavesLabel_coinLabel_iff hbase port).1 hpp.1
    obtain ⟨b', v', rfl, -⟩ := (leavesLabel_coinLabel_iff hbase port').1 hpp.2.1
    have hl : cellLabel b = cellLabel b' := hpp.2.2
    rw [hS b v, hS b' v', hl]
    exact (diagonalMass_callInput_runtime ℓ _ hρ).trans
      (diagonalMass_callInput_runtime ℓ' _ hρ).symm
  · have hempty : ∀ port, C port = ∅ := fun port ↦ Set.eq_empty_of_forall_notMem fun p hp ↦
      hbase (by rw [← hC port p hp]; exact base_subset_coinLabel _)
    have hzero' : ∀ coins : Coins, (programmedRuntime RateBits CapacityBits ()).queryWeight I
        (fun port ↦ diagonalMass (C port)) (x coins) ρ₀ j = 0 :=
      fun coins ↦ queryWeight_eq_zero_of_supportedOn _ I (fun _ ↦ True) Set.univ
        (fun _ _ _ _ _ ↦ querySupportedOn_univ _ _) _
        (fun port σ _ ↦ by rw [hempty port, diagonalMass_empty]) _ (callsOnly_true _)
        (querySupportedOn_univ _ _) j
    rw [hzero' values, hzero' values']

/-- **The coins of the ideal game's outcome are lazily sampled for weights charging the head
calls by their label** (`lazilySampledFor_of_agreeUntilPaired`,
`agreeUntilPaired_hardwiredGameOutcome`). -/
theorem lazilySampledFor_hardwiredGameOutcome_coinData (I : LocalSig.instruments.Interp)
    (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
    (ρ₀ : Matrix (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit))
      (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit)) ℂ)
    (hρ₀ : ρ₀.PosSemidef) (j : ℕ) :
    LazilySampledFor (programmedRuntime RateBits CapacityBits ()) I HeadAdmissible
      (fun s : HardwiredRegister RateBits CapacityBits Unit ↦ coinLabel s.2.1)
      (fun coins : Coins ↦ hardwiredGameOutcome (coinData π seed coins) A) (fun _ ↦ ρ₀) j :=
  lazilySampledFor_of_agreeUntilPaired I _
    (fun _ hbase _ _ hagree ↦ agreeUntilPaired_hardwiredGameOutcome hbase π seed hagree A) ρ₀ hρ₀ j

/-- **The coins of the ideal game are lazily sampled for weights charging the head calls by
their label** (`lazilySampledFor_of_agreeUntilPaired`, `agreeUntilPaired_hardwiredGame`). -/
theorem lazilySampledFor_hardwiredGame_coinData (I : LocalSig.instruments.Interp)
    (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
    (ρ₀ : Matrix (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit))
      (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit)) ℂ)
    (hρ₀ : ρ₀.PosSemidef) (j : ℕ) :
    LazilySampledFor (programmedRuntime RateBits CapacityBits ()) I HeadAdmissible
      (fun s : HardwiredRegister RateBits CapacityBits Unit ↦ coinLabel s.2.1)
      (fun coins : Coins ↦ hardwiredGame (coinData π seed coins) A) (fun _ ↦ ρ₀) j :=
  lazilySampledFor_of_agreeUntilPaired I _
    (fun _ hbase _ _ hagree ↦ agreeUntilPaired_hardwiredGame hbase π seed hagree A) ρ₀ hρ₀ j

end leanSphincs.Quantum
