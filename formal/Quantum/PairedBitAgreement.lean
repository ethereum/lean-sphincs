module

public import Quantum.BitGame
public import Quantum.PairedGameAgreement

@[expose] public section

/-!
# The ideal game under two coins agrees bit by bit until head calls of the same label

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the program calls of the event bound
(`quantum-security/OPEN-DECISIONS.md` §2). `Quantum/PairedGameAgreement.lean` charges the head
calls of the ideal game under the coin label `coinLabel`. That label is too coarse for the
sources of the program flips: a hardwired `capacityKeyIn` cell off the head of a path has a
pseudo-random block, whose address fields name an arbitrary slot, so the coin label of the
hardwired cells may contain the coins of an input not yet programmed. The bit labels of
`Quantum/BitLabel.lean` under the parameter-aware cell label `cellBitsAt` disclose nothing at a
block that does not carry the key's parameter, which under the non-head condition
(`GoodNonHeads`) no off-head ideal cell does. This file proves the paired agreement of
`Quantum/PairedGameAgreement.lean` for the bit labels, under any cell label that is the bit label
at the head blocks (`HeadLabel`), as `Quantum/BitGame.lean` does for the agreement.

* **Paired leaving ports** (`PairedLeaveBits cellLabel disclosed port port'`): both leave the bit
  label of the hardwired cells and have the same cell label (`portLabelBy`).
* **The game and its outcome** (`agreeUntilPaired_hardwiredGame_bits`,
  `agreeUntilPaired_hardwiredGameOutcome_bits`).
* **Lazy sampling with weights at the head calls** (`HeadAdmissibleBy`,
  `lazilySampledFor_of_agreeUntilPaired_bits`, `lazilySampledFor_bitsOutcomeAt`): the bits of the
  coins of the ideal game's outcome at a fixed assignment of the bits of the base are lazily
  sampled, by the parameter-aware bit label, for weights that charge a head call through the label
  of its cell and the runtime state alone.

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Finset Quantum
open scoped ComplexOrder

universe u v u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum SufCma

variable [Params]

/-! ## Paired leaving ports -/

/-- **The label of a port under a cell label**: the label of the cell of a `capacityKeyIn`
program port, empty for the other ports. -/
noncomputable def portLabelBy (cellLabel : RateBits → Finset BitSlot) :
    HardwiredSpec.Port → Finset BitSlot
  | .inr (.programCapacityKeyIn block _) => cellLabel block
  | _ => ∅

/-- **Paired leaving ports under a cell label**: both leave the disclosed bit label, with the
same cell label. -/
def PairedLeaveBits (cellLabel : RateBits → Finset BitSlot) (disclosed : Finset BitSlot)
    (port port' : HardwiredSpec.Port) : Prop :=
  LeavesLabel (cellsLabel cellLabel) disclosed port ∧
    LeavesLabel (cellsLabel cellLabel) disclosed port' ∧
      portLabelBy cellLabel port = portLabelBy cellLabel port'

/-! ## The program calls of a batch -/

section calls

variable {disclosed : Finset BitSlot} (hbase : bitsOf base ⊆ disclosed) (π : Equiv.Perm SpongeState)
  {coins coins' : Coins} (hagree : AgreeBits disclosed coins coins')
  (cellLabel : RateBits → Finset BitSlot)
include hbase hagree

/-- **The program calls of two lists of inputs agreeing up to the first uncovered input agree
until that input's paired first ports**, under a cell label that is the bit label at the inputs'
head blocks: as `agreeUntil_programCalls_flatMap_bits`; the first ports of the two first
uncovered inputs program head cells of the inputs' common label. -/
theorem agreeUntilPaired_programCalls_flatMap_bits {B C : QReg} {α : Type}
    {inputs inputs' : List HashInput} (hprefix : PrefixAgreeOn inputBits disclosed inputs inputs')
    (hown : ∀ input ∈ inputs,
      bitsOf (ownCoins (slotFields input) (occurrenceOf input)) ⊆ inputBits input)
    (hlabel : ∀ input ∈ inputs, cellLabel (headBlock input) = inputBits input)
    (hlabel' : ∀ input ∈ inputs', cellLabel (headBlock input) = inputBits input)
    (k k' : Unit → QComp HardwiredSpec B C α)
    (hk : (∀ input ∈ inputs, inputBits input ⊆ disclosed) →
      AgreeUntilPaired (PairedLeaveBits cellLabel disclosed) (k ()) (k' ())) :
    AgreeUntilPaired (PairedLeaveBits cellLabel disclosed)
      ((programCalls (inputs.flatMap (idealPorts π coins))).bind k)
      ((programCalls (inputs'.flatMap (idealPorts π coins'))).bind k') := by
  induction hprefix with
  | nil =>
    rw [List.flatMap_nil]
    show AgreeUntilPaired (PairedLeaveBits cellLabel disclosed)
      ((QuantumComp₂.pure ()).bind k) ((QuantumComp₂.pure ()).bind k')
    rw [QuantumComp₂.pure_bind, QuantumComp₂.pure_bind]
    exact hk fun _ hx ↦ (List.not_mem_nil hx).elim
  | cons x x' rest rest' hlab heq h ih =>
    rw [List.flatMap_cons, List.flatMap_cons, programCalls_append, programCalls_append,
      QuantumComp₂.bind_assoc, QuantumComp₂.bind_assoc]
    by_cases hx : inputBits x ⊆ disclosed
    · obtain rfl := heq hx
      rw [idealPorts_eq_of_agreeBits π x
        (hagree.mono ((hown x (List.mem_cons_self ..)).trans hx))]
      refine (agreeUntilPaired_refl _ _).bind₂ fun _ ↦ ?_
      refine ih hx (fun z hz ↦ hown z (List.mem_cons_of_mem _ hz))
        (fun z hz ↦ hlabel z (List.mem_cons_of_mem _ hz))
        (fun z hz ↦ hlabel' z (List.mem_cons_of_mem _ hz)) fun hrest ↦ hk fun z hz ↦ ?_
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hx
      · exact hrest z hz
    · obtain ⟨rest₁, hx₁⟩ := idealPorts_eq_cons π coins x
      obtain ⟨rest₁', hx₁'⟩ := idealPorts_eq_cons π coins' x'
      rw [hx₁, hx₁']
      show AgreeUntilPaired (PairedLeaveBits cellLabel disclosed)
        (((programCall _).bind fun _ ↦ programCalls rest₁).bind _)
        (((programCall _).bind fun _ ↦ programCalls rest₁').bind _)
      rw [QuantumComp₂.bind_assoc, QuantumComp₂.bind_assoc]
      have hl : cellLabel (headBlock x) = inputBits x := hlabel x (List.mem_cons_self ..)
      have hl' : cellLabel (headBlock x') = inputBits x' := hlabel' x' (List.mem_cons_self ..)
      refine agreeUntilPaired_programCall_bind ⟨?_, ?_, ?_⟩ _ _
      · refine (leavesLabel_cellsLabel_iff cellLabel hbase _).2 ⟨_, _, rfl, ?_⟩
        rw [hl]
        exact hx
      · refine (leavesLabel_cellsLabel_iff cellLabel hbase _).2 ⟨_, _, rfl, ?_⟩
        rw [hl', ← hlab]
        exact hx
      · show cellLabel (headBlock x) = cellLabel (headBlock x')
        rw [hl, hl', hlab]

end calls

/-! ## The game under two coins -/

section game

variable {disclosed : Finset BitSlot} (hbase : bitsOf base ⊆ disclosed) (π : Equiv.Perm SpongeState)
  (seed : MasterSeed) {coins coins' : Coins} (hagree : AgreeBits disclosed coins coins')
  (cellLabel : RateBits → Finset BitSlot)
  (hhead : HeadLabel (coinSeeded seed coins).parameter cellLabel)
include hbase hagree hhead

/-- **The hardwired challenger of the ideal data agrees bit by bit under two coins until paired
leaving calls**, from any transcript whose public inputs are covered. -/
theorem agreeUntilPaired_hardwiredChallenged_logRequests_bits {α : Type} :
    ∀ {A B : QReg} (x : QComp SchemeSpec A B α) (log : SigningLog Message SigningAnswer),
      InputsCoveredBits (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) log)
        disclosed →
      AgreeUntilPaired (PairedLeaveBits cellLabel disclosed)
        (hardwiredChallenged (coinData π seed coins) (logRequests₂ x log))
        (hardwiredChallenged (coinData π seed coins') (logRequests₂ x log)) := by
  have hparameter : (coinSeeded seed coins').parameter = (coinSeeded seed coins).parameter :=
    (parameter_coinSeeded_eq_of_agreeBits seed (hagree.mono hbase)).symm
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
      rw [digestReads_coinData_eq π seed (agreeOn_of_agreeBits hagree hbase)]
      refine (agreeUntilPaired_refl _ _).bind₂ fun _ ↦ ?_
      refine (agreeUntilPaired_refl _ _).bind₂ fun digest ↦ ?_
      refine agreeUntilPaired_programCalls_flatMap_bits hbase π hagree cellLabel
        (prefixAgree_batchInputs_coinData_bits π seed hbase hagree log hcov r digest)
        (fun input hin ↦ ownBits_subset_inputBits _ hin)
        (fun input hin ↦ headLabel_eq_inputBits hhead _ rfl hin)
        (fun input hin ↦ headLabel_eq_inputBits hhead _ hparameter hin) _ _ fun hbatch ↦ ?_
      rw [← signAnswerOf_coinData_eq_of_batch_coveredBits π seed hagree log hcov r digest hbatch]
      exact ih _ _ (inputsCoveredBits_of_batch _ (disclosedLog_subset_append _ _ _) hcov hbatch)

/-- **The SUF-CMA game against the hardwired challenger of the ideal data agrees bit by bit
under two coins until paired leaving calls.** -/
theorem agreeUntilPaired_hardwiredGame_bits (A : SchemeAdversary) :
    AgreeUntilPaired (PairedLeaveBits cellLabel disclosed)
      (hardwiredGame (coinData π seed coins) A) (hardwiredGame (coinData π seed coins') A) := by
  unfold hardwiredGame
  rw [← coinData_publicKey_eq_of_agreeOn π seed (agreeOn_of_agreeBits hagree hbase)]
  simp only [coinData_inner]
  exact (agreeUntilPaired_hardwiredChallenged_logRequests_bits hbase π seed hagree cellLabel hhead
    (withSigningLog (A (coinData π seed coins).publicKey)) []
    fun input hin ↦ by
      rw [disclosedLog_nil] at hin
      exact absurd hin (not_publicInput_rootPosition _ _)).bind₂
    fun run ↦ agreeUntilPaired_refl _ _

/-- **The outcome of the ideal game agrees bit by bit under two coins until paired leaving
calls**, as the game does. -/
theorem agreeUntilPaired_hardwiredGameOutcome_bits (A : SchemeAdversary) :
    AgreeUntilPaired (PairedLeaveBits cellLabel disclosed)
      (hardwiredGameOutcome (coinData π seed coins) A)
      (hardwiredGameOutcome (coinData π seed coins') A) := by
  unfold hardwiredGameOutcome
  rw [← coinData_publicKey_eq_of_agreeOn π seed (agreeOn_of_agreeBits hagree hbase)]
  simp only [coinData_inner]
  exact (agreeUntilPaired_hardwiredChallenged_logRequests_bits hbase π seed hagree cellLabel hhead
    (withSigningLog (A (coinData π seed coins).publicKey)) []
    fun input hin ↦ by
      rw [disclosedLog_nil] at hin
      exact absurd hin (not_publicInput_rootPosition _ _)).bind₂
    fun run ↦ agreeUntilPaired_refl _ _

end game

/-! ## Lazy sampling with weights at the head calls -/

/-- **Families of sets charging the head calls through a cell label**: the set at a
`capacityKeyIn` program port looks at the runtime state alone, through a set depending on the
port only through the label of its cell; the other ports are unrestricted. -/
def HeadAdmissibleBy (cellLabel : RateBits → Finset BitSlot)
    (C : ∀ port : HardwiredSpec.Port,
      Set (HardwiredSpec.In port × HardwiredRegister RateBits CapacityBits Unit)) : Prop :=
  ∃ S : Finset BitSlot → Set (HardwiredRegister RateBits CapacityBits Unit),
    ∀ block value, C (.inr (.programCapacityKeyIn block value)) = {p | p.2 ∈ S (cellLabel block)}

/-- **Programs agreeing bit by bit until paired leaving calls are lazily sampled for weights
charging the head calls through the cell label**, at the programmed runtime from a positive
initial state, by the bit label of the hardwired cells under the cell label: as
`lazilySampledFor_of_agreeUntilPaired`. -/
theorem lazilySampledFor_of_agreeUntilPaired_bits (I : LocalSig.instruments.Interp) {α : Type}
    (cellLabel : RateBits → Finset BitSlot)
    (x : (BitSlot → ZMod 2) → QComp HardwiredSpec (QReg.of Unit) (QReg.of Unit) α)
    (hagree : ∀ disclosed, bitsOf base ⊆ disclosed → ∀ bits bits' : BitSlot → ZMod 2,
      AgreeOn disclosed bits bits' →
        AgreeUntilPaired (PairedLeaveBits cellLabel disclosed) (x bits) (x bits'))
    (ρ₀ : Matrix (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit))
      (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit)) ℂ)
    (hρ₀ : ρ₀.PosSemidef) (j : ℕ) :
    LazilySampledFor (programmedRuntime RateBits CapacityBits ()) I (HeadAdmissibleBy cellLabel)
      (fun s : HardwiredRegister RateBits CapacityBits Unit ↦ cellsLabel cellLabel s.2.1) x
      (fun _ ↦ ρ₀) j := by
  intro disclosed values values' hvalues C hC hadm
  have hzero : ∀ (port : HardwiredSpec.Port)
      (σ : Matrix (HardwiredSpec.In port × QReg.of (HardwiredRegister RateBits CapacityBits Unit))
        (HardwiredSpec.In port × QReg.of (HardwiredRegister RateBits CapacityBits Unit)) ℂ),
      QuerySupportedOn (fun m : HardwiredSpec.In port × HardwiredRegister RateBits CapacityBits Unit
        ↦ m.2) {s | ¬ cellsLabel cellLabel s.2.1 ⊆ disclosed} σ →
        diagonalMass (C port) σ = 0 :=
    fun port σ hσ ↦ diagonalMass_eq_zero_of_supportedOn
      (S := {s : HardwiredRegister RateBits CapacityBits Unit |
        ¬ cellsLabel cellLabel s.2.1 ⊆ disclosed})
      (fun p hp hgone ↦ hgone (le_of_eq (hC port p hp))) hσ
  by_cases hbase : bitsOf base ⊆ disclosed
  · refine queryWeight_eq_of_agreeUntilPaired (programmedRuntime RateBits CapacityBits ()) I
      (fun _ ↦ True) Set.univ Set.univ {s | ¬ cellsLabel cellLabel s.2.1 ⊆ disclosed}
      {s | ¬ cellsLabel cellLabel s.2.1 ⊆ disclosed} (fun _ ↦ True)
      (fun _ _ _ _ _ ↦ querySupportedOn_univ _ _) (fun _ _ _ _ _ ↦ querySupportedOn_univ _ _)
      (fun port _ r σ hσ ↦ querySupportedOn_programmedRuntime_step_domain
        {W | ¬ cellsLabel cellLabel W ⊆ disclosed}
        (fun W W' hWW' hW hW' ↦ hW ((cellsLabel_mono cellLabel hWW').trans hW')) () port r hσ)
      (fun port _ r σ hσ ↦ querySupportedOn_programmedRuntime_step_domain
        {W | ¬ cellsLabel cellLabel W ⊆ disclosed}
        (fun W W' hWW' hW hW' ↦ hW ((cellsLabel_mono cellLabel hWW').trans hW')) () port r hσ)
      (PairedLeaveBits cellLabel disclosed)
      (fun _ _ hpp _ r σ hσ ↦
        querySupportedOn_programmedRuntime_step_of_leavesLabel_domain (cellsLabel cellLabel) ()
          disclosed hpp.1 r hσ)
      (fun _ _ hpp _ r σ hσ ↦
        querySupportedOn_programmedRuntime_step_of_leavesLabel_domain (cellsLabel cellLabel) ()
          disclosed hpp.2.1 r hσ)
      (fun port ↦ diagonalMass (C port)) hzero hzero ?_
      (hagree disclosed hbase values values' hvalues) (callsOnly_true _) (callsOnly_true _)
      hρ₀ (querySupportedOn_univ _ _) (querySupportedOn_univ _ _) j
    intro B port port' E E' ℓ ℓ' ρ hpp hρ _ _
    obtain ⟨S, hS⟩ := hadm
    rcases port with port | port
    · exact absurd hpp.1 id
    rcases port' with port' | port'
    · exact absurd hpp.2.1 id
    obtain ⟨b, v, rfl, -⟩ := (leavesLabel_cellsLabel_iff cellLabel hbase port).1 hpp.1
    obtain ⟨b', v', rfl, -⟩ := (leavesLabel_cellsLabel_iff cellLabel hbase port').1 hpp.2.1
    have hl : cellLabel b = cellLabel b' := hpp.2.2
    rw [hS b v, hS b' v', hl]
    exact (diagonalMass_callInput_runtime ℓ _ hρ).trans
      (diagonalMass_callInput_runtime ℓ' _ hρ).symm
  · have hempty : ∀ port, C port = ∅ := fun port ↦ Set.eq_empty_of_forall_notMem fun p hp ↦
      hbase (by rw [← hC port p hp]; exact bitsOf_base_subset_cellsLabel _ _)
    have hzero' : ∀ bits : BitSlot → ZMod 2,
        (programmedRuntime RateBits CapacityBits ()).queryWeight I
          (fun port ↦ diagonalMass (C port)) (x bits) ρ₀ j = 0 :=
      fun bits ↦ queryWeight_eq_zero_of_supportedOn _ I (fun _ ↦ True) Set.univ
        (fun _ _ _ _ _ ↦ querySupportedOn_univ _ _) _
        (fun port σ _ ↦ by rw [hempty port, diagonalMass_empty]) _ (callsOnly_true _)
        (querySupportedOn_univ _ _) j
    rw [hzero' values, hzero' values']

/-- **The outcome of the ideal game at a fixed assignment of the bits of the base**: the
outcome at the coins with those bits, their base bits replaced by `baseBits`. -/
noncomputable def bitsOutcomeAt (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (A : SchemeAdversary) (baseBits : (s : bitsOf base) → ZMod 2) (bits : BitSlot → ZMod 2) :=
  hardwiredGameOutcome (coinData π seed (toCoins (updateOn (bitsOf base) bits baseBits))) A

/-- **The bits of the coins of the ideal game's outcome at a fixed assignment of the base are
lazily sampled for weights charging the head calls through the parameter-aware cell label**, by
the parameter-aware bit label at the assignment's parameter. -/
theorem lazilySampledFor_bitsOutcomeAt (I : LocalSig.instruments.Interp)
    (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
    (baseBits : (s : bitsOf base) → ZMod 2)
    (ρ₀ : Matrix (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit))
      (QReg.of Unit × QReg.of (HardwiredRegister RateBits CapacityBits Unit)) ℂ)
    (hρ₀ : ρ₀.PosSemidef) (j : ℕ) :
    LazilySampledFor (programmedRuntime RateBits CapacityBits ()) I
      (HeadAdmissibleBy (cellBitsAt (baseParameter seed baseBits)))
      (fun s : HardwiredRegister RateBits CapacityBits Unit ↦
        coinBitsAt (baseParameter seed baseBits) s.2.1)
      (bitsOutcomeAt π seed A baseBits) (fun _ ↦ ρ₀) j :=
  lazilySampledFor_of_agreeUntilPaired_bits I _ _
    (fun disclosed hbase bits bits' hagree ↦ by
      have h : AgreeBits disclosed (toCoins (updateOn (bitsOf base) bits baseBits))
          (toCoins (updateOn (bitsOf base) bits' baseBits)) := by
        unfold AgreeBits
        rw [coinBit_toCoins, coinBit_toCoins]
        exact agreeOn_updateOn_updateOn _ hagree baseBits
      unfold bitsOutcomeAt
      refine agreeUntilPaired_hardwiredGameOutcome_bits hbase π seed h (cellBitsAt _) ?_ A
      rw [parameter_updateOn]
      exact headLabel_cellBitsAt _) ρ₀ hρ₀ j

end leanSphincs.Quantum

end
