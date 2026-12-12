module

public import Quantum.BitBatch
public import Quantum.GameAgreement
public import Quantum.PurifiedDomainLazy
public import Quantum.TupleSources

@[expose] public section

/-!
# The agreement of the ideal game under two coins, bit by bit

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), towards the payload-keyed head cells.
`Quantum/GameAgreement.lean` proves that the SUF-CMA game against the hardwired challenger of
the ideal data agrees under two coins agreeing on a disclosed set of coins until a program port
leaves the coin label. This file proves it for the bit labels (`Quantum/BitLabel.lean`), under
any cell label agreeing with the bit labels at the head blocks of the inputs at the key's
parameter (`HeadLabel`: the bit label `cellBits` and the parameter-aware label
`cellBitsAt parameter`): coins agreeing on a disclosed set of bit slots containing the bits
of the base give the same game until a program port leaves the label
(`agreeUntil_hardwiredGame_bits`, through `agreeUntil_programCalls_flatMap_bits` and
`agreeUntil_hardwiredChallenged_logRequests_bits`). The lazy sampling of the bits of the coins
at the purified programmed runtime follows: by the bit label of the hardwired cells for the
whole family (`lazilySampledOn_purified_coinBits`), and by the parameter-aware label for the
family at a fixed assignment of the bits of the base (`bitsGameAt`, `baseParameter`,
`lazilySampledOn_purified_coinBitsAt`), whose parameter is fixed.

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Finset Quantum
open leanSphincs.Concrete (treeIndexAt leafIndexAt digestIndex digestLeaves)

universe u v u₁ v₁ w

namespace leanSphincs.Quantum

open _root_.Quantum SufCma

variable [Params]

/-! ## The cell labels at the head blocks -/

/-- **A cell label at a parameter**: the bit label at the head block of every tweakable hash
input at the parameter. -/
def HeadLabel (parameter : PublicParameter) (cellLabel : RateBits → Finset BitSlot) : Prop :=
  ∀ (domain : HashDomain) (payload : HashInput),
    cellLabel (headBlock (tweakableHashInput parameter domain payload)) =
      cellBits (headBlock (tweakableHashInput parameter domain payload))

theorem headLabel_cellBits (parameter : PublicParameter) : HeadLabel parameter cellBits :=
  fun _ _ ↦ rfl

theorem headLabel_cellBitsAt (parameter : PublicParameter) :
    HeadLabel parameter (cellBitsAt parameter) :=
  cellBitsAt_headBlock parameter

/-- Every batch input is a tweakable hash input at the parameter. -/
theorem exists_tweakable_of_mem_batchInputs (L : SeededHashes) {D D' : Set ValuePosition}
    {input : HashInput} (hin : input ∈ L.batchInputs D D') :
    ∃ (domain : HashDomain) (payload : HashInput),
      input = tweakableHashInput L.parameter domain payload := by
  rcases (L.mem_batchInputs_iff D D' input).1 hin with
    ⟨lay, tree, leaf, -, -, -, -, counter, -, rfl⟩ | ⟨s, hs, -, rfl⟩
  · exact ⟨_, _, rfl⟩
  · obtain ⟨domain, rfl, -⟩ := exists_domain_of_mem_public hs
    exact ⟨domain, _, rfl⟩

/-- A cell label at the parameter is the bit label at the head block of every batch input. -/
theorem headLabel_eq_inputBits {parameter : PublicParameter} {cellLabel : RateBits → Finset BitSlot}
    (h : HeadLabel parameter cellLabel) (L : SeededHashes) (hL : L.parameter = parameter)
    {D D' : Set ValuePosition} {input : HashInput} (hin : input ∈ L.batchInputs D D') :
    cellLabel (headBlock input) = inputBits input := by
  obtain ⟨domain, payload, rfl⟩ := exists_tweakable_of_mem_batchInputs L hin
  rw [hL]
  exact h domain payload

/-! ## The program calls of a batch -/

section calls

variable {disclosed : Finset BitSlot} (hbase : bitsOf base ⊆ disclosed) (π : Equiv.Perm SpongeState)
  {coins coins' : Coins} (hagree : AgreeBits disclosed coins coins')
  (cellLabel : RateBits → Finset BitSlot)
include hbase hagree

/-- **The program calls of two lists of inputs agreeing up to the first uncovered input agree
until that input's first port**, under a cell label that is the bit label at the inputs' head
blocks. -/
theorem agreeUntil_programCalls_flatMap_bits {B C : QReg} {α : Type}
    {inputs inputs' : List HashInput} (hprefix : PrefixAgreeOn inputBits disclosed inputs inputs')
    (hown : ∀ input ∈ inputs,
      bitsOf (ownCoins (slotFields input) (occurrenceOf input)) ⊆ inputBits input)
    (hlabel : ∀ input ∈ inputs, cellLabel (headBlock input) = inputBits input)
    (hlabel' : ∀ input ∈ inputs', cellLabel (headBlock input) = inputBits input)
    (k k' : Unit → QComp HardwiredSpec B C α)
    (hk : (∀ input ∈ inputs, inputBits input ⊆ disclosed) →
      AgreeUntil (LeavesLabel (cellsLabel cellLabel) disclosed) (k ()) (k' ())) :
    AgreeUntil (LeavesLabel (cellsLabel cellLabel) disclosed)
      ((programCalls (inputs.flatMap (idealPorts π coins))).bind k)
      ((programCalls (inputs'.flatMap (idealPorts π coins'))).bind k') := by
  induction hprefix with
  | nil =>
    rw [List.flatMap_nil]
    show AgreeUntil (LeavesLabel (cellsLabel cellLabel) disclosed)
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
      refine (agreeUntil_refl _ _).bind₂ fun _ ↦ ?_
      refine ih hx (fun z hz ↦ hown z (List.mem_cons_of_mem _ hz))
        (fun z hz ↦ hlabel z (List.mem_cons_of_mem _ hz))
        (fun z hz ↦ hlabel' z (List.mem_cons_of_mem _ hz)) fun hrest ↦ hk fun z hz ↦ ?_
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hx
      · exact hrest z hz
    · obtain ⟨rest₁, hx₁⟩ := idealPorts_eq_cons π coins x
      obtain ⟨rest₁', hx₁'⟩ := idealPorts_eq_cons π coins' x'
      rw [hx₁, hx₁']
      show AgreeUntil (LeavesLabel (cellsLabel cellLabel) disclosed)
        (((programCall _).bind fun _ ↦ programCalls rest₁).bind _)
        (((programCall _).bind fun _ ↦ programCalls rest₁').bind _)
      rw [QuantumComp₂.bind_assoc, QuantumComp₂.bind_assoc]
      refine agreeUntil_programCall_bind ?_ ?_ _ _
      · refine (leavesLabel_cellsLabel_iff cellLabel hbase _).2 ⟨_, _, rfl, ?_⟩
        rw [hlabel x (List.mem_cons_self ..)]
        exact hx
      · refine (leavesLabel_cellsLabel_iff cellLabel hbase _).2 ⟨_, _, rfl, ?_⟩
        rw [hlabel' x' (List.mem_cons_self ..), ← hlab]
        exact hx

end calls

/-! ## The game under two coins -/

section game

variable {disclosed : Finset BitSlot} (hbase : bitsOf base ⊆ disclosed) (π : Equiv.Perm SpongeState)
  (seed : MasterSeed) {coins coins' : Coins} (hagree : AgreeBits disclosed coins coins')
  (cellLabel : RateBits → Finset BitSlot)
  (hhead : HeadLabel (coinSeeded seed coins).parameter cellLabel)
include hbase hagree hhead

/-- **The hardwired challenger of the ideal data agrees under two coins until a program port
leaves the disclosed label**, from any transcript whose public inputs are covered. -/
theorem agreeUntil_hardwiredChallenged_logRequests_bits {α : Type} :
    ∀ {A B : QReg} (x : QComp SchemeSpec A B α) (log : SigningLog Message SigningAnswer),
      InputsCoveredBits (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) log)
        disclosed →
      AgreeUntil (LeavesLabel (cellsLabel cellLabel) disclosed)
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
      refine (agreeUntil_refl _ _).bind fun u leaf ↦ ?_
      obtain ⟨rfl, _⟩ := leaf
      exact ih () log hcov
    | signing r =>
      intro log hcov
      rw [logRequests₂_signing, hardwiredChallenged_signing_data,
        hardwiredChallenged_signing_data]
      unfold hardwiredSigningAnswer
      simp only [QuantumComp₂.bind_assoc, QuantumComp₂.pure_bind, coinData_batch]
      rw [digestReads_coinData_eq π seed (agreeOn_of_agreeBits hagree hbase)]
      refine (agreeUntil_refl _ _).bind₂ fun _ ↦ ?_
      refine (agreeUntil_refl _ _).bind₂ fun digest ↦ ?_
      refine agreeUntil_programCalls_flatMap_bits hbase π hagree cellLabel
        (prefixAgree_batchInputs_coinData_bits π seed hbase hagree log hcov r digest)
        (fun input hin ↦ ownBits_subset_inputBits _ hin)
        (fun input hin ↦ headLabel_eq_inputBits hhead _ rfl hin)
        (fun input hin ↦ headLabel_eq_inputBits hhead _ hparameter hin) _ _ fun hbatch ↦ ?_
      rw [← signAnswerOf_coinData_eq_of_batch_coveredBits π seed hagree log hcov r digest hbatch]
      exact ih _ _ (inputsCoveredBits_of_batch _ (disclosedLog_subset_append _ _ _) hcov hbatch)

/-- **The SUF-CMA game against the hardwired challenger of the ideal data agrees under two
coins agreeing on a disclosed set of bits containing the bits of the base, until a program port
leaves the set**, under any cell label that is the bit label at the key's parameter. -/
theorem agreeUntil_hardwiredGame_bits (A : SchemeAdversary) :
    AgreeUntil (LeavesLabel (cellsLabel cellLabel) disclosed)
      (hardwiredGame (coinData π seed coins) A) (hardwiredGame (coinData π seed coins') A) := by
  have hinit : InputsCoveredBits (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) [])
      disclosed := by
    intro input hin
    rw [disclosedLog_nil] at hin
    exact absurd hin (not_publicInput_rootPosition _ _)
  unfold hardwiredGame
  rw [← coinData_publicKey_eq_of_agreeOn π seed (agreeOn_of_agreeBits hagree hbase)]
  simp only [coinData_inner]
  exact (agreeUntil_hardwiredChallenged_logRequests_bits hbase π seed hagree cellLabel hhead
    (withSigningLog (A (coinData π seed coins).publicKey)) [] hinit).bind₂
    fun run ↦ agreeUntil_refl _ _

end game

/-! ## The lazy sampling of the bits -/

/-- The game under a family of bits: the game of the ideal data at the coins with those bits. -/
noncomputable def bitsGame (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
    (bits : BitSlot → ZMod 2) : QComp HardwiredSpec (QReg.of Unit) (QReg.of Unit) Bool :=
  hardwiredGame (coinData π seed (toCoins bits)) A

theorem bitsGame_coinBit (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
    (coins : Coins) :
    bitsGame π seed A (coinBit coins) = hardwiredGame (coinData π seed coins) A := by
  unfold bitsGame
  rw [toCoins_coinBit]

/-- **The bits of the coins of the ideal game are lazily sampled by the bit label of the
hardwired cells**, at the purified programmed runtime of any hardwired cells. -/
theorem lazilySampledOn_purified_coinBits (T : HardwiredCells RateBits CapacityBits)
    (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
    (ρ₀ : Matrix (QReg.of Unit × QReg.of (PurifiedRegister RateBits CapacityBits Unit))
      (QReg.of Unit × QReg.of (PurifiedRegister RateBits CapacityBits Unit)) ℂ) (j : ℕ) :
    LazilySampledOn (purifiedHardwiredRuntime RateBits CapacityBits T ()) .instruments
      (fun port ↦ port.isLeft = true)
      (fun s : PurifiedRegister RateBits CapacityBits Unit ↦ coinBits s.2.1)
      (bitsGame π seed A) (fun _ ↦ ρ₀) j :=
  lazilySampledOn_purifiedHardwiredRuntime_domain .instruments T coinBits
    (fun _ _ ↦ cellsLabel_mono _) (bitsOf base) (bitsOf_base_subset_cellsLabel _) ()
    (bitsGame π seed A) ρ₀
    (fun disclosed hbase bits bits' hagree ↦ by
      have h : AgreeBits disclosed (toCoins bits) (toCoins bits') := by
        unfold AgreeBits
        rwa [coinBit_toCoins, coinBit_toCoins]
      unfold bitsGame
      exact agreeUntil_hardwiredGame_bits hbase π seed h cellBits (headLabel_cellBits _) A) j

/-- **The game at a fixed assignment of the bits of the base**: the bits with their base bits
replaced by `baseBits`. -/
noncomputable def bitsGameAt (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (A : SchemeAdversary) (baseBits : (s : bitsOf base) → ZMod 2) (bits : BitSlot → ZMod 2) :
    QComp HardwiredSpec (QReg.of Unit) (QReg.of Unit) Bool :=
  bitsGame π seed A (updateOn (bitsOf base) bits baseBits)

/-- **The parameter of an assignment of the bits of the base.** -/
noncomputable def baseParameter (seed : MasterSeed) (baseBits : (s : bitsOf base) → ZMod 2) :
    PublicParameter :=
  (coinSeeded seed (toCoins (updateOn (bitsOf base) (fun _ ↦ 0) baseBits))).parameter

/-- The parameter is the base assignment's, whatever the other bits. -/
theorem parameter_updateOn (seed : MasterSeed) (baseBits : (s : bitsOf base) → ZMod 2)
    (bits : BitSlot → ZMod 2) :
    (coinSeeded seed (toCoins (updateOn (bitsOf base) bits baseBits))).parameter =
      baseParameter seed baseBits := by
  symm
  refine parameter_coinSeeded_eq_of_agreeBits seed ?_
  unfold AgreeBits
  rw [coinBit_toCoins, coinBit_toCoins]
  intro slot hslot
  rw [updateOn_apply_of_mem _ _ _ hslot, updateOn_apply_of_mem _ _ _ hslot]

/-- **The bits of the coins of the ideal game at a fixed assignment of the base are lazily
sampled by the parameter-aware bit label at the assignment's parameter.** -/
theorem lazilySampledOn_purified_coinBitsAt (T : HardwiredCells RateBits CapacityBits)
    (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
    (baseBits : (s : bitsOf base) → ZMod 2)
    (ρ₀ : Matrix (QReg.of Unit × QReg.of (PurifiedRegister RateBits CapacityBits Unit))
      (QReg.of Unit × QReg.of (PurifiedRegister RateBits CapacityBits Unit)) ℂ) (j : ℕ) :
    LazilySampledOn (purifiedHardwiredRuntime RateBits CapacityBits T ()) .instruments
      (fun port ↦ port.isLeft = true)
      (fun s : PurifiedRegister RateBits CapacityBits Unit ↦
        coinBitsAt (baseParameter seed baseBits) s.2.1)
      (bitsGameAt π seed A baseBits) (fun _ ↦ ρ₀) j :=
  lazilySampledOn_purifiedHardwiredRuntime_domain .instruments T
    (coinBitsAt (baseParameter seed baseBits)) (fun _ _ ↦ cellsLabel_mono _) (bitsOf base)
    (bitsOf_base_subset_cellsLabel _) () (bitsGameAt π seed A baseBits) ρ₀
    (fun disclosed hbase bits bits' hagree ↦ by
      have h : AgreeBits disclosed (toCoins (updateOn (bitsOf base) bits baseBits))
          (toCoins (updateOn (bitsOf base) bits' baseBits)) := by
        unfold AgreeBits
        rw [coinBit_toCoins, coinBit_toCoins]
        exact agreeOn_updateOn_updateOn _ hagree baseBits
      unfold bitsGameAt bitsGame
      refine agreeUntil_hardwiredGame_bits hbase π seed h (cellBitsAt _) ?_ A
      rw [parameter_updateOn]
      exact headLabel_cellBitsAt _) j

end leanSphincs.Quantum

end
