module

public import Quantum.BitBatch
public import Quantum.GameAgreement
public import Quantum.PurifiedDomainLazy

@[expose] public section

/-!
# The agreement of the ideal game under two coins, bit by bit

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), towards the payload-keyed head cells.
`Quantum/GameAgreement.lean` proves that the SUF-CMA game against the hardwired challenger of
the ideal data agrees under two coins agreeing on a disclosed set of coins until a program port
leaves the coin label. This file proves it for the bit labels (`Quantum/BitLabel.lean`):
coins agreeing on a disclosed set of bit slots containing the bits of the base give the same
game until a program port leaves the bit label (`agreeUntil_hardwiredGame_bits`, through
`agreeUntil_programCalls_flatMap_bits` and `agreeUntil_hardwiredChallenged_logRequests_bits`).
The lazy sampling of the bits of the coins at the purified programmed runtime follows
(`lazilySampledOn_purified_coinBits`): the coins are a family of bits (`coinsBitsEquiv`), and
the game under the bits is lazily sampled by the bit label of the hardwired cells.

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Finset Quantum
open leanSphincs.Concrete (treeIndexAt leafIndexAt digestIndex digestLeaves)

universe u v u₁ v₁ w

namespace leanSphincs.Quantum

open _root_.Quantum SufCma

variable [Params]

/-! ## The program calls of a batch -/

section calls

variable {disclosed : Finset BitSlot} (hbase : bitsOf base ⊆ disclosed) (π : Equiv.Perm SpongeState)
  {coins coins' : Coins} (hagree : AgreeBits disclosed coins coins')
include hbase hagree

/-- **The program calls of two lists of inputs agreeing up to the first uncovered input agree
until that input's first port**, under the bit labels. -/
theorem agreeUntil_programCalls_flatMap_bits {B C : QReg} {α : Type}
    {inputs inputs' : List HashInput} (hprefix : PrefixAgreeOn inputBits disclosed inputs inputs')
    (hown : ∀ input ∈ inputs,
      bitsOf (ownCoins (slotFields input) (occurrenceOf input)) ⊆ inputBits input)
    (k k' : Unit → QComp HardwiredSpec B C α)
    (hk : (∀ input ∈ inputs, inputBits input ⊆ disclosed) →
      AgreeUntil (LeavesLabel coinBits disclosed) (k ()) (k' ())) :
    AgreeUntil (LeavesLabel coinBits disclosed)
      ((programCalls (inputs.flatMap (idealPorts π coins))).bind k)
      ((programCalls (inputs'.flatMap (idealPorts π coins'))).bind k') := by
  induction hprefix with
  | nil =>
    rw [List.flatMap_nil]
    show AgreeUntil (LeavesLabel coinBits disclosed) ((QuantumComp₂.pure ()).bind k)
      ((QuantumComp₂.pure ()).bind k')
    rw [QuantumComp₂.pure_bind, QuantumComp₂.pure_bind]
    exact hk fun _ hx ↦ (List.not_mem_nil hx).elim
  | cons x x' rest rest' hlabel heq h ih =>
    rw [List.flatMap_cons, List.flatMap_cons, programCalls_append, programCalls_append,
      QuantumComp₂.bind_assoc, QuantumComp₂.bind_assoc]
    by_cases hx : inputBits x ⊆ disclosed
    · obtain rfl := heq hx
      rw [idealPorts_eq_of_agreeBits π x
        (hagree.mono ((hown x (List.mem_cons_self ..)).trans hx))]
      refine (agreeUntil_refl _ _).bind₂ fun _ ↦ ?_
      refine ih hx (fun z hz ↦ hown z (List.mem_cons_of_mem _ hz)) fun hrest ↦ hk fun z hz ↦ ?_
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hx
      · exact hrest z hz
    · obtain ⟨rest₁, hx₁⟩ := idealPorts_eq_cons π coins x
      obtain ⟨rest₁', hx₁'⟩ := idealPorts_eq_cons π coins' x'
      rw [hx₁, hx₁']
      show AgreeUntil (LeavesLabel coinBits disclosed)
        (((programCall _).bind fun _ ↦ programCalls rest₁).bind _)
        (((programCall _).bind fun _ ↦ programCalls rest₁').bind _)
      rw [QuantumComp₂.bind_assoc, QuantumComp₂.bind_assoc]
      refine agreeUntil_programCall_bind ?_ ?_ _ _
      · exact (leavesLabel_coinBits_iff hbase _).2 ⟨_, _, rfl, hx⟩
      · refine (leavesLabel_coinBits_iff hbase _).2 ⟨_, _, rfl, ?_⟩
        show ¬ inputBits x' ⊆ disclosed
        rwa [← hlabel]

end calls

/-! ## The game under two coins -/

section game

variable {disclosed : Finset BitSlot} (hbase : bitsOf base ⊆ disclosed) (π : Equiv.Perm SpongeState)
  (seed : MasterSeed) {coins coins' : Coins} (hagree : AgreeBits disclosed coins coins')
include hbase hagree

/-- **The hardwired challenger of the ideal data agrees under two coins until a program port
leaves the disclosed bit label**, from any transcript whose public inputs are covered. -/
theorem agreeUntil_hardwiredChallenged_logRequests_bits {α : Type} :
    ∀ {A B : QReg} (x : QComp SchemeSpec A B α) (log : SigningLog Message SigningAnswer),
      InputsCoveredBits (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) log)
        disclosed →
      AgreeUntil (LeavesLabel coinBits disclosed)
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
      rw [digestReads_coinData_eq π seed (agreeOn_of_agreeBits hagree hbase)]
      refine (agreeUntil_refl _ _).bind₂ fun _ ↦ ?_
      refine (agreeUntil_refl _ _).bind₂ fun digest ↦ ?_
      refine agreeUntil_programCalls_flatMap_bits hbase π hagree
        (prefixAgree_batchInputs_coinData_bits π seed hbase hagree log hcov r digest)
        (fun input hin ↦ ownBits_subset_inputBits _ hin) _ _ fun hbatch ↦ ?_
      rw [← signAnswerOf_coinData_eq_of_batch_coveredBits π seed hagree log hcov r digest hbatch]
      exact ih _ _ (inputsCoveredBits_of_batch _ (disclosedLog_subset_append _ _ _) hcov hbatch)

/-- **The SUF-CMA game against the hardwired challenger of the ideal data agrees under two
coins agreeing on a disclosed set of bits containing the bits of the base, until a program port
leaves the set.** -/
theorem agreeUntil_hardwiredGame_bits (A : SchemeAdversary) :
    AgreeUntil (LeavesLabel coinBits disclosed) (hardwiredGame (coinData π seed coins) A)
      (hardwiredGame (coinData π seed coins') A) := by
  have hinit : InputsCoveredBits (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) [])
      disclosed := by
    intro input hin
    rw [disclosedLog_nil] at hin
    exact absurd hin (not_publicInput_rootPosition _ _)
  unfold hardwiredGame
  rw [← coinData_publicKey_eq_of_agreeOn π seed (agreeOn_of_agreeBits hagree hbase)]
  simp only [coinData_inner]
  exact (agreeUntil_hardwiredChallenged_logRequests_bits hbase π seed hagree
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
    (fun _ _ ↦ coinBits_mono) (bitsOf base) bitsOf_base_subset_coinBits () (bitsGame π seed A) ρ₀
    (fun disclosed hbase bits bits' hagree ↦ by
      have h : AgreeBits disclosed (toCoins bits) (toCoins bits') := by
        unfold AgreeBits
        rwa [coinBit_toCoins, coinBit_toCoins]
      unfold bitsGame
      exact agreeUntil_hardwiredGame_bits hbase π seed h A) j

end leanSphincs.Quantum

end
