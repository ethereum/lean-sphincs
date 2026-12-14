module

public import Quantum.HeadCharge
public import Quantum.TargetBadGame
public import Quantum.PairedBitAgreement

@[expose] public section

/-!
# The head charge of the ideal game

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the program calls of the event bound
(`quantum-security/OPEN-DECISIONS.md` §2). `Quantum/HeadCharge.lean` dominates the program-flip
weights of the ideal game by any weights charging the head call of every signing path at least
the weights of the path's pulled-back sets. This file gives the concrete charge, in the shape the
adaptive view lemma takes (`sum_queryWeight_adaptive_le_of_admissible`): one weight per position
`i` on a path, each the diagonal mass of a family of sets that at a head port looks at the head's
label and the runtime state only (`HeadAdmissible`).

* **The head family** (`headFamily`): for sets `S b` of runtime states keyed by a block, the sets
  `{p | p.2 ∈ S block}` at the `capacityKeyIn` program ports, empty elsewhere; keyed through the
  coin label of the block, it is admissible for the lazy sampling (`headAdmissible_headFamily`).
  Keyed through a bit cell label, it is admissible for the bit lazy sampling
  (`headAdmissibleBy_headFamily_inter`).
* **The head sets** (`pathHeadSet`): for a label `lab` of the blocks, at position `i` and a label
  `ℒ`, the union of the `i`-th pulled-back sets of the paths of the batch inputs whose head block
  has label `ℒ`; the head family takes at a block `b` the head set of `lab b`.
* **The paths are short** (`length_idealPorts_le`): at most three cells per round.
* **The domination** (`totalWeight_le_sum_headFamily`): the program-flip weights of the ideal
  game's outcome, charging each program call by a set `X port`, are at most the sum over the
  positions `i < 3 · maxRounds` of the total weights of the head families of the head sets.

Status: a toolkit result. No security statement about leanSphincs is proved in this file.
-/

open IPFunctor OracleComp OracleSpec Matrix Finset
open scoped ENNReal ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime
open leanSphincs.Keccak (padFirst)

variable [Params]

open SufCma

/-! ## The length of a path -/

theorem length_idealAbsorb_le (π : Equiv.Perm SpongeState) (coins : Coins) (input : HashInput) :
    ∀ (blocks : List RateBits) (state : SpongeState) (round : ℕ),
      (idealAbsorb π coins input state round blocks).length ≤ 3 * (maxRounds - round)
  | [], _, _ => by simp [idealAbsorb]
  | block :: rest, state, round => by
    unfold idealAbsorb
    split_ifs with h
    · have := length_idealAbsorb_le π coins input rest
        (idealStateAfter coins (coinIndexOf input round h)) (round + 1)
      simp only [List.length_append, idealRound, List.length_cons, List.length_nil] at this ⊢
      omega
    · simp

/-- **The paths are short**: the ideal ports of an input are at most three per round. -/
theorem length_idealPorts_le (π : Equiv.Perm SpongeState) (coins : Coins) (input : HashInput) :
    (idealPorts π coins input).length ≤ 3 * maxRounds := by
  have := length_idealAbsorb_le π coins input (blocks padFirst input) 0 0
  simpa [idealPorts, idealRecords] using this

/-! ## The head family -/

/-- **The head family** of sets of runtime states keyed by a block: at a `capacityKeyIn` program
port, the runtime states in the set of the port's block; empty at the other ports. -/
def headFamily (S : RateBits → Set (HardwiredRegister RateBits CapacityBits Unit)) :
    ∀ port : HardwiredSpec.Port,
      Set (HardwiredSpec.In port × HardwiredRegister RateBits CapacityBits Unit)
  | .inr (.programCapacityKeyIn block _) => {p | p.2 ∈ S block}
  | _ => ∅

/-- The head family restricted to a set of runtime states is a head family. -/
theorem headFamily_inter (S : RateBits → Set (HardwiredRegister RateBits CapacityBits Unit))
    (T : Set (HardwiredRegister RateBits CapacityBits Unit)) :
    (fun port ↦ headFamily S port ∩ {p | p.2 ∈ T}) = headFamily fun b ↦ S b ∩ T := by
  funext port
  rcases port with _ | (_ | _ | _) <;> first | rfl | exact Set.empty_inter _

/-- A head family keyed through the coin label of the block is admissible for the lazy sampling
of the game. -/
theorem headAdmissible_headFamily
    (S : Finset CoinName → Set (HardwiredRegister RateBits CapacityBits Unit)) :
    HeadAdmissible (headFamily fun b ↦ S (cellLabel b)) :=
  ⟨S, fun _ _ ↦ rfl⟩

/-- A head family keyed through the coin label of the block stays admissible after restricting
to a set of runtime states. -/
theorem headAdmissible_headFamily_inter
    (S : Finset CoinName → Set (HardwiredRegister RateBits CapacityBits Unit))
    (T : Set (HardwiredRegister RateBits CapacityBits Unit)) :
    HeadAdmissible fun port ↦ headFamily (fun b ↦ S (cellLabel b)) port ∩ {p | p.2 ∈ T} := by
  rw [headFamily_inter]
  exact headAdmissible_headFamily fun ℒ ↦ S ℒ ∩ T

/-- A head family keyed through a bit cell label stays admissible for the bit lazy sampling
after restricting to a set of runtime states. -/
theorem headAdmissibleBy_headFamily_inter (cellLabel : RateBits → Finset BitSlot)
    (S : Finset BitSlot → Set (HardwiredRegister RateBits CapacityBits Unit))
    (T : Set (HardwiredRegister RateBits CapacityBits Unit)) :
    HeadAdmissibleBy cellLabel
      fun port ↦ headFamily (fun b ↦ S (cellLabel b)) port ∩ {p | p.2 ∈ T} := by
  rw [headFamily_inter]
  exact ⟨fun ℒ ↦ S ℒ ∩ T, fun _ _ ↦ rfl⟩

/-- **The head sets** for a label of the blocks: at position `i` and a label `ℒ`, the runtime
states in the `i`-th pulled-back set of the path of some batch input whose head block has label
`ℒ`. -/
def pathHeadSet {Slot : Type} (lab : RateBits → Finset Slot) (π : Equiv.Perm SpongeState)
    (seed : MasterSeed) (coins : Coins)
    (X : ProgramPort RateBits CapacityBits → Set (HardwiredRegister RateBits CapacityBits Unit))
    (i : ℕ) (ℒ : Finset Slot) : Set (HardwiredRegister RateBits CapacityBits Unit) :=
  {s | ∃ (D D' : Set ValuePosition) (input : HashInput),
    input ∈ (coinSeeded seed coins).batchInputs D D' ∧ lab (headBlock input) = ℒ ∧
      s ∈ pathSet X (idealPorts π coins input) i}

/-! ## The domination -/

section game

variable {Slot : Type} (lab : RateBits → Finset Slot)
  (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
  (hardwired₀ : HardwiredCells RateBits CapacityBits)
  (X : ProgramPort RateBits CapacityBits → Set (HardwiredRegister RateBits CapacityBits Unit))

/-- **The head weight**: the sum over the positions `i < 3 · maxRounds` of the diagonal masses
of the head families of the head sets. -/
noncomputable def pathHeadWeight : ∀ port : HardwiredSpec.Port, Matrix (HardwiredSpec.In port ×
    (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) (HardwiredSpec.In port ×
      (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ → ℝ≥0∞ :=
  fun port σ ↦ ∑ i : Fin (3 * maxRounds),
    diagonalMass (headFamily (fun b ↦ pathHeadSet lab π seed coins X i (lab b)) port) σ

/-- The head weight vanishes at the sponge and read ports. -/
theorem pathHeadWeight_inl (port) (σ) :
    pathHeadWeight lab π seed coins hardwired₀ X (.inl port) σ = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact diagonalMass_empty σ

open scoped Classical in
/-- **The head weight covers the paths**: at the head call of the path of a batch input, the
head weight is at least the weights of the path's pulled-back sets. -/
theorem sum_potential_pathSet_le_pathHeadWeight (D D' : Set ValuePosition) (input : HashInput)
    (hin : input ∈ (coinSeeded seed coins).batchInputs D D')
    (head : ProgramPort RateBits CapacityBits) (rest : List (ProgramPort RateBits CapacityBits))
    (hpath : idealPorts π coins input = head :: rest)
    (τ : Matrix (HardwiredSpec.In (.inr head) ×
        (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (HardwiredSpec.In (.inr head) ×
        (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ) (hτ : τ.PosSemidef) :
    ∑ i ∈ Finset.range (head :: rest).length,
        potential (hardwiredProjector (pathSet X (head :: rest) i)) τ ≤
      pathHeadWeight lab π seed coins hardwired₀ X (.inr head) τ := by
  obtain ⟨rest', hrest'⟩ := idealPorts_eq_cons π coins input
  have hlen := length_idealPorts_le π coins input
  rw [hpath] at hrest' hlen
  obtain ⟨rfl, -⟩ := List.cons.inj hrest'
  calc ∑ i ∈ Finset.range (_ :: rest).length,
        potential (hardwiredProjector (pathSet X (_ :: rest) i)) τ
      = ∑ i ∈ Finset.range (_ :: rest).length,
          diagonalMass {q : Unit × HardwiredRegister RateBits CapacityBits Unit |
            q.2 ∈ pathSet X (_ :: rest) i} τ :=
        Finset.sum_congr rfl fun i _ ↦ potential_hardwiredProjector_eq _ hτ
    _ ≤ ∑ i ∈ Finset.range (3 * maxRounds),
          diagonalMass {q : Unit × HardwiredRegister RateBits CapacityBits Unit |
            q.2 ∈ pathSet X (_ :: rest) i} τ :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hlen)
    _ ≤ ∑ i ∈ Finset.range (3 * maxRounds),
          diagonalMass (headFamily (fun b ↦ pathHeadSet lab π seed coins X i (lab b))
            (.inr (.programCapacityKeyIn (headBlock input)
              (coins ⟨.capacityKeyIn, coinIndexOf input 0 (Nat.succ_pos _)⟩)))) τ :=
        Finset.sum_le_sum fun i _ ↦ diagonalMass_mono
          (fun q hq ↦ show q.2 ∈ pathHeadSet lab π seed coins X i (lab (headBlock input)) from
            ⟨D, D', input, hin, rfl, by rw [hpath]; exact hq⟩) τ
    _ = _ := (Fin.sum_univ_eq_sum_range (fun i ↦
          diagonalMass (headFamily (fun b ↦ pathHeadSet lab π seed coins X i (lab b))
            (.inr (.programCapacityKeyIn (headBlock input)
              (coins ⟨.capacityKeyIn, coinIndexOf input 0 (Nat.succ_pos _)⟩)))) τ) _).symm

open scoped Classical in
/-- **The program flips of the ideal game's outcome by the head families**: for weights
vanishing at the sponge and read ports and charging each program call at most the weight of a
set `X port`, the total weight of the outcome of the ideal game is at most the sum over the
positions `i < 3 · maxRounds` of the total weights of the head families of the head sets
(`totalWeight_hardwiredGameOutcome_le`, `sum_potential_pathSet_le_pathHeadWeight`). -/
theorem totalWeight_le_sum_headFamily
    (w : ∀ port : HardwiredSpec.Port, Matrix (HardwiredSpec.In port ×
      (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) (HardwiredSpec.In port ×
        (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ → ℝ≥0∞)
    (hw : ∀ port σ, σ.PosSemidef → w (.inr port) σ ≤ potential (hardwiredProjector (X port)) σ)
    (hw₀ : ∀ port σ, w (.inl port) σ = 0)
    (A : SchemeAdversary)
    {ρ : Matrix (QReg.of Unit × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D)
      (QReg.of Unit × (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).D) ℂ}
    (hρ : ρ.PosSemidef) :
    (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments w
        (hardwiredGameOutcome (coinData π seed coins) A) ρ ≤
      ∑ i : Fin (3 * maxRounds),
        (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()).totalWeight .instruments
          (fun port ↦
            diagonalMass (headFamily (fun b ↦ pathHeadSet lab π seed coins X i (lab b)) port))
          (hardwiredGameOutcome (coinData π seed coins) A) ρ := by
  refine (totalWeight_hardwiredGameOutcome_le π seed coins hardwired₀ w
    (pathHeadWeight lab π seed coins hardwired₀ X) X hw ?_
    (fun D D' input hin head rest hpath τ hτ ↦
      sum_potential_pathSet_le_pathHeadWeight lab π seed coins hardwired₀ X D D' input hin head rest
        hpath τ hτ) A hρ).trans (le_of_eq ?_)
  · rintro (port | port) hport σ
    · rw [hw₀, pathHeadWeight_inl]
    · exact absurd hport (by simp)
  · have hsum := queryWeight_fintype_sum
      (spongeHardwiredRuntime RateBits CapacityBits hardwired₀ ()) .instruments
      (fun (i : Fin (3 * maxRounds)) port ↦
        diagonalMass (headFamily (fun b ↦ pathHeadSet lab π seed coins X i (lab b)) port))
      (hardwiredGameOutcome (coinData π seed coins) A) ρ
    unfold QuantumRuntime.totalWeight pathHeadWeight
    rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    exact tsum_congr hsum

end game

end leanSphincs.Quantum
