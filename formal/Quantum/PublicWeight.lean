module

public import Quantum.GameSupport
public import Quantum.GameHybrid
public import Quantum.CoinTable

@[expose] public section

/-!
# The hidden weight at the public states

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), the hidden-source step. The adaptive view
lemma (`sum_queryWeight_adaptive_le`, `Quantum/AdaptiveView.lean`) asks that every input state
of a sponge or read call at a hidden cell name an undisclosed source. For the ideal game this
holds at the **public states** alone (`publicStates`, `Quantum/GameSupport.lean`: the hardwired
cells are the public cells of some transcript), and the game makes every sponge or read call at
a public state (`callsWithin_hardwiredGame`). This file restricts the hidden weight accordingly.

* The diagonal mass on a set of inputs is the mass on the inputs whose register state is in the
  support (`diagonalMass_inter_of_supportedOn`).
* **The hidden weight of the coin game is its weight at the public states**
  (`hiddenWeight_coinTable_eq_public`): under clean coins the hidden mass of the `j`-th call of
  the game against the ideal data (`coinData`, the hardwired data of the coins' table,
  `tableData_coinTable`) at any hidden cells is the diagonal mass at the hidden cells not
  hardwired, restricted to the public states of the coins' table.

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Quantum Matrix Finset
open scoped Kronecker ENNReal

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-- **The diagonal mass on a set of inputs is the mass on the inputs whose register state is in
the support.** -/
theorem diagonalMass_inter_of_supportedOn {M Z : Type} [Fintype M] [DecidableEq M]
    {q : M → Z} {S : Set Z} (C : Set M) {σ : Matrix M M ℂ} (hσ : QuerySupportedOn q S σ) :
    diagonalMass C σ = diagonalMass (C ∩ {a | q a ∈ S}) σ := by
  unfold diagonalMass
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ C
  · by_cases h0 : σ a a = 0
    · by_cases ha' : a ∈ C ∩ {a | q a ∈ S}
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha']
      · rw [Set.indicator_of_mem ha, Set.indicator_of_notMem ha', h0, Complex.zero_re,
          ENNReal.ofReal_zero]
    · have ha' : a ∈ C ∩ {a | q a ∈ S} := ⟨ha, (hσ a a h0).1⟩
      rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha']
  · rw [Set.indicator_of_notMem ha,
      Set.indicator_of_notMem fun h ↦ ha (Set.mem_of_mem_inter_left h)]

variable [Params]

section coinGame

open SufCma

variable (keys₀ : SpongeKeys RateBits CapacityBits) (π : Equiv.Perm SpongeState)
  (seed : MasterSeed) (coins : Coins) (hclean : Clean π seed coins)
include hclean

/-- **The hidden weight of the coin game is its weight at the public states.** Under clean
coins, the hidden mass of the `j`-th call of the game against the ideal data at the hidden cells
`hidden` is the diagonal mass at the hidden cells not hardwired, restricted to the public states
of the coins' table. -/
theorem hiddenWeight_coinTable_eq_public (A : SchemeAdversary)
    (hidden : HiddenCells RateBits CapacityBits) (j : ℕ) :
    hiddenWeight (coinTable keys₀ π seed coins) A hidden j =
      (programmedRuntime RateBits CapacityBits ()).queryWeight .instruments
        (fun port ↦ diagonalMass (hiddenSet hidden port ∩
          {p | p.2 ∈ publicStates (coinTable keys₀ π seed coins)}))
        (hardwiredGame (coinData π seed coins) A)
        ((SubState.basis ()).matrix ⊗ₖ (programmedRuntime RateBits CapacityBits ()).init.matrix)
        j := by
  unfold hiddenWeight
  rw [← tableData_coinTable keys₀ π seed coins hclean]
  refine queryWeight_eq_of_callsWithin .instruments (hiddenMass hidden) _
    (fun port _ σ hσ ↦ ?_) (fun port hport σ ↦ ?_)
    (callsWithin_hardwiredGame (coinTable keys₀ π seed coins) A) ?_ j
  · rw [hiddenMass_eq_diagonalMass]
    exact diagonalMass_inter_of_supportedOn _ hσ
  · rcases port with sponge | program
    · exact absurd rfl hport
    · rw [hiddenMass_eq_diagonalMass]
      show diagonalMass (hiddenSet hidden (.inr program)) σ = _
      rw [hiddenSet_program, Set.empty_inter]
  · exact querySupportedOn_kronecker_single _
      (show _ ∈ publicAt (coinTable keys₀ π seed coins) [] from (publicCells_nil _).symm)

end coinGame

end leanSphincs.Quantum
