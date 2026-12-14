module

public import Quantum.WinClassification
public import Quantum.IdealSplit

@[expose] public section

/-!
# The classified outcomes of a win outside `H`

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e), decided in
`quantum-security/OPEN-DECISIONS.md` §2). The classification of a win outside `H`
(`classification_of_mem_winValuedSet`, `Quantum/WinClassification.lean`) concludes a condition on
the game's *outcome* alone (the forgery, and the verifier's read log through the coin view) and
the coins: it does not look at the final state. So the mass of a win outside `H` is at most the
law of the outcomes satisfying it, an event of the outcome that the purification does not see.

* **Generic** (`finalMass_leaf_eq_evalDistMap`): the final mass of a condition on the leaf alone
  is the law of the run's observation at that condition.
* `ClassifiedOutcome π seed coins o`: the classification's disjunction at the coin view of the
  read log of the outcome `o`, with the SHAKE256 table of the coins: a canonical opening, a tree
  hit, or a landed index with a WOTS+C or FORS exception.
* `classifiedOutcome_of_mem_winValuedSet`: a final state of a win outside `H` with ideal values
  and read states has a classified outcome, under the non-head condition and with distinct cells
  in the ideal history.
* **The bound** (`winFreeMass_le_classified`): under the same conditions on the coins,
  `winFreeMass` is at most the final mass of the classified outcomes, that is the law of the
  outcome at `ClassifiedOutcome` (`winFreeMass_le_evalDistMap_classified`).

**Status.** The classified outcomes are stated at the coin view; reading their cases as events
of the final databases with targets read off the coins, and bounding those, are later parts. No
security theorem is proved here.
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## The final mass of a condition on the leaf -/

section generic

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {W : QReg → Type w} {A : QReg}

/-- **The final mass of a condition on the leaf is the law of the observation**: the states at
the leaves `p` with `g p ∈ s` carry the whole trace of their branch. -/
theorem finalMass_leaf_eq_evalDistMap {γ : Type*} [MeasurableSpace γ] (x : QuantumComp L spec W A)
    (ρ : SubState A) (g : (Σ u, W u) → γ) {s : Set γ} (hs : MeasurableSet s) :
    finalMass R I x (ρ.matrix ⊗ₖ R.init.matrix) (fun p ↦ {_a | g p ∈ s}) =
      R.evalDistMap I x ρ g s := by
  classical
  rw [R.evalDistMap_apply I x ρ g hs]
  unfold finalMass
  refine tsum_congr fun p ↦ ?_
  have hσ : (ρ.matrix ⊗ₖ R.init.matrix).PosSemidef := (ρ.prod R.init).posSemidef
  by_cases hp : g p ∈ s
  · simp only [hp, Set.ofPred_true, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [matrix_jointPost, ← ofReal_trace_re_eq_diagonalMass_univ _
      ((R.run I x).posSemidef_branch_apply p hσ)]
  · simp only [hp, Set.ofPred_false, not_false_eq_true, Set.indicator_of_notMem, mul_zero]
    exact diagonalMass_empty _

end generic

/-! ## The classified outcomes -/

section game

open SufCma Security.SignatureWitness Concrete

variable [Params] (π : Equiv.Perm SpongeState) (seed : MasterSeed)

/-- **The classified outcomes**: at the coin view of the outcome's read log, with the SHAKE256
table of the coins, the forgery is a canonical opening, a tree hit, or a landed index with a
WOTS+C or FORS exception. -/
def ClassifiedOutcome (coins : Coins) (o : OutcomeValue) : Prop :=
  letI : ShakeTable := coinShakeTable coins
  (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter (coinView π coins o.2.2.1)
        (coinData π seed coins).publicKey.parameter seed
        (index (coinView π coins o.2.2.1) (coinData π seed coins).publicKey o.1.1.1 o.1.1.2) lay =
          some (counter lay)) ∧
      CanonicalOpening (coinView π coins o.2.2.1) (coinData π seed coins).publicKey seed
        o.1.1.1 o.1.1.2 counter
        (chosenWord (coinView π coins o.2.2.1) (coinData π seed coins).publicKey.parameter
          seed (index (coinView π coins o.2.2.1) (coinData π seed coins).publicKey
            o.1.1.1 o.1.1.2))) ∨
    (∃ j, j < numLayers ∧ TreeHit (coinView π coins o.2.2.1)
      (coinData π seed coins).publicKey seed o.1.1.1 o.1.1.2 j) ∨
    (Landed (index (coinView π coins o.2.2.1) (coinData π seed coins).publicKey
        o.1.1.1 o.1.1.2) ∧
      ((∃ lay, WotsException (coinView π coins o.2.2.1) (coinData π seed coins).publicKey
          seed o.1.1.1 o.1.1.2 lay) ∨
        ForsException (coinView π coins o.2.2.1) (coinData π seed coins).publicKey seed
          o.1.1.1 o.1.1.2))

variable {π seed}

/-- **A win outside `H` has a classified outcome**, at a final state with ideal values and read
states, under the non-head condition and with distinct cells in the ideal history. -/
theorem classifiedOutcome_of_mem_winValuedSet {coins : Coins} (hb : 0 < keptHeight topLayer)
    (hgood : GoodNonHeads π coins) (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winValuedSet π seed coins p) : ClassifiedOutcome π seed coins p.2.2 :=
  classification_of_mem_winValuedSet π (inst := coinShakeTable coins) rfl hb hgood hnodup ha

variable (π seed) (A : SchemeAdversary)

/-- **The mass of a win outside `H` is at most the final mass of the classified outcomes**, under
the non-head condition and with distinct cells in the ideal history. -/
theorem winFreeMass_le_classified {coins : Coins} (hb : 0 < keptHeight topLayer)
    (hgood : GoodNonHeads π coins) (hnodup : (History.cells (idealHistory π seed coins)).Nodup) :
    winFreeMass π seed A coins ≤
      finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
        (fun p ↦ {_a | ClassifiedOutcome π seed coins p.2.2}) := by
  rw [winFreeMass_eq_valued]
  unfold finalMass
  refine tsum_le_tsum fun p ↦ diagonalMass_mono (S := winValuedSet π seed coins p)
    (T := {_a | ClassifiedOutcome π seed coins p.2.2}) (fun a ha ↦ ?_) _
  exact classifiedOutcome_of_mem_winValuedSet hb hgood hnodup ha

/-- **The mass of a win outside `H` is at most the law of the classified outcomes**, under the
non-head condition and with distinct cells in the ideal history: an event of the outcome alone. -/
theorem winFreeMass_le_evalDistMap_classified [MeasurableSpace OutcomeValue] {coins : Coins}
    (hmeas : MeasurableSet {o | ClassifiedOutcome π seed coins o})
    (hb : 0 < keptHeight topLayer) (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup) :
    winFreeMass π seed A coins ≤
      (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()).evalDistMap .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) (SubState.basis ()) (fun p ↦ p.2.2)
        {o | ClassifiedOutcome π seed coins o} := by
  have h := finalMass_leaf_eq_evalDistMap (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
    (hardwiredGameOutcome (coinData π seed coins) A) (SubState.basis ()) (fun p ↦ p.2.2) hmeas
  simp only [Set.mem_ofPred_eq] at h
  rw [← h]
  exact winFreeMass_le_classified π seed A hb hgood hnodup

end game

end leanSphincs.Quantum

end
