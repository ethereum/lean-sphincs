module

public import Quantum.PoolTargets

@[expose] public section

/-!
# The single hits of a win outside `H` on the verifier's read log

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e); the route of
`quantum-security/OPEN-DECISIONS.md` §2). A classified outcome is a hit on the coins' restricted
targets in the verifier's trace at the coin view of its read log, the canonical opening, or a
paired WOTS+C case (`classifiedOutcome_cases_pool`, `Quantum/PoolTargets.lean`). On the
verifier's trace the coin view is the union view of the log at the final states of a win outside
`H` (`coinView_eq_of_mem_verifierTrace`), and the log determines the trace, so the hit is a
condition on the read log alone:

* `TraceAgrees`, `TraceDetermined`: on the verifier's trace the coin view is the union view of
  the read log, and the log determines every input of the trace; both hold at the final states
  of a win outside `H` with ideal values and read states (`traceAgrees_of_mem_winValuedSet`,
  `traceDetermined_of_mem_winValuedSet`).
* `LogHit`: an input of the verifier's trace, determined by the read log, whose union-view hash
  value is the coins' restricted target at it (`poolTargets` of the coin hash).
* `LogCase`: a log hit, the canonical opening, or a landed index with a paired WOTS+C case; a
  classified outcome on whose trace the views agree and which the log determines is one
  (`logCase_of_classified`), so `winFreeMass` is at most the law of `LogCase`
  (`winFreeMass_le_logCase`, `winFreeMass_le_evalDistMap_logCase`).

**Status.** Deterministic, and the mass transfer of `Quantum/WinOutcome.lean`. Reading a log hit
as an event of the final databases (the per-tail target, the read error) is a later part. No
security bound is proved here.
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime
open SufCma Security.SignatureWitness

variable [Params] (π : Equiv.Perm SpongeState) (seed : MasterSeed)

/-! ## The events of the outcome -/

/-- **On the verifier's trace the coin view is the union view of the read log.** -/
def TraceAgrees (coins : Coins) (o : OutcomeValue) : Prop :=
  ∀ t ∈ verifierTrace π (coinData π seed coins).publicKey o,
    coinView π coins o.2.2.1 t = unionKeccak π o.2.2.1.toSpongeDatabases t

/-- **The read log determines every input of the verifier's trace.** -/
def TraceDetermined (coins : Coins) (o : OutcomeValue) : Prop :=
  ∀ t ∈ verifierTrace π (coinData π seed coins).publicKey o,
    Determines π o.2.2.1.toSpongeDatabases t

/-- **A hit on the coins' restricted targets in the verifier's trace, read off the log**: an input
of the trace, determined by the log, whose union-view hash value is the coins' target at it. -/
def LogHit (coins : Coins) (o : OutcomeValue) : Prop :=
  letI : ShakeTable := coinShakeTable coins
  ∃ input ∈ verifierTrace π (coinData π seed coins).publicKey o,
    Determines π o.2.2.1.toSpongeDatabases input ∧
    truncateHash (unionKeccak π o.2.2.1.toSpongeDatabases input).run ∈
      poolTargets (coinSeeded seed coins).keccakAnswer seed (coinData π seed coins).publicKey
        input

/-- **The cases of a win outside `H` on its outcome**: a log hit, the canonical opening at the
coin view, or a landed index with a paired WOTS+C case at the coin view. -/
def LogCase (coins : Coins) (o : OutcomeValue) : Prop :=
  letI : ShakeTable := coinShakeTable coins
  LogHit π seed coins o ∨
    (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter (coinView π coins o.2.2.1)
        (coinData π seed coins).publicKey.parameter seed
        (index (coinView π coins o.2.2.1) (coinData π seed coins).publicKey o.1.1.1 o.1.1.2)
          lay = some (counter lay)) ∧
      CanonicalOpening (coinView π coins o.2.2.1) (coinData π seed coins).publicKey seed
        o.1.1.1 o.1.1.2 counter
        (chosenWord (coinView π coins o.2.2.1) (coinData π seed coins).publicKey.parameter seed
          (index (coinView π coins o.2.2.1) (coinData π seed coins).publicKey o.1.1.1
            o.1.1.2))) ∨
    (Landed (index (coinView π coins o.2.2.1) (coinData π seed coins).publicKey o.1.1.1
        o.1.1.2) ∧
      ∃ lay, PairedWots (coinView π coins o.2.2.1) (coinData π seed coins).publicKey seed
        o.1.1.1 o.1.1.2 lay)

variable {π seed}

/-- **A classified outcome on whose trace the views agree and which the log determines is one of
the cases.** -/
theorem logCase_of_classified {coins : Coins} {o : OutcomeValue}
    (h : ClassifiedOutcome π seed coins o) (hagree : TraceAgrees π seed coins o)
    (hdet : TraceDetermined π seed coins o) : LogCase π seed coins o := by
  let _ : ShakeTable := coinShakeTable coins
  rcases classifiedOutcome_cases_pool π seed coins h with ⟨input, hin, hout⟩ | hcanon | hpaired
  · have hqueries : queries (coinView π coins o.2.2.1)
        (Concrete.verify (coinData π seed coins).publicKey o.1.1.1 o.1.1.2 :
          OracleComp HashSpec Bool) = verifierTrace π (coinData π seed coins).publicKey o :=
      queries_eq_of_forall_mem_queries _ _ _ hagree
    rw [Security.SignatureWitness.trace, queriedInputs_eq_queries, hqueries] at hin
    refine Or.inl ⟨input, hin, hdet input hin, ?_⟩
    rw [← hagree input hin]
    exact hout
  · exact Or.inr (Or.inl hcanon)
  · exact Or.inr (Or.inr hpaired)

/-! ## At the final states of a win outside `H` -/

/-- On the verifier's trace the views agree at a final state of a win outside `H` with ideal
values and read states. -/
theorem traceAgrees_of_mem_winValuedSet {coins : Coins} (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winValuedSet π seed coins p) : TraceAgrees π seed coins p.2.2 :=
  fun _ ht ↦ coinView_eq_of_mem_verifierTrace π hgood hnodup ha ht

/-- The read log determines the verifier's trace at a final state of a win outside `H` with
ideal values and read states. -/
theorem traceDetermined_of_mem_winValuedSet {coins : Coins}
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winValuedSet π seed coins p) : TraceDetermined π seed coins p.2.2 :=
  fun t ht ↦ ha.2.1.2.2.2.1 t ht

/-- **A win outside `H` with ideal values and read states is one of the cases.** -/
theorem logCase_of_mem_winValuedSet {coins : Coins} (hb : 0 < keptHeight topLayer)
    (hgood : GoodNonHeads π coins) (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winValuedSet π seed coins p) : LogCase π seed coins p.2.2 :=
  logCase_of_classified (classifiedOutcome_of_mem_winValuedSet hb hgood hnodup ha)
    (traceAgrees_of_mem_winValuedSet hgood hnodup ha) (traceDetermined_of_mem_winValuedSet ha)

variable (π seed) (A : SchemeAdversary)

/-- **The mass of a win outside `H` is at most the final mass of the cases**, under the non-head
condition and with distinct cells in the ideal history. -/
theorem winFreeMass_le_logCase {coins : Coins} (hb : 0 < keptHeight topLayer)
    (hgood : GoodNonHeads π coins) (hnodup : (History.cells (idealHistory π seed coins)).Nodup) :
    winFreeMass π seed A coins ≤
      finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
        (fun p ↦ {_a | LogCase π seed coins p.2.2}) := by
  rw [winFreeMass_eq_valued]
  unfold finalMass
  refine tsum_le_tsum fun p ↦ diagonalMass_mono (S := winValuedSet π seed coins p)
    (T := {_a | LogCase π seed coins p.2.2}) (fun a ha ↦ ?_) _
  exact logCase_of_mem_winValuedSet hb hgood hnodup ha

/-- **The mass of a win outside `H` is at most the law of the cases**, an event of the outcome
alone, under the non-head condition and with distinct cells in the ideal history. -/
theorem winFreeMass_le_evalDistMap_logCase [MeasurableSpace OutcomeValue] {coins : Coins}
    (hmeas : MeasurableSet {o | LogCase π seed coins o})
    (hb : 0 < keptHeight topLayer) (hgood : GoodNonHeads π coins)
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup) :
    winFreeMass π seed A coins ≤
      (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()).evalDistMap .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) (SubState.basis ()) (fun p ↦ p.2.2)
        {o | LogCase π seed coins o} := by
  have h := finalMass_leaf_eq_evalDistMap (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
    (hardwiredGameOutcome (coinData π seed coins) A) (SubState.basis ()) (fun p ↦ p.2.2) hmeas
  simp only [Set.mem_ofPred_eq] at h
  rw [← h]
  exact winFreeMass_le_logCase π seed A hb hgood hnodup

end leanSphincs.Quantum

end
