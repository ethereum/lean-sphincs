module

public import Quantum.LogHits
public import Quantum.OffPathMass

@[expose] public section

/-!
# A win outside `H` split into a bad read log, `OffPath` and the other cases

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e); the route of
`quantum-security/OPEN-DECISIONS.md` §2). A win outside `H` is a log hit, the canonical opening
or a paired WOTS+C case (`winFreeMass_le_logCase`, `Quantum/LogHits.lean`). A log hit puts every
database the read log extends into `TargetBad`, or the read log is `OffPath`
(`Quantum/OffPathTails.lean`), whose mass is bounded (`Quantum/OffPathMass.lean`). This file
splits the mass of a win outside `H` at the final states accordingly:

* `logHit_cases`: a log hit puts every database the read log extends into `TargetBad` of the
  per-tail target, or the read log is `OffPath` for an input of the trace. The case split does
  not depend on the database.
* `logBadSet`: the final states of a win outside `H` with ideal values and an agreeing read log
  at which every database the read log extends is in `TargetBad`; `OtherCase`: the canonical
  opening or a paired WOTS+C case without a log hit, an event of the outcome.
* `winFreeMass_le_split`: the mass of a win outside `H` is at most the mass of `logBadSet`, the
  mass of `OffPath` and the mass of `OtherCase`, under the non-head condition and distinct cells
  in the ideal history; `winFreeMass_le_split_valued` keeps the third mass on the win outside
  `H` (`otherValuedSet`), which the reduction of the canonical opening to coverage needs.

**Status.** Deterministic, and the subadditivity of the final mass. The read error (the final
hardwired union extends the read log) and the event bound of `TargetBad` are later parts. No
security bound is proved here.
-/

open Matrix
open scoped ENNReal

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime
open SufCma

variable [Params] (π : Equiv.Perm SpongeState) (seed : MasterSeed)

/-! ## The cases of a log hit -/

/-- **The read log puts every database it extends into `TargetBad`** of the per-tail target. -/
def LogBad (coins : Coins) (o : OutcomeValue) : Prop :=
  ∀ databases : SpongeDatabases RateBits CapacityBits,
    ExtendsAll databases o.2.2.1.toSpongeDatabases →
      databases ∈ TargetBad π rateDigest (coinTailTarget π seed coins)

/-- **The cases other than a log hit**: the canonical opening or a paired WOTS+C case, without a
log hit. -/
def OtherCase (coins : Coins) (o : OutcomeValue) : Prop :=
  LogCase π seed coins o ∧ ¬ LogHit π seed coins o

variable {π seed}

/-- **A log hit puts every database the read log extends into `TargetBad`, or the read log is
`OffPath` for an input of the trace.** -/
theorem logHit_cases {coins : Coins} {o : OutcomeValue} (h : LogHit π seed coins o) :
    LogBad π seed coins o ∨
      ∃ hit ∈ verifierTrace π (coinData π seed coins).publicKey o,
        OffPath π coins o.2.2.1.toSpongeDatabases hit := by
  obtain ⟨input, hin, hdet, htarget⟩ := h
  by_cases hhonest : databaseTail π o.2.2.1.toSpongeDatabases (blocks Keccak.padFirst input) ∈
      honestTails coins
  · exact Or.inr ⟨input, hin, offPath_of_mem_honestTails hdet htarget hhonest⟩
  · exact Or.inl fun databases hext ↦
      mem_targetBad_of_logHit_of_extendsAll hext hdet htarget hhonest

/-! ## The split of the mass -/

variable (π seed)

/-- **The final states of a bad read log**: a win outside `H` with ideal values and an agreeing
read log, at which every database the read log extends is in `TargetBad`. -/
def logBadSet (coins : Coins) (p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u) :
    Set (p.1 × PurifiedState) :=
  {a | a ∈ winValuedSet π seed coins p ∧ LogBad π seed coins p.2.2}

variable (A : SchemeAdversary)

/-- **The mass of a win outside `H` is at most the masses of a bad read log, of `OffPath` and of
the other cases**, under the non-head condition and with distinct cells in the ideal history. -/
theorem winFreeMass_le_split {coins : Coins} (hb : 0 < keptHeight topLayer)
    (hgood : GoodNonHeads π coins) (hnodup : (History.cells (idealHistory π seed coins)).Nodup) :
    winFreeMass π seed A coins ≤
      finalMass (purifiedHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
          (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (logBadSet π seed coins) +
        offPathMass π seed A coins +
        finalMass (purifiedHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
          (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
          (fun p ↦ {_a | OtherCase π seed coins p.2.2}) := by
  rw [winFreeMass_eq_valued]
  unfold offPathMass finalMass
  rw [← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun p ↦ ?_
  have hsub : winValuedSet π seed coins p ⊆
      logBadSet π seed coins p ∪ offPathSet π seed coins p ∪
        {_a | OtherCase π seed coins p.2.2} := by
    intro a ha
    have hcase := logCase_of_mem_winValuedSet hb hgood hnodup ha
    by_cases hhit : LogHit π seed coins p.2.2
    · rcases logHit_cases hhit with hbad | hoff
      · exact Or.inl (Or.inl ⟨ha, hbad⟩)
      · exact Or.inl (Or.inr ⟨hgood, hnodup, ha, hoff⟩)
    · exact Or.inr ⟨hcase, hhit⟩
  refine (diagonalMass_mono hsub _).trans ?_
  refine (diagonalMass_union_le _ _ _).trans ?_
  gcongr
  exact diagonalMass_union_le _ _ _

/-- **The final states of the other cases outside `H`**: a win outside `H` with ideal values and
an agreeing read log, in the canonical opening or a paired WOTS+C case without a log hit. This
keeps what the reduction of the canonical opening to coverage needs: outside `H`, every FORS
secret the forgery opens is disclosed. -/
def otherValuedSet (coins : Coins) (p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u) :
    Set (p.1 × PurifiedState) :=
  {a | a ∈ winValuedSet π seed coins p ∧ OtherCase π seed coins p.2.2}

/-- **The split with the other cases kept outside `H`**: as `winFreeMass_le_split`, with the
third mass on `otherValuedSet`, which is below the mass of `OtherCase` alone. -/
theorem winFreeMass_le_split_valued {coins : Coins} (hb : 0 < keptHeight topLayer)
    (hgood : GoodNonHeads π coins) (hnodup : (History.cells (idealHistory π seed coins)).Nodup) :
    winFreeMass π seed A coins ≤
      finalMass (purifiedHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
          (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (logBadSet π seed coins) +
        offPathMass π seed A coins +
        finalMass (purifiedHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
          (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
          (otherValuedSet π seed coins) := by
  rw [winFreeMass_eq_valued]
  unfold offPathMass finalMass
  rw [← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun p ↦ ?_
  have hsub : winValuedSet π seed coins p ⊆
      logBadSet π seed coins p ∪ offPathSet π seed coins p ∪ otherValuedSet π seed coins p := by
    intro a ha
    have hcase := logCase_of_mem_winValuedSet hb hgood hnodup ha
    by_cases hhit : LogHit π seed coins p.2.2
    · rcases logHit_cases hhit with hbad | hoff
      · exact Or.inl (Or.inl ⟨ha, hbad⟩)
      · exact Or.inl (Or.inr ⟨hgood, hnodup, ha, hoff⟩)
    · exact Or.inr ⟨ha, hcase, hhit⟩
  refine (diagonalMass_mono hsub _).trans ?_
  refine (diagonalMass_union_le _ _ _).trans ?_
  gcongr
  exact diagonalMass_union_le _ _ _

end leanSphincs.Quantum

end
