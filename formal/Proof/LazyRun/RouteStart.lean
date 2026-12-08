module

public import Proof.LazyRun.Expose
public import Proof.LazyRun.PreparedRun

@[expose] public section

/-! The routes of the final bound start from the seed-free win of an internalized adversary: the stopped
prepared experiment from exposed knowledge. The small route exposes the chain values at and above every
prepared word, the large and heavy routes expose the value of every FORS leaf. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params]

open HiddenReveal HiddenCost Eager Short Concrete
open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce HiddenGraph Internalize GraphView

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

set_option maxRecDepth 100000 in
theorem seedFree_le_exposeP (adversary : Adversary) (q : Nat) :
    Pr{let x ← seedFreeExperiment (internalize adversary) q}[Win x] ≤
      Pr{let x ← (do
        let keyOutput ← $ᵗ HashOutput
        let fixed ← $ᵗ HiddenGraph.Table
        let highs ← $ᵗ CoordinateHighs
        let remaining ← $ᵗ RemainingOutputs
        let prepared ← preparation keyOutput fixed highs remaining
        let known ← exposeR (aboveList prepared.1)
          (knownOf fixed)
        HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
          (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
            (sampleData keyOutput fixed highs remaining))))
          known prepared.2)}[(HiddenReveal.StopOr RichWin) x] := by
  refine (seedFree_le_expose (internalize adversary) q Win
    (fun keyOutput fixed highs remaining outsideTable =>
      aboveList
        (resultsOf (truncateHash keyOutput) (keyMessages (sampleData keyOutput fixed highs remaining))
          (outsideFn (splitMaterial keyOutput highs remaining fixed)
            (splitAnswers highs remaining fixed) outsideTable)))).trans (le_of_eq ?_)
  refine probEvent_bind_congr₂ _ _ _ _ _ fun keyOutput => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun fixed => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun highs => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun remaining => ?_
  have hshort : OnlyShort (HiddenCost.erase (HiddenCost.trace
      (sampleProgram (internalize adversary) q keyOutput fixed highs remaining))) :=
    OnlyC.erase (OnlyC.trace (OnlyC.cap (OnlyC.costGame (truncateHash keyOutput)
      (GraphView.publicData (labelsOf (splitMaterial keyOutput highs remaining fixed)
        (splitAnswers highs remaining fixed))) adversary) q))
  unfold outsideFn
  rw [(evalDist_expose_prep (sampleModel keyOutput highs remaining) _ (truncateHash keyOutput)
      (keyMessages (sampleData keyOutput fixed highs remaining))
      (fun key => shortMessage_keyMessage _ _ _ _) _ hshort _
      (aboveList)).prEvent_eq]
  refine probEvent_bind_congr₂ _ _ _ _ _ fun prepared => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun known => ?_
  rw [probEvent_stopOr_map]
  unfold HiddenOutside.stoppedExperiment
  refine probEvent_bind_congr₂ _ _ _ _ _ fun table => ?_
  have hprog : sampleProgram (internalize adversary) q keyOutput fixed highs remaining =
      (fun result => Option.map outcomeWins result.1) <$> richProgram (internalize adversary) q
        (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining) :=
    cap_costGame_eq _ _ _ _
  rw [hprog, trace_map, erase_map, outside_stopped_map, probEvent_stopOr_map]
  have hevent : (HiddenReveal.StopOr ((Win ∘ Prod.fst) ∘ fun result :
      ((Option Outcome × List HiddenGraph.Coordinate) × List (Entry HashInput)) × QueryCache HashSpec =>
        ((Option.map outcomeWins result.1.1.1, result.1.2), result.2))) =
      HiddenReveal.StopOr RichWin := by
    funext result
    rcases result with _ | ⟨⟨⟨outcome, reveals⟩, entries⟩, cache⟩
    · rfl
    · rcases outcome with _ | value <;> simp [HiddenReveal.StopOr, Win, RichWin]
  rw [hevent]

/-! ### The values of the FORS leaves -/

/-- The value coordinate of every FORS leaf. -/
noncomputable def forsValueList : List Coordinate :=
  (Finset.univ.filter fun c : Coordinate => ∃ index κ leaf, c = .fors index κ leaf 1).toList

theorem mem_forsValueList {c : Coordinate} :
    c ∈ forsValueList ↔ ∃ index κ leaf, c = .fors index κ leaf 1 := by
  simp [forsValueList]

section ExposeAll

variable {ι : Type}
noncomputable local instance exposeAllDecEq : DecidableEq ι := Classical.decEq _

/-- Exposing a list keeps what was known, and knows exactly what was known and the list. -/
theorem exposeR_known_all :
    ∀ (cs : List ι) (known k : HiddenReveal.Knowledge ι), k ∈ support (exposeR cs known) →
      (∀ c v, known c = some v → k c = some v) ∧ (∀ c, k c ≠ none ↔ known c ≠ none ∨ c ∈ cs)
  | [], known, k, hk => by
      rw [exposeR, support_pure, Set.mem_singleton_iff] at hk
      subst hk
      exact ⟨fun _ _ h => h, fun c => by simp⟩
  | c :: cs, known, k, hk => by
      rw [exposeR, mem_support_bind_iff] at hk
      obtain ⟨r, hr, hk⟩ := hk
      obtain ⟨h1, h2⟩ := exposeR_known_all cs r.2 k hk
      cases hc : known c with
      | none =>
          rw [QueryImpl.withCaching_run_none _ hc, support_map] at hr
          obtain ⟨value, _, rfl⟩ := hr
          have hne : ∀ c', c' ≠ c → (known.cacheQuery c value) c' = known c' :=
            fun c' h => QueryCache.cacheQuery_of_ne _ _ h
          refine ⟨fun c' v hv => h1 c' v ?_, fun c' => ?_⟩
          · have hcc : c' ≠ c := by
              rintro rfl
              rw [hv] at hc
              cases hc
            rw [hne c' hcc]
            exact hv
          · rw [h2 c', List.mem_cons]
            by_cases hcc : c' = c
            · subst hcc
              simp
            · rw [hne c' hcc]
              simp [hcc]
      | some value =>
          rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hr
          subst hr
          refine ⟨h1, fun c' => ?_⟩
          rw [h2 c', List.mem_cons]
          by_cases hcc : c' = c
          · subst hcc
            simp [hc]
          · simp [hcc]

end ExposeAll

theorem knownOf_ne_none_iff (fixed : HiddenGraph.Table) (c : Coordinate) :
    knownOf fixed c ≠ none ↔ KnownCoordinate c := by
  simp only [knownOf, QueryCache.ofFn_apply]
  by_cases h : KnownCoordinate c <;> simp [h]

/-- The knowledge of the large and heavy routes: the fixed knowledge is kept, and the known coordinates
are the fixed ones and the values of the FORS leaves. -/
theorem exposeV_known_support (fixed : HiddenGraph.Table) (k : HiddenReveal.Knowledge Coordinate)
    (hk : k ∈ support (exposeR forsValueList (knownOf fixed))) :
    (∀ c v, knownOf fixed c = some v → k c = some v) ∧
      (∀ c, k c ≠ none ↔ KnownCoordinate c ∨ ∃ index κ leaf, c = .fors index κ leaf 1) := by
  obtain ⟨h1, h2⟩ := exposeR_known_all _ _ k hk
  refine ⟨h1, fun c => ?_⟩
  rw [h2 c, knownOf_ne_none_iff, mem_forsValueList]

/-- The value of every FORS leaf is known. -/
theorem exposeV_value_known (fixed : HiddenGraph.Table) (k : HiddenReveal.Knowledge Coordinate)
    (hk : k ∈ support (exposeR forsValueList (knownOf fixed))) (index : Index) (κ : FTree) (leaf : FLeaf) :
    k (.fors index κ leaf 1) ≠ none :=
  ((exposeV_known_support fixed k hk).2 _).mpr (Or.inr ⟨index, κ, leaf, rfl⟩)

/-- The form read by the classification: a known coordinate is fixed or the value of a FORS leaf. -/
theorem exposeV_known_cases (fixed : HiddenGraph.Table) (k : HiddenReveal.Knowledge Coordinate)
    (hk : k ∈ support (exposeR forsValueList (knownOf fixed))) (c : Coordinate) (v : Digest)
    (hc : k c = some v) : KnownCoordinate c ∨ ∃ index κ leaf, c = .fors index κ leaf 1 :=
  ((exposeV_known_support fixed k hk).2 c).mp (by rw [hc]; exact Option.some_ne_none v)

set_option maxRecDepth 100000 in
/-- The stopped prepared experiment from the fixed knowledge and the value of every FORS leaf. -/
theorem seedFree_le_exposeV (adversary : Adversary) (q : Nat) :
    Pr{let x ← seedFreeExperiment (internalize adversary) q}[Win x] ≤
      Pr{let x ← (do
        let keyOutput ← $ᵗ HashOutput
        let fixed ← $ᵗ HiddenGraph.Table
        let highs ← $ᵗ CoordinateHighs
        let remaining ← $ᵗ RemainingOutputs
        let prepared ← preparation keyOutput fixed highs remaining
        let known ← exposeR forsValueList (knownOf fixed)
        HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
          (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
            (sampleData keyOutput fixed highs remaining))))
          known prepared.2)}[(HiddenReveal.StopOr RichWin) x] := by
  refine (seedFree_le_expose (internalize adversary) q Win
    (fun _ _ _ _ _ => forsValueList)).trans (le_of_eq ?_)
  refine probEvent_bind_congr₂ _ _ _ _ _ fun keyOutput => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun fixed => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun highs => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun remaining => ?_
  have hshort : OnlyShort (HiddenCost.erase (HiddenCost.trace
      (sampleProgram (internalize adversary) q keyOutput fixed highs remaining))) :=
    OnlyC.erase (OnlyC.trace (OnlyC.cap (OnlyC.costGame (truncateHash keyOutput)
      (GraphView.publicData (labelsOf (splitMaterial keyOutput highs remaining fixed)
        (splitAnswers highs remaining fixed))) adversary) q))
  unfold outsideFn
  rw [(evalDist_expose_prep (sampleModel keyOutput highs remaining) _ (truncateHash keyOutput)
      (keyMessages (sampleData keyOutput fixed highs remaining))
      (fun key => shortMessage_keyMessage _ _ _ _) _ hshort _
      (fun _ => forsValueList)).prEvent_eq]
  refine probEvent_bind_congr₂ _ _ _ _ _ fun prepared => ?_
  refine probEvent_bind_congr₂ _ _ _ _ _ fun known => ?_
  rw [probEvent_stopOr_map]
  unfold HiddenOutside.stoppedExperiment
  refine probEvent_bind_congr₂ _ _ _ _ _ fun table => ?_
  have hprog : sampleProgram (internalize adversary) q keyOutput fixed highs remaining =
      (fun result => Option.map outcomeWins result.1) <$> richProgram (internalize adversary) q
        (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining) :=
    cap_costGame_eq _ _ _ _
  rw [hprog, trace_map, erase_map, outside_stopped_map, probEvent_stopOr_map]
  have hevent : (HiddenReveal.StopOr ((Win ∘ Prod.fst) ∘ fun result :
      ((Option Outcome × List HiddenGraph.Coordinate) × List (Entry HashInput)) × QueryCache HashSpec =>
        ((Option.map outcomeWins result.1.1.1, result.1.2), result.2))) =
      HiddenReveal.StopOr RichWin := by
    funext result
    rcases result with _ | ⟨⟨⟨outcome, reveals⟩, entries⟩, cache⟩
    · rfl
    · rcases outcome with _ | value <;> simp [HiddenReveal.StopOr, Win, RichWin]
  rw [hevent]

end leanSphincs.Security.HiddenBridge

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal leanSphincs.Base.Domination
open HiddenBridge Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

/-! ### From the stopped experiment to the interpreted run, from exposed leaf values -/

theorem stopped_table_leK (hb : 0 < keptHeight topLayer) (adversary : Adversary) (q : ℕ) (hq : q < 2 ^ 256)
    (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (known : Knowledge Coordinate)
    (hknownOf : ∀ c v, knownOf fixed c = some v → known c = some v)
    (hknown : ∀ c v, known c = some v → KnownCoordinate c ∨ ∃ index κ leaf, c = .fors index κ leaf 1)
    (table : Coordinate → Digest) (hagree : Agrees known table) :
    Pr{let x ← HiddenOutside.stopped (sampleModel keyOutput highs remaining) table
        (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
          (sampleData keyOutput fixed highs remaining))))
        known prepared.2}[(HiddenReveal.StopOr RichWin) x] ≤
      Pr{let r ←
        fixedRun (sampleModel keyOutput highs remaining) table
          (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
            (sampleData keyOutput fixed highs remaining))))
          (DebtState.start prepared.2 known)}[CorrectGuess table r.2 ∨
          PairHit (sampleModel keyOutput highs remaining) table r.2 ∨
          badFor keyOutput fixed highs remaining prepared.1 table (r.1, r.2.cache)] := by
  have htable : tableExtending (knownOf fixed) table = table :=
    (agrees_iff_extending _ table).1 fun c v hc => hagree c v (hknownOf c v hc)
  refine le_trans (prEvent_mono_of_support _ _ _ fun r hr hwin => ?_)
    (stopped_le_fixedRun (sampleModel keyOutput highs remaining) table _
      (fun v => badFor keyOutput fixed highs remaining prepared.1 table v)
      (DebtState.start prepared.2 known) hagree)
  rcases r with _ | ⟨⟨⟨res, reveals⟩, entries⟩, cacheF⟩
  · trivial
  · obtain ⟨outcome, hres, hw⟩ := hwin
    simp only at hres
    subst hres
    rcases win_implies_badK hb adversary q hq keyOutput fixed highs remaining prepared hprepared table htable
      known hknown outcome reveals entries cacheF hr hw with h | h
    · exact Or.inl h
    · exact Or.inr ⟨outcome, rfl, h⟩

set_option maxRecDepth 100000 in
/-- The stopped experiment of one prepared sample is bounded by the interpreted run, from any knowledge
that keeps the fixed knowledge, holds only fixed coordinates and FORS leaf values, and holds the value of
every FORS leaf: every pair row is then exposed from the start, so no cached input is a pair hit. -/
theorem stopped_le_interpK (hb : 0 < keptHeight topLayer) (adversary : Adversary) (q : ℕ) (hq : q < 2 ^ 256)
    (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (tg : Targeting HashInput HashOutput Coordinate) (known : Knowledge Coordinate)
    (hknownOf : ∀ c v, knownOf fixed c = some v → known c = some v)
    (hknown : ∀ c v, known c = some v → KnownCoordinate c ∨ ∃ index κ leaf, c = .fors index κ leaf 1)
    (hvalues : ∀ index κ leaf, known (.fors index κ leaf 1) ≠ none) :
    Pr{let x ← HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
        (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
          (sampleData keyOutput fixed highs remaining))))
        known prepared.2}[(HiddenReveal.StopOr RichWin) x] ≤
      Pr{let x ←
        interp tg prepared.2 (sampleModel keyOutput highs remaining)
          (costGameX (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
            (internalize adversary)) q (DebtState.start prepared.2 known) >>=
          fun result => (fun table => (table, result)) <$> completion result.2.known}[CorrectGuess x.1 x.2.2 ∨
          badFor keyOutput fixed highs remaining prepared.1 x.1 (((x.2.1.1, x.2.1.2.1), x.2.1.2.2.1), x.2.2.cache)] := by
  have hrow : ∀ bytes, (sampleModel keyOutput highs remaining).pair bytes ≠ none →
      (sampleModel keyOutput highs remaining).parse bytes = none := by
    intro bytes h
    rw [sampleModel_parse]
    exact pairRow_parse _ (by rwa [sampleModel_pair] at h)
  have hstart : PairsSettled (sampleModel keyOutput highs remaining) (DebtState.start prepared.2 known) := by
    intro bytes p hpair
    have hclean : prepared.2 bytes = none :=
      prepared_not_pair keyOutput fixed highs remaining prepared hprepared bytes
        (by rw [hpair]; exact Option.some_ne_none p)
    rw [sampleModel_pair] at hpair
    obtain ⟨index, κ, nd, a, b, -, rfl⟩ := pairRow_some hpair
    exact ⟨⟨hvalues index κ _, hvalues index κ _⟩, fun hcache => absurd hclean hcache⟩
  unfold HiddenOutside.stoppedExperiment
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc _ ≤ ∑' table, Pr{let x ← completion known}[x = table] *
        Pr{let r ← (fixedRun (sampleModel keyOutput highs remaining) table
            (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
              (sampleData keyOutput fixed highs remaining))))
            (DebtState.start prepared.2 known))}[CorrectGuess table r.2 ∨
            PairHit (sampleModel keyOutput highs remaining) table r.2 ∨
            badFor keyOutput fixed highs remaining prepared.1 table (r.1, r.2.cache)] := by
        refine tsum_le_tsum fun table => ?_
        by_cases htab : table ∈ support (completion known)
        · have hag : Agrees known table := by
            unfold completion at htab
            rw [support_map] at htab
            obtain ⟨t, _, rfl⟩ := htab
            exact fun c v hc => completion_known _ c v hc t
          have := stopped_table_leK hb adversary q hq keyOutput fixed highs remaining prepared
            hprepared known hknownOf hknown table hag
          exact mul_le_mul_right this _
        · rw [(prEvent_eq_zero_of_not_mem_support _) htab, zero_mul, zero_mul]
    _ = Pr{let x ← (withTable (fun table => fixedRun (sampleModel keyOutput highs remaining) table
            (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
              (sampleData keyOutput fixed highs remaining))))
            (DebtState.start prepared.2 known)) known)}[CorrectGuess x.1 x.2.2 ∨
            PairHit (sampleModel keyOutput highs remaining) x.1 x.2.2 ∨
            badFor keyOutput fixed highs remaining prepared.1 x.1 (x.2.1, x.2.2.cache)] := by
        unfold withTable
        rw [OracleComp.prEvent_bind_eq_tsum]
        refine tsum_congr fun table => ?_
        rw [prEvent_map]
    _ = Pr{let x ← (lazyRun (sampleModel keyOutput highs remaining)
            (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
              (sampleData keyOutput fixed highs remaining))))
            (DebtState.start prepared.2 known) >>= fun result =>
              (fun table => (table, result)) <$> completion result.2.known)}[CorrectGuess x.1 x.2.2 ∨
            PairHit (sampleModel keyOutput highs remaining) x.1 x.2.2 ∨
            badFor keyOutput fixed highs remaining prepared.1 x.1 (x.2.1, x.2.2.cache)] :=
        (withTable_fixedRun _ _ _).prEvent_eq _
    _ = Pr{let x ←
          interp tg prepared.2 (sampleModel keyOutput highs remaining)
            (costGameX (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
              (internalize adversary)) q (DebtState.start prepared.2 known) >>=
            fun result => (fun table => (table, result)) <$> completion result.2.known}[CorrectGuess x.1 x.2.2 ∨
            PairHit (sampleModel keyOutput highs remaining) x.1 x.2.2 ∨
            badFor keyOutput fixed highs remaining prepared.1 x.1
              (((x.2.1.1, x.2.1.2.1), x.2.1.2.2.1), x.2.2.cache)] := by
        unfold richProgram
        rw [lazyRun_wrapped tg prepared.2]
        have hcomp : ((fun out : Run HashInput Coordinate HiddenBridge.Outcome × State =>
              (((out.1.1, out.1.2.1), out.1.2.2.1), out.2)) <$>
            interp tg prepared.2 (sampleModel keyOutput highs remaining)
              (costGameX (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
                (internalize adversary)) q (DebtState.start prepared.2 known)) >>=
              (fun result => (fun table => (table, result)) <$> completion result.2.known) =
            (fun x : (Coordinate → Digest) × (Run HashInput Coordinate HiddenBridge.Outcome × State) =>
              (x.1, (((x.2.1.1, x.2.1.2.1), x.2.1.2.2.1), x.2.2))) <$>
            (interp tg prepared.2 (sampleModel keyOutput highs remaining)
              (costGameX (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
                (internalize adversary)) q (DebtState.start prepared.2 known) >>=
              fun result => (fun table => (table, result)) <$> completion result.2.known) := by
          rw [bind_map_left, map_bind]
          refine bind_congr fun out => ?_
          rw [Functor.map_map]
        rw [hcomp, prEvent_map]
    _ ≤ _ := by
        -- every pair row is exposed from the start and no prepared input is a pair input: no pair hit
        refine prEvent_mono_of_support _ _ _ fun x hx h => ?_
        rw [mem_support_bind_iff] at hx
        obtain ⟨out, hout, hx⟩ := hx
        rw [support_map] at hx
        obtain ⟨table, htab, rfl⟩ := hx
        have hag : Agrees out.2.known table := by
          unfold completion at htab
          rw [support_map] at htab
          obtain ⟨t, _, rfl⟩ := htab
          exact fun c v hc => completion_known _ c v hc t
        have hsettled := interp_pairsSettled tg prepared.2 (sampleModel keyOutput highs remaining) hrow _ q
          (DebtState.start prepared.2 known) hstart out hout
        rcases h with h | h | h
        · exact Or.inl h
        · exact absurd h (not_pairHit_of_settled (sampleModel keyOutput highs remaining) out.2 hsettled table hag)
        · exact Or.inr h

set_option maxRecDepth 100000 in
/-- From the stopped experiment with the value of every FORS leaf exposed to the interpreted run. -/
theorem stopped_le_interp_exposeK (hb : 0 < keptHeight topLayer) (adversary : Adversary) (q : ℕ) (hq : q < 2 ^ 256)
    (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (tg : Targeting HashInput HashOutput Coordinate) (known : Knowledge Coordinate)
    (hk : known ∈ support (exposeR forsValueList (knownOf fixed))) :
    Pr{let x ← HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
        (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
          (sampleData keyOutput fixed highs remaining))))
        known prepared.2}[(HiddenReveal.StopOr RichWin) x] ≤
      Pr{let x ←
        interp tg prepared.2 (sampleModel keyOutput highs remaining)
          (costGameX (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
            (internalize adversary)) q (DebtState.start prepared.2 known) >>=
          fun result => (fun table => (table, result)) <$> completion result.2.known}[CorrectGuess x.1 x.2.2 ∨
          badFor keyOutput fixed highs remaining prepared.1 x.1 (((x.2.1.1, x.2.1.2.1), x.2.1.2.2.1), x.2.2.cache)] :=
  stopped_le_interpK hb adversary q hq keyOutput fixed highs remaining prepared hprepared tg known
    (exposeV_known_support fixed known hk).1 (exposeV_known_cases fixed known hk)
    (exposeV_value_known fixed known hk)

end leanSphincs.Security.ForsPotential
