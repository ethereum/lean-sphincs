module

public import Proof.Quantum.Chunk.Count
public import Proof.Quantum.Multi.Within
public import Proof.Quantum.Routing.Block
public import Proof.Quantum.Compat.MultiRpmSecurity
public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Games.Instances
public import Proof.Quantum.Parallel.DirectToChoice
public import Proof.Quantum.Parallel.Double
public import Proof.Quantum.Compat.Security
public import Proof.Quantum.Multi.Compile

/-!
# The game of rounds of any width

The wide game has one direct port per round width `w : ℕ`, on the register `Fin w → Slot`, and
answers a round by the coherent permutation on each of its slots (`wideOracle`). Its counted law
`wideLaw` records, on every path, the output, the number of rounds and the number of slots.

`stopWide d W a` stops the adversary `a` before more than `d` rounds or `W` slots; it restricts the
counted law to at most `d` rounds and `W` slots (`wideLaw_stopWide`, `lawOf_stopWide`).
-/

@[expose] public section

namespace leanSphincs.QuantumGame.Chunk

open _root_.Quantum IPFunctor MeasureTheory QuantumBridge
open scoped ENNReal

variable {n : ℕ}

/-! ## The wide game, for any register family -/

section wide

variable {T : ℕ → QReg}

/-- The joint law of the output, the number of rounds and the number of slots on each path. -/
noncomputable def wideLaw (O : QuantumRuntime (directSpec T)) (h : Multi.Honest n)
    (a : Multi.TaggedAdversary n T) : @Measure (Multi.GameResult n) ⊤ :=
  letI : MeasurableSpace (Multi.GameResult n) := ⊤
  (Multi.runtimeOf O fun u ↦ (h u).sign).evalDist₂ .instruments
    (countBy (Multi.charge Multi.direct) (Multi.charge work)
      (Multi.logged (a fun u ↦ (h u).pk))) (SubState.basis ())

/-- Stop before more than `d` rounds or `W` slots. -/
noncomputable def stopWide (d W : ℕ) (a : Multi.TaggedAdversary n T) :
    Multi.TaggedAdversary n T :=
  fun pk ↦ stopBy (Multi.charge Multi.direct) (Multi.charge work) d W (a pk)

theorem isChargeBound_stopWide_direct (d W : ℕ) (a : Multi.TaggedAdversary n T) (pk) :
    IFreeM.IsChargeBound (stopWide d W a pk) (Multi.charge Multi.direct) d :=
  isChargeBound_stopFrom_left (Multi.charge_onQueries _) d W (a pk)

theorem isChargeBound_stopWide_work (d W : ℕ) (a : Multi.TaggedAdversary n T) (pk) :
    IFreeM.IsChargeBound (stopWide d W a pk) (Multi.charge work) W :=
  isChargeBound_stopFrom_right (Multi.charge_onQueries _) d W (a pk)

variable (O : QuantumRuntime (directSpec T)) (h : Multi.Honest n)

/-- The output law is the image of the counted law. -/
theorem lawOf_eq_map_wideLaw (a : Multi.TaggedAdversary n T) :
    Multi.lawOf O h a = @Measure.map _ _ ⊤ ⊤ Prod.fst (wideLaw O h a) := by
  let : MeasurableSpace (Multi.Output n) := ⊤
  let : MeasurableSpace (Multi.GameResult n) := ⊤
  change ((Multi.runtimeOf O fun u ↦ (h u).sign).run₂ _
      (Multi.logged (a fun u ↦ (h u).pk))).outcomeMeasure _ =
    (((Multi.runtimeOf O fun u ↦ (h u).sign).run₂ _
      (countBy (Multi.charge Multi.direct) (Multi.charge work)
        (Multi.logged (a fun u ↦ (h u).pk)))).outcomeMeasure _).map Prod.fst
  rw [← SubInstrument.outcomeMeasure_map_eq_map measurable_from_top,
    ← QuantumRuntime.run₂_map]
  exact congrArg (fun x ↦ ((Multi.runtimeOf O fun u ↦ (h u).sign).run₂ .instruments x).outcomeMeasure _)
    (countBy_map_fst _ _ (Multi.logged (a fun u ↦ (h u).pk))).symm

/-- Stopping restricts the counted law to at most `d` rounds and `W` slots. -/
theorem wideLaw_stopWide (d W : ℕ) (a : Multi.TaggedAdversary n T) :
    wideLaw O h (stopWide d W a) =
      @Measure.restrict _ ⊤ (wideLaw O h a) {z | z.2.1 ≤ d ∧ z.2.2 ≤ W} := by
  have e : Multi.logged (stopWide d W a fun u ↦ (h u).pk) =
      stopBy (Multi.charge Multi.direct) (Multi.charge work) d W
        (Multi.logged (a fun u ↦ (h u).pk)) :=
    Multi.logSigns_stopFrom _ _ _ _ _ _ _
  unfold wideLaw
  rw [e]
  exact evalDist₂_countBy_stopBy _ _ _ _ _

theorem lawOf_stopWide (d W : ℕ) (a : Multi.TaggedAdversary n T) (G : Set (Multi.Output n)) :
    Multi.lawOf O h (stopWide d W a) G = wideLaw O h a {z | z.1 ∈ G ∧ z.2.1 ≤ d ∧ z.2.2 ≤ W} := by
  let : MeasurableSpace (Multi.Output n) := ⊤
  let : MeasurableSpace (Multi.GameResult n) := ⊤
  rw [lawOf_eq_map_wideLaw, Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top,
    wideLaw_stopWide, Measure.restrict_apply MeasurableSpace.measurableSet_top]
  rfl

end wide

/-! ## The scheme's slots -/

/-- The register of one slot: a direction bit and the two halves of the state. -/
abbrev Slot : QReg := Choice.rpmChoiceReg (X × Z)

/-- The coherent permutation on one slot. -/
def slotPerm (σ : Equiv.Perm Model.KeccakState) : Equiv.Perm Slot :=
  Choice.perm (Choice.rpmSplit (X × Z)) (rpmAction σ)

/-- Each round acts by the coherent permutation on each of its slots. -/
noncomputable def wideOracle (σ : Equiv.Perm Model.KeccakState) :
    QuantumRuntime (directSpec (wideReg Slot)) :=
  unitaryOracle (wideAct (slotPerm σ))

end leanSphincs.QuantumGame.Chunk
