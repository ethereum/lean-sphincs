module

public import Proof.Quantum.Chunk.Count
public import Proof.Quantum.Multi.Within
public import Proof.Quantum.Routing.Block
public import Proof.Qrpm.Multi.Instances

/-!
# The game of rounds of any width

The wide game has one direct port per round width `w : ℕ`, on the register `Fin w → Slot`, and
answers a round by the coherent permutation on each of its slots (`wideOracle`). Its counted law
`wideLaw` records, on every path, the output, the number of rounds and the number of slots.

`compileWide d W a` stops the adversary `a` before more than `d` rounds or `W` slots
(`stopWide`), splits each round into chunks of `P = chunkWidth d W = W / d + 1` lanes (`split`)
and pads each chunk to one layer of width `P` (`pad`). The result is an adversary of the
parallel game of width `P` with at most `2 * d` rounds on every path
(`isChargeBound_compileWide`).

**`wideWin_le`.** The mass of the paths of the wide game with at most `d` rounds and `W` slots
whose output is a fresh forgery within the signing caps is at most the coherent permutation
game's winning mass of `compileWide d W a` within `2 * d` rounds and the same signing caps.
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

/-- **Agreement on cheap rounds.** Replacing the steps of the rounds of width at most `W` by equal
ones does not change the output law of an adversary with at most `W` slots on every path. -/
theorem lawOf_withStep (s : ∀ w, SubInstrument (T w × O.D) (T w × O.D) Unit) {W : ℕ}
    (hs : ∀ w, w ≤ W → s w = O.step w) (a : Multi.TaggedAdversary n T)
    (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (Multi.charge work) W) :
    Multi.lawOf (withStep O s) h a = Multi.lawOf O h a := by
  let R := Multi.runtimeOf O fun u ↦ (h u).sign
  have hr : (Multi.runtimeOf (withStep O s) fun u ↦ (h u).sign).run .instruments
      (Multi.logged (a fun u ↦ (h u).pk)) = R.run .instruments (Multi.logged (a fun u ↦ (h u).pk)) :=
    run_withStep_eq R (fun port ↦ (Multi.runtimeOf (withStep O s) fun u ↦ (h u).sign).step port)
      (Multi.charge work) work (fun _ _ _ _ ↦ rfl)
      (fun port hp ↦ by
        cases port with
        | direct w => exact hs w hp
        | sign u m => rfl)
      (Multi.isChargeBound_logged _ (ha fun u ↦ (h u).pk))
  have hr₂ : (Multi.runtimeOf (withStep O s) fun u ↦ (h u).sign).run₂ .instruments
      (Multi.logged (a fun u ↦ (h u).pk)) = R.run₂ .instruments (Multi.logged (a fun u ↦ (h u).pk)) := by
    unfold QuantumRuntime.run₂
    rw [hr]
    rfl
  let : MeasurableSpace (Multi.Output n) := ⊤
  exact congrArg (fun p ↦ DSubInstrument.outcomeMeasure p ((SubState.basis ()).prod O.init)) hr₂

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

/-- The padding dummy: a forward call on the zero input, with the uniform superposition of
outputs. -/
noncomputable def slotDummy (t : Slot) : ℂ :=
  Routing.plus (I := Bool × (X × Z)) (Y := X × Z) (false, 0) ((t.1, t.2.1), t.2.2)

theorem slotDummy_norm : ∑ t : Slot, star (slotDummy t) * slotDummy t = 1 := by
  rw [← Routing.plus_norm (I := Bool × (X × Z)) (Y := X × Z) (false, 0)]
  exact Fintype.sum_equiv (Equiv.prodAssoc Bool (X × Z) (X × Z)).symm _ _ fun _ ↦ rfl

theorem slotDummy_slotPerm (σ : Equiv.Perm Model.KeccakState) (t : Slot) :
    slotDummy (slotPerm σ t) = slotDummy t := by
  rcases t with ⟨_ | _, p⟩ <;> rfl

/-! ## Compiling the wide adversary -/

/-- The width of the layers: `W / d + 1`, so that `W < (W / d + 1) * d` for `d > 0`. -/
def chunkWidth (d W : ℕ) : ℕ := W / d + 1

theorem chunkWidth_pos (d W : ℕ) : 0 < chunkWidth d W := Nat.succ_pos _

theorem chunkBudget_chunkWidth (d W : ℕ) : chunkBudget (chunkWidth d W) d W ≤ 2 * d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [chunkBudget]
  · exact chunkBudget_le (chunkWidth_pos d W) (by
      rw [chunkWidth, Nat.mul_comm]
      exact Nat.lt_mul_div_succ W hd)

/-- Stop at `d` rounds and `W` slots, split the rounds into chunks of `chunkWidth d W` lanes and
pad each chunk to one layer. -/
noncomputable def compileWide (d W : ℕ) (a : Multi.TaggedAdversary n (wideReg Slot)) :
    Multi.Adversary n (chunkWidth d W) Parallel.RpmC :=
  Multi.compile (pad slotDummy slotDummy_norm)
    (Multi.compile (split (chunkWidth_pos d W) W) (stopWide d W a))

/-- The compiled adversary makes at most `2 * d` calls on every path. -/
theorem isChargeBound_compileWide (d W : ℕ) (a : Multi.TaggedAdversary n (wideReg Slot)) (pk) :
    IFreeM.IsChargeBound (compileWide d W a pk) (Multi.charge Multi.direct) (2 * d) := by
  have h := Multi.isChargeBound_compile_direct (pad (P := chunkWidth d W) slotDummy slotDummy_norm)
    (isChargeBound_split_direct (chunkWidth_pos d W) W
      (isChargeBound_stopWide_direct d W a pk) (isChargeBound_stopWide_work d W a pk))
  rw [Nat.one_mul] at h
  exact h.mono (chunkBudget_chunkWidth d W)

/-- The output law of the compiled adversary is that of the stopped wide adversary. -/
theorem lawOf_compileWide (σ : Equiv.Perm Model.KeccakState) (h : Multi.Honest n) (d W : ℕ)
    (a : Multi.TaggedAdversary n (wideReg Slot)) :
    Multi.lawOf (Parallel.oracle (chunkWidth d W) fun _ ↦ slotPerm σ) h (compileWide d W a) =
      Multi.lawOf (wideOracle σ) h (stopWide d W a) := by
  rw [compileWide, Multi.lawOf_compile, pad_oracle _ _ _ (slotDummy_slotPerm σ),
    Multi.lawOf_compile]
  exact lawOf_withStep (wideOracle σ) h _ (fun w hw ↦ split_step (chunkWidth_pos d W) _ hw) _
    (isChargeBound_stopWide_work d W a)

/-- **The chain at one permutation.** The paths of the wide game within `d` rounds and `W` slots
whose output lies in `G` have at most the winning mass of the compiled adversary within `2 * d`
rounds, if every output in `G` is a fresh forgery within the signing caps. -/
theorem wideLaw_le (σ : Equiv.Perm Model.KeccakState) (h : Multi.Honest n) (d W B s : ℕ)
    (a : Multi.TaggedAdversary n (wideReg Slot)) (G : Set (Multi.Output n))
    (hG : ∀ o ∈ G, Multi.wins h o ∧ o.2.length ≤ B ∧ Multi.logCount o.1.1 o.2 ≤ s) :
    wideLaw (wideOracle σ) h a {z | z.1 ∈ G ∧ z.2.1 ≤ d ∧ z.2.2 ≤ W} ≤
      Multi.winWithin (Parallel.oracle (chunkWidth d W) fun _ ↦ slotPerm σ) h (2 * d) B s
        (compileWide d W a) := by
  let : MeasurableSpace (Multi.Output n) := ⊤
  let : MeasurableSpace (Multi.GameResult n) := ⊤
  let O := Parallel.oracle (R := fun _ : Unit ↦ Slot) (chunkWidth d W) fun _ ↦ slotPerm σ
  rw [← lawOf_stopWide, ← lawOf_compileWide, Multi.lawOf_eq_map,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  have hd := Multi.countLawOf_directCount_gt O h (compileWide d W a)
    (isChargeBound_compileWide d W a _)
  have hs := Multi.countLawOf_signCount_ne_length O h (compileWide d W a)
  refine (measure_mono (t := {z | Multi.winsWithin h (2 * d) B s z} ∪
      ({z | 2 * d < Multi.directCount z} ∪ {z | Multi.signCount z ≠ z.1.2.length}))
    fun z hz ↦ ?_).trans ((measure_union_le _ _).trans ?_)
  · obtain ⟨hw, hB, hu⟩ := hG _ hz
    by_cases h1 : 2 * d < Multi.directCount z
    · exact Or.inr (Or.inl h1)
    by_cases h2 : Multi.signCount z = z.1.2.length
    · exact Or.inl ⟨hw, Nat.le_of_not_lt h1, h2 ▸ hB, hu⟩
    · exact Or.inr (Or.inr h2)
  · rw [measure_union_null hd hs, add_zero]
    rfl

/-- **The chain.** Averaged over the worlds of the coherent game. -/
theorem wideWin_le (p : Spec.Profile) (d W B s : ℕ) (a : Multi.TaggedAdversary n (wideReg Slot))
    (G : Multi.Honest n → Set (Multi.Output n))
    (hG : ∀ h, ∀ o ∈ G h, Multi.wins h o ∧ o.2.length ≤ B ∧ Multi.logCount o.1.1 o.2 ≤ s) :
    (avg fun w : Multi.PermWorld n ↦ wideLaw (wideOracle w.1) (Multi.permHonest p w) a
        {z | z.1 ∈ G (Multi.permHonest p w) ∧ z.2.1 ≤ d ∧ z.2.2 ≤ W}) ≤
      Multi.rpmChoiceWinWithin p (2 * d) B s (compileWide d W a) := by
  rw [Multi.rpmChoiceWinWithin, Multi.sampledWinWithin_uniform]
  exact avg_mono fun w ↦ wideLaw_le w.1 _ d W B s a _ (hG _)

end leanSphincs.QuantumGame.Chunk
