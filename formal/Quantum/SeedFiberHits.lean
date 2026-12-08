module

public import Quantum.SeedExploration

@[expose] public section

/-!
# The seed fibers as weights along the exploration

Slice S3 of `quantum-security/qrpm-design.md` (§7.5), part 17. Along the exploration of all
seeds' chains (`Quantum/SeedExploration.lean`), a block (a derivation and a round) is processed
seed by seed. Its **fiber** at a capacity `y` is the number of its seeds whose chain reads
round's capacity `y` (`blockFiber`; at the staged blocks these are the fibers of the condition
`GoodPublicFibers`, `blockFiber_eq_keysFiber`, `blockFiber_eq_otherFiber`). The seeds of a
block fall into **classes**, the seeds with the same state entering the round (the chains
that have merged); the fiber at `y` is the sum, over the distinct states whose image has
capacity `y`, of the class sizes (`blockFiber_eq_sum_classSize`). Processing the block's seeds
in order, the **weight** at `y` is that sum over the states seen so far (`weightBelow`): it
grows exactly at a seed whose state is new, by the class size of the state
(`weightBelow_succ`). So a fiber reaches `3` only at a new state whose class size, added to
the weight at its image's capacity, reaches `3`: a **violation hit** of the exploration, with a
class size of at most `2` when the previous round's fibers are at most `2`
(`blockFiber_le_two_of_no_hit`). The first block with a fiber of `3` therefore has a violation
hit (`exists_hitsAt_of_not_goodPublicFibers`), and the fraction of public parts failing the
condition is bounded by the hits' probability in the counting file to follow.

**Status.** This file counts nothing: it reduces the fiber condition to hits. No theorem
concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset

namespace leanSphincs.Quantum

variable [Params]

/-! ## The blocks' fibers, classes and weights -/

section blocks

variable (φ : Equiv.Perm SpongeState) (parameter : PublicParameter) (slots : OtherSlots)

/-- The state entering a block at a seed index. -/
noncomputable def blockInput (b : ℕ) (i : ℕ) : SpongeState :=
  seedsInput φ parameter slots (seedStep b i)

/-- The capacity a block's round reads at a seed index. -/
noncomputable def blockPosition (b : ℕ) (i : ℕ) : CapacityBits :=
  (φ (blockInput φ parameter slots b i)).2

/-- The seeds of a block whose round reads a capacity. -/
noncomputable def blockFiberSet (b : ℕ) (y : CapacityBits) : Finset (Fin seedCount) :=
  univ.filter fun i ↦ blockPosition φ parameter slots b i.val = y

/-- **The fiber of a block at a capacity**: the number of its seeds whose round reads it. -/
noncomputable def blockFiber (b : ℕ) (y : CapacityBits) : ℕ :=
  #(blockFiberSet φ parameter slots b y)

/-- **The class size of a state** at a block: the seeds entering the block at it. -/
noncomputable def classSize (b : ℕ) (x : SpongeState) : ℕ :=
  #(univ.filter fun i : Fin seedCount ↦ blockInput φ parameter slots b i.val = x)

/-- The states entering a block at the seed indices below `n`. -/
noncomputable def inputsBelow (b n : ℕ) : Finset SpongeState :=
  (range n).image (blockInput φ parameter slots b)

/-- **The weight of a capacity after the seeds below `n`**: the class sizes of the states seen
so far whose image has the capacity. -/
noncomputable def weightBelow (b n : ℕ) (y : CapacityBits) : ℕ :=
  ∑ x ∈ (inputsBelow φ parameter slots b n).filter fun x ↦ (φ x).2 = y,
    classSize φ parameter slots b x

theorem weightBelow_zero (b : ℕ) (y : CapacityBits) :
    weightBelow φ parameter slots b 0 y = 0 := by
  rw [weightBelow, inputsBelow, range_zero, image_empty, filter_empty, sum_empty]

/-- **The weight grows at a new state** by its class size, at its image's capacity. -/
theorem weightBelow_succ (b n : ℕ) (y : CapacityBits) :
    weightBelow φ parameter slots b (n + 1) y =
      weightBelow φ parameter slots b n y +
        if blockInput φ parameter slots b n ∉ inputsBelow φ parameter slots b n ∧
            (φ (blockInput φ parameter slots b n)).2 = y then
          classSize φ parameter slots b (blockInput φ parameter slots b n)
        else 0 := by
  rw [weightBelow, weightBelow, inputsBelow, range_add_one, image_insert, ← inputsBelow]
  by_cases hnew : blockInput φ parameter slots b n ∉ inputsBelow φ parameter slots b n
  · rw [filter_insert]
    by_cases hy : (φ (blockInput φ parameter slots b n)).2 = y
    · rw [ite_eq_left hy, sum_insert (fun h ↦ hnew (mem_filter.1 h).1), ite_eq_left ⟨hnew, hy⟩,
        Nat.add_comm]
    · rw [ite_eq_right hy, ite_eq_right fun h ↦ hy h.2, Nat.add_zero]
  · rw [not_not] at hnew
    rw [insert_eq_of_mem hnew, ite_eq_right fun h ↦ h.1 hnew, Nat.add_zero]

/-- **The fiber is the weight after all seeds.** -/
theorem blockFiber_eq_weightBelow (b : ℕ) (y : CapacityBits) :
    blockFiber φ parameter slots b y = weightBelow φ parameter slots b seedCount y := by
  rw [blockFiber, weightBelow, inputsBelow]
  -- the seeds reading `y` are partitioned by their states
  have hmaps : (blockFiberSet φ parameter slots b y : Set (Fin seedCount)).MapsTo
      (fun i ↦ blockInput φ parameter slots b i.val)
      (((range seedCount).image (blockInput φ parameter slots b)).filter
        fun x ↦ (φ x).2 = y) := by
    intro i hi
    rw [blockFiberSet, coe_filter] at hi
    rw [mem_coe, mem_filter, mem_image]
    exact ⟨⟨i.val, mem_range.2 i.isLt, rfl⟩, hi.2⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [classSize]
  congr 1
  ext i
  simp only [blockFiberSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    rw [blockPosition, h]
    exact (mem_filter.1 hx).2

/-- **A fiber of `3` or more arises at a hit**: some new state's class size, added to the weight
so far at its image's capacity, reaches `3`. -/
theorem exists_hit_of_three_le_blockFiber (b : ℕ) {y : CapacityBits}
    (h : 3 ≤ blockFiber φ parameter slots b y) :
    ∃ n < seedCount, blockInput φ parameter slots b n ∉ inputsBelow φ parameter slots b n ∧
      (φ (blockInput φ parameter slots b n)).2 = y ∧
      3 ≤ weightBelow φ parameter slots b n y +
        classSize φ parameter slots b (blockInput φ parameter slots b n) := by
  rw [blockFiber_eq_weightBelow] at h
  by_contra hnot
  push Not at hnot
  -- the weight stays below `3` through every seed
  have hle : ∀ n ≤ seedCount, weightBelow φ parameter slots b n y ≤ 2 := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [weightBelow_zero]
      exact Nat.zero_le _
    | succ n ih =>
      intro hn
      rw [weightBelow_succ]
      split_ifs with hcond
      · exact Nat.lt_succ_iff.1 (hnot n (by omega) hcond.1 hcond.2)
      · rw [Nat.add_zero]
        exact ih (Nat.le_of_succ_le hn)
  exact absurd h (Nat.not_le.2 (Nat.lt_succ_of_le (hle seedCount le_rfl)))

end blocks

end leanSphincs.Quantum

namespace leanSphincs.Quantum

variable [Params]

/-! ## The classes of a block -/

/-- A **cell block**: the key derivation's, or a round-`0` block; its states are the seeds'
cells. -/
def CellBlock (b : ℕ) : Prop := (stepDomain b).1 = .keys ∨ stepRound b = 0

noncomputable instance (b : ℕ) : Decidable (CellBlock b) := inferInstanceAs (Decidable (_ ∨ _))

theorem cellStep_seedStep_iff (b : ℕ) {i : ℕ} (hi : i < seedCount) :
    CellStep (seedStep b i) ↔ CellBlock b := by
  rw [CellStep, CellBlock, stepBlock_seedStep b hi]

/-- The block of the previous round of a block's derivation. -/
noncomputable def prevBlock (b : ℕ) : ℕ := stepOf (stepDomain b) (stepRound b - 1)

theorem prevBlock_lt {b : ℕ} (h : stepRound b ≠ 0) : prevBlock b < b := by
  conv_rhs => rw [← stepOf_stepDomain_stepRound b]
  rw [prevBlock, stepOf, stepOf]
  have := domainCount_pos
  have : stepRound b - 1 < stepRound b := Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos
  nlinarith

theorem stepDomain_prevBlock (b : ℕ) : stepDomain (prevBlock b) = stepDomain b :=
  stepDomain_stepOf _ _

theorem stepRound_prevBlock (b : ℕ) : stepRound (prevBlock b) = stepRound b - 1 :=
  stepRound_stepOf _ _

theorem previousStep_seedStep (b : ℕ) {i : ℕ} (hi : i < seedCount) :
    previousStep (seedStep b i) = seedStep (prevBlock b) i := by
  rw [previousStep, prevBlock, stepBlock_seedStep b hi, stepSeedIndex_seedStep b hi]

section blocks

variable (φ : Equiv.Perm SpongeState) (parameter : PublicParameter) (slots : OtherSlots)

/-- At a cell block, the state at a seed index is the seed's cell. -/
theorem blockInput_of_cellBlock {b : ℕ} (hb : CellBlock b) {i : ℕ} (hi : i < seedCount) :
    blockInput φ parameter slots b i =
      (stagedCell parameter (stepDomain b).1 (seedOfIndex ⟨i, hi⟩), 0) := by
  rw [blockInput, seedsInput_of_cellStep φ parameter slots ((cellStep_seedStep_iff b hi).2 hb),
    stepBlock_seedStep b hi, stepSeed_seedStep b hi]

/-- At a block that is no cell block, the state at a seed index is the slot of the previous round
and the capacity the previous block reads at the index. -/
theorem blockInput_of_not_cellBlock {b : ℕ} (hb : ¬ CellBlock b) {i : ℕ} (hi : i < seedCount) :
    blockInput φ parameter slots b i =
      (slotOutputs slots ⟨(stepDomain b).1, fun h ↦ hb (Or.inl h), (stepDomain b).2⟩
          (stepRound b - 1),
        blockPosition φ parameter slots (prevBlock b) i) := by
  have hblock := stepBlock_seedStep b hi
  rw [blockInput, seedsInput_of_not_cellStep φ parameter slots
    (fun h ↦ hb ((cellStep_seedStep_iff b hi).1 h)), previousStep_seedStep b hi, blockPosition,
    blockInput]
  simp only [hblock]

/-- At a cell block, every class has one seed. -/
theorem classSize_of_cellBlock {b : ℕ} (hb : CellBlock b) {i : ℕ} (hi : i < seedCount) :
    classSize φ parameter slots b (blockInput φ parameter slots b i) = 1 := by
  rw [classSize, card_eq_one]
  refine ⟨⟨i, hi⟩, ?_⟩
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  rw [blockInput_of_cellBlock φ parameter slots hb hi,
    blockInput_of_cellBlock φ parameter slots hb j.isLt, Prod.mk.injEq, stagedCell_eq_iff]
  constructor
  · rintro ⟨⟨-, h⟩, -⟩
    exact Fin.ext (Fin.mk.inj (seedOfIndex.injective h))
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- **At a block that is no cell block, the class of a seed's state is the previous block's
fiber at the capacity the seed reads there.** -/
theorem classSize_of_not_cellBlock {b : ℕ} (hb : ¬ CellBlock b) {i : ℕ} (hi : i < seedCount) :
    classSize φ parameter slots b (blockInput φ parameter slots b i) =
      blockFiber φ parameter slots (prevBlock b)
        (blockPosition φ parameter slots (prevBlock b) i) := by
  rw [classSize, blockFiber, blockFiberSet]
  refine congrArg card ?_
  ext j
  simp only [mem_filter, mem_univ, true_and]
  rw [blockInput_of_not_cellBlock φ parameter slots hb hi,
    blockInput_of_not_cellBlock φ parameter slots hb j.isLt, Prod.mk.injEq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- A class is at most `2` when the previous block's fibers are. -/
theorem classSize_le_two {b : ℕ} (hprev : ¬ CellBlock b →
      ∀ y, blockFiber φ parameter slots (prevBlock b) y ≤ 2) {i : ℕ} (hi : i < seedCount) :
    classSize φ parameter slots b (blockInput φ parameter slots b i) ≤ 2 := by
  by_cases hb : CellBlock b
  · rw [classSize_of_cellBlock φ parameter slots hb hi]
    exact Nat.le_succ 1
  · rw [classSize_of_not_cellBlock φ parameter slots hb hi]
    exact hprev hb _

end blocks

/-! ## The relevant blocks and the condition -/

/-- **The relevant blocks**: those of the fiber condition, the key derivation's round `0` and
every round of the other derivations (the key derivation's later rounds are dummies). -/
def RelevantBlock (b : ℕ) : Prop :=
  b < domainCount * derivationBlocks ∧ ((stepDomain b).1 = .keys → stepRound b = 0)

theorem stepRound_lt_of_block {b : ℕ} (hb : b < domainCount * derivationBlocks) :
    stepRound b < derivationBlocks :=
  Nat.div_lt_of_lt_mul hb

/-- The previous block of a relevant block that is no cell block is relevant. -/
theorem relevantBlock_prevBlock {b : ℕ} (hb : RelevantBlock b) (hcell : ¬ CellBlock b) :
    RelevantBlock (prevBlock b) := by
  refine ⟨?_, fun hkeys ↦ ?_⟩
  · rw [prevBlock]
    exact stepOf_lt _ (lt_of_le_of_lt (Nat.sub_le _ _) (stepRound_lt_of_block hb.1))
  · rw [stepDomain_prevBlock] at hkeys
    exact absurd (Or.inl hkeys) hcell

end leanSphincs.Quantum

namespace leanSphincs.Quantum

variable [Params]

/-! ## The violation target, from the history -/

/-- The seed index of a history's length within its block. -/
def historyIndex (history : List (SpongeState × SpongeState)) : ℕ :=
  history.length - stepBlock history.length * seedCount

/-- The entries of the current block so far, read off the history. -/
noncomputable def historyEntries (history : List (SpongeState × SpongeState)) :
    Finset (SpongeState × SpongeState) :=
  (range (historyIndex history)).image fun j ↦
    history.getD (stepBlock history.length * seedCount + j) zeroPair

/-- **The class of a state, from the history**: `1` at a cell block, else the number of the
previous block's entries whose image has the state's capacity. -/
noncomputable def historyClass (history : List (SpongeState × SpongeState)) (x : SpongeState) :
    ℕ :=
  if CellBlock (stepBlock history.length) then 1
  else #(univ.filter fun j : Fin seedCount ↦
    (history.getD (prevBlock (stepBlock history.length) * seedCount + j.val) zeroPair).2.2 = x.2)

/-- **The weight of a capacity, from the history**: the classes of the current block's states so
far whose image has the capacity. -/
noncomputable def historyWeight (history : List (SpongeState × SpongeState)) (y : CapacityBits) :
    ℕ :=
  ∑ e ∈ (historyEntries history).filter fun e ↦ e.2.2 = y, historyClass history e.1

/-- **The violation target**: the states whose image's capacity has a weight that, with the
class of the next state, reaches `3`; empty when that class is `3` or more (a violation at the
previous block then). -/
noncomputable def violationTarget (parameter : PublicParameter) (slots : OtherSlots)
    (history : List (SpongeState × SpongeState)) : Finset SpongeState :=
  if 3 ≤ historyClass history (seedsNext parameter slots history) then ∅
  else univ.filter fun x ↦
    3 ≤ historyWeight history x.2 + historyClass history (seedsNext parameter slots history)

section explored

variable (φ : Equiv.Perm SpongeState) (parameter : PublicParameter) (slots : OtherSlots)

/-- An entry of the exploration. -/
theorem getD_explore_seedsNext {u t : ℕ} (hu : u < t) :
    (explore (seedsNext parameter slots) φ t).getD u zeroPair =
      (seedsInput φ parameter slots u, φ (seedsInput φ parameter slots u)) := by
  rw [explore_seedsNext, getD_map_range_of_lt _ _ hu]

theorem historyIndex_explore (b : ℕ) {n : ℕ} (hn : n < seedCount) :
    historyIndex (explore (seedsNext parameter slots) φ (seedStep b n)) = n := by
  rw [historyIndex, length_explore, stepBlock_seedStep b hn, seedStep, Nat.add_sub_cancel_left]

/-- The entries of the block so far are the states seen so far with their images. -/
theorem historyEntries_explore (b : ℕ) {n : ℕ} (hn : n < seedCount) :
    historyEntries (explore (seedsNext parameter slots) φ (seedStep b n)) =
      (range n).image fun j ↦
        (blockInput φ parameter slots b j, φ (blockInput φ parameter slots b j)) := by
  rw [historyEntries, historyIndex_explore φ parameter slots b hn]
  refine image_congr fun j hj ↦ ?_
  rw [length_explore, stepBlock_seedStep b hn]
  have hlt : b * seedCount + j < seedStep b n := Nat.add_lt_add_left (mem_range.1 hj) _
  rw [getD_explore_seedsNext φ parameter slots hlt]
  rfl

/-- The class of the next state, from the explored history, is its class. -/
theorem historyClass_explore (b : ℕ) {n : ℕ} (hn : n < seedCount) {i : ℕ} (hi : i < seedCount) :
    historyClass (explore (seedsNext parameter slots) φ (seedStep b n))
        (blockInput φ parameter slots b i) =
      classSize φ parameter slots b (blockInput φ parameter slots b i) := by
  rw [historyClass, length_explore, stepBlock_seedStep b hn]
  split_ifs with hcell
  · rw [classSize_of_cellBlock φ parameter slots hcell hi]
  · rw [classSize_of_not_cellBlock φ parameter slots hcell hi, blockFiber, blockFiberSet]
    refine congrArg card (filter_congr fun j _ ↦ ?_)
    have hround : stepRound b ≠ 0 := fun h ↦ hcell (Or.inr h)
    have hlt : prevBlock b * seedCount + j.val < seedStep b n :=
      seedStep_lt_seedStep (prevBlock_lt hround) j.isLt n
    rw [getD_explore_seedsNext φ parameter slots hlt,
      blockInput_of_not_cellBlock φ parameter slots hcell hi]
    rfl

/-- The weight from the explored history is the weight so far. -/
theorem historyWeight_explore (b : ℕ) {n : ℕ} (hn : n < seedCount) (y : CapacityBits) :
    historyWeight (explore (seedsNext parameter slots) φ (seedStep b n)) y =
      weightBelow φ parameter slots b n y := by
  rw [historyWeight, historyEntries_explore φ parameter slots b hn, weightBelow, inputsBelow]
  -- the entries are the states with their images, injectively
  have hinj : ∀ s : Finset SpongeState, Set.InjOn (fun x : SpongeState ↦ (x, φ x)) s :=
    fun _ x _ x' _ h ↦ (Prod.mk.inj h).1
  rw [show ((fun j ↦ (blockInput φ parameter slots b j,
      φ (blockInput φ parameter slots b j))) : ℕ → SpongeState × SpongeState) =
      (fun x : SpongeState ↦ (x, φ x)) ∘ blockInput φ parameter slots b from rfl,
    ← image_image, filter_image, sum_image (hinj _)]
  refine sum_congr (filter_congr fun x _ ↦ Iff.rfl) fun x hx ↦ ?_
  obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_filter.1 hx).1
  exact historyClass_explore φ parameter slots b hn (lt_of_lt_of_le (mem_range.1 hj) hn.le)

/-- **A violation hit at a step**: the step's state is new in the exploration and its class,
added to the weight so far at its image's capacity, reaches `3`, the class being at most `2`. -/
theorem hitsAt_violationTarget_iff (b : ℕ) {n : ℕ} (hn : n < seedCount) :
    HitsAt (seedsNext parameter slots) (violationTarget parameter slots) (seedStep b n) φ ↔
      blockInput φ parameter slots b n ∉
          inputs (explore (seedsNext parameter slots) φ (seedStep b n)) ∧
        classSize φ parameter slots b (blockInput φ parameter slots b n) < 3 ∧
        3 ≤ weightBelow φ parameter slots b n (φ (blockInput φ parameter slots b n)).2 +
          classSize φ parameter slots b (blockInput φ parameter slots b n) := by
  rw [HitsAt, seedsNext_explore, violationTarget, seedsNext_explore]
  rw [← blockInput, historyClass_explore φ parameter slots b hn hn]
  constructor
  · rintro ⟨hfresh, hmem⟩
    split_ifs at hmem with hclass
    · exact absurd hmem (Finset.notMem_empty _)
    · rw [mem_filter, historyWeight_explore φ parameter slots b hn] at hmem
      exact ⟨hfresh, Nat.lt_of_not_le hclass, hmem.2⟩
  · rintro ⟨hfresh, hclass, hweight⟩
    refine ⟨hfresh, ?_⟩
    rw [ite_eq_right (Nat.not_le.2 hclass)]
    simp only [mem_filter, mem_univ, true_and]
    rw [historyWeight_explore φ parameter slots b hn]
    exact hweight

end explored

end leanSphincs.Quantum

namespace leanSphincs.Quantum

variable [Params]

/-! ## The relevant blocks are the fibers of the condition -/

theorem stepDomain_zero : stepDomain 0 = keysDomain :=
  (stepDomain_eq 0 ⟨0, domainCount_pos⟩ (Nat.zero_mod _)).trans domainOfIndex_zero

theorem stepOf_keysDomain_zero : stepOf keysDomain 0 = 0 := by
  rw [stepOf, Nat.zero_mul, Nat.add_zero, ← domainOfIndex_zero, Equiv.symm_apply_apply]

theorem cellBlock_zero : CellBlock 0 :=
  Or.inl (congrArg (fun d : HiddenDomain ↦ d.1) stepDomain_zero)

theorem seedStep_lt_of_lt {b : ℕ} (hb : b < domainCount * derivationBlocks) {n : ℕ}
    (hn : n < seedCount) : seedStep b n < seedSteps := by
  rw [seedSteps, seedStep]
  calc b * seedCount + n < b * seedCount + seedCount := Nat.add_lt_add_left hn _
    _ = (b + 1) * seedCount := by ring
    _ ≤ domainCount * derivationBlocks * seedCount := Nat.mul_le_mul_right _ hb

section publicPart

variable (P : PublicTable)

/-- The key derivation's block is block `0`, and its fibers are the key fibers. -/
theorem blockFiber_zero (y : CapacityBits) :
    blockFiber (spongePerm P.1 P.2.1) (publicParameter P) P.2.2.2 0 y = #(keysFiber P y) := by
  rw [blockFiber, blockFiberSet, keysFiber]
  refine card_filter_equiv_eq seedOfIndex _ _ fun i ↦ ?_
  rw [blockPosition, blockInput_of_cellBlock _ _ _ cellBlock_zero i.isLt, keysPosition_eq]
  have hkeys : (stepDomain 0).1 = .keys := congrArg (fun d : HiddenDomain ↦ d.1) stepDomain_zero
  rw [hkeys]

/-- At the block of a round of another derivation, the states are the explicit chains. -/
theorem blockInput_stepOf_other (φ : Equiv.Perm SpongeState) (parameter : PublicParameter)
    (slots : OtherSlots) (domain : OtherDomain) (r : ℕ) {i : ℕ} (hi : i < seedCount) :
    blockInput φ parameter slots (stepOf domain.toHidden r) i =
      chainOf φ (stagedCell parameter domain.1 (seedOfIndex ⟨i, hi⟩)) (slotOutputs slots domain)
        r := by
  have h1 := stepBlock_seedStep (stepOf domain.toHidden r) hi
  have h2 : stepDomain (stepBlock (seedStep (stepOf domain.toHidden r) i)) = domain.toHidden := by
    rw [h1, stepDomain_stepOf]
  have h3 : stepRound (stepBlock (seedStep (stepOf domain.toHidden r) i)) = r := by
    rw [h1, stepRound_stepOf]
  have h4 : stepSeed (seedStep (stepOf domain.toHidden r) i) = seedOfIndex ⟨i, hi⟩ :=
    stepSeed_seedStep _ hi
  have hkeys : ¬ (domain.toHidden).1 = .keys := domain.2.1
  rw [blockInput]
  unfold seedsInput
  simp only [h2, h3, h4, dite_eq_right hkeys]
  rfl

/-- The fibers at the block of a round of another derivation are the condition's fibers. -/
theorem blockFiber_stepOf_other (domain : OtherDomain) (r : Fin derivationBlocks)
    (y : CapacityBits) :
    blockFiber (spongePerm P.1 P.2.1) (publicParameter P) P.2.2.2 (stepOf domain.toHidden r.val) y =
      #(otherFiber P domain r y) := by
  rw [blockFiber, blockFiberSet, otherFiber]
  refine card_filter_equiv_eq seedOfIndex _ _ fun i ↦ ?_
  rw [blockPosition, blockInput_stepOf_other _ _ _ domain r.val i.isLt, otherPosition_eq_chainOf]

/-- A relevant block is the key derivation's or the block of a round of another derivation. -/
theorem relevantBlock_cases {b : ℕ} (hb : RelevantBlock b) :
    b = 0 ∨
      ∃ (domain : OtherDomain) (r : Fin derivationBlocks), b = stepOf domain.toHidden r.val := by
  by_cases hkeys : (stepDomain b).1 = .keys
  · left
    have hround := hb.2 hkeys
    rw [← stepOf_stepDomain_stepRound b, hround, show stepDomain b = keysDomain from
      Subtype.ext hkeys, stepOf_keysDomain_zero]
  · right
    exact ⟨⟨(stepDomain b).1, hkeys, (stepDomain b).2⟩, ⟨stepRound b, stepRound_lt_of_block hb.1⟩,
      (stepOf_stepDomain_stepRound b).symm⟩

/-- **The condition fails at some relevant block with a fiber of `3`.** -/
theorem exists_relevantBlock_of_not_goodPublicFibers (h : ¬ GoodPublicFibers P 2) :
    ∃ b, RelevantBlock b ∧
      ∃ y, 3 ≤ blockFiber (spongePerm P.1 P.2.1) (publicParameter P) P.2.2.2 b y := by
  rw [GoodPublicFibers, not_and_or] at h
  rcases h with h | h
  · push Not at h
    obtain ⟨y, hy⟩ := h
    have hlt := stepOf_lt keysDomain derivationBlocks_pos
    have hround := stepRound_stepOf keysDomain 0
    rw [stepOf_keysDomain_zero] at hlt hround
    refine ⟨0, ⟨hlt, fun _ ↦ hround⟩, y, ?_⟩
    rw [blockFiber_zero]
    exact hy
  · push Not at h
    obtain ⟨domain, r, y, hy⟩ := h
    refine ⟨stepOf domain.toHidden r.val, ⟨stepOf_lt _ r.isLt, fun hkeys ↦ ?_⟩, y, ?_⟩
    · rw [stepDomain_stepOf] at hkeys
      exact absurd hkeys domain.2.1
    · rw [blockFiber_stepOf_other]
      exact hy

/-- **The condition holds when every relevant block's fibers are at most `2`.** -/
theorem goodPublicFibers_of_forall
    (h : ∀ b, RelevantBlock b → ∀ y,
      blockFiber (spongePerm P.1 P.2.1) (publicParameter P) P.2.2.2 b y ≤ 2) :
    GoodPublicFibers P 2 := by
  by_contra hnot
  obtain ⟨b, hb, y, hy⟩ := exists_relevantBlock_of_not_goodPublicFibers P hnot
  exact absurd (h b hb y) (Nat.not_le.2 hy)

end publicPart

/-! ## The first violation is a hit -/

section hits

variable (φ : Equiv.Perm SpongeState) {parameter : PublicParameter} {slots : OtherSlots}
  (hdistinct : DistinctSlots parameter slots)
include hdistinct

/-- **A state new in its block is new in the exploration**, at a relevant block under the
distinct-slots condition. -/
theorem notMem_inputs_of_notMem_inputsBelow {b : ℕ} (hb : RelevantBlock b) {n : ℕ}
    (hn : n < seedCount)
    (hnew : blockInput φ parameter slots b n ∉ inputsBelow φ parameter slots b n) :
    blockInput φ parameter slots b n ∉
      inputs (explore (seedsNext parameter slots) φ (seedStep b n)) := by
  intro hmem
  obtain ⟨u, hu, hx⟩ := (mem_inputs_explore_seedsNext φ parameter slots _).1 hmem
  have ht : seedStep b n < seedSteps := seedStep_lt_of_lt hb.1 hn
  rcases seedsInput_eq_of_lt φ hdistinct hu ht (hu.trans ht) hx.symm with
    ⟨-, -, hblock, -⟩ | ⟨hkeys, hround, -, -⟩
  · rw [stepBlock_seedStep b hn] at hblock
    have hidx : stepSeedIndex u < n := by
      have := seedStep_stepBlock u
      rw [hblock] at this
      rw [← this, seedStep, seedStep] at hu
      omega
    refine hnew (mem_image.2 ⟨stepSeedIndex u, mem_range.2 hidx, ?_⟩)
    show seedsInput φ parameter slots (seedStep b (stepSeedIndex u)) =
      blockInput φ parameter slots b n
    conv_lhs => rw [← hblock, seedStep_stepBlock]
    exact hx.symm
  · rw [stepBlock_seedStep b hn] at hkeys hround
    exact hround (hb.2 hkeys)

/-- **The first relevant block with a fiber of `3` has a violation hit**: its previous block's
fibers are at most `2`, so the classes are, and the new state whose class takes the weight at
its capacity to `3` is a hit. -/
theorem exists_hitsAt_of_three_le_blockFiber {b : ℕ} (hb : RelevantBlock b)
    (hprev : ¬ CellBlock b → ∀ y, blockFiber φ parameter slots (prevBlock b) y ≤ 2)
    {y : CapacityBits} (hy : 3 ≤ blockFiber φ parameter slots b y) :
    ∃ n < seedCount,
      HitsAt (seedsNext parameter slots) (violationTarget parameter slots) (seedStep b n) φ := by
  obtain ⟨n, hn, hnew, rfl, hweight⟩ := exists_hit_of_three_le_blockFiber φ parameter slots b hy
  refine ⟨n, hn, ?_⟩
  rw [hitsAt_violationTarget_iff φ parameter slots b hn]
  have hclass := classSize_le_two φ parameter slots hprev hn
  exact ⟨notMem_inputs_of_notMem_inputsBelow φ hdistinct hb hn hnew, by omega, hweight⟩

end hits

open scoped Classical in
/-- **A public part failing the fiber condition has a violation hit** in the exploration of its
seeds' chains, under the distinct-slots condition: at the first relevant block with a fiber of
`3`. -/
theorem exists_hitsAt_of_not_goodPublicFibers {P : PublicTable}
    (hdistinct : DistinctSlots (publicParameter P) P.2.2.2) (h : ¬ GoodPublicFibers P 2) :
    ∃ t < seedSteps, HitsAt (seedsNext (publicParameter P) P.2.2.2)
      (violationTarget (publicParameter P) P.2.2.2) t (spongePerm P.1 P.2.1) := by
  have hex := exists_relevantBlock_of_not_goodPublicFibers P h
  let b := Nat.find hex
  have hb : RelevantBlock b ∧ ∃ y,
      3 ≤ blockFiber (spongePerm P.1 P.2.1) (publicParameter P) P.2.2.2 b y := Nat.find_spec hex
  obtain ⟨hrel, y, hy⟩ := hb
  have hprev : ¬ CellBlock b → ∀ y,
      blockFiber (spongePerm P.1 P.2.1) (publicParameter P) P.2.2.2 (prevBlock b) y ≤ 2 := by
    intro hcell y'
    by_contra hlt
    have hround : stepRound b ≠ 0 := fun h0 ↦ hcell (Or.inr h0)
    exact Nat.find_min hex (prevBlock_lt hround)
      ⟨relevantBlock_prevBlock hrel hcell, y', Nat.not_le.1 hlt⟩
  obtain ⟨n, hn, hhit⟩ := exists_hitsAt_of_three_le_blockFiber _ hdistinct hrel hprev hy
  exact ⟨seedStep b n, seedStep_lt_of_lt hrel.1 hn, hhit⟩

end leanSphincs.Quantum
