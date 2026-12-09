module

public import Quantum.SeedFiberHits

@[expose] public section

/-!
# The fraction of public parts failing the seed-fiber condition

Slice S3 of `quantum-security/qrpm-design.md` (§7.5), part 18. `Quantum/SeedFiberHits.lean`
shows that a public part failing `GoodPublicFibers P 2` has a violation hit in the exploration
of its seeds' chains. This file counts those hits. A violation hit at a step is a hit on a
target whose size depends on the history: for a step whose state has a class of `1`, the states
whose image's capacity has weight `2` already, at most `|RateBits|` times the number of such
capacities; for a class of `2`, the states whose image's capacity is already read, at most
`|RateBits| · seedCount`; a class of `3` or more never hits. The capacities of weight `2` are
accounted for by the merges of the derivation's rounds so far
(`card_heavy_le_sum_merges`), so under the **merge condition** `GoodMerges` (every complete
earlier block and the current block so far have at most `mergeBound` merge hits) the class-`1`
target holds at most `|RateBits| · mergeBound · derivationBlocks` states, and the steps of
class `2` of a block number at most twice the heavy capacities of the previous block. The
merge condition fails only when a block has more than `mergeBound` merge hits, which the
binomial tail of `Quantum/HitCounts.lean` bounds. So the permutations with a violation hit are
counted in three parts (`card_hitsBefore_violation_le`), and the fraction of public parts
failing the fiber condition is that count over the permutations, added to the fraction failing
the distinct-slots condition (`fraction_not_goodPublicFibers_le`), with the numbers at Keccak's
sizes at the end.

**Status.** This file counts tables: no security bound is stated. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.Quantum

variable [Params]

/-! ## The merge condition and the classes along the exploration -/

/-- **The merge bound**: a block with more merge hits is counted apart. -/
def mergeBound : ℕ := 128

section events

variable (parameter : PublicParameter) (slots : OtherSlots)

open scoped Classical in
/-- **The merge condition at a step**: every complete earlier block, and the current block so
far, have at most `mergeBound` merge hits. -/
def GoodMerges (t : ℕ) (φ : Equiv.Perm SpongeState) : Prop :=
  (∀ b' < stepBlock t, hitCount (seedsNext parameter slots) mergeTarget (b' * seedCount)
    (b' * seedCount + seedCount) φ ≤ mergeBound) ∧
  hitCount (seedsNext parameter slots) mergeTarget (stepBlock t * seedCount) t φ ≤ mergeBound

/-- **The class of a step's state**, from the history. -/
noncomputable def stepClass (t : ℕ) (φ : Equiv.Perm SpongeState) : ℕ :=
  historyClass (explore (seedsNext parameter slots) φ t)
    (seedsNext parameter slots (explore (seedsNext parameter slots) φ t))

open scoped Classical in
/-- The merge condition is determined by the history. -/
theorem goodMerges_of_explore_eq {t : ℕ} {φ σ : Equiv.Perm SpongeState}
    (h : explore (seedsNext parameter slots) σ t = explore (seedsNext parameter slots) φ t)
    (hφ : GoodMerges parameter slots t φ) : GoodMerges parameter slots t σ := by
  have hblock : stepBlock t * seedCount ≤ t := by
    rw [stepBlock]
    exact Nat.div_mul_le_self t seedCount
  refine ⟨fun b' hb' ↦ ?_, ?_⟩
  · have hle : b' * seedCount + seedCount ≤ t := by
      calc b' * seedCount + seedCount = (b' + 1) * seedCount := by ring
        _ ≤ stepBlock t * seedCount := Nat.mul_le_mul_right _ hb'
        _ ≤ t := hblock
    rw [hitCount_eq_of_explore_eq _ _ _ _ (explore_eq_of_explore_eq _ hle h)]
    exact hφ.1 b' hb'
  · rw [hitCount_eq_of_explore_eq _ _ _ _ h]
    exact hφ.2

theorem stepClass_eq_of_explore_eq {t : ℕ} {φ σ : Equiv.Perm SpongeState}
    (h : explore (seedsNext parameter slots) σ t = explore (seedsNext parameter slots) φ t) :
    stepClass parameter slots t σ = stepClass parameter slots t φ := by
  rw [stepClass, stepClass, h]

open scoped Classical in
/-- A partial merge count is at most the full one. -/
theorem hitCount_le_of_le (next : List (SpongeState × SpongeState) → SpongeState)
    (target : List (SpongeState × SpongeState) → Finset SpongeState) (n₀ : ℕ) {n m : ℕ}
    (hnm : n ≤ m) (φ : Equiv.Perm SpongeState) :
    hitCount next target n₀ n φ ≤ hitCount next target n₀ m φ :=
  card_le_card (filter_subset_filter _ (Ico_subset_Ico_right hnm))

open scoped Classical in
/-- **A step failing the merge condition has a block with more than `mergeBound` merge hits**,
among the blocks up to its own. -/
theorem exists_block_of_not_goodMerges {t : ℕ} {φ : Equiv.Perm SpongeState}
    (h : ¬ GoodMerges parameter slots t φ) :
    ∃ b ≤ stepBlock t, mergeBound + 1 ≤ hitCount (seedsNext parameter slots) mergeTarget
      (b * seedCount) (b * seedCount + seedCount) φ := by
  rw [GoodMerges, not_and_or] at h
  rcases h with h | h
  · push Not at h
    obtain ⟨b', hb', hcount⟩ := h
    exact ⟨b', hb'.le, hcount⟩
  · refine ⟨stepBlock t, le_rfl, ?_⟩
    have hle : t ≤ stepBlock t * seedCount + seedCount := by
      rw [stepBlock]
      calc t = seedCount * (t / seedCount) + t % seedCount := (Nat.div_add_mod t seedCount).symm
        _ ≤ seedCount * (t / seedCount) + seedCount :=
          Nat.add_le_add_left (Nat.mod_lt t seedCount_pos).le _
        _ = t / seedCount * seedCount + seedCount := by rw [Nat.mul_comm]
    exact (Nat.not_le.1 h).trans_le (hitCount_le_of_le _ _ _ hle φ)

end events

/-! ## The targets under the merge condition -/

section generic

variable {A B : Type} [Fintype A] [Fintype B]

/-- Filters on the second coordinate compare pointwise (generic, so that no membership at the
sponge types is elaborated). -/
theorem filter_snd_subset (p q : B → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ y, p y → q y) :
    ((univ : Finset (A × B)).filter fun x ↦ p x.2) ⊆ (univ : Finset (A × B)).filter fun x ↦ q x.2 :=
  filter_subset_filter _ (fun x hx ↦ hx) |>.trans (by
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, h _ hx.2⟩)

theorem filter_snd_congr (p q : B → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ y, p y ↔ q y) :
    ((univ : Finset (A × B)).filter fun x ↦ p x.2) =
      (univ : Finset (A × B)).filter fun x ↦ q x.2 :=
  filter_congr fun x _ ↦ h x.2

end generic

section targets

variable (φ : Equiv.Perm SpongeState) {parameter : PublicParameter} {slots : OtherSlots}
  (hdistinct : DistinctSlots parameter slots)
include hdistinct

/-- The class of a step's state is its explicit class. -/
theorem stepClass_eq {b : ℕ} {n : ℕ} (hn : n < seedCount) :
    stepClass parameter slots (seedStep b n) φ =
      classSize φ parameter slots b (blockInput φ parameter slots b n) := by
  rw [stepClass, seedsNext_explore, ← blockInput, historyClass_explore φ parameter slots b hn hn]

/-- A class is at least `1`. -/
theorem one_le_stepClass (t : ℕ) : 1 ≤ stepClass parameter slots t φ := by
  rw [← seedStep_stepBlock t, stepClass_eq φ hdistinct (stepSeedIndex_lt t)]
  exact one_le_classSize φ parameter slots _ (stepSeedIndex_lt t)

open scoped Classical in
/-- **Under the merge condition, the heavy capacities of the previous block of a relevant block
are at most `mergeBound · derivationBlocks`**: at most `mergeBound` merges per round of the
derivation, over fewer than `derivationBlocks` rounds. -/
theorem card_heavy_prevBlock_le {b : ℕ} (hb : RelevantBlock b) (hcell : ¬ CellBlock b)
    {n : ℕ} (hgood : GoodMerges parameter slots (seedStep b n) φ) (hn : n < seedCount) :
    #(univ.filter fun y ↦ 2 ≤ blockFiber φ parameter slots (prevBlock b) y) ≤
      mergeBound * (derivationBlocks - 1) := by
  obtain ⟨round, hround⟩ := Nat.exists_eq_succ_of_ne_zero fun h ↦ hcell (Or.inr h)
  have hprev : prevBlock b = stepOf (stepDomain b) round := by
    rw [prevBlock, hround, Nat.succ_sub_one]
  rw [hprev]
  refine (card_heavy_le_sum_merges φ parameter slots (stepDomain b) round).trans ?_
  have hlt : round + 1 ≤ derivationBlocks - 1 := by
    have := stepRound_lt_of_block hb.1
    omega
  calc (∑ r ∈ range (round + 1), mergesBelow φ parameter slots (stepOf (stepDomain b) r) seedCount)
      ≤ ∑ _r ∈ range (round + 1), mergeBound := by
        refine sum_le_sum fun r hr ↦ ?_
        have hr' := mem_range.1 hr
        have hrel : RelevantBlock (stepOf (stepDomain b) r) :=
          ⟨stepOf_lt _ (by omega), fun hkeys ↦ by
            rw [stepDomain_stepOf] at hkeys
            exact absurd (Or.inl hkeys) hcell⟩
        rw [← hitCount_mergeTarget_eq φ hdistinct hrel le_rfl]
        refine hgood.1 _ ?_
        rw [stepBlock_seedStep b hn]
        conv_rhs => rw [← stepOf_stepDomain_stepRound b, hround]
        rw [stepOf, stepOf]
        exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) domainCount_pos) _
    _ = (round + 1) * mergeBound := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ (derivationBlocks - 1) * mergeBound := Nat.mul_le_mul_right _ hlt
    _ = mergeBound * (derivationBlocks - 1) := Nat.mul_comm _ _

open scoped Classical in
/-- **The violation target of a step of class `1`** holds at most
`|RateBits| · mergeBound · derivationBlocks` states under the merge condition. -/
theorem card_violationTarget_le_of_class_one {t : ℕ}
    (hgood : GoodMerges parameter slots t φ) (hclass : stepClass parameter slots t φ = 1) :
    #(violationTarget parameter slots (explore (seedsNext parameter slots) φ t)) ≤
      Fintype.card RateBits * (mergeBound * derivationBlocks) := by
  obtain ⟨b, n, hn, rfl⟩ : ∃ b n, n < seedCount ∧ t = seedStep b n :=
    ⟨stepBlock t, stepSeedIndex t, stepSeedIndex_lt t, (seedStep_stepBlock t).symm⟩
  rw [violationTarget, length_explore, stepBlock_seedStep b hn]
  split_ifs with hempty
  · rw [card_empty]
    exact Nat.zero_le _
  · rw [not_or, not_not] at hempty
    rw [seedsNext_explore, ← blockInput, historyClass_explore φ parameter slots b hn hn,
      ← stepClass_eq φ hdistinct hn, hclass]
    -- the target: the states whose capacity has weight at least `2`
    have htarget : (univ.filter fun x : SpongeState ↦ 3 ≤ historyWeight
        (explore (seedsNext parameter slots) φ (seedStep b n)) x.2 + 1) =
        univ.filter fun x : SpongeState ↦ x.2 ∈ heavyBelow φ parameter slots b n := by
      refine filter_snd_congr (A := RateBits) (B := CapacityBits)
        (fun y ↦ 3 ≤ historyWeight (explore (seedsNext parameter slots) φ (seedStep b n)) y + 1)
        (fun y ↦ y ∈ heavyBelow φ parameter slots b n) fun y ↦ ?_
      rw [historyWeight_explore φ parameter slots b hn, heavyBelow, heavyG, weightBelow_eq]
      simp only [mem_filter, mem_univ, true_and]
      omega
    rw [htarget, card_filter_snd_mem]
    refine Nat.mul_le_mul_left _ ?_
    refine (card_heavyBelow_le φ parameter slots b hn.le).trans ?_
    have hmerges : mergesBelow φ parameter slots b n ≤ mergeBound := by
      rw [← hitCount_mergeTarget_eq φ hdistinct hempty.1 hn.le]
      have := hgood.2
      rw [stepBlock_seedStep b hn] at this
      exact this
    by_cases hcell : CellBlock b
    · rw [heavyInputsBelow_of_cellBlock φ parameter slots hcell hn.le, card_empty, Nat.zero_add]
      exact hmerges.trans (Nat.le_mul_of_pos_right _ derivationBlocks_pos)
    · refine (Nat.add_le_add (card_heavyInputsBelow_le φ parameter slots hcell hn.le) hmerges).trans
        ?_
      refine (Nat.add_le_add_right (card_heavy_prevBlock_le φ hdistinct hempty.1 hcell hgood hn)
        _).trans ?_
      have := derivationBlocks_pos
      refine le_of_eq ?_
      calc mergeBound * (derivationBlocks - 1) + mergeBound
          = mergeBound * (derivationBlocks - 1 + 1) := by ring
        _ = mergeBound * derivationBlocks := by rw [Nat.sub_add_cancel this]

open scoped Classical in
/-- **The violation target of a step of class `2`** holds at most `|RateBits| · seedCount`
states: the states whose capacity is already read. -/
theorem card_violationTarget_le_of_class_two {t : ℕ}
    (hclass : stepClass parameter slots t φ = 2) :
    #(violationTarget parameter slots (explore (seedsNext parameter slots) φ t)) ≤
      Fintype.card RateBits * seedCount := by
  obtain ⟨b, n, hn, rfl⟩ : ∃ b n, n < seedCount ∧ t = seedStep b n :=
    ⟨stepBlock t, stepSeedIndex t, stepSeedIndex_lt t, (seedStep_stepBlock t).symm⟩
  rw [violationTarget, length_explore, stepBlock_seedStep b hn]
  split_ifs with hempty
  · rw [card_empty]
    exact Nat.zero_le _
  · rw [seedsNext_explore, ← blockInput, historyClass_explore φ parameter slots b hn hn,
      ← stepClass_eq φ hdistinct hn, hclass]
    have hsub : (univ.filter fun x : SpongeState ↦ 3 ≤ historyWeight
        (explore (seedsNext parameter slots) φ (seedStep b n)) x.2 + 2) ⊆
        univ.filter fun x : SpongeState ↦
          x.2 ∈ (inputsBelowG (blockInput φ parameter slots b) n).image fun x ↦ (φ x).2 := by
      refine filter_snd_subset (A := RateBits) (B := CapacityBits)
        (fun y ↦ 3 ≤ historyWeight (explore (seedsNext parameter slots) φ (seedStep b n)) y + 2)
        (fun y ↦ y ∈ (inputsBelowG (blockInput φ parameter slots b) n).image fun x ↦ (φ x).2)
        fun y hy ↦ ?_
      rw [historyWeight_explore φ parameter slots b hn, weightBelow_eq] at hy
      have h1 : 1 ≤ weightG (blockInput φ parameter slots b) (fun x ↦ (φ x).2)
          (classSize φ parameter slots b) n y := by omega
      exact exists_of_one_le_weightG _ _ _ n h1
    refine (card_le_card hsub).trans ?_
    refine (card_filter_snd_mem_image_le (A := RateBits) (B := CapacityBits) _ _).trans ?_
    refine Nat.mul_le_mul_left _ ?_
    rw [inputsBelowG]
    exact card_image_le.trans (by rw [card_range]; exact hn.le)

/-- **The violation target of a step of class `3` or more is empty.** -/
theorem violationTarget_eq_empty_of_three_le {t : ℕ}
    (hclass : 3 ≤ stepClass parameter slots t φ) :
    violationTarget parameter slots (explore (seedsNext parameter slots) φ t) = ∅ := by
  rw [stepClass] at hclass
  rw [violationTarget, ite_eq_left (Or.inr hclass)]

end targets

end leanSphincs.Quantum

namespace leanSphincs.Quantum

variable [Params]

/-! ## The steps of class `2`, generically -/

section genericTwo

variable {State : Type} [DecidableEq State] (x : ℕ → State) (cls : State → ℕ)

open scoped Classical in
/-- **The indices whose class has two elements are at most twice the heavy states**, when a
class size counts the indices with the state. -/
theorem card_filter_cls_eq_two_le (S : ℕ)
    (hcls : ∀ n < S, cls (x n) = #((range S).filter fun m ↦ x m = x n)) :
    #((range S).filter fun n ↦ cls (x n) = 2) ≤ 2 * #(heavyInputsG x cls S) := by
  have hmaps : (((range S).filter fun n ↦ cls (x n) = 2 : Finset ℕ) : Set ℕ).MapsTo x
      (heavyInputsG x cls S) := by
    intro n hn
    rw [coe_filter] at hn
    rw [mem_coe, heavyInputsG, mem_filter, inputsBelowG]
    exact ⟨mem_image.2 ⟨n, hn.1, rfl⟩, hn.2.symm ▸ le_rfl⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  calc (∑ s ∈ heavyInputsG x cls S,
        #(((range S).filter fun n ↦ cls (x n) = 2).filter fun n ↦ x n = s))
      ≤ ∑ _s ∈ heavyInputsG x cls S, 2 := by
        refine sum_le_sum fun s _ ↦ ?_
        by_cases hempty : ((range S).filter fun n ↦ cls (x n) = 2).filter (fun n ↦ x n = s) = ∅
        · rw [hempty, card_empty]
          exact Nat.zero_le _
        · obtain ⟨n, hn⟩ := nonempty_iff_ne_empty.2 hempty
          rw [mem_filter, mem_filter] at hn
          obtain ⟨⟨hnS, hclass⟩, rfl⟩ := hn
          refine le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) ?_
          rw [← hcls n (mem_range.1 hnS), hclass]
    _ = 2 * #(heavyInputsG x cls S) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

end genericTwo

/-! ## The three parts, generically -/

section genericParts

variable {Perm : Type} [Fintype Perm] [DecidableEq Perm]

/-- **A union bound in three parts**: a permutation hitting at some step either breaks a
block condition, or hits at a step of class `1` or `2` under the condition. The counted
predicates are explicit functions with pointwise characterizations, so that the lemma applies
at the concrete types with their own decidability instances. -/
theorem card_filter_exists_hit_le (Hit Good : ℕ → Perm → Prop) (cls : ℕ → Perm → ℕ)
    (Big : ℕ → Perm → Prop) (N B : ℕ) (F : Perm → Prop) [DecidablePred F]
    (hF : ∀ π, F π → ∃ t < N, Hit t π)
    (Bg : ℕ → Perm → Prop) [∀ b, DecidablePred (Bg b)] (hBg : ∀ b π, Big b π → Bg b π)
    (G₁ G₂ : ℕ → Perm → Prop) [∀ t, DecidablePred (G₁ t)] [∀ t, DecidablePred (G₂ t)]
    (hG₁ : ∀ t π, (Good t π ∧ cls t π = 1) ∧ Hit t π → G₁ t π)
    (hG₂ : ∀ t π, (Good t π ∧ cls t π = 2) ∧ Hit t π → G₂ t π)
    (hbig : ∀ t < N, ∀ π, Hit t π → ¬ Good t π → ∃ b < B, Big b π)
    (hcls : ∀ t < N, ∀ π, Hit t π → Good t π → cls t π = 1 ∨ cls t π = 2) :
    #(univ.filter F) ≤
      (∑ b ∈ range B, #(univ.filter (Bg b))) +
      (∑ t ∈ range N, #(univ.filter (G₁ t))) +
      (∑ t ∈ range N, #(univ.filter (G₂ t))) := by
  have hsub : (univ.filter F) ⊆
      ((range B).biUnion fun b ↦ univ.filter (Bg b)) ∪
      ((range N).biUnion fun t ↦ univ.filter (G₁ t)) ∪
      ((range N).biUnion fun t ↦ univ.filter (G₂ t)) := by
    intro π hπ
    rw [mem_filter] at hπ
    obtain ⟨t, ht, hhit⟩ := hF π hπ.2
    simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and, mem_range]
    by_cases hgood : Good t π
    · rcases hcls t ht π hhit hgood with h1 | h2
      · exact Or.inl (Or.inr ⟨t, ht, hG₁ t π ⟨⟨hgood, h1⟩, hhit⟩⟩)
      · exact Or.inr ⟨t, ht, hG₂ t π ⟨⟨hgood, h2⟩, hhit⟩⟩
    · obtain ⟨b, hb, hbig'⟩ := hbig t ht π hhit hgood
      exact Or.inl (Or.inl ⟨b, hb, hBg b π hbig'⟩)
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_biUnion_le)
  exact (card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le)

end genericParts

/-! ## The steps of class `2` and the three parts, at the sponge -/

section classTwo

variable (φ : Equiv.Perm SpongeState) {parameter : PublicParameter} {slots : OtherSlots}

open scoped Classical in
/-- **The seeds of a block whose class has two seeds** are at most twice its heavy classes. -/
theorem card_filter_classSize_eq_two_le (b : ℕ) :
    #((range seedCount).filter fun n ↦
      classSize φ parameter slots b (blockInput φ parameter slots b n) = 2) ≤
      2 * #(heavyInputsBelow φ parameter slots b seedCount) :=
  card_filter_cls_eq_two_le _ _ seedCount fun n _ ↦ by
    rw [classSize, card_filter_range_eq]

end classTwo

section assembly

variable {parameter : PublicParameter} {slots : OtherSlots}
  (hdistinct : DistinctSlots parameter slots)
include hdistinct

open scoped Classical in
/-- **The permutations with a violation hit, in three parts**: a block with more than
`mergeBound` merge hits; a step of class `1` hitting under the merge condition; a step of class
`2` hitting under the merge condition. -/
theorem card_hitsBefore_violation_le :
    #(univ.filter fun φ : Equiv.Perm SpongeState ↦
      HitsBefore (seedsNext parameter slots) (violationTarget parameter slots) seedSteps φ) ≤
      (∑ b ∈ range (domainCount * derivationBlocks), #(univ.filter fun φ : Equiv.Perm SpongeState ↦
        mergeBound + 1 ≤ hitCount (seedsNext parameter slots) mergeTarget (b * seedCount)
          (b * seedCount + seedCount) φ)) +
      (∑ t ∈ range seedSteps, #(univ.filter fun φ : Equiv.Perm SpongeState ↦
        (GoodMerges parameter slots t φ ∧ stepClass parameter slots t φ = 1) ∧
          HitsAt (seedsNext parameter slots) (violationTarget parameter slots) t φ)) +
      (∑ t ∈ range seedSteps, #(univ.filter fun φ : Equiv.Perm SpongeState ↦
        (GoodMerges parameter slots t φ ∧ stepClass parameter slots t φ = 2) ∧
          HitsAt (seedsNext parameter slots) (violationTarget parameter slots) t φ)) :=
  card_filter_exists_hit_le
    (HitsAt (seedsNext parameter slots) (violationTarget parameter slots))
    (GoodMerges parameter slots) (stepClass parameter slots)
    (fun b φ ↦ mergeBound + 1 ≤ hitCount (seedsNext parameter slots) mergeTarget (b * seedCount)
      (b * seedCount + seedCount) φ)
    seedSteps (domainCount * derivationBlocks)
    (fun φ ↦ HitsBefore (seedsNext parameter slots) (violationTarget parameter slots) seedSteps φ)
    (fun _ h ↦ h)
    (fun b φ ↦ mergeBound + 1 ≤ hitCount (seedsNext parameter slots) mergeTarget (b * seedCount)
      (b * seedCount + seedCount) φ)
    (fun _ _ h ↦ h)
    (fun t φ ↦ (GoodMerges parameter slots t φ ∧ stepClass parameter slots t φ = 1) ∧
      HitsAt (seedsNext parameter slots) (violationTarget parameter slots) t φ)
    (fun t φ ↦ (GoodMerges parameter slots t φ ∧ stepClass parameter slots t φ = 2) ∧
      HitsAt (seedsNext parameter slots) (violationTarget parameter slots) t φ)
    (fun _ _ h ↦ h) (fun _ _ h ↦ h)
    (fun t ht φ _ hgood ↦ by
      obtain ⟨b, hb, hcount⟩ := exists_block_of_not_goodMerges parameter slots hgood
      exact ⟨b, lt_of_le_of_lt hb (stepBlock_lt_of_lt ht), hcount⟩)
    fun t _ φ hhit _ ↦ by
      have hone := one_le_stepClass φ hdistinct t
      rcases Nat.lt_or_ge (stepClass parameter slots t φ) 3 with hlt | hge
      · omega
      · exfalso
        have := hhit.2
        rw [violationTarget_eq_empty_of_three_le φ hdistinct hge] at this
        exact absurd this (Finset.notMem_empty _)

end assembly

end leanSphincs.Quantum

namespace leanSphincs.Quantum

variable [Params]

/-! ## Generic helpers for the counts -/

section genericCounts

variable {Perm : Type} [Fintype Perm] [DecidableEq Perm]

/-- A filter by a predicate preserved along a relation is closed under it. -/
theorem filter_closed_of_imp (P : Perm → Prop) [DecidablePred P] (R : Perm → Perm → Prop)
    (hP : ∀ π σ, R σ π → P π → P σ) :
    ∀ π ∈ univ.filter P, ∀ σ, R σ π → σ ∈ univ.filter P := by
  intro π hπ σ hσ
  rw [mem_filter] at hπ ⊢
  exact ⟨mem_univ _, hP π σ hσ hπ.2⟩

/-- Counting the pairs `(i, π)` either way. -/
theorem sum_card_filter_comm {ι : Type} (s : Finset ι) (P : ι → Perm → Prop)
    [∀ i π, Decidable (P i π)] :
    ∑ i ∈ s, #(univ.filter fun π ↦ P i π) = ∑ π, #(s.filter fun i ↦ P i π) := by
  simp only [card_filter]
  exact sum_comm

/-- The pairs with a fixed first coordinate are at most all permutations. -/
theorem card_filter_le_card_perm (P : Perm → Prop) [DecidablePred P] :
    #(univ.filter P) ≤ Fintype.card Perm :=
  card_le_univ _

/-- A bound on the elements of a filter, from a bound under the predicate. -/
theorem forall_mem_filter_of_imp (P : Perm → Prop) [DecidablePred P] (f : Perm → ℕ) (c : ℕ)
    (h : ∀ π, P π → f π ≤ c) : ∀ π ∈ univ.filter P, f π ≤ c := by
  intro π hπ
  rw [mem_filter] at hπ
  exact h π hπ.2

end genericCounts

/-- The steps of `B` blocks of `S` steps, counted block by block. -/
theorem card_filter_range_mul_le (B S : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    #((range (B * S)).filter P) ≤ ∑ b ∈ range B, #((range S).filter fun n ↦ P (b * S + n)) := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · rw [Nat.mul_zero, range_zero, filter_empty, card_empty]
    exact Nat.zero_le _
  have hsub : (range (B * S)).filter P ⊆ (range B).biUnion fun b ↦
      ((range S).filter fun n ↦ P (b * S + n)).image fun n ↦ b * S + n := by
    intro t ht
    rw [mem_filter, mem_range] at ht
    rw [mem_biUnion]
    refine ⟨t / S, mem_range.2 (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht.1)), ?_⟩
    rw [mem_image]
    refine ⟨t % S, ?_, Nat.div_add_mod' t S⟩
    rw [mem_filter, mem_range, Nat.div_add_mod' t S]
    exact ⟨Nat.mod_lt _ hS, ht.2⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun b _ ↦ card_image_le))

/-! ## The three parts, bounded -/

section parts

variable {parameter : PublicParameter} {slots : OtherSlots}
  (hdistinct : DistinctSlots parameter slots)

/-- The unexplored states: the gap of the swap argument. -/
abbrev stateGap : ℕ := Fintype.card SpongeState - seedSteps

theorem seedStep_block_le {b : ℕ} (hb : b < domainCount * derivationBlocks) :
    b * seedCount + seedCount ≤ seedSteps := by
  rw [seedSteps]
  calc b * seedCount + seedCount = (b + 1) * seedCount := by ring
    _ ≤ domainCount * derivationBlocks * seedCount := Nat.mul_le_mul_right _ hb

open scoped Classical in
/-- **Part one**: the permutations with more than `mergeBound` merge hits in a block, by the
binomial tail at the target bound `|RateBits| · seedCount`. -/
theorem card_bigBlock_mul_le {b : ℕ} (hb : b < domainCount * derivationBlocks) :
    #(univ.filter fun φ : Equiv.Perm SpongeState ↦ mergeBound + 1 ≤
      hitCount (seedsNext parameter slots) mergeTarget (b * seedCount)
        (b * seedCount + seedCount) φ) * stateGap ^ (mergeBound + 1) ≤
      seedCount.choose (mergeBound + 1) *
        ((Fintype.card RateBits * seedCount) ^ (mergeBound + 1) *
          Fintype.card (Equiv.Perm SpongeState)) := by
  have h := card_filter_le_hitCount_mul_le (seedsNext parameter slots) mergeTarget
    (b * seedCount) (Fintype.card RateBits * seedCount) card_mergeTarget_le
    (b * seedCount + seedCount) (Nat.le_add_right _ _) (mergeBound + 1)
  rw [Nat.add_sub_cancel_left] at h
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.sub_le_sub_left (seedStep_block_le hb) _) _)) h

include hdistinct

open scoped Classical in
/-- **Part two**: at a step, the permutations of class `1` under the merge condition that hit,
by the swap argument on the closed event at the target bound
`|RateBits| · mergeBound · derivationBlocks`. -/
theorem card_classOne_hit_mul_le {t : ℕ} (ht : t < seedSteps) :
    #(univ.filter fun φ : Equiv.Perm SpongeState ↦
      (GoodMerges parameter slots t φ ∧ stepClass parameter slots t φ = 1) ∧
        HitsAt (seedsNext parameter slots) (violationTarget parameter slots) t φ) * stateGap ≤
      Fintype.card (Equiv.Perm SpongeState) *
        (Fintype.card RateBits * (mergeBound * derivationBlocks)) := by
  have h := card_filter_hitsAt_mul_le (seedsNext parameter slots) (violationTarget parameter slots)
    t (Fintype.card RateBits * (mergeBound * derivationBlocks))
    (univ.filter fun φ : Equiv.Perm SpongeState ↦
      GoodMerges parameter slots t φ ∧ stepClass parameter slots t φ = 1)
    (filter_closed_of_imp _ _ fun π σ hσ hπ ↦
      ⟨goodMerges_of_explore_eq parameter slots hσ hπ.1,
        (stepClass_eq_of_explore_eq parameter slots hσ).trans hπ.2⟩)
    (forall_mem_filter_of_imp _ _ _ fun π hπ ↦
      card_violationTarget_le_of_class_one π hdistinct hπ.1 hπ.2)
  rw [filter_filter] at h
  refine le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left ht.le _)) (h.trans ?_)
  exact Nat.mul_le_mul_right _ (card_filter_le_card_perm _)

open scoped Classical in
/-- **Part three, at a step**: the permutations of class `2` under the merge condition that
hit, at the target bound `|RateBits| · seedCount`, against the permutations of class `2`. -/
theorem card_classTwo_hit_mul_le {t : ℕ} (ht : t < seedSteps) :
    #(univ.filter fun φ : Equiv.Perm SpongeState ↦
      (GoodMerges parameter slots t φ ∧ stepClass parameter slots t φ = 2) ∧
        HitsAt (seedsNext parameter slots) (violationTarget parameter slots) t φ) * stateGap ≤
      #(univ.filter fun φ : Equiv.Perm SpongeState ↦
        GoodMerges parameter slots t φ ∧ stepClass parameter slots t φ = 2) *
        (Fintype.card RateBits * seedCount) := by
  have h := card_filter_hitsAt_mul_le (seedsNext parameter slots) (violationTarget parameter slots)
    t (Fintype.card RateBits * seedCount)
    (univ.filter fun φ : Equiv.Perm SpongeState ↦
      GoodMerges parameter slots t φ ∧ stepClass parameter slots t φ = 2)
    (filter_closed_of_imp _ _ fun π σ hσ hπ ↦
      ⟨goodMerges_of_explore_eq parameter slots hσ hπ.1,
        (stepClass_eq_of_explore_eq parameter slots hσ).trans hπ.2⟩)
    (forall_mem_filter_of_imp _ _ _ fun π hπ ↦
      card_violationTarget_le_of_class_two π hdistinct hπ.2)
  rw [filter_filter] at h
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left ht.le _)) h

open scoped Classical in
/-- **The steps of class `2` of a block under the merge condition** are at most
`2 · mergeBound · (derivationBlocks - 1)`, for every permutation. -/
theorem card_filter_classTwo_block_le (φ : Equiv.Perm SpongeState) {b : ℕ}
    (hb : b < domainCount * derivationBlocks) :
    #((range seedCount).filter fun n ↦ GoodMerges parameter slots (seedStep b n) φ ∧
      stepClass parameter slots (seedStep b n) φ = 2) ≤
      2 * (mergeBound * (derivationBlocks - 1)) := by
  by_cases hempty : ((range seedCount).filter fun n ↦ GoodMerges parameter slots (seedStep b n) φ ∧
      stepClass parameter slots (seedStep b n) φ = 2) = ∅
  · rw [hempty, card_empty]
    exact Nat.zero_le _
  obtain ⟨n₀, hn₀⟩ := nonempty_iff_ne_empty.2 hempty
  rw [mem_filter, mem_range] at hn₀
  have hsub : ((range seedCount).filter fun n ↦ GoodMerges parameter slots (seedStep b n) φ ∧
      stepClass parameter slots (seedStep b n) φ = 2) ⊆
      (range seedCount).filter fun n ↦
        classSize φ parameter slots b (blockInput φ parameter slots b n) = 2 := by
    intro n hn
    rw [mem_filter, mem_range] at hn ⊢
    rw [stepClass_eq φ hdistinct hn.1] at hn
    exact ⟨hn.1, hn.2.2⟩
  refine (card_le_card hsub).trans ((card_filter_classSize_eq_two_le φ b).trans ?_)
  refine Nat.mul_le_mul_left _ ?_
  by_cases hcell : CellBlock b
  · rw [heavyInputsBelow_of_cellBlock φ parameter slots hcell le_rfl, card_empty]
    exact Nat.zero_le _
  · have hrel : RelevantBlock b := ⟨hb, fun hkeys ↦ absurd (Or.inl hkeys) hcell⟩
    exact (card_heavyInputsBelow_le φ parameter slots hcell le_rfl).trans
      (card_heavy_prevBlock_le φ hdistinct hrel hcell hn₀.2.1 hn₀.1)

open scoped Classical in
/-- **The steps of class `2` under the merge condition, over all steps and permutations.** -/
theorem sum_card_classTwo_le :
    (∑ t ∈ range seedSteps, #(univ.filter fun φ : Equiv.Perm SpongeState ↦
      GoodMerges parameter slots t φ ∧ stepClass parameter slots t φ = 2)) ≤
      Fintype.card (Equiv.Perm SpongeState) *
        (domainCount * derivationBlocks * (2 * (mergeBound * (derivationBlocks - 1)))) := by
  rw [sum_card_filter_comm]
  calc (∑ φ : Equiv.Perm SpongeState, #((range seedSteps).filter fun t ↦
        GoodMerges parameter slots t φ ∧ stepClass parameter slots t φ = 2))
      ≤ ∑ _φ : Equiv.Perm SpongeState,
          domainCount * derivationBlocks * (2 * (mergeBound * (derivationBlocks - 1))) := by
        refine sum_le_sum fun φ _ ↦ ?_
        rw [seedSteps]
        refine (card_filter_range_mul_le _ _ _).trans ?_
        calc (∑ b ∈ range (domainCount * derivationBlocks), #((range seedCount).filter fun n ↦
              GoodMerges parameter slots (b * seedCount + n) φ ∧
                stepClass parameter slots (b * seedCount + n) φ = 2))
            ≤ ∑ _b ∈ range (domainCount * derivationBlocks),
                2 * (mergeBound * (derivationBlocks - 1)) :=
              sum_le_sum fun b hb ↦
                card_filter_classTwo_block_le hdistinct φ (mem_range.1 hb)
          _ = domainCount * derivationBlocks * (2 * (mergeBound * (derivationBlocks - 1))) := by
              rw [sum_const, card_range, smul_eq_mul]
    _ = Fintype.card (Equiv.Perm SpongeState) *
          (domainCount * derivationBlocks * (2 * (mergeBound * (derivationBlocks - 1)))) := by
        rw [sum_const, card_univ, smul_eq_mul]

end parts

end leanSphincs.Quantum

namespace leanSphincs.Quantum

variable [Params]

/-! ## The violation hits, as a fraction of the permutations -/

/-- The arithmetic of the three parts, over variables (never run on the concrete
cardinalities): from `W ≤ X + Y + Z`, `X · G^(M+1) ≤ P · C₁`, `Y · G ≤ P · C₂` and
`Z · G ≤ P · C₃`, `W · G^(M+1) ≤ P · (C₁ + (C₂ + C₃) · G^M)`. -/
theorem parts_arith (W X Y Z G P C₁ C₂ C₃ : ℕ) {M : ℕ} (h : W ≤ X + Y + Z)
    (h1 : X * G ^ (M + 1) ≤ P * C₁) (h2 : Y * G ≤ P * C₂) (h3 : Z * G ≤ P * C₃) :
    W * G ^ (M + 1) ≤ P * (C₁ + (C₂ + C₃) * G ^ M) := by
  have hgap : G ^ (M + 1) = G * G ^ M := pow_succ' G M
  calc W * G ^ (M + 1) ≤ (X + Y + Z) * G ^ (M + 1) := Nat.mul_le_mul_right _ h
    _ = X * G ^ (M + 1) + (Y * G + Z * G) * G ^ M := by rw [hgap]; ring
    _ ≤ P * C₁ + (P * C₂ + P * C₃) * G ^ M :=
        Nat.add_le_add h1 (Nat.mul_le_mul_right _ (Nat.add_le_add h2 h3))
    _ = P * (C₁ + (C₂ + C₃) * G ^ M) := by ring

section genericAssembly

variable {Perm : Type} [Fintype Perm] [DecidableEq Perm]

/-- **The three parts assembled, generically**: from the union bound and the three parts'
bounds, the hitting permutations times `G^(M+1)` are at most `P` times the parts' bounds. -/
theorem card_filter_violation_mul_le (F : Perm → Prop) [DecidablePred F]
    (Bg : ℕ → Perm → Prop) [∀ b, DecidablePred (Bg b)]
    (G₁ G₂ E₂ : ℕ → Perm → Prop) [∀ t, DecidablePred (G₁ t)] [∀ t, DecidablePred (G₂ t)]
    [∀ t, DecidablePred (E₂ t)] (N B G P c₁ x₁ c₂ c₃ d : ℕ) {M : ℕ}
    (h : #(univ.filter F) ≤
      (∑ b ∈ range B, #(univ.filter (Bg b))) + (∑ t ∈ range N, #(univ.filter (G₁ t))) +
        (∑ t ∈ range N, #(univ.filter (G₂ t))))
    (h1 : ∀ b < B, #(univ.filter (Bg b)) * G ^ (M + 1) ≤ c₁ * (x₁ * P))
    (h2 : ∀ t < N, #(univ.filter (G₁ t)) * G ≤ P * c₂)
    (h3 : ∀ t < N, #(univ.filter (G₂ t)) * G ≤ #(univ.filter (E₂ t)) * c₃)
    (h4 : (∑ t ∈ range N, #(univ.filter (E₂ t))) ≤ P * d) :
    #(univ.filter F) * G ^ (M + 1) ≤
      P * (B * (c₁ * x₁) + (N * c₂ + d * c₃) * G ^ M) := by
  refine parts_arith _ _ _ _ G P _ _ _ h ?_ ?_ ?_
  · rw [sum_mul]
    calc (∑ b ∈ range B, #(univ.filter (Bg b)) * G ^ (M + 1))
        ≤ ∑ _b ∈ range B, c₁ * (x₁ * P) := sum_le_sum fun b hb ↦ h1 b (mem_range.1 hb)
      _ = P * (B * (c₁ * x₁)) := by rw [sum_const, card_range, smul_eq_mul]; ring
  · rw [sum_mul]
    calc (∑ t ∈ range N, #(univ.filter (G₁ t)) * G)
        ≤ ∑ _t ∈ range N, P * c₂ := sum_le_sum fun t ht ↦ h2 t (mem_range.1 ht)
      _ = P * (N * c₂) := by rw [sum_const, card_range, smul_eq_mul]; ring
  · rw [sum_mul]
    calc (∑ t ∈ range N, #(univ.filter (G₂ t)) * G)
        ≤ ∑ t ∈ range N, #(univ.filter (E₂ t)) * c₃ := sum_le_sum fun t ht ↦ h3 t (mem_range.1 ht)
      _ = (∑ t ∈ range N, #(univ.filter (E₂ t))) * c₃ := (sum_mul _ _ _).symm
      _ ≤ P * d * c₃ := Nat.mul_le_mul_right _ h4
      _ = P * (d * c₃) := Nat.mul_assoc _ _ _

end genericAssembly

section fractions

variable {parameter : PublicParameter} {slots : OtherSlots}
  (hdistinct : DistinctSlots parameter slots)
include hdistinct

open scoped Classical in
/-- **The permutations with a violation hit, counted**: times the gap to the power
`mergeBound + 1`, at most all permutations times the three parts' bounds. -/
theorem card_hitsBefore_violation_mul_le :
    #(univ.filter fun φ : Equiv.Perm SpongeState ↦
      HitsBefore (seedsNext parameter slots) (violationTarget parameter slots) seedSteps φ) *
        stateGap ^ (mergeBound + 1) ≤
      Fintype.card (Equiv.Perm SpongeState) *
        (domainCount * derivationBlocks *
            (seedCount.choose (mergeBound + 1) *
              (Fintype.card RateBits * seedCount) ^ (mergeBound + 1)) +
          (seedSteps * (Fintype.card RateBits * (mergeBound * derivationBlocks)) +
            domainCount * derivationBlocks * (2 * (mergeBound * (derivationBlocks - 1))) *
              (Fintype.card RateBits * seedCount)) * stateGap ^ mergeBound) :=
  card_filter_violation_mul_le
    (fun φ ↦ HitsBefore (seedsNext parameter slots) (violationTarget parameter slots) seedSteps φ)
    (fun b φ ↦ mergeBound + 1 ≤ hitCount (seedsNext parameter slots) mergeTarget (b * seedCount)
      (b * seedCount + seedCount) φ)
    (fun t φ ↦ (GoodMerges parameter slots t φ ∧ stepClass parameter slots t φ = 1) ∧
      HitsAt (seedsNext parameter slots) (violationTarget parameter slots) t φ)
    (fun t φ ↦ (GoodMerges parameter slots t φ ∧ stepClass parameter slots t φ = 2) ∧
      HitsAt (seedsNext parameter slots) (violationTarget parameter slots) t φ)
    (fun t φ ↦ GoodMerges parameter slots t φ ∧ stepClass parameter slots t φ = 2)
    seedSteps (domainCount * derivationBlocks) stateGap (Fintype.card (Equiv.Perm SpongeState))
    (seedCount.choose (mergeBound + 1)) ((Fintype.card RateBits * seedCount) ^ (mergeBound + 1))
    (Fintype.card RateBits * (mergeBound * derivationBlocks)) (Fintype.card RateBits * seedCount)
    (domainCount * derivationBlocks * (2 * (mergeBound * (derivationBlocks - 1))))
    (M := mergeBound)
    (card_hitsBefore_violation_le hdistinct) (fun _ hb ↦ card_bigBlock_mul_le hb)
    (fun _ ht ↦ card_classOne_hit_mul_le hdistinct ht)
    (fun _ ht ↦ card_classTwo_hit_mul_le hdistinct ht) (sum_card_classTwo_le hdistinct)

end fractions

end leanSphincs.Quantum

namespace leanSphincs.Quantum

variable [Params]

/-! ## Over the public parts -/

section genericProduct

variable {K I Sl : Type} [Fintype K] [Fintype I] [Fintype Sl]

/-- **A count over triples with a condition on the third coordinate**: the triples satisfying
`F` are at most `|K|` times (the bad third coordinates times `|I|`, plus every third coordinate
times the bound `c` holding when the third coordinate is good), everything times `g`. -/
theorem card_filter_prod3_mul_le (F : K × I × Sl → Prop) [DecidablePred F] (D : Sl → Prop)
    [DecidablePred D] (f : K → I → Sl → Prop) [∀ k i s, Decidable (f k i s)]
    (hF : ∀ x, F x ↔ f x.1 x.2.1 x.2.2) (c g : ℕ)
    (hgood : ∀ k s, D s → #(univ.filter fun i ↦ f k i s) * g ≤ c) :
    #(univ.filter F) * g ≤
      Fintype.card K *
        (#(univ.filter fun s ↦ ¬ D s) * (Fintype.card I * g) + Fintype.card Sl * c) := by
  have hsplit : #(univ.filter F) = ∑ k, ∑ s, #(univ.filter fun i ↦ f k i s) := by
    rw [filter_congr fun x _ ↦ hF x, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [card_filter]
  have hinner : ∀ k, (∑ s, #(univ.filter fun i ↦ f k i s)) * g ≤
      #(univ.filter fun s ↦ ¬ D s) * (Fintype.card I * g) + Fintype.card Sl * c := by
    intro k
    rw [sum_mul]
    calc (∑ s, #(univ.filter fun i ↦ f k i s) * g)
        ≤ ∑ s, ((if D s then 0 else 1) * (Fintype.card I * g) + c) := by
          refine sum_le_sum fun s _ ↦ ?_
          by_cases hs : D s
          · rw [ite_eq_left hs, Nat.zero_mul, Nat.zero_add]
            exact hgood k s hs
          · rw [ite_eq_right hs, Nat.one_mul]
            refine le_trans (Nat.mul_le_mul_right _ (card_le_univ _)) (Nat.le_add_right _ _)
      _ = #(univ.filter fun s ↦ ¬ D s) * (Fintype.card I * g) + Fintype.card Sl * c := by
          rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← sum_mul, card_filter]
          congr 2
          refine sum_congr rfl fun s _ ↦ ?_
          by_cases hs : D s
          · rw [ite_eq_left hs, ite_eq_right (not_not.2 hs)]
          · rw [ite_eq_right hs, ite_eq_left hs]
  rw [hsplit, sum_mul]
  calc (∑ k, (∑ s, #(univ.filter fun i ↦ f k i s)) * g)
      ≤ ∑ _k : K, (#(univ.filter fun s ↦ ¬ D s) * (Fintype.card I * g) + Fintype.card Sl * c) :=
        sum_le_sum fun k _ ↦ hinner k
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

end genericProduct

section genericFunctions

/-! The counts of the distinct-slots condition, over functions `I → V` on abstract types. -/

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] [AddCommGroup V]

/-- The functions sending `i` to a given value: at most `|V| ^ (|I| - 1)`. -/
theorem card_filter_apply_eq_le (i : I) (v : V) :
    #(univ.filter fun f : I → V ↦ f i = v) ≤ Fintype.card V ^ (Fintype.card I - 1) := by
  have h := card_filter_agree_le {i} (fun _ ↦ v)
  rw [card_singleton] at h
  refine le_trans (le_of_eq (congrArg card (filter_congr fun f _ ↦ ?_))) h
  simp only [mem_singleton, forall_eq]

/-- The functions agreeing at two distinct points: at most `|V| ^ (|I| - 1)`. -/
theorem card_filter_apply_eq_apply_le {i i' : I} (hne : i ≠ i') :
    #(univ.filter fun f : I → V ↦ f i = f i') ≤ Fintype.card V ^ (Fintype.card I - 1) := by
  have hsub : (univ.filter fun f : I → V ↦ f i = f i') ⊆
      (univ : Finset V).biUnion fun v ↦ univ.filter fun f : I → V ↦ ∀ r ∈ ({i, i'} : Finset I),
        f r = (fun _ ↦ v) r := by
    intro f hf
    rw [mem_filter] at hf
    rw [mem_biUnion]
    refine ⟨f i, mem_univ _, ?_⟩
    rw [mem_filter]
    refine ⟨mem_univ _, fun r hr ↦ ?_⟩
    rcases mem_insert.1 hr with rfl | hr
    · rfl
    · rw [mem_singleton.1 hr]
      exact hf.2.symm
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc (∑ v : V, #(univ.filter fun f : I → V ↦ ∀ r ∈ ({i, i'} : Finset I), f r = (fun _ ↦ v) r))
      ≤ ∑ _v : V, Fintype.card V ^ (Fintype.card I - 2) := by
        refine sum_le_sum fun v _ ↦ ?_
        have h := card_filter_agree_le ({i, i'} : Finset I) (fun _ ↦ v)
        rw [card_pair hne] at h
        exact h
    _ = Fintype.card V * Fintype.card V ^ (Fintype.card I - 2) := by
        rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ Fintype.card V ^ (Fintype.card I - 1) := by
        have hI : 2 ≤ Fintype.card I := by
          have := Fintype.card_le_of_injective (fun b : Bool ↦ if b then i else i') fun b b' h ↦ by
            cases b <;> cases b' <;> simp_all
          rwa [Fintype.card_bool] at this
        rw [← pow_succ', show Fintype.card I - 2 + 1 = Fintype.card I - 1 by omega]

/-- **The functions that are not injective**: at most `|I|² · |V| ^ (|I| - 1)`. -/
theorem card_not_injective_le :
    #(univ.filter fun f : I → V ↦ ¬ Function.Injective f) ≤
      Fintype.card I * Fintype.card I * Fintype.card V ^ (Fintype.card I - 1) := by
  have hsub : (univ.filter fun f : I → V ↦ ¬ Function.Injective f) ⊆
      (univ : Finset (I × I)).biUnion fun p ↦
        if p.1 = p.2 then ∅ else univ.filter fun f : I → V ↦ f p.1 = f p.2 := by
    intro f hf
    rw [mem_filter, Function.Injective] at hf
    push Not at hf
    obtain ⟨i, i', heq, hne⟩ := hf.2
    rw [mem_biUnion]
    refine ⟨(i, i'), mem_univ _, ?_⟩
    rw [ite_eq_right hne, mem_filter]
    exact ⟨mem_univ _, heq⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc (∑ p : I × I, #(if p.1 = p.2 then ∅ else univ.filter fun f : I → V ↦ f p.1 = f p.2))
      ≤ ∑ _p : I × I, Fintype.card V ^ (Fintype.card I - 1) := by
        refine sum_le_sum fun p _ ↦ ?_
        by_cases hp : p.1 = p.2
        · rw [ite_eq_left hp, card_empty]
          exact Nat.zero_le _
        · rw [ite_eq_right hp]
          exact card_filter_apply_eq_apply_le hp
    _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul]

/-- **The functions taking a value in a set somewhere**: at most
`|I| · |vals| · |V| ^ (|I| - 1)`. -/
theorem card_exists_mem_le (vals : Finset V) :
    #(univ.filter fun f : I → V ↦ ∃ i, f i ∈ vals) ≤
      Fintype.card I * #vals * Fintype.card V ^ (Fintype.card I - 1) := by
  have hsub : (univ.filter fun f : I → V ↦ ∃ i, f i ∈ vals) ⊆
      ((univ : Finset I) ×ˢ vals).biUnion fun p ↦ univ.filter fun f : I → V ↦ f p.1 = p.2 := by
    intro f hf
    rw [mem_filter] at hf
    obtain ⟨i, hi⟩ := hf.2
    rw [mem_biUnion]
    refine ⟨(i, f i), mem_product.2 ⟨mem_univ _, hi⟩, ?_⟩
    rw [mem_filter]
    exact ⟨mem_univ _, rfl⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc (∑ p ∈ (univ : Finset I) ×ˢ vals, #(univ.filter fun f : I → V ↦ f p.1 = p.2))
      ≤ ∑ _p ∈ (univ : Finset I) ×ˢ vals, Fintype.card V ^ (Fintype.card I - 1) :=
        sum_le_sum fun p _ ↦ card_filter_apply_eq_le p.1 p.2
    _ = _ := by rw [sum_const, card_product, card_univ, smul_eq_mul]

end genericFunctions

end leanSphincs.Quantum

namespace leanSphincs.Quantum

variable [Params]

/-! ## The distinct-slots condition, counted -/

/-- The pairs of a round and another derivation: the indices of the slots. -/
abbrev SlotIndex : Type := Fin derivationBlocks × OtherDomain

/-- The slots as one function of the slot indices. -/
noncomputable def slotsEquiv : (SlotIndex → RateBits) ≃ OtherSlots :=
  Equiv.curry _ _ _

/-- The hidden derivations' cells at a parameter. -/
noncomputable def hiddenCells (parameter : PublicParameter) : Finset RateBits :=
  (univ : Finset (HiddenDomain × MasterSeed)).image fun p ↦ stagedCell parameter p.1.1 p.2

theorem card_hiddenCells_le (parameter : PublicParameter) :
    #(hiddenCells parameter) ≤ domainCount * seedCount := by
  rw [hiddenCells]
  refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_prod, seedCount_eq]

open scoped Classical in
/-- **The slots failing the distinct-slots condition at a parameter**: at most
`(|SlotIndex|² + |SlotIndex| · domainCount · seedCount) · |RateBits| ^ (|SlotIndex| - 1)`. -/
theorem card_not_distinctSlots_le (parameter : PublicParameter) :
    #(univ.filter fun slots : OtherSlots ↦ ¬ DistinctSlots parameter slots) ≤
      (Fintype.card SlotIndex * Fintype.card SlotIndex +
          Fintype.card SlotIndex * (domainCount * seedCount)) *
        Fintype.card RateBits ^ (Fintype.card SlotIndex - 1) := by
  -- the condition on the curried slots is the condition on the function
  have hiff : ∀ f : SlotIndex → RateBits,
      (¬ Function.Injective f ∨ ∃ i, f i ∈ hiddenCells parameter) ↔
        ¬ DistinctSlots parameter (slotsEquiv f) := by
    intro f
    have hfun : (fun p : SlotIndex ↦ slotsEquiv f p.1 p.2) = f := funext fun _ ↦ rfl
    rw [DistinctSlots, not_and_or, hfun]
    refine or_congr Iff.rfl ?_
    push Not
    constructor
    · rintro ⟨⟨k, domain⟩, hmem⟩
      obtain ⟨⟨domain', seed⟩, -, hcell⟩ := mem_image.1 hmem
      exact ⟨k, domain, domain', seed, hcell.symm⟩
    · rintro ⟨k, domain, domain', seed, h⟩
      exact ⟨(k, domain), mem_image.2 ⟨(domain', seed), mem_univ _, h.symm⟩⟩
  have heq := card_filter_equiv_eq slotsEquiv
    (fun f : SlotIndex → RateBits ↦ ¬ Function.Injective f ∨ ∃ i, f i ∈ hiddenCells parameter)
    (fun slots : OtherSlots ↦ ¬ DistinctSlots parameter slots) hiff
  rw [← heq, filter_or]
  refine (card_union_le _ _).trans ?_
  rw [Nat.add_mul]
  refine Nat.add_le_add card_not_injective_le ((card_exists_mem_le _).trans ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_hiddenCells_le parameter))

/-! ## The inner permutations at a public part -/

/-- A public part failing the fiber condition, as a table of keys, inner permutation and
slots, has a violation hit in the exploration of its public permutation. -/
theorem hitsBefore_of_not_goodPublicFibers (keys : SpongeKeys RateBits CapacityBits)
    (inner : Equiv.Perm SpongeState) (slots : DerivationSlots)
    (hdistinct : DistinctSlots (slotParameter slots.1) slots.2)
    (h : ¬ GoodPublicFibers (keys, inner, slots) 2) :
    HitsBefore (seedsNext (slotParameter slots.1) slots.2)
      (violationTarget (slotParameter slots.1) slots.2) seedSteps (spongePerm keys inner) := by
  have hex := exists_hitsAt_of_not_goodPublicFibers (P := (keys, inner, slots)) hdistinct h
  obtain ⟨t, ht, hhit⟩ := hex
  exact ⟨t, ht, hhit⟩

/-- A filter is at most the filter by a predicate its image under a bijection satisfies
(generic, with no decidable equality of the type). -/
theorem card_filter_le_of_imp_equiv {A : Type} [Fintype A] (e : A ≃ A) (p q : A → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ a, p a → q (e a)) :
    #(univ.filter p) ≤ #(univ.filter q) := by
  refine card_le_card_of_injOn e ?_ fun a _ a' _ hab ↦ e.injective hab
  intro a ha
  rw [coe_filter] at ha
  rw [mem_coe, mem_filter]
  exact ⟨mem_univ _, h a ha.2⟩

open scoped Classical in
/-- **At a public part whose slots are distinct, the inner permutations failing the fiber
condition are at most the permutations with a violation hit.** -/
theorem card_filter_inner_le (keys : SpongeKeys RateBits CapacityBits) (slots : DerivationSlots)
    (hdistinct : DistinctSlots (slotParameter slots.1) slots.2) :
    #(univ.filter fun inner : Equiv.Perm SpongeState ↦
      ¬ GoodPublicFibers (keys, inner, slots) 2) ≤
      #(univ.filter fun φ : Equiv.Perm SpongeState ↦
        HitsBefore (seedsNext (slotParameter slots.1) slots.2)
          (violationTarget (slotParameter slots.1) slots.2) seedSteps φ) :=
  card_filter_le_of_imp_equiv (spongePermEquivOfKeys keys)
    (fun inner : Equiv.Perm SpongeState ↦ ¬ GoodPublicFibers (keys, inner, slots) 2)
    (fun φ : Equiv.Perm SpongeState ↦ HitsBefore (seedsNext (slotParameter slots.1) slots.2)
      (violationTarget (slotParameter slots.1) slots.2) seedSteps φ)
    fun inner h ↦ hitsBefore_of_not_goodPublicFibers keys inner slots hdistinct h

open scoped Classical in
/-- **The public parts failing the fiber condition, counted**: times the gap's power, at most
all keys times (the slots failing the distinct-slots condition at their key slot, times all
permutations and the gap's power, plus all slots times all permutations times the three parts'
bound). -/
theorem card_not_goodPublicFibers_mul_le :
    #(univ.filter fun P : PublicTable ↦ ¬ GoodPublicFibers P 2) *
        stateGap ^ (mergeBound + 1) ≤
      Fintype.card (SpongeKeys RateBits CapacityBits) *
        (#(univ.filter fun slots : DerivationSlots ↦
            ¬ DistinctSlots (slotParameter slots.1) slots.2) *
          (Fintype.card (Equiv.Perm SpongeState) * stateGap ^ (mergeBound + 1)) +
          Fintype.card DerivationSlots *
            (Fintype.card (Equiv.Perm SpongeState) *
              (domainCount * derivationBlocks *
                  (seedCount.choose (mergeBound + 1) *
                    (Fintype.card RateBits * seedCount) ^ (mergeBound + 1)) +
                (seedSteps * (Fintype.card RateBits * (mergeBound * derivationBlocks)) +
                  domainCount * derivationBlocks * (2 * (mergeBound * (derivationBlocks - 1))) *
                    (Fintype.card RateBits * seedCount)) * stateGap ^ mergeBound))) :=
  card_filter_prod3_mul_le (K := SpongeKeys RateBits CapacityBits)
    (I := Equiv.Perm SpongeState) (Sl := DerivationSlots)
    (fun P ↦ ¬ GoodPublicFibers P 2)
    (fun slots ↦ DistinctSlots (slotParameter slots.1) slots.2)
    (fun keys inner slots ↦ ¬ GoodPublicFibers (keys, inner, slots) 2) (fun _ ↦ Iff.rfl)
    _ (stateGap ^ (mergeBound + 1))
    fun keys slots hd ↦ by
      have h1 := card_filter_inner_le keys slots hd
      have h2 := card_hitsBefore_violation_mul_le hd
      have h3 := Nat.mul_le_mul_right (stateGap ^ (mergeBound + 1)) h1
      exact h3.trans h2

end leanSphincs.Quantum
