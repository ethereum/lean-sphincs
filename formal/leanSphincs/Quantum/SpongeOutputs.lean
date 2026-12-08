module

public import leanSphincs.Quantum.SpongeCombinatorics
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-!
# Reachable outputs, collisions and preimages of the decomposed sponge

Slice T3 of `quantum-security/qrpm-design.md` (§3.5, the capacity events), after §6.1 of Alagic,
Carolan, Majenz and Tokat, *The Sponge is Quantum Indifferentiable* (ePrint 2025/731). A
nonempty tail `blocks₀ ++ [block]` ends with a round whose intermediate rate `rateMid` is its
*head*; the sponge's output after absorbing `blocks₀ ++ [block]` is the head plus `rateKey` of
the final capacity (Definition 6.1 of the paper).

* `IsHeadTail π databases blocks capacity rateMid`: `blocks` is a nonempty tail of `capacity`
  with head `rateMid`;
* `TailReaches π databases truncate blocks output`: absorbing `blocks` outputs `output`, after
  truncating the final rate with `truncate`;
* `OutputCollision π databases truncate`: two distinct tails reach the same output
  (Definition 6.5 of the paper);
* `ReachesOutput π databases truncate output`: some tail reaches `output` (the predicate `P_y`
  of Corollary 6.12 of the paper).

For a good database without a collision (or without a path to `output`), we count the values of
a fresh cell of `rateKey`, `capacityKeyIn` or `capacityKeyOut` that create a collision (a path
to `output`) or make the database bad: the per-query cases of Lemma 6.6 of the paper. The sets
`CollisionBad` and `PreimageBad` collect the databases that are bad or hold a collision (a path
to `output₀`); `Quantum/CapacityEvents.lean` turns their counts into fresh-cell bounds.

The variable `size` bounds the number of entries of the databases, `bound` is the bound of
`GoodPermutation`, and `fiberBound` bounds the fibers of `truncate`. Nothing in this file
depends on the scheme.
-/

namespace leanSphincs.Quantum

open _root_.Quantum

variable {Rate Capacity Output : Type} [AddCommGroup Rate] [AddCommGroup Capacity]

/-- `blocks` is a nonempty tail of `capacity` whose last round has intermediate rate `rateMid`,
the head of `blocks`. -/
def IsHeadTail (π : Equiv.Perm (Rate × Capacity)) (databases : SpongeDatabases Rate Capacity)
    (blocks : List Rate) (capacity : Capacity) (rateMid : Rate) : Prop :=
  ∃ blocks₀ capacity₀ block keyIn capacityMid keyOut, blocks = blocks₀ ++ [block] ∧
    IsTail π databases blocks₀ capacity₀ ∧ databases.capacityKeyIn block = some keyIn ∧
    π (block, capacity₀ + keyIn) = (rateMid, capacityMid) ∧
    databases.capacityKeyOut rateMid = some keyOut ∧ capacity = capacityMid + keyOut

/-- The sponge outputs `output` after absorbing `blocks`: `truncate` of the head of `blocks`
plus `rateKey` of its final capacity. `truncate` cuts the rate down to the output (`id` for the
full rate). -/
def TailReaches (π : Equiv.Perm (Rate × Capacity)) (databases : SpongeDatabases Rate Capacity)
    (truncate : Rate → Output) (blocks : List Rate) (output : Output) : Prop :=
  ∃ capacity rateMid keyRate, IsHeadTail π databases blocks capacity rateMid ∧
    databases.rateKey capacity = some keyRate ∧ output = truncate (rateMid + keyRate)

/-- A collision (Definition 6.5 of the paper): two distinct tails reach the same output. -/
def OutputCollision (π : Equiv.Perm (Rate × Capacity))
    (databases : SpongeDatabases Rate Capacity) (truncate : Rate → Output) : Prop :=
  ∃ blocks blocks' output, blocks ≠ blocks' ∧ TailReaches π databases truncate blocks output ∧
    TailReaches π databases truncate blocks' output

/-- Some tail reaches the output `output`: the predicate `P_y` of Corollary 6.12 of the
paper. -/
def ReachesOutput (π : Equiv.Perm (Rate × Capacity))
    (databases : SpongeDatabases Rate Capacity) (truncate : Rate → Output) (output : Output) :
    Prop :=
  ∃ blocks, TailReaches π databases truncate blocks output

/-- `databases` extends `databases'` on all three databases. -/
def ExtendsAll (databases databases' : SpongeDatabases Rate Capacity) : Prop :=
  Extends databases databases' ∧
    ∀ capacity keyRate, databases'.rateKey capacity = some keyRate →
      databases.rateKey capacity = some keyRate

variable {π : Equiv.Perm (Rate × Capacity)} {databases databases' : SpongeDatabases Rate Capacity}
  {truncate : Rate → Output}

/-! ## Tails and heads -/

section Tails

omit [AddCommGroup Rate]

theorem isTail_nil_iff {capacity : Capacity} : IsTail π databases [] capacity ↔ capacity = 0 := by
  constructor
  · intro h
    generalize hs : ([] : List Rate) = s at h
    cases h with
    | nil => rfl
    | snoc => simp at hs
  · rintro rfl
    exact .nil

theorem isTail_snoc_iff {blocks : List Rate} {block : Rate} {capacity : Capacity} :
    IsTail π databases (blocks ++ [block]) capacity ↔
      ∃ capacity₀ keyIn rateMid capacityMid keyOut, IsTail π databases blocks capacity₀ ∧
        databases.capacityKeyIn block = some keyIn ∧
        π (block, capacity₀ + keyIn) = (rateMid, capacityMid) ∧
        databases.capacityKeyOut rateMid = some keyOut ∧ capacity = capacityMid + keyOut := by
  constructor
  · intro h
    generalize hs : blocks ++ [block] = s at h
    cases h with
    | nil => simp at hs
    | snoc htail hkeyIn hπ hkeyOut =>
      obtain ⟨rfl, h1⟩ := List.append_inj' hs rfl
      obtain rfl := List.singleton_injective h1
      exact ⟨_, _, _, _, _, htail, hkeyIn, hπ, hkeyOut, rfl⟩
  · rintro ⟨capacity₀, keyIn, rateMid, capacityMid, keyOut, htail, hkeyIn, hπ, hkeyOut, rfl⟩
    exact .snoc htail hkeyIn hπ hkeyOut

/-- A tail reaches only one capacity. -/
theorem IsTail.unique {blocks : List Rate} {capacity capacity' : Capacity}
    (h : IsTail π databases blocks capacity) (h' : IsTail π databases blocks capacity') :
    capacity = capacity' := by
  induction h generalizing capacity' with
  | nil => exact (isTail_nil_iff.1 h').symm
  | snoc _ hkeyIn hπ hkeyOut ih =>
    obtain ⟨capacity₀', keyIn', rateMid', capacityMid', keyOut', htail', hkeyIn2, hπ2, hkeyOut2,
      rfl⟩ := isTail_snoc_iff.1 h'
    obtain rfl := ih htail'
    obtain rfl := Option.some_injective _ (hkeyIn.symm.trans hkeyIn2)
    rw [hπ, Prod.mk.injEq] at hπ2
    obtain ⟨rfl, rfl⟩ := hπ2
    obtain rfl := Option.some_injective _ (hkeyOut.symm.trans hkeyOut2)
    rfl

theorem IsHeadTail.isTail {blocks : List Rate} {capacity : Capacity} {rateMid : Rate}
    (h : IsHeadTail π databases blocks capacity rateMid) : IsTail π databases blocks capacity := by
  obtain ⟨blocks₀, capacity₀, block, keyIn, capacityMid, keyOut, rfl, htail, hkeyIn, hπ, hkeyOut,
    rfl⟩ := h
  exact .snoc htail hkeyIn hπ hkeyOut

theorem IsHeadTail.mono (hext : Extends databases databases') {blocks : List Rate}
    {capacity : Capacity} {rateMid : Rate} (h : IsHeadTail π databases' blocks capacity rateMid) :
    IsHeadTail π databases blocks capacity rateMid := by
  obtain ⟨blocks₀, capacity₀, block, keyIn, capacityMid, keyOut, rfl, htail, hkeyIn, hπ, hkeyOut,
    rfl⟩ := h
  exact ⟨blocks₀, capacity₀, block, keyIn, capacityMid, keyOut, rfl, htail.mono hext,
    hext.1 _ _ hkeyIn, hπ, hext.2 _ _ hkeyOut, rfl⟩

/-- A tail determines its capacity and its head. -/
theorem IsHeadTail.unique {blocks : List Rate} {capacity capacity' : Capacity}
    {rateMid rateMid' : Rate} (h : IsHeadTail π databases blocks capacity rateMid)
    (h' : IsHeadTail π databases blocks capacity' rateMid') :
    capacity = capacity' ∧ rateMid = rateMid' := by
  obtain ⟨blocks₀, capacity₀, block, keyIn, capacityMid, keyOut, rfl, htail, hkeyIn, hπ, hkeyOut,
    rfl⟩ := h
  obtain ⟨blocks₀', capacity₀', block', keyIn', capacityMid', keyOut', hs, htail', hkeyIn2, hπ2,
    hkeyOut2, rfl⟩ := h'
  obtain ⟨rfl, h1⟩ := List.append_inj' hs rfl
  obtain rfl := List.singleton_injective h1
  obtain rfl := htail.unique htail'
  obtain rfl := Option.some_injective _ (hkeyIn.symm.trans hkeyIn2)
  rw [hπ, Prod.mk.injEq] at hπ2
  obtain ⟨rfl, rfl⟩ := hπ2
  obtain rfl := Option.some_injective _ (hkeyOut.symm.trans hkeyOut2)
  exact ⟨rfl, rfl⟩

/-- A head-tail of `databases'` whose tail is a tail of the smaller `databases` is a head-tail
of `databases`. -/
theorem IsHeadTail.of_isTail (hext : Extends databases' databases) {blocks : List Rate}
    {capacity : Capacity} {rateMid : Rate} (htail : IsTail π databases blocks capacity)
    (h : IsHeadTail π databases' blocks capacity rateMid) :
    IsHeadTail π databases blocks capacity rateMid := by
  obtain ⟨blocks₀, -, block, -, -, -, rfl, -⟩ := id h
  obtain ⟨capacity₀', keyIn', rateMid', capacityMid', keyOut', htail', hkeyIn', hπ', hkeyOut',
    hcapacity⟩ := isTail_snoc_iff.1 htail
  have h0 : IsHeadTail π databases (blocks₀ ++ [block]) capacity rateMid' :=
    ⟨blocks₀, capacity₀', block, keyIn', capacityMid', keyOut', rfl, htail', hkeyIn', hπ',
      hkeyOut', hcapacity⟩
  obtain ⟨-, rfl⟩ := (h0.mono hext).unique h
  exact h0

/-- In a good database a capacity has at most one head-tail. -/
theorem GoodDatabases.isHeadTail_unique (hgood : GoodDatabases π databases)
    {blocks blocks' : List Rate} {capacity : Capacity} {rateMid rateMid' : Rate}
    (h : IsHeadTail π databases blocks capacity rateMid)
    (h' : IsHeadTail π databases blocks' capacity rateMid') :
    blocks = blocks' ∧ rateMid = rateMid' := by
  obtain rfl := hgood.1 capacity blocks blocks' h.isTail h'.isTail
  exact ⟨rfl, (h.unique h').2⟩

omit [AddCommGroup Capacity] in
theorem extends_of_eq (hkeyIn : databases.capacityKeyIn = databases'.capacityKeyIn)
    (hkeyOut : databases.capacityKeyOut = databases'.capacityKeyOut) :
    Extends databases databases' :=
  ⟨fun _ _ h ↦ hkeyIn ▸ h, fun _ _ h ↦ hkeyOut ▸ h⟩

end Tails

/-! ## Upward closure -/

omit [AddCommGroup Rate] in
/-- A database contained in a good database is good. -/
theorem GoodDatabases.of_extendsAll (hext : ExtendsAll databases databases')
    (hgood : GoodDatabases π databases) : GoodDatabases π databases' :=
  hgood.mono hext.1

theorem TailReaches.mono (hext : ExtendsAll databases databases') {blocks : List Rate}
    {output : Output} (h : TailReaches π databases' truncate blocks output) :
    TailReaches π databases truncate blocks output := by
  obtain ⟨capacity, rateMid, keyRate, hhead, hkeyRate, rfl⟩ := h
  exact ⟨capacity, rateMid, keyRate, hhead.mono hext.1, hext.2 _ _ hkeyRate, rfl⟩

theorem OutputCollision.mono (hext : ExtendsAll databases databases')
    (h : OutputCollision π databases' truncate) : OutputCollision π databases truncate := by
  obtain ⟨blocks, blocks', output, hne, h1, h2⟩ := h
  exact ⟨blocks, blocks', output, hne, h1.mono hext, h2.mono hext⟩

theorem ReachesOutput.mono (hext : ExtendsAll databases databases') {output : Output}
    (h : ReachesOutput π databases' truncate output) :
    ReachesOutput π databases truncate output := by
  obtain ⟨blocks, hblocks⟩ := h
  exact ⟨blocks, hblocks.mono hext⟩

/-! ## Updates of `rateKey` -/

section SetRateKey

variable [DecidableEq Capacity]

/-- A path in `databases` with a fresh `rateKey` cell at `capacity` set to `value`: an old path,
or a path through `capacity`. -/
theorem tailReaches_setRateKey_iff {capacity : Capacity} {value : Rate}
    (hfresh : databases.rateKey capacity = none) {blocks : List Rate} {output : Output} :
    TailReaches π (databases.setRateKey capacity value) truncate blocks output ↔
      TailReaches π databases truncate blocks output ∨
        ∃ rateMid, IsHeadTail π databases blocks capacity rateMid ∧
          output = truncate (rateMid + value) := by
  have hext : Extends databases (databases.setRateKey capacity value) := extends_of_eq rfl rfl
  have hext' : Extends (databases.setRateKey capacity value) databases := extends_of_eq rfl rfl
  constructor
  · rintro ⟨capacity₁, rateMid, keyRate, hhead, hkeyRate, rfl⟩
    by_cases h1 : capacity₁ = capacity
    · subst h1
      simp only [Function.update_self, Option.some.injEq] at hkeyRate
      exact .inr ⟨rateMid, hhead.mono hext, hkeyRate ▸ rfl⟩
    · dsimp only [SpongeDatabases.setRateKey] at hkeyRate
      rw [Function.update_of_ne h1] at hkeyRate
      exact .inl ⟨capacity₁, rateMid, keyRate, hhead.mono hext, hkeyRate, rfl⟩
  · rintro (⟨capacity₁, rateMid, keyRate, hhead, hkeyRate, rfl⟩ | ⟨rateMid, hhead, rfl⟩)
    · have h1 : capacity₁ ≠ capacity := by rintro rfl; simp [hfresh] at hkeyRate
      exact ⟨capacity₁, rateMid, keyRate, hhead.mono hext',
        by simp [Function.update_of_ne h1, hkeyRate], rfl⟩
    · exact ⟨capacity, rateMid, value, hhead.mono hext', by simp, rfl⟩

omit [AddCommGroup Capacity] [DecidableEq Capacity] in
/-- Values `value` whose translates by `rate₀` all have the same output lie in one translated
fiber. -/
theorem card_le_of_truncate_translate [Fintype Rate] [DecidableEq Output] {fiberBound : ℕ}
    (hfiber : ∀ output, (Finset.univ.filter fun rate ↦ truncate rate = output).card ≤ fiberBound)
    {values : Finset Rate} (rate₀ : Rate) (output : Output)
    (h : ∀ value ∈ values, truncate (rate₀ + value) = output) : values.card ≤ fiberBound :=
  (Finset.card_le_card_of_injOn (rate₀ + ·) (fun value hvalue ↦ by simp [h value hvalue])
    fun _ _ _ _ he ↦ add_left_cancel he).trans (hfiber output)

open scoped Classical in
/-- A fresh `rateKey` cell creates a collision for at most `databases.rateKey.size * fiberBound`
values, with `fiberBound` a bound on the fibers of `truncate`: the new path runs through the
fresh capacity, whose head-tail is unique, and its output is one of the old outputs, one per
cell. -/
theorem card_outputCollision_setRateKey_le [Fintype Rate] [Fintype Capacity]
    [DecidableEq Output] {fiberBound : ℕ}
    (hfiber : ∀ output, (Finset.univ.filter fun rate ↦ truncate rate = output).card ≤ fiberBound)
    (hgood : GoodDatabases π databases) (hcoll : ¬ OutputCollision π databases truncate)
    {capacity : Capacity} (hfresh : databases.rateKey capacity = none) :
    (Finset.univ.filter fun value : Rate ↦
      OutputCollision π (databases.setRateKey capacity value) truncate).card ≤
        databases.rateKey.size * fiberBound := by
  let R : Rate → Capacity → Prop := fun value capacity₁ ↦
    ∃ blocks rateMid keyRate, IsHeadTail π databases blocks capacity₁ rateMid ∧
      databases.rateKey capacity₁ = some keyRate ∧
      ∃ blocks' rateMid', IsHeadTail π databases blocks' capacity rateMid' ∧
        truncate (rateMid' + value) = truncate (rateMid + keyRate)
  have key : ∀ value blocks blocks' output, TailReaches π databases truncate blocks output →
      (∃ rateMid', IsHeadTail π databases blocks' capacity rateMid' ∧
        output = truncate (rateMid' + value)) →
      1 ≤ ((Finset.univ.filter fun capacity₁ ↦
        (databases.rateKey capacity₁).isSome).bipartiteAbove R value).card := by
    rintro value blocks blocks' output ⟨capacity₁, rateMid, keyRate, hhead, hkeyRate, rfl⟩
      ⟨rateMid', hhead', houtput⟩
    refine Finset.one_le_card.2 ⟨capacity₁,
      (Finset.mem_bipartiteAbove R).2 ⟨by simp [hkeyRate], ?_⟩⟩
    exact ⟨blocks, rateMid, keyRate, hhead, hkeyRate, blocks', rateMid', hhead', houtput.symm⟩
  set S : Finset Rate := Finset.univ.filter fun value : Rate ↦
    OutputCollision π (databases.setRateKey capacity value) truncate
  have h1 : ∀ value ∈ S, 1 ≤ ((Finset.univ.filter fun capacity₁ ↦
      (databases.rateKey capacity₁).isSome).bipartiteAbove R value).card := by
    intro value hvalue
    obtain ⟨blocks, blocks', output, hne, h1, h2⟩ := (Finset.mem_filter.1 hvalue).2
    rcases (tailReaches_setRateKey_iff hfresh).1 h1 with h1 | h1 <;>
      rcases (tailReaches_setRateKey_iff hfresh).1 h2 with h2 | h2
    · exact absurd ⟨blocks, blocks', output, hne, h1, h2⟩ hcoll
    · exact key value blocks blocks' output h1 h2
    · exact key value blocks' blocks output h2 h1
    · obtain ⟨rateMid, hhead, -⟩ := h1
      obtain ⟨rateMid', hhead', -⟩ := h2
      exact absurd (hgood.isHeadTail_unique hhead hhead').1 hne
  have h2 : ∀ capacity₁ ∈ Finset.univ.filter (fun capacity₁ ↦
      (databases.rateKey capacity₁).isSome), (S.bipartiteBelow R capacity₁).card ≤ fiberBound := by
    intro capacity₁ _
    rcases Finset.eq_empty_or_nonempty (S.bipartiteBelow R capacity₁) with he | ⟨value₀, hvalue₀⟩
    · simp [he]
    obtain ⟨-, blocks₀, rateMid₀, keyRate₀, hhead₀, hkeyRate₀, blocks₀', rateMid₀', hhead₀', -⟩ :=
      (Finset.mem_bipartiteBelow R).1 hvalue₀
    refine card_le_of_truncate_translate hfiber rateMid₀' (truncate (rateMid₀ + keyRate₀))
      fun value hvalue ↦ ?_
    obtain ⟨-, blocks, rateMid, keyRate, hhead, hkeyRate, blocks', rateMid', hhead', he⟩ :=
      (Finset.mem_bipartiteBelow R).1 hvalue
    obtain ⟨-, rfl⟩ := hgood.isHeadTail_unique hhead hhead₀
    obtain rfl := Option.some_injective _ (hkeyRate.symm.trans hkeyRate₀)
    obtain ⟨-, rfl⟩ := hgood.isHeadTail_unique hhead' hhead₀'
    exact he
  simpa [Database.size] using Finset.card_mul_le_card_mul R h1 h2

open scoped Classical in
/-- A fresh `rateKey` cell creates a path to `output` for at most `fiberBound` values, with
`fiberBound` a bound on the fibers of `truncate`: translates by the head of the fresh capacity's
unique head-tail of `truncate`'s fiber of `output`. -/
theorem card_reachesOutput_setRateKey_le [Fintype Rate] [DecidableEq Output] {fiberBound : ℕ}
    (hfiber : ∀ output, (Finset.univ.filter fun rate ↦ truncate rate = output).card ≤ fiberBound)
    (hgood : GoodDatabases π databases) {output : Output}
    (houtput : ¬ ReachesOutput π databases truncate output) {capacity : Capacity}
    (hfresh : databases.rateKey capacity = none) :
    (Finset.univ.filter fun value : Rate ↦
      ReachesOutput π (databases.setRateKey capacity value) truncate output).card ≤
        fiberBound := by
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun value : Rate ↦
      ReachesOutput π (databases.setRateKey capacity value) truncate output) with
    he | ⟨value₀, hvalue₀⟩
  · simp [he]
  obtain ⟨blocks₀, hblocks₀⟩ := (Finset.mem_filter.1 hvalue₀).2
  rcases (tailReaches_setRateKey_iff hfresh).1 hblocks₀ with hblocks₀ | ⟨rateMid₀, hhead₀, -⟩
  · exact absurd ⟨blocks₀, hblocks₀⟩ houtput
  refine card_le_of_truncate_translate hfiber rateMid₀ output fun value hvalue ↦ ?_
  obtain ⟨blocks, hblocks⟩ := (Finset.mem_filter.1 hvalue).2
  rcases (tailReaches_setRateKey_iff hfresh).1 hblocks with hblocks | ⟨rateMid, hhead, he⟩
  · exact absurd ⟨blocks, hblocks⟩ houtput
  obtain ⟨-, rfl⟩ := hgood.isHeadTail_unique hhead hhead₀
  exact he.symm

omit [AddCommGroup Rate] [AddCommGroup Capacity] [DecidableEq Capacity] in
theorem card_fiber_id_le [Fintype Rate] [DecidableEq Rate] (rate : Rate) :
    (Finset.univ.filter fun rate' : Rate ↦ id rate' = rate).card ≤ 1 :=
  Finset.card_le_one.2 fun _ ha _ hb ↦ by simp_all

open scoped Classical in
/-- Full-rate output: a fresh `rateKey` cell creates a collision for at most
`databases.rateKey.size` values. -/
theorem card_outputCollision_setRateKey_id_le [Fintype Rate] [Fintype Capacity]
    [DecidableEq Rate] (hgood : GoodDatabases π databases)
    (hcoll : ¬ OutputCollision π databases id) {capacity : Capacity}
    (hfresh : databases.rateKey capacity = none) :
    (Finset.univ.filter fun value : Rate ↦
      OutputCollision π (databases.setRateKey capacity value) id).card ≤
        databases.rateKey.size :=
  (card_outputCollision_setRateKey_le card_fiber_id_le hgood hcoll hfresh).trans_eq (mul_one _)

open scoped Classical in
/-- Full-rate output: a fresh `rateKey` cell creates a path to `output` for at most one
value. -/
theorem card_reachesOutput_setRateKey_id_le [Fintype Rate] [DecidableEq Rate]
    (hgood : GoodDatabases π databases) {output : Rate}
    (houtput : ¬ ReachesOutput π databases id output) {capacity : Capacity}
    (hfresh : databases.rateKey capacity = none) :
    (Finset.univ.filter fun value : Rate ↦
      ReachesOutput π (databases.setRateKey capacity value) id output).card ≤ 1 :=
  card_reachesOutput_setRateKey_le card_fiber_id_le hgood houtput hfresh

end SetRateKey

/-! ## Paths after an update of `capacityKeyIn` or `capacityKeyOut` -/

/-- If `databases'` extends `databases` with the same `rateKey`, and every tail of `databases'`
is a tail of `databases` or reaches a capacity outside the domain of `databases.rateKey`, then
every path of `databases'` is a path of `databases`. -/
theorem TailReaches.of_tails (hext : Extends databases' databases)
    (hrateKey : databases'.rateKey = databases.rateKey)
    (htails : ∀ blocks capacity, IsTail π databases' blocks capacity →
      IsTail π databases blocks capacity ∨ databases.rateKey capacity = none)
    {blocks : List Rate} {output : Output}
    (h : TailReaches π databases' truncate blocks output) :
    TailReaches π databases truncate blocks output := by
  obtain ⟨capacity, rateMid, keyRate, hhead, hkeyRate, rfl⟩ := h
  rw [hrateKey] at hkeyRate
  rcases htails blocks capacity hhead.isTail with htail | hnone
  · exact ⟨capacity, rateMid, keyRate, hhead.of_isTail hext htail, hkeyRate, rfl⟩
  · simp [hnone] at hkeyRate

theorem OutputCollision.of_tails (hext : Extends databases' databases)
    (hrateKey : databases'.rateKey = databases.rateKey)
    (htails : ∀ blocks capacity, IsTail π databases' blocks capacity →
      IsTail π databases blocks capacity ∨ databases.rateKey capacity = none)
    (h : OutputCollision π databases' truncate) : OutputCollision π databases truncate := by
  obtain ⟨blocks, blocks', output, hne, h1, h2⟩ := h
  exact ⟨blocks, blocks', output, hne, h1.of_tails hext hrateKey htails,
    h2.of_tails hext hrateKey htails⟩

theorem ReachesOutput.of_tails (hext : Extends databases' databases)
    (hrateKey : databases'.rateKey = databases.rateKey)
    (htails : ∀ blocks capacity, IsTail π databases' blocks capacity →
      IsTail π databases blocks capacity ∨ databases.rateKey capacity = none)
    {output : Output} (h : ReachesOutput π databases' truncate output) :
    ReachesOutput π databases truncate output := by
  obtain ⟨blocks, hblocks⟩ := h
  exact ⟨blocks, hblocks.of_tails hext hrateKey htails⟩

omit [AddCommGroup Rate] in
open scoped Classical in
/-- In a good database at most one intermediate pair has rate `rateMid`, so at most
`databases.rateKey.size` shifts `value` move its capacity into the domain of
`databases.rateKey`. -/
theorem card_intermediatePairs_shift_le [Fintype Capacity] (hgood : GoodDatabases π databases)
    (rateMid : Rate) :
    (Finset.univ.filter fun value : Capacity ↦
      ∃ state ∈ intermediatePairs π databases, state.1 = rateMid ∧
        (databases.rateKey (state.2 + value)).isSome).card ≤ databases.rateKey.size := by
  refine Finset.card_le_card_of_forall_subsingleton
    (fun value capacity₁ ↦ ∃ state ∈ intermediatePairs π databases, state.1 = rateMid ∧
      capacity₁ = state.2 + value) ?_ ?_
  · intro value hvalue
    obtain ⟨state, hstate, h1, h2⟩ := (Finset.mem_filter.1 hvalue).2
    exact ⟨state.2 + value, by simpa using h2, state, hstate, h1, rfl⟩
  · intro capacity₁ _ value ⟨_, state, hstate, h1, he⟩ value' ⟨_, state', hstate', h1', he'⟩
    obtain rfl := hgood.2 state hstate state' hstate' (h1.trans h1'.symm)
    exact add_left_cancel (he.symm.trans he')

omit [AddCommGroup Rate] in
open scoped Classical in
/-- If outside `avoid` every update `update value` is good and its tails are old tails or reach
capacities outside the domain of `databases.rateKey`, then only `value ∈ avoid` make
`update value` bad or satisfy a predicate `P` that, like collisions and paths to an output,
transfers back along such updates. -/
theorem card_bad_le_of_tails [Fintype Capacity] {P : SpongeDatabases Rate Capacity → Prop}
    (hP : ∀ databases', Extends databases' databases → databases'.rateKey = databases.rateKey →
      (∀ blocks capacity, IsTail π databases' blocks capacity →
        IsTail π databases blocks capacity ∨ databases.rateKey capacity = none) →
      P databases' → P databases)
    (hnP : ¬ P databases) (update : Capacity → SpongeDatabases Rate Capacity)
    (avoid : Finset Capacity) (hext : ∀ value, Extends (update value) databases)
    (hrateKey : ∀ value, (update value).rateKey = databases.rateKey)
    (havoid : ∀ value ∉ avoid, GoodDatabases π (update value) ∧
      ∀ blocks capacity, IsTail π (update value) blocks capacity →
        IsTail π databases blocks capacity ∨ databases.rateKey capacity = none) :
    (Finset.univ.filter fun value ↦ ¬ GoodDatabases π (update value) ∨ P (update value)).card ≤
      avoid.card := by
  refine Finset.card_le_card fun value hvalue ↦ ?_
  by_contra hvalueAvoid
  obtain ⟨hgood', htails⟩ := havoid value hvalueAvoid
  rcases (Finset.mem_filter.1 hvalue).2 with h | h
  · exact h hgood'
  · exact hnP (hP _ (hext value) (hrateKey value) htails h)

section SetCapacityKeyIn

variable [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity]
  {size bound : ℕ}

omit [AddCommGroup Rate] in
theorem setCapacityKeyIn_tails (hgood : GoodDatabases π databases) {block : Rate}
    (hfresh : databases.capacityKeyIn block = none) {value : Capacity}
    (hvalue : value ∉ badCapacityKeyInValues π databases block) :
    GoodDatabases π (databases.setCapacityKeyIn block value) ∧
      ∀ blocks capacity, IsTail π (databases.setCapacityKeyIn block value) blocks capacity →
        IsTail π databases blocks capacity ∨ databases.rateKey capacity = none :=
  ⟨goodDatabases_setCapacityKeyIn hgood hfresh hvalue, fun blocks capacity h ↦
    .inl ((isTail_setCapacityKeyIn_iff hgood hfresh hvalue blocks capacity).1 h)⟩

open scoped Classical in
/-- A fresh `capacityKeyIn` cell makes a good database without a collision bad or colliding for
at most `(size + 1) * ((size + 1) * size + 2 * size) * bound` values: outside
`badCapacityKeyInValues` the tails, hence the paths, are the old ones. -/
theorem card_bad_outputCollision_setCapacityKeyIn_le (hgood : GoodDatabases π databases)
    (hπ : GoodPermutation π bound) {block : Rate} (hfresh : databases.capacityKeyIn block = none)
    (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size)
    (hcoll : ¬ OutputCollision π databases truncate) :
    (Finset.univ.filter fun value : Capacity ↦
      ¬ GoodDatabases π (databases.setCapacityKeyIn block value) ∨
        OutputCollision π (databases.setCapacityKeyIn block value) truncate).card ≤
      (size + 1) * ((size + 1) * size + 2 * size) * bound :=
  (card_bad_le_of_tails (P := fun databases ↦ OutputCollision π databases truncate)
    (fun _ hext hrateKey htails h ↦ h.of_tails hext hrateKey htails) hcoll _ _
    (fun _ ↦ extends_setCapacityKeyIn hfresh) (fun _ ↦ rfl)
    fun _ hvalue ↦ setCapacityKeyIn_tails hgood hfresh hvalue).trans
      (card_badCapacityKeyInValues_le hgood hπ hsizeIn hsizeOut)

open scoped Classical in
/-- A fresh `capacityKeyIn` cell makes a good database without a path to `output₀` bad or
reaching `output₀` for at most `(size + 1) * ((size + 1) * size + 2 * size) * bound` values. -/
theorem card_bad_reachesOutput_setCapacityKeyIn_le (hgood : GoodDatabases π databases)
    (hπ : GoodPermutation π bound) {block : Rate} (hfresh : databases.capacityKeyIn block = none)
    (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) {output₀ : Output}
    (houtput₀ : ¬ ReachesOutput π databases truncate output₀) :
    (Finset.univ.filter fun value : Capacity ↦
      ¬ GoodDatabases π (databases.setCapacityKeyIn block value) ∨
        ReachesOutput π (databases.setCapacityKeyIn block value) truncate output₀).card ≤
      (size + 1) * ((size + 1) * size + 2 * size) * bound :=
  (card_bad_le_of_tails (P := fun databases ↦ ReachesOutput π databases truncate output₀)
    (fun _ hext hrateKey htails h ↦ h.of_tails hext hrateKey htails) houtput₀ _ _
    (fun _ ↦ extends_setCapacityKeyIn hfresh) (fun _ ↦ rfl)
    fun _ hvalue ↦ setCapacityKeyIn_tails hgood hfresh hvalue).trans
      (card_badCapacityKeyInValues_le hgood hπ hsizeIn hsizeOut)

end SetCapacityKeyIn

section SetCapacityKeyOut

variable [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity]
  {size bound : ℕ}

open scoped Classical in
/-- The values of a fresh `capacityKeyOut` cell at `rateMid` to avoid: `badCapacityKeyOutValues`,
and the shifts moving the capacity of the intermediate pair with rate `rateMid` into the domain
of `databases.rateKey`. -/
noncomputable def badCapacityKeyOutOutputValues (π : Equiv.Perm (Rate × Capacity))
    (databases : SpongeDatabases Rate Capacity) (rateMid : Rate) : Finset Capacity :=
  badCapacityKeyOutValues π databases rateMid ∪
    Finset.univ.filter fun value : Capacity ↦
      ∃ state ∈ intermediatePairs π databases, state.1 = rateMid ∧
        (databases.rateKey (state.2 + value)).isSome

omit [AddCommGroup Rate] in
theorem card_badCapacityKeyOutOutputValues_le (hgood : GoodDatabases π databases)
    (hπ : GoodPermutation π bound) (rateMid : Rate)
    (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) :
    (badCapacityKeyOutOutputValues π databases rateMid).card ≤
      (size + 1) + size * ((size + 1) * size + size + 1) * bound + size * size * bound +
        databases.rateKey.size :=
  (Finset.card_union_le _ _).trans
    (Nat.add_le_add (card_badCapacityKeyOutValues_le hgood hπ hsizeIn hsizeOut)
      (by convert card_intermediatePairs_shift_le hgood rateMid))

omit [AddCommGroup Rate] in
/-- Outside `badCapacityKeyOutOutputValues` a fresh `capacityKeyOut` cell keeps goodness, and its
only new tail reaches a capacity outside the domain of `databases.rateKey`. -/
theorem setCapacityKeyOut_tails (hgood : GoodDatabases π databases) {rateMid : Rate}
    (hfresh : databases.capacityKeyOut rateMid = none) {value : Capacity}
    (hvalue : value ∉ badCapacityKeyOutOutputValues π databases rateMid) :
    GoodDatabases π (databases.setCapacityKeyOut rateMid value) ∧
      ∀ blocks capacity, IsTail π (databases.setCapacityKeyOut rateMid value) blocks capacity →
        IsTail π databases blocks capacity ∨ databases.rateKey capacity = none := by
  classical
  rw [badCapacityKeyOutOutputValues, Finset.mem_union, not_or, Finset.mem_filter, not_and]
    at hvalue
  obtain ⟨hcases, hgood'⟩ := setCapacityKeyOut_of_notMem hgood hfresh hvalue.1
  refine ⟨hgood', fun blocks capacity h ↦ ?_⟩
  rcases hcases with ⟨-, htails⟩ |
    ⟨blocks₀, capacity₀, block₀, keyIn₀, capacityMid, htail₀, hkeyIn₀, hπ₀, htails, -⟩
  · exact .inl ((htails blocks capacity).1 h)
  rcases (htails blocks capacity).1 h with h | ⟨-, rfl⟩
  · exact .inl h
  refine .inr (Option.not_isSome_iff_eq_none.1 fun hs ↦ ?_)
  exact hvalue.2 (Finset.mem_univ _)
    ⟨(rateMid, capacityMid), ⟨block₀, capacity₀, keyIn₀, ⟨blocks₀, htail₀⟩, hkeyIn₀, hπ₀⟩, rfl, hs⟩

open scoped Classical in
/-- A fresh `capacityKeyOut` cell makes a good database without a collision bad or colliding for
at most `(size + 1) + size * ((size + 1) * size + size + 1) * bound + size * size * bound +
databases.rateKey.size` values: outside `badCapacityKeyOutOutputValues` the only new tail ends
at a capacity outside the domain of `databases.rateKey`, so no new path reaches an output. -/
theorem card_bad_outputCollision_setCapacityKeyOut_le (hgood : GoodDatabases π databases)
    (hπ : GoodPermutation π bound) {rateMid : Rate}
    (hfresh : databases.capacityKeyOut rateMid = none)
    (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size)
    (hcoll : ¬ OutputCollision π databases truncate) :
    (Finset.univ.filter fun value : Capacity ↦
      ¬ GoodDatabases π (databases.setCapacityKeyOut rateMid value) ∨
        OutputCollision π (databases.setCapacityKeyOut rateMid value) truncate).card ≤
      (size + 1) + size * ((size + 1) * size + size + 1) * bound + size * size * bound +
        databases.rateKey.size :=
  (card_bad_le_of_tails (P := fun databases ↦ OutputCollision π databases truncate)
    (fun _ hext hrateKey htails h ↦ h.of_tails hext hrateKey htails) hcoll _ _
    (fun _ ↦ extends_setCapacityKeyOut hfresh) (fun _ ↦ rfl)
    fun _ hvalue ↦ setCapacityKeyOut_tails hgood hfresh hvalue).trans
      (card_badCapacityKeyOutOutputValues_le hgood hπ rateMid hsizeIn hsizeOut)

open scoped Classical in
/-- A fresh `capacityKeyOut` cell makes a good database without a path to `output₀` bad or
reaching `output₀` for at most `(size + 1) + size * ((size + 1) * size + size + 1) * bound +
size * size * bound + databases.rateKey.size` values. -/
theorem card_bad_reachesOutput_setCapacityKeyOut_le (hgood : GoodDatabases π databases)
    (hπ : GoodPermutation π bound) {rateMid : Rate}
    (hfresh : databases.capacityKeyOut rateMid = none)
    (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) {output₀ : Output}
    (houtput₀ : ¬ ReachesOutput π databases truncate output₀) :
    (Finset.univ.filter fun value : Capacity ↦
      ¬ GoodDatabases π (databases.setCapacityKeyOut rateMid value) ∨
        ReachesOutput π (databases.setCapacityKeyOut rateMid value) truncate output₀).card ≤
      (size + 1) + size * ((size + 1) * size + size + 1) * bound + size * size * bound +
        databases.rateKey.size :=
  (card_bad_le_of_tails (P := fun databases ↦ ReachesOutput π databases truncate output₀)
    (fun _ hext hrateKey htails h ↦ h.of_tails hext hrateKey htails) houtput₀ _ _
    (fun _ ↦ extends_setCapacityKeyOut hfresh) (fun _ ↦ rfl)
    fun _ hvalue ↦ setCapacityKeyOut_tails hgood hfresh hvalue).trans
      (card_badCapacityKeyOutOutputValues_le hgood hπ rateMid hsizeIn hsizeOut)

end SetCapacityKeyOut

/-! ## Per-port flip counts -/

/-- The databases that are bad or contain a collision. -/
def CollisionBad (π : Equiv.Perm (Rate × Capacity)) (truncate : Rate → Output) :
    Set (SpongeDatabases Rate Capacity) :=
  {databases | ¬ GoodDatabases π databases ∨ OutputCollision π databases truncate}

/-- The databases that are bad or contain a path to `output₀`. -/
def PreimageBad (π : Equiv.Perm (Rate × Capacity)) (truncate : Rate → Output)
    (output₀ : Output) : Set (SpongeDatabases Rate Capacity) :=
  {databases | ¬ GoodDatabases π databases ∨ ReachesOutput π databases truncate output₀}

section Ports

variable [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity]
  [DecidableEq Output] {size bound fiberBound : ℕ}

omit [DecidableEq Rate] in
open scoped Classical in
/-- The `rateKey` port of `CollisionBad`: at most `size * fiberBound` values of a fresh cell flip
into the set. -/
theorem card_collisionBad_setRateKey_le
    (hfiber : ∀ output, (Finset.univ.filter fun rate ↦ truncate rate = output).card ≤ fiberBound)
    (hD : databases ∉ CollisionBad π truncate) (hsizeRate : databases.rateKey.size ≤ size)
    {capacity : Capacity} (hfresh : databases.rateKey capacity = none) :
    (Finset.univ.filter fun value : Rate ↦
      databases.setRateKey capacity value ∈ CollisionBad π truncate).card ≤ size * fiberBound := by
  have hD : GoodDatabases π databases ∧ ¬ OutputCollision π databases truncate :=
    have h : ¬ (¬ GoodDatabases π databases ∨ OutputCollision π databases truncate) := hD
    ⟨not_not.1 (not_or.1 h).1, (not_or.1 h).2⟩
  refine (Finset.card_le_card fun value hvalue ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩).trans
    ((card_outputCollision_setRateKey_le hfiber hD.1 hD.2 hfresh).trans
      (Nat.mul_le_mul_right _ hsizeRate))
  rcases (Finset.mem_filter.1 hvalue).2 with h | h
  · exact absurd ((goodDatabases_rateKey_iff _).2 hD.1) h
  · exact h

omit [Fintype Capacity] [DecidableEq Rate] in
open scoped Classical in
/-- The `rateKey` port of `PreimageBad`: at most `fiberBound` values of a fresh cell flip into
the set. -/
theorem card_preimageBad_setRateKey_le
    (hfiber : ∀ output, (Finset.univ.filter fun rate ↦ truncate rate = output).card ≤ fiberBound)
    {output₀ : Output} (hD : databases ∉ PreimageBad π truncate output₀) {capacity : Capacity}
    (hfresh : databases.rateKey capacity = none) :
    (Finset.univ.filter fun value : Rate ↦
      databases.setRateKey capacity value ∈ PreimageBad π truncate output₀).card ≤ fiberBound := by
  have hD : GoodDatabases π databases ∧ ¬ ReachesOutput π databases truncate output₀ :=
    have h : ¬ (¬ GoodDatabases π databases ∨ ReachesOutput π databases truncate output₀) := hD
    ⟨not_not.1 (not_or.1 h).1, (not_or.1 h).2⟩
  refine (Finset.card_le_card fun value hvalue ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩).trans
    (card_reachesOutput_setRateKey_le hfiber hD.1 hD.2 hfresh)
  rcases (Finset.mem_filter.1 hvalue).2 with h | h
  · exact absurd ((goodDatabases_rateKey_iff _).2 hD.1) h
  · exact h

omit [DecidableEq Output] in
open scoped Classical in
/-- The `capacityKeyIn` port of `CollisionBad`. -/
theorem card_collisionBad_setCapacityKeyIn_le (hπ : GoodPermutation π bound)
    (hD : databases ∉ CollisionBad π truncate) (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) {block : Rate}
    (hfresh : databases.capacityKeyIn block = none) :
    (Finset.univ.filter fun value : Capacity ↦
      databases.setCapacityKeyIn block value ∈ CollisionBad π truncate).card ≤
        (size + 1) * ((size + 1) * size + 2 * size) * bound := by
  have h : ¬ (¬ GoodDatabases π databases ∨ OutputCollision π databases truncate) := hD
  refine le_trans (Finset.card_le_card fun value hvalue ↦ ?_)
    (card_bad_outputCollision_setCapacityKeyIn_le (not_not.1 (not_or.1 h).1) hπ hfresh hsizeIn
      hsizeOut (not_or.1 h).2)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hvalue).2⟩

omit [DecidableEq Output] in
open scoped Classical in
/-- The `capacityKeyIn` port of `PreimageBad`. -/
theorem card_preimageBad_setCapacityKeyIn_le (hπ : GoodPermutation π bound) {output₀ : Output}
    (hD : databases ∉ PreimageBad π truncate output₀)
    (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) {block : Rate}
    (hfresh : databases.capacityKeyIn block = none) :
    (Finset.univ.filter fun value : Capacity ↦
      databases.setCapacityKeyIn block value ∈ PreimageBad π truncate output₀).card ≤
        (size + 1) * ((size + 1) * size + 2 * size) * bound := by
  have h : ¬ (¬ GoodDatabases π databases ∨ ReachesOutput π databases truncate output₀) := hD
  refine le_trans (Finset.card_le_card fun value hvalue ↦ ?_)
    (card_bad_reachesOutput_setCapacityKeyIn_le (not_not.1 (not_or.1 h).1) hπ hfresh hsizeIn
      hsizeOut (not_or.1 h).2)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hvalue).2⟩

omit [DecidableEq Output] in
open scoped Classical in
/-- The `capacityKeyOut` port of `CollisionBad`. -/
theorem card_collisionBad_setCapacityKeyOut_le (hπ : GoodPermutation π bound)
    (hD : databases ∉ CollisionBad π truncate) (hsizeRate : databases.rateKey.size ≤ size)
    (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) {rateMid : Rate}
    (hfresh : databases.capacityKeyOut rateMid = none) :
    (Finset.univ.filter fun value : Capacity ↦
      databases.setCapacityKeyOut rateMid value ∈ CollisionBad π truncate).card ≤
        (size + 1) + size * ((size + 1) * size + size + 1) * bound + size * size * bound +
          size := by
  have h : ¬ (¬ GoodDatabases π databases ∨ OutputCollision π databases truncate) := hD
  refine le_trans (Finset.card_le_card fun value hvalue ↦ ?_)
    ((card_bad_outputCollision_setCapacityKeyOut_le (not_not.1 (not_or.1 h).1) hπ hfresh hsizeIn
      hsizeOut (not_or.1 h).2).trans (Nat.add_le_add_left hsizeRate _))
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hvalue).2⟩

omit [DecidableEq Output] in
open scoped Classical in
/-- The `capacityKeyOut` port of `PreimageBad`. -/
theorem card_preimageBad_setCapacityKeyOut_le (hπ : GoodPermutation π bound) {output₀ : Output}
    (hD : databases ∉ PreimageBad π truncate output₀) (hsizeRate : databases.rateKey.size ≤ size)
    (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) {rateMid : Rate}
    (hfresh : databases.capacityKeyOut rateMid = none) :
    (Finset.univ.filter fun value : Capacity ↦
      databases.setCapacityKeyOut rateMid value ∈ PreimageBad π truncate output₀).card ≤
        (size + 1) + size * ((size + 1) * size + size + 1) * bound + size * size * bound +
          size := by
  have h : ¬ (¬ GoodDatabases π databases ∨ ReachesOutput π databases truncate output₀) := hD
  refine le_trans (Finset.card_le_card fun value hvalue ↦ ?_)
    ((card_bad_reachesOutput_setCapacityKeyOut_le (not_not.1 (not_or.1 h).1) hπ hfresh hsizeIn
      hsizeOut (not_or.1 h).2).trans (Nat.add_le_add_left hsizeRate _))
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hvalue).2⟩

end Ports

end leanSphincs.Quantum

end
