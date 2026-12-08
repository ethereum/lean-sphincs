module

public import leanSphincs.Quantum.SpongeDatabase

@[expose] public section

/-!
# Counting tails, intermediate pairs and the bad values of a single update

Slice T2 of `quantum-security/qrpm-design.md` (§3.2, §3.3), after §5.3 of Alagic, Carolan,
Majenz and Tokat, *The Sponge is Quantum Indifferentiable* (ePrint 2025/731): Lemma 5.12 (a good
database has at most `|capacityKeyOut| + 1` capacities with a tail and at most
`|capacityKeyIn| (|capacityKeyOut| + 1)` intermediate pairs), the monotonicity of goodness, and
the bad values of a single update of a capacity-key cell (the bad events of Lemmas 5.14, 5.16 and
5.18).

**Why single updates.** A compressed-oracle query touches one cell of one table. The transition
bound of slice T3 charges the query by the fraction of values of that cell that take a good
database to a bad one; this file names those values and bounds their number in terms of the sizes
of the tables and the `GoodPermutation` bound of `π`.

* `badCapacityKeyInValues π databases block`: the values `value` for which setting the fresh
  cell `block` of `capacityKeyIn` to `value` may break goodness, because a new intermediate pair
  `π (block, capacity + value)` has its rate in `badRates π databases` (the rates of the
  intermediate pairs and the recorded cells of `capacityKeyOut`) or two of the new pairs share a
  rate. Outside this set the tails do not change (`isTail_setCapacityKeyIn_iff`).
* `badCapacityKeyOutValues π databases rateMid`: the values `value` for which setting the fresh
  cell `rateMid` of `capacityKeyOut` to `value` may break goodness. If an intermediate pair
  `(rateMid, capacityMid)` exists, the capacity `capacityMid + value` gets a tail; bad are the
  values for which it already had one, or a new intermediate pair
  `π (block, capacityMid + value + capacityKeyIn block)` has its rate in `badRates π databases`
  or at `rateMid`, or two of the new pairs share a rate. Outside this set exactly one tail is
  added (`setCapacityKeyOut_of_notMem`).
* `card_badCapacityKeyIn_le`, `card_badCapacityKeyOut_le`: how many values make the updated
  database bad, with both table sizes at most `size` and `π` good with bound `bound`:

  ```
  capacityKeyIn:  (size + 1) * ((size + 1) * size + 2 * size) * bound
  capacityKeyOut: (size + 1) + size * ((size + 1) * size + size + 1) * bound + size * size * bound
  ```

The paper's bad events omit collisions among the new intermediate pairs; they are covered here
through the `pair` field of `GoodPermutation`. Nothing in this file depends on the scheme.
-/

namespace leanSphincs.Quantum

open _root_.Quantum Finset

variable {Rate Capacity : Type} {π : Equiv.Perm (Rate × Capacity)}

/-! ## Monotonicity -/

theorem IsTail.mono [AddCommGroup Capacity] {databases databases' : SpongeDatabases Rate Capacity}
    (hext : Extends databases databases') {blocks : List Rate} {capacity : Capacity}
    (h : IsTail π databases' blocks capacity) : IsTail π databases blocks capacity := by
  induction h with
  | nil => exact .nil
  | snoc _ hkeyIn hπ hkeyOut ih => exact .snoc ih (hext.1 _ _ hkeyIn) hπ (hext.2 _ _ hkeyOut)

theorem HasTail.mono [AddCommGroup Capacity]
    {databases databases' : SpongeDatabases Rate Capacity} (hext : Extends databases databases')
    {capacity : Capacity} (h : HasTail π databases' capacity) : HasTail π databases capacity :=
  let ⟨blocks, hblocks⟩ := h
  ⟨blocks, hblocks.mono hext⟩

theorem intermediatePairs_mono [AddCommGroup Capacity]
    {databases databases' : SpongeDatabases Rate Capacity} (hext : Extends databases databases') :
    intermediatePairs π databases' ⊆ intermediatePairs π databases := by
  rintro state ⟨block, capacity, keyIn, hcapacity, hkeyIn, rfl⟩
  exact ⟨block, capacity, keyIn, hcapacity.mono hext, hext.1 _ _ hkeyIn, rfl⟩

/-- A database contained in a good database is good. -/
theorem GoodDatabases.mono [AddCommGroup Capacity]
    {databases databases' : SpongeDatabases Rate Capacity} (hext : Extends databases databases')
    (hgood : GoodDatabases π databases) : GoodDatabases π databases' :=
  ⟨fun capacity blocks blocks' h h' ↦ hgood.1 capacity blocks blocks' (h.mono hext) (h'.mono hext),
    fun _ hstate _ hstate' h ↦
      hgood.2 _ (intermediatePairs_mono hext hstate) _ (intermediatePairs_mono hext hstate') h⟩

/-- Updates of the `rateKey` table never matter for goodness. -/
theorem goodDatabases_rateKey_iff [AddCommGroup Capacity]
    {databases : SpongeDatabases Rate Capacity} (table : Database Capacity Rate) :
    GoodDatabases π { databases with rateKey := table } ↔ GoodDatabases π databases :=
  ⟨GoodDatabases.mono ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩,
    GoodDatabases.mono ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩⟩

/-- A tail is empty, reaching `0`, or ends at `capacityMid + capacityKeyOut rateMid` for an
intermediate pair `(rateMid, capacityMid)`. -/
theorem IsTail.eq_nil_or [AddCommGroup Capacity] {databases : SpongeDatabases Rate Capacity}
    {blocks : List Rate} {capacity : Capacity} (h : IsTail π databases blocks capacity) :
    (blocks = [] ∧ capacity = 0) ∨
      ∃ rateMid capacityMid keyOut, (rateMid, capacityMid) ∈ intermediatePairs π databases ∧
        databases.capacityKeyOut rateMid = some keyOut ∧ capacity = capacityMid + keyOut := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | snoc htail hkeyIn hπ hkeyOut =>
    exact .inr ⟨_, _, _, ⟨_, _, _, ⟨_, htail⟩, hkeyIn, hπ⟩, hkeyOut, rfl⟩

theorem extends_setCapacityKeyIn [AddCommGroup Capacity] [DecidableEq Rate]
    {databases : SpongeDatabases Rate Capacity} {block : Rate} {value : Capacity}
    (hfresh : databases.capacityKeyIn block = none) :
    Extends (databases.setCapacityKeyIn block value) databases :=
  ⟨fun block' keyIn h ↦ by
    dsimp only
    rwa [Function.update_of_ne (by rintro rfl; simp [hfresh] at h)], fun _ _ h ↦ h⟩

theorem extends_setCapacityKeyOut [AddCommGroup Capacity] [DecidableEq Rate]
    {databases : SpongeDatabases Rate Capacity} {rateMid : Rate} {value : Capacity}
    (hfresh : databases.capacityKeyOut rateMid = none) :
    Extends (databases.setCapacityKeyOut rateMid value) databases :=
  ⟨fun _ _ h ↦ h, fun rateMid' keyOut h ↦ by
    dsimp only
    rwa [Function.update_of_ne (by rintro rfl; simp [hfresh] at h)]⟩

/-! ## A single update of `capacityKeyIn` -/

/-- If no new intermediate pair `π (block, capacity + value)` has its rate recorded in
`capacityKeyOut`, setting the fresh cell `block` of `capacityKeyIn` to `value` adds no tail. -/
theorem isTail_setCapacityKeyIn_iff_of_forall [AddCommGroup Capacity] [DecidableEq Rate]
    {databases : SpongeDatabases Rate Capacity} {block : Rate} {value : Capacity}
    (hfresh : databases.capacityKeyIn block = none)
    (hkeyOut : ∀ capacity, HasTail π databases capacity →
      databases.capacityKeyOut (π (block, capacity + value)).1 = none)
    (blocks : List Rate) (capacity : Capacity) :
    IsTail π (databases.setCapacityKeyIn block value) blocks capacity ↔
      IsTail π databases blocks capacity := by
  refine ⟨fun h ↦ ?_, IsTail.mono (extends_setCapacityKeyIn hfresh)⟩
  induction h with
  | nil => exact .nil
  | @snoc blocks capacity block' rateMid keyIn capacityMid keyOut _ hkeyIn hπ hkeyOut' ih =>
    by_cases hblock : block' = block
    · subst hblock
      obtain rfl : value = keyIn := by simpa using hkeyIn
      have := hkeyOut capacity ⟨blocks, ih⟩
      rw [hπ] at this
      exact absurd hkeyOut' (by simp [this])
    · exact .snoc ih (by simpa [hblock] using hkeyIn) hπ hkeyOut'

theorem goodDatabases_setCapacityKeyIn_of_forall [AddCommGroup Capacity] [DecidableEq Rate]
    {databases : SpongeDatabases Rate Capacity} {block : Rate} {value : Capacity}
    (hgood : GoodDatabases π databases) (hfresh : databases.capacityKeyIn block = none)
    (hpairs : ∀ capacity, HasTail π databases capacity →
      ∀ state ∈ intermediatePairs π databases, (π (block, capacity + value)).1 ≠ state.1)
    (hkeyOut : ∀ capacity, HasTail π databases capacity →
      databases.capacityKeyOut (π (block, capacity + value)).1 = none)
    (hdistinct : ∀ capacity capacity', HasTail π databases capacity →
      HasTail π databases capacity' →
      (π (block, capacity + value)).1 = (π (block, capacity' + value)).1 → capacity = capacity') :
    GoodDatabases π (databases.setCapacityKeyIn block value) := by
  have htail := isTail_setCapacityKeyIn_iff_of_forall hfresh hkeyOut
  have hpairs' : ∀ state ∈ intermediatePairs π (databases.setCapacityKeyIn block value),
      state ∈ intermediatePairs π databases ∨
        ∃ capacity, HasTail π databases capacity ∧ π (block, capacity + value) = state := by
    rintro state ⟨block', capacity, keyIn, ⟨blocks, hblocks⟩, hkeyIn, rfl⟩
    have hblocks' := (htail blocks capacity).1 hblocks
    clear hblocks
    by_cases hblock : block' = block
    · subst hblock
      obtain rfl : value = keyIn := by simpa using hkeyIn
      exact .inr ⟨capacity, ⟨blocks, hblocks'⟩, rfl⟩
    · exact .inl ⟨block', capacity, keyIn, ⟨blocks, hblocks'⟩, by simpa [hblock] using hkeyIn, rfl⟩
  refine ⟨fun capacity blocks blocks' h h' ↦
    hgood.1 capacity blocks blocks' ((htail blocks capacity).1 h) ((htail blocks' capacity).1 h'),
    fun state hstate state' hstate' h ↦ ?_⟩
  rcases hpairs' state hstate with hstate | ⟨capacity, hcapacity, rfl⟩ <;>
    rcases hpairs' state' hstate' with hstate' | ⟨capacity', hcapacity', rfl⟩
  · exact hgood.2 state hstate state' hstate' h
  · exact absurd h.symm (hpairs capacity' hcapacity' state hstate)
  · exact absurd h (hpairs capacity hcapacity state' hstate')
  · rw [hdistinct capacity capacity' hcapacity hcapacity' h]

/-! ## A single update of `capacityKeyOut` -/

/-- If no intermediate pair has the rate `rateMid`, setting the fresh cell `rateMid` of
`capacityKeyOut` to any value adds no tail. -/
theorem isTail_setCapacityKeyOut_iff_of_forall [AddCommGroup Capacity] [DecidableEq Rate]
    {databases : SpongeDatabases Rate Capacity} {rateMid : Rate} {value : Capacity}
    (hfresh : databases.capacityKeyOut rateMid = none)
    (hnone : ∀ capacityMid, (rateMid, capacityMid) ∉ intermediatePairs π databases)
    (blocks : List Rate) (capacity : Capacity) :
    IsTail π (databases.setCapacityKeyOut rateMid value) blocks capacity ↔
      IsTail π databases blocks capacity := by
  refine ⟨fun h ↦ ?_, IsTail.mono (extends_setCapacityKeyOut hfresh)⟩
  induction h with
  | nil => exact .nil
  | @snoc blocks capacity block rateMid' keyIn capacityMid keyOut _ hkeyIn hπ hkeyOut ih =>
    by_cases hrate : rateMid' = rateMid
    · subst hrate
      exact absurd ⟨block, capacity, keyIn, ⟨blocks, ih⟩, hkeyIn, hπ⟩ (hnone capacityMid)
    · exact .snoc ih hkeyIn hπ (by simpa [hrate] using hkeyOut)

theorem goodDatabases_setCapacityKeyOut_of_forall [AddCommGroup Capacity] [DecidableEq Rate]
    {databases : SpongeDatabases Rate Capacity} {rateMid : Rate} {value : Capacity}
    (hgood : GoodDatabases π databases) (hfresh : databases.capacityKeyOut rateMid = none)
    (hnone : ∀ capacityMid, (rateMid, capacityMid) ∉ intermediatePairs π databases) :
    GoodDatabases π (databases.setCapacityKeyOut rateMid value) := by
  have htail := isTail_setCapacityKeyOut_iff_of_forall (value := value) hfresh hnone
  have hpairs : intermediatePairs π (databases.setCapacityKeyOut rateMid value) ⊆
      intermediatePairs π databases := by
    rintro state ⟨block, capacity, keyIn, ⟨blocks, hblocks⟩, hkeyIn, rfl⟩
    exact ⟨block, capacity, keyIn, ⟨blocks, (htail blocks capacity).1 hblocks⟩, hkeyIn, rfl⟩
  exact ⟨fun capacity blocks blocks' h h' ↦
    hgood.1 capacity blocks blocks' ((htail blocks capacity).1 h) ((htail blocks' capacity).1 h'),
    fun state hstate state' hstate' ↦ hgood.2 state (hpairs hstate) state' (hpairs hstate')⟩

/-- If the intermediate pair `(rateMid, capacityMid) = π (block₀, capacity₀ + keyIn₀)` exists
and no new intermediate pair `π (block, capacityMid + keyIn + value)` has its rate recorded in
`capacityKeyOut` or equal to `rateMid`, setting the fresh cell `rateMid` of `capacityKeyOut` to
`value` adds exactly the tail of `capacityMid + value` through `(rateMid, capacityMid)`. -/
theorem isTail_setCapacityKeyOut_iff [AddCommGroup Capacity] [DecidableEq Rate]
    {databases : SpongeDatabases Rate Capacity} {rateMid : Rate}
    (hgood : GoodDatabases π databases) (hfresh : databases.capacityKeyOut rateMid = none)
    {blocks₀ : List Rate} {capacity₀ : Capacity} {block₀ : Rate}
    {keyIn₀ capacityMid value : Capacity}
    (htail₀ : IsTail π databases blocks₀ capacity₀)
    (hkeyIn₀ : databases.capacityKeyIn block₀ = some keyIn₀)
    (hπ₀ : π (block₀, capacity₀ + keyIn₀) = (rateMid, capacityMid))
    (hkeyOut : ∀ block keyIn, databases.capacityKeyIn block = some keyIn →
      databases.capacityKeyOut (π (block, capacityMid + keyIn + value)).1 = none)
    (hrate : ∀ block keyIn, databases.capacityKeyIn block = some keyIn →
      (π (block, capacityMid + keyIn + value)).1 ≠ rateMid)
    (blocks : List Rate) (capacity : Capacity) :
    IsTail π (databases.setCapacityKeyOut rateMid value) blocks capacity ↔
      IsTail π databases blocks capacity ∨
        (blocks = blocks₀ ++ [block₀] ∧ capacity = capacityMid + value) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | nil => exact .inl .nil
    | @snoc blocks capacity block rateMid' keyIn capacityMid' keyOut _ hkeyIn hπ hkeyOut' ih =>
      rcases ih with ih | ⟨rfl, rfl⟩
      · by_cases hrate' : rateMid' = rateMid
        · subst hrate'
          obtain rfl : value = keyOut := by simpa using hkeyOut'
          have hmid : capacityMid' = capacityMid := congrArg Prod.snd
            (hgood.2 _ ⟨block, capacity, keyIn, ⟨blocks, ih⟩, hkeyIn, hπ⟩ _
              ⟨block₀, capacity₀, keyIn₀, ⟨blocks₀, htail₀⟩, hkeyIn₀, hπ₀⟩ rfl)
          subst hmid
          obtain ⟨rfl, hcap⟩ := Prod.mk.inj (π.injective (hπ.trans hπ₀.symm))
          obtain rfl : keyIn = keyIn₀ := Option.some.inj (hkeyIn.symm.trans hkeyIn₀)
          obtain rfl := add_right_cancel hcap
          exact .inr ⟨by rw [hgood.1 _ _ _ ih htail₀], rfl⟩
        · exact .inl (.snoc ih hkeyIn hπ (by simpa [hrate'] using hkeyOut'))
      · rw [add_right_comm] at hπ
        by_cases hrate' : rateMid' = rateMid
        · exact (hrate block keyIn hkeyIn (by rw [hπ]; exact hrate')).elim
        · have := hkeyOut block keyIn hkeyIn
          rw [hπ] at this
          exact absurd hkeyOut' (by simp [hrate', this])
  · rintro (h | ⟨rfl, rfl⟩)
    · exact h.mono (extends_setCapacityKeyOut hfresh)
    · exact .snoc (htail₀.mono (extends_setCapacityKeyOut hfresh)) hkeyIn₀ hπ₀ (by simp)

theorem goodDatabases_setCapacityKeyOut [AddCommGroup Capacity] [DecidableEq Rate]
    {databases : SpongeDatabases Rate Capacity} {rateMid : Rate}
    (hgood : GoodDatabases π databases) (hfresh : databases.capacityKeyOut rateMid = none)
    {blocks₀ : List Rate} {capacity₀ : Capacity} {block₀ : Rate}
    {keyIn₀ capacityMid value : Capacity}
    (htail₀ : IsTail π databases blocks₀ capacity₀)
    (hkeyIn₀ : databases.capacityKeyIn block₀ = some keyIn₀)
    (hπ₀ : π (block₀, capacity₀ + keyIn₀) = (rateMid, capacityMid))
    (hnew : ¬ HasTail π databases (capacityMid + value))
    (hpairs : ∀ block keyIn, databases.capacityKeyIn block = some keyIn →
      ∀ state ∈ intermediatePairs π databases,
        (π (block, capacityMid + keyIn + value)).1 ≠ state.1)
    (hkeyOut : ∀ block keyIn, databases.capacityKeyIn block = some keyIn →
      databases.capacityKeyOut (π (block, capacityMid + keyIn + value)).1 = none)
    (hrate : ∀ block keyIn, databases.capacityKeyIn block = some keyIn →
      (π (block, capacityMid + keyIn + value)).1 ≠ rateMid)
    (hdistinct : ∀ block keyIn block' keyIn', databases.capacityKeyIn block = some keyIn →
      databases.capacityKeyIn block' = some keyIn' →
      (π (block, capacityMid + keyIn + value)).1 = (π (block', capacityMid + keyIn' + value)).1 →
      block = block') :
    GoodDatabases π (databases.setCapacityKeyOut rateMid value) := by
  have htails := isTail_setCapacityKeyOut_iff hgood hfresh htail₀ hkeyIn₀ hπ₀ hkeyOut hrate
  have hpairs' : ∀ state ∈ intermediatePairs π (databases.setCapacityKeyOut rateMid value),
      state ∈ intermediatePairs π databases ∨
        ∃ block keyIn, databases.capacityKeyIn block = some keyIn ∧
          π (block, capacityMid + keyIn + value) = state := by
    rintro state ⟨block, capacity, keyIn, ⟨blocks, hblocks⟩, hkeyIn, rfl⟩
    rcases (htails blocks capacity).1 hblocks with hblocks | ⟨-, rfl⟩
    · exact .inl ⟨block, capacity, keyIn, ⟨blocks, hblocks⟩, hkeyIn, rfl⟩
    · exact .inr ⟨block, keyIn, hkeyIn, by rw [add_right_comm]⟩
  refine ⟨fun capacity blocks blocks' h h' ↦ ?_, fun state hstate state' hstate' h ↦ ?_⟩
  · rcases (htails blocks capacity).1 h with h | ⟨rfl, hcapacity⟩ <;>
      rcases (htails blocks' capacity).1 h' with h' | ⟨rfl, hcapacity'⟩
    · exact hgood.1 capacity blocks blocks' h h'
    · exact (hnew ⟨blocks, hcapacity' ▸ h⟩).elim
    · exact (hnew ⟨blocks', hcapacity ▸ h'⟩).elim
    · rfl
  · rcases hpairs' state hstate with hstate | ⟨block, keyIn, hkeyIn, rfl⟩ <;>
      rcases hpairs' state' hstate' with hstate' | ⟨block', keyIn', hkeyIn', rfl⟩
    · exact hgood.2 state hstate state' hstate' h
    · exact absurd h.symm (hpairs block' keyIn' hkeyIn' state hstate)
    · exact absurd h (hpairs block keyIn hkeyIn state' hstate')
    · obtain rfl := hdistinct block keyIn block' keyIn' hkeyIn hkeyIn' h
      obtain rfl : keyIn = keyIn' := Option.some.inj (hkeyIn.symm.trans hkeyIn')
      rfl

/-! ## Counting -/

theorem card_filter_add_left [AddCommGroup Capacity] [Fintype Capacity] (shift : Capacity)
    (P : Capacity → Prop) [DecidablePred P] :
    #(univ.filter fun value ↦ P (shift + value)) = #(univ.filter P) :=
  card_equiv (Equiv.addLeft shift) fun value ↦ by simp

/-- The values `value` with `(π (rate, shift + value)).1 = rate'` are counted by `rateCount`. -/
theorem card_rate_shift [AddCommGroup Capacity] [Fintype Capacity] [DecidableEq Rate]
    (π : Equiv.Perm (Rate × Capacity)) (rate rate' : Rate) (shift : Capacity) :
    #(univ.filter fun value ↦ (π (rate, shift + value)).1 = rate') = rateCount π rate rate' :=
  card_filter_add_left shift fun w ↦ (π (rate, w)).1 = rate'

/-- The values `value` for which `(rate, shift + value)` and `(rate', shift' + value)` share the
rate of their images are counted by `pairCount` at the difference `shift' - shift`. -/
theorem card_pair_shift [AddCommGroup Capacity] [Fintype Capacity] [DecidableEq Rate]
    (π : Equiv.Perm (Rate × Capacity)) (rate rate' : Rate) (shift shift' : Capacity) :
    #(univ.filter fun value ↦ (π (rate, shift + value)).1 = (π (rate', shift' + value)).1) =
      pairCount π rate rate' (shift' - shift) := by
  rw [pairCount, ← card_filter_add_left shift
    fun w ↦ (π (rate, w)).1 = (π (rate', w + (shift' - shift))).1]
  congr 1
  refine filter_congr fun value _ ↦ ?_
  simp only [show shift + value + (shift' - shift) = shift' + value by abel]

open Classical in
/-- The capacities with a tail, as a finite set. -/
noncomputable def tailCapacities [AddCommGroup Capacity] [Fintype Capacity]
    (π : Equiv.Perm (Rate × Capacity)) (databases : SpongeDatabases Rate Capacity) :
    Finset Capacity :=
  univ.filter (HasTail π databases)

@[simp] theorem mem_tailCapacities [AddCommGroup Capacity] [Fintype Capacity]
    {databases : SpongeDatabases Rate Capacity} {capacity : Capacity} :
    capacity ∈ tailCapacities π databases ↔ HasTail π databases capacity := by
  simp [tailCapacities]

open Classical in
/-- The intermediate pairs, as a finite set. -/
noncomputable def intermediatePairsFinset [AddCommGroup Capacity] [Fintype Rate]
    [Fintype Capacity] (π : Equiv.Perm (Rate × Capacity))
    (databases : SpongeDatabases Rate Capacity) : Finset (Rate × Capacity) :=
  univ.filter (· ∈ intermediatePairs π databases)

@[simp] theorem mem_intermediatePairsFinset [AddCommGroup Capacity] [Fintype Rate]
    [Fintype Capacity] {databases : SpongeDatabases Rate Capacity} {state : Rate × Capacity} :
    state ∈ intermediatePairsFinset π databases ↔ state ∈ intermediatePairs π databases := by
  simp [intermediatePairsFinset]

/-- Lemma 5.12 of the paper, tails: a good database has at most `|capacityKeyOut| + 1`
capacities with a tail. -/
theorem card_tailCapacities_le [AddCommGroup Capacity] [Fintype Rate] [Fintype Capacity]
    {databases : SpongeDatabases Rate Capacity} (hgood : GoodDatabases π databases) :
    #(tailCapacities π databases) ≤ databases.capacityKeyOut.size + 1 := by
  classical
  let endOf : Rate → Capacity := fun rateMid ↦
    if h : ∃ pair : Capacity × Capacity, (rateMid, pair.1) ∈ intermediatePairs π databases ∧
        databases.capacityKeyOut rateMid = some pair.2 then h.choose.1 + h.choose.2
    else 0
  have hsub : tailCapacities π databases ⊆
      insert 0 ((univ.filter fun rateMid ↦ (databases.capacityKeyOut rateMid).isSome).image
        endOf) := by
    intro capacity hcapacity
    obtain ⟨blocks, hblocks⟩ := mem_tailCapacities.1 hcapacity
    rcases hblocks.eq_nil_or with ⟨-, rfl⟩ | ⟨rateMid, capacityMid, keyOut, hpair, hkeyOut, rfl⟩
    · exact mem_insert_self _ _
    · refine mem_insert_of_mem
        (mem_image.2 ⟨rateMid, mem_filter.2 ⟨mem_univ _, by simp [hkeyOut]⟩, ?_⟩)
      have h : ∃ pair : Capacity × Capacity, (rateMid, pair.1) ∈ intermediatePairs π databases ∧
          databases.capacityKeyOut rateMid = some pair.2 := ⟨(capacityMid, keyOut), hpair, hkeyOut⟩
      have hchoose : h.choose = (capacityMid, keyOut) :=
        Prod.ext (congrArg Prod.snd (hgood.2 _ h.choose_spec.1 _ hpair rfl))
          (Option.some.inj (h.choose_spec.2.symm.trans hkeyOut))
      simp only [endOf, dite_eq_left h, hchoose]
  calc #(tailCapacities π databases)
      ≤ #(insert 0 ((univ.filter fun rateMid ↦ (databases.capacityKeyOut rateMid).isSome).image
          endOf)) := card_le_card hsub
    _ ≤ #((univ.filter fun rateMid ↦ (databases.capacityKeyOut rateMid).isSome).image endOf) + 1 :=
        card_insert_le _ _
    _ ≤ databases.capacityKeyOut.size + 1 := Nat.add_le_add_right card_image_le _

/-- Lemma 5.12 of the paper, intermediate pairs: a good database has at most
`|capacityKeyIn| (|capacityKeyOut| + 1)` of them. -/
theorem card_intermediatePairs_le [AddCommGroup Capacity] [Fintype Rate] [Fintype Capacity]
    {databases : SpongeDatabases Rate Capacity} (hgood : GoodDatabases π databases) :
    #(intermediatePairsFinset π databases) ≤
      databases.capacityKeyIn.size * (databases.capacityKeyOut.size + 1) := by
  classical
  have hsub : intermediatePairsFinset π databases ⊆
      ((univ.filter fun block ↦ (databases.capacityKeyIn block).isSome) ×ˢ
        tailCapacities π databases).image
        fun pair ↦ π (pair.1, pair.2 + (databases.capacityKeyIn pair.1).getD 0) := by
    intro state hstate
    obtain ⟨block, capacity, keyIn, hcapacity, hkeyIn, rfl⟩ :=
      mem_intermediatePairsFinset.1 hstate
    exact mem_image.2 ⟨(block, capacity),
      mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, by simp [hkeyIn]⟩, mem_tailCapacities.2 hcapacity⟩,
      by simp [hkeyIn]⟩
  calc #(intermediatePairsFinset π databases) ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = databases.capacityKeyIn.size * #(tailCapacities π databases) := card_product _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (card_tailCapacities_le hgood)

/-- The rates a new intermediate pair must avoid: the rates of the intermediate pairs and the
recorded cells of `capacityKeyOut`. -/
noncomputable def badRates [AddCommGroup Capacity] [Fintype Rate] [Fintype Capacity]
    [DecidableEq Rate] (π : Equiv.Perm (Rate × Capacity))
    (databases : SpongeDatabases Rate Capacity) : Finset Rate :=
  (intermediatePairsFinset π databases).image Prod.fst ∪
    univ.filter fun rateMid ↦ (databases.capacityKeyOut rateMid).isSome

theorem card_badRates_le [AddCommGroup Capacity] [Fintype Rate] [Fintype Capacity]
    [DecidableEq Rate] {databases : SpongeDatabases Rate Capacity} {size : ℕ}
    (hgood : GoodDatabases π databases) (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) :
    #(badRates π databases) ≤ (size + 1) * size + size :=
  (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans
    ((card_intermediatePairs_le hgood).trans
      ((Nat.mul_le_mul hsizeIn (Nat.succ_le_succ hsizeOut)).trans_eq (Nat.mul_comm _ _))))
    hsizeOut)

/-- **The bad values of a fresh `capacityKeyIn` cell.** The values `value` for which setting the
cell `block` of `capacityKeyIn` to `value` may break goodness: a new intermediate pair
`π (block, capacity + value)`, for a `capacity` with a tail, has its rate in `badRates`, or two of
them share a rate. -/
noncomputable def badCapacityKeyInValues [AddCommGroup Capacity] [Fintype Rate]
    [Fintype Capacity] [DecidableEq Rate] [DecidableEq Capacity]
    (π : Equiv.Perm (Rate × Capacity)) (databases : SpongeDatabases Rate Capacity)
    (block : Rate) : Finset Capacity :=
  (tailCapacities π databases).biUnion fun capacity ↦
    ((badRates π databases).biUnion fun rateMid ↦
      univ.filter fun value ↦ (π (block, capacity + value)).1 = rateMid) ∪
      ((tailCapacities π databases).erase capacity).biUnion fun capacity' ↦
        univ.filter fun value ↦ (π (block, capacity + value)).1 = (π (block, capacity' + value)).1

theorem card_badCapacityKeyInValues_le [AddCommGroup Capacity] [Fintype Rate]
    [Fintype Capacity] [DecidableEq Rate] [DecidableEq Capacity]
    {databases : SpongeDatabases Rate Capacity} {block : Rate} {size bound : ℕ}
    (hgood : GoodDatabases π databases) (hπ : GoodPermutation π bound)
    (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) :
    #(badCapacityKeyInValues π databases block) ≤
      (size + 1) * ((size + 1) * size + 2 * size) * bound := by
  have htails : #(tailCapacities π databases) ≤ size + 1 :=
    (card_tailCapacities_le hgood).trans (by omega)
  refine (card_biUnion_le_card_mul _ _ (((size + 1) * size + size) * bound + size * bound)
    fun capacity hcapacity ↦ ?_).trans ?_
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (card_biUnion_le_card_mul _ _ bound fun rateMid _ ↦
        (card_rate_shift π block rateMid capacity).trans_le (hπ.rate block rateMid)).trans
          (Nat.mul_le_mul_right _ (card_badRates_le hgood hsizeIn hsizeOut))
    · refine (card_biUnion_le_card_mul _ _ bound fun capacity' hcapacity' ↦ ?_).trans
        (Nat.mul_le_mul_right _ ?_)
      · rw [card_pair_shift]
        exact hπ.pair _ _ _ fun h ↦
          (mem_erase.1 hcapacity').1 (sub_eq_zero.1 (Prod.mk.inj h).2)
      · rw [card_erase_of_mem hcapacity]
        omega
  · calc #(tailCapacities π databases) * (((size + 1) * size + size) * bound + size * bound)
        ≤ (size + 1) * (((size + 1) * size + size) * bound + size * bound) :=
          Nat.mul_le_mul_right _ htails
      _ = _ := by ring

/-- Outside `badCapacityKeyInValues`, setting the fresh cell `block` of `capacityKeyIn` keeps the
tails and goodness. -/
theorem setCapacityKeyIn_of_notMem [AddCommGroup Capacity] [Fintype Rate] [Fintype Capacity]
    [DecidableEq Rate] [DecidableEq Capacity] {databases : SpongeDatabases Rate Capacity}
    {block : Rate} {value : Capacity} (hgood : GoodDatabases π databases)
    (hfresh : databases.capacityKeyIn block = none)
    (hvalue : value ∉ badCapacityKeyInValues π databases block) :
    (∀ blocks capacity, IsTail π (databases.setCapacityKeyIn block value) blocks capacity ↔
        IsTail π databases blocks capacity) ∧
      GoodDatabases π (databases.setCapacityKeyIn block value) := by
  have hkeyOut : ∀ capacity, HasTail π databases capacity →
      databases.capacityKeyOut (π (block, capacity + value)).1 = none := by
    intro capacity hcapacity
    by_contra hne
    exact hvalue (mem_biUnion.2 ⟨capacity, mem_tailCapacities.2 hcapacity,
      mem_union_left _ (mem_biUnion.2 ⟨_, mem_union_right _
        (mem_filter.2 ⟨mem_univ _, Option.isSome_iff_ne_none.2 hne⟩),
        mem_filter.2 ⟨mem_univ _, rfl⟩⟩)⟩)
  refine ⟨isTail_setCapacityKeyIn_iff_of_forall hfresh hkeyOut,
    goodDatabases_setCapacityKeyIn_of_forall hgood hfresh
      (fun capacity hcapacity state hstate h ↦ hvalue ?_) hkeyOut
      (fun capacity capacity' hcapacity hcapacity' h ↦ ?_)⟩
  · exact mem_biUnion.2 ⟨capacity, mem_tailCapacities.2 hcapacity, mem_union_left _ (mem_biUnion.2
      ⟨state.1, mem_union_left _ (mem_image.2 ⟨state, mem_intermediatePairsFinset.2 hstate, rfl⟩),
        mem_filter.2 ⟨mem_univ _, h⟩⟩)⟩
  · by_contra hne
    exact hvalue (mem_biUnion.2 ⟨capacity, mem_tailCapacities.2 hcapacity,
      mem_union_right _ (mem_biUnion.2 ⟨capacity',
        mem_erase.2 ⟨Ne.symm hne, mem_tailCapacities.2 hcapacity'⟩,
        mem_filter.2 ⟨mem_univ _, h⟩⟩)⟩)

theorem isTail_setCapacityKeyIn_iff [AddCommGroup Capacity] [Fintype Rate] [Fintype Capacity]
    [DecidableEq Rate] [DecidableEq Capacity] {databases : SpongeDatabases Rate Capacity}
    {block : Rate} {value : Capacity} (hgood : GoodDatabases π databases)
    (hfresh : databases.capacityKeyIn block = none)
    (hvalue : value ∉ badCapacityKeyInValues π databases block) (blocks : List Rate)
    (capacity : Capacity) :
    IsTail π (databases.setCapacityKeyIn block value) blocks capacity ↔
      IsTail π databases blocks capacity :=
  (setCapacityKeyIn_of_notMem hgood hfresh hvalue).1 blocks capacity

theorem goodDatabases_setCapacityKeyIn [AddCommGroup Capacity] [Fintype Rate]
    [Fintype Capacity] [DecidableEq Rate] [DecidableEq Capacity]
    {databases : SpongeDatabases Rate Capacity} {block : Rate} {value : Capacity}
    (hgood : GoodDatabases π databases) (hfresh : databases.capacityKeyIn block = none)
    (hvalue : value ∉ badCapacityKeyInValues π databases block) :
    GoodDatabases π (databases.setCapacityKeyIn block value) :=
  (setCapacityKeyIn_of_notMem hgood hfresh hvalue).2

open Classical in
/-- Lemmas 5.14 and 5.16 of the paper, with the pair condition: few values make the database with
a fresh `capacityKeyIn` cell set bad. -/
theorem card_badCapacityKeyIn_le [AddCommGroup Capacity] [Fintype Rate] [Fintype Capacity]
    [DecidableEq Rate] [DecidableEq Capacity] {databases : SpongeDatabases Rate Capacity}
    {block : Rate} {size bound : ℕ} (hgood : GoodDatabases π databases)
    (hπ : GoodPermutation π bound) (hfresh : databases.capacityKeyIn block = none)
    (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) :
    #(univ.filter fun value : Capacity ↦
        ¬ GoodDatabases π (databases.setCapacityKeyIn block value)) ≤
      (size + 1) * ((size + 1) * size + 2 * size) * bound := by
  refine (card_le_card fun value hvalue ↦ ?_).trans
    (card_badCapacityKeyInValues_le (block := block) hgood hπ hsizeIn hsizeOut)
  by_contra hmem
  exact (mem_filter.1 hvalue).2 (goodDatabases_setCapacityKeyIn hgood hfresh hmem)

/-- **The bad values of a fresh `capacityKeyOut` cell at a given intermediate pair.** Given the
intermediate pair `(rateMid, capacityMid)`, the values `value` for which setting the cell
`rateMid` of `capacityKeyOut` to `value` may break goodness: `capacityMid + value` already has a
tail, a new intermediate pair `π (block, capacityMid + capacityKeyIn block + value)` has its rate
in `badRates` or at `rateMid`, or two of them share a rate. -/
noncomputable def badCapacityKeyOutValuesAt [AddCommGroup Capacity] [Fintype Rate]
    [Fintype Capacity] [DecidableEq Rate] [DecidableEq Capacity]
    (π : Equiv.Perm (Rate × Capacity)) (databases : SpongeDatabases Rate Capacity)
    (rateMid : Rate) (capacityMid : Capacity) : Finset Capacity :=
  (univ.filter fun value ↦ capacityMid + value ∈ tailCapacities π databases) ∪
    (univ.filter fun block ↦ (databases.capacityKeyIn block).isSome).biUnion (fun block ↦
      (insert rateMid (badRates π databases)).biUnion fun rateMid' ↦
        univ.filter fun value ↦
          (π (block, capacityMid + (databases.capacityKeyIn block).getD 0 + value)).1 = rateMid') ∪
    (univ.filter fun block ↦ (databases.capacityKeyIn block).isSome).biUnion fun block ↦
      ((univ.filter fun block ↦ (databases.capacityKeyIn block).isSome).erase block).biUnion
        fun block' ↦ univ.filter fun value ↦
          (π (block, capacityMid + (databases.capacityKeyIn block).getD 0 + value)).1 =
            (π (block', capacityMid + (databases.capacityKeyIn block').getD 0 + value)).1

open Classical in
/-- **The bad values of a fresh `capacityKeyOut` cell.** Empty if no intermediate pair has the
rate `rateMid`, else `badCapacityKeyOutValuesAt` of the (on a good database, unique) one. -/
noncomputable def badCapacityKeyOutValues [AddCommGroup Capacity] [Fintype Rate]
    [Fintype Capacity] [DecidableEq Rate] [DecidableEq Capacity]
    (π : Equiv.Perm (Rate × Capacity)) (databases : SpongeDatabases Rate Capacity)
    (rateMid : Rate) : Finset Capacity :=
  if h : ∃ capacityMid, (rateMid, capacityMid) ∈ intermediatePairs π databases then
    badCapacityKeyOutValuesAt π databases rateMid h.choose
  else ∅

theorem card_badCapacityKeyOutValuesAt_le [AddCommGroup Capacity] [Fintype Rate]
    [Fintype Capacity] [DecidableEq Rate] [DecidableEq Capacity]
    {databases : SpongeDatabases Rate Capacity} {rateMid : Rate} {size bound : ℕ}
    (hgood : GoodDatabases π databases) (hπ : GoodPermutation π bound)
    (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) (capacityMid : Capacity) :
    #(badCapacityKeyOutValuesAt π databases rateMid capacityMid) ≤
      (size + 1) + size * ((size + 1) * size + size + 1) * bound + size * size * bound := by
  have hrecorded : #(univ.filter fun block ↦ (databases.capacityKeyIn block).isSome) ≤ size :=
    hsizeIn
  refine (card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
  · refine (card_filter_add_left capacityMid (· ∈ tailCapacities π databases)).trans_le
      ((card_le_card fun value hvalue ↦ (mem_filter.1 hvalue).2).trans ?_)
    exact (card_tailCapacities_le hgood).trans (by omega)
  · refine (card_biUnion_le_card_mul _ _ (((size + 1) * size + size + 1) * bound)
      fun block _ ↦ ?_).trans
      ((Nat.mul_le_mul_right _ hrecorded).trans_eq (Nat.mul_assoc _ _ _).symm)
    refine (card_biUnion_le_card_mul _ _ bound fun rateMid' _ ↦
      (card_rate_shift π block rateMid' _).trans_le (hπ.rate block rateMid')).trans
      (Nat.mul_le_mul_right _ ?_)
    have := card_badRates_le hgood hsizeIn hsizeOut
    exact (card_insert_le _ _).trans (by omega)
  · refine (card_biUnion_le_card_mul _ _ (size * bound) fun block _ ↦ ?_).trans
      ((Nat.mul_le_mul_right _ hrecorded).trans_eq (Nat.mul_assoc _ _ _).symm)
    refine (card_biUnion_le_card_mul _ _ bound fun block' hblock' ↦ ?_).trans
      (Nat.mul_le_mul_right _ (card_erase_le.trans hrecorded))
    rw [card_pair_shift]
    exact hπ.pair _ _ _ fun h ↦ (mem_erase.1 hblock').1 (Prod.mk.inj h).1.symm

theorem card_badCapacityKeyOutValues_le [AddCommGroup Capacity] [Fintype Rate]
    [Fintype Capacity] [DecidableEq Rate] [DecidableEq Capacity]
    {databases : SpongeDatabases Rate Capacity} {rateMid : Rate} {size bound : ℕ}
    (hgood : GoodDatabases π databases) (hπ : GoodPermutation π bound)
    (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) :
    #(badCapacityKeyOutValues π databases rateMid) ≤
      (size + 1) + size * ((size + 1) * size + size + 1) * bound + size * size * bound := by
  rw [badCapacityKeyOutValues]
  split_ifs
  · exact card_badCapacityKeyOutValuesAt_le hgood hπ hsizeIn hsizeOut _
  · simp

/-- Outside `badCapacityKeyOutValues`, setting the fresh cell `rateMid` of `capacityKeyOut` keeps
goodness and adds at most one tail: none if no intermediate pair has the rate `rateMid`, else the
tail of `capacityMid + value` through the unique intermediate pair `(rateMid, capacityMid)`, a
capacity that had no tail. -/
theorem setCapacityKeyOut_of_notMem [AddCommGroup Capacity] [Fintype Rate] [Fintype Capacity]
    [DecidableEq Rate] [DecidableEq Capacity] {databases : SpongeDatabases Rate Capacity}
    {rateMid : Rate} {value : Capacity} (hgood : GoodDatabases π databases)
    (hfresh : databases.capacityKeyOut rateMid = none)
    (hvalue : value ∉ badCapacityKeyOutValues π databases rateMid) :
    (((∀ capacityMid, (rateMid, capacityMid) ∉ intermediatePairs π databases) ∧
        ∀ blocks capacity,
          IsTail π (databases.setCapacityKeyOut rateMid value) blocks capacity ↔
            IsTail π databases blocks capacity) ∨
      ∃ blocks₀ capacity₀ block₀ keyIn₀ capacityMid,
        IsTail π databases blocks₀ capacity₀ ∧ databases.capacityKeyIn block₀ = some keyIn₀ ∧
        π (block₀, capacity₀ + keyIn₀) = (rateMid, capacityMid) ∧
        (∀ blocks capacity,
          IsTail π (databases.setCapacityKeyOut rateMid value) blocks capacity ↔
            IsTail π databases blocks capacity ∨
              (blocks = blocks₀ ++ [block₀] ∧ capacity = capacityMid + value)) ∧
        ¬ HasTail π databases (capacityMid + value)) ∧
      GoodDatabases π (databases.setCapacityKeyOut rateMid value) := by
  by_cases h : ∃ capacityMid, (rateMid, capacityMid) ∈ intermediatePairs π databases
  · obtain ⟨capacityMid, hpair, hvalue⟩ : ∃ capacityMid,
        (rateMid, capacityMid) ∈ intermediatePairs π databases ∧
          value ∉ badCapacityKeyOutValuesAt π databases rateMid capacityMid := by
      refine ⟨h.choose, h.choose_spec, ?_⟩
      rw [badCapacityKeyOutValues, dite_eq_left h] at hvalue
      exact hvalue
    obtain ⟨block₀, capacity₀, keyIn₀, ⟨blocks₀, htail₀⟩, hkeyIn₀, hπ₀⟩ := hpair
    have hmem : ∀ block keyIn, databases.capacityKeyIn block = some keyIn →
        block ∈ univ.filter fun block ↦ (databases.capacityKeyIn block).isSome :=
      fun block keyIn h ↦ mem_filter.2 ⟨mem_univ _, by simp [h]⟩
    have hnew : ¬ HasTail π databases (capacityMid + value) := fun hcapacity ↦
      hvalue (mem_union_left _ (mem_union_left _
        (mem_filter.2 ⟨mem_univ _, mem_tailCapacities.2 hcapacity⟩)))
    have hrates : ∀ block keyIn, databases.capacityKeyIn block = some keyIn →
        ∀ rateMid' ∈ insert rateMid (badRates π databases),
          (π (block, capacityMid + keyIn + value)).1 ≠ rateMid' :=
      fun block keyIn hkeyIn rateMid' hrateMid' h ↦
        hvalue (mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨block, hmem block keyIn hkeyIn,
          mem_biUnion.2 ⟨rateMid', hrateMid',
            mem_filter.2 ⟨mem_univ _, by rwa [hkeyIn, Option.getD_some]⟩⟩⟩)))
    have hkeyOut : ∀ block keyIn, databases.capacityKeyIn block = some keyIn →
        databases.capacityKeyOut (π (block, capacityMid + keyIn + value)).1 = none :=
      fun block keyIn hkeyIn ↦ by
        by_contra hne
        exact hrates block keyIn hkeyIn _ (mem_insert_of_mem (mem_union_right _
          (mem_filter.2 ⟨mem_univ _, Option.isSome_iff_ne_none.2 hne⟩))) rfl
    have hrate : ∀ block keyIn, databases.capacityKeyIn block = some keyIn →
        (π (block, capacityMid + keyIn + value)).1 ≠ rateMid :=
      fun block keyIn hkeyIn ↦ hrates block keyIn hkeyIn rateMid (mem_insert_self _ _)
    refine ⟨.inr ⟨blocks₀, capacity₀, block₀, keyIn₀, capacityMid, htail₀, hkeyIn₀, hπ₀,
      isTail_setCapacityKeyOut_iff hgood hfresh htail₀ hkeyIn₀ hπ₀ hkeyOut hrate, hnew⟩,
      goodDatabases_setCapacityKeyOut hgood hfresh htail₀ hkeyIn₀ hπ₀ hnew
        (fun block keyIn hkeyIn state hstate ↦ hrates block keyIn hkeyIn _
          (mem_insert_of_mem (mem_union_left _
            (mem_image.2 ⟨state, mem_intermediatePairsFinset.2 hstate, rfl⟩))))
        hkeyOut hrate fun block keyIn block' keyIn' hkeyIn hkeyIn' h ↦ ?_⟩
    by_contra hne
    refine hvalue (mem_union_right _ (mem_biUnion.2 ⟨block, hmem _ _ hkeyIn, mem_biUnion.2
      ⟨block', mem_erase.2 ⟨Ne.symm hne, hmem _ _ hkeyIn'⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩⟩))
    simp only [hkeyIn, hkeyIn', Option.getD_some]
    exact h
  · have hnone : ∀ capacityMid, (rateMid, capacityMid) ∉ intermediatePairs π databases :=
      fun capacityMid hpair ↦ h ⟨capacityMid, hpair⟩
    exact ⟨.inl ⟨hnone, isTail_setCapacityKeyOut_iff_of_forall hfresh hnone⟩,
      goodDatabases_setCapacityKeyOut_of_forall hgood hfresh hnone⟩

theorem goodDatabases_setCapacityKeyOut_of_notMem [AddCommGroup Capacity] [Fintype Rate]
    [Fintype Capacity] [DecidableEq Rate] [DecidableEq Capacity]
    {databases : SpongeDatabases Rate Capacity} {rateMid : Rate} {value : Capacity}
    (hgood : GoodDatabases π databases) (hfresh : databases.capacityKeyOut rateMid = none)
    (hvalue : value ∉ badCapacityKeyOutValues π databases rateMid) :
    GoodDatabases π (databases.setCapacityKeyOut rateMid value) :=
  (setCapacityKeyOut_of_notMem hgood hfresh hvalue).2

open Classical in
/-- Lemma 5.18 of the paper, with the pair condition: few values make the database with a fresh
`capacityKeyOut` cell set bad. -/
theorem card_badCapacityKeyOut_le [AddCommGroup Capacity] [Fintype Rate] [Fintype Capacity]
    [DecidableEq Rate] [DecidableEq Capacity] {databases : SpongeDatabases Rate Capacity}
    {rateMid : Rate} {size bound : ℕ} (hgood : GoodDatabases π databases)
    (hπ : GoodPermutation π bound) (hfresh : databases.capacityKeyOut rateMid = none)
    (hsizeIn : databases.capacityKeyIn.size ≤ size)
    (hsizeOut : databases.capacityKeyOut.size ≤ size) :
    #(univ.filter fun value : Capacity ↦
        ¬ GoodDatabases π (databases.setCapacityKeyOut rateMid value)) ≤
      (size + 1) + size * ((size + 1) * size + size + 1) * bound + size * size * bound := by
  refine (card_le_card fun value hvalue ↦ ?_).trans
    (card_badCapacityKeyOutValues_le (rateMid := rateMid) hgood hπ hsizeIn hsizeOut)
  by_contra hmem
  exact (mem_filter.1 hvalue).2 (goodDatabases_setCapacityKeyOut_of_notMem hgood hfresh hmem)

end leanSphincs.Quantum

end
