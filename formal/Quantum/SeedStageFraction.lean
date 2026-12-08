module

public import Quantum.SeedStage
public import Quantum.PermutationGoodness
public import Quantum.KeccakBounds

@[expose] public section

/-!
# The bad fraction of the seed stage

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 4: the bound on the fraction of the
slotted tables outside the good set `GoodSeedStage` of `Quantum/SeedStage.lean`, the term the
seed-level view lemma (`avg_hiddenMass_seedCells_seedReparam_le`) adds to `2^-256` per call. A
table is bad when two seed derivations share a hidden position: the capacity at which a squeeze
round of one derivation reads `rateKey` equals that of another round, of the same or of another
derivation. The hidden position of round `k` of a derivation is the capacity of the `(k + 1)`-th
iterate of the table's permutation `φ = spongePerm keys inner` on the derivation's cell, and
`φ` is a uniform permutation of the sponge state when the keys and the inner permutation are
uniform (`spongePermEquivOfKeys`). So the count is a count of permutations: the chains of all
derivations are explored step by step, and the image of a fresh input is spread evenly over the
unused states (the swap argument `card_filter_image_mem_mul_le` of
`Quantum/PermutationGoodness.lean`), so it lands on a capacity seen before, or on the capacity
`0` of the starting states, for at most `(t + 1) |RateBits| / (|SpongeState| - t)` of the
permutations at step `t`.

* **Exploring a permutation adaptively**, over any finite `Point`. A history is the list of the
  inputs explored so far with their images; `explore next π t` explores `t` steps, each input
  computed by `next` from the history (`explore_eq_of_agree`: two permutations that agree on the
  inputs of a history explore it alike); `HitsAt next target t π`: the input of step `t` is fresh
  and its image lies in the target of the history; `HitsBefore next target n π`: it hits at some
  step `t < n`. `card_hitsAt_mul_le`: the permutations hitting at step `t` number at most
  `|Perm| · bound / (N - t)`, by the swap argument on each history (fiber);
  `card_hitsBefore_mul_le`: at most `n · |Perm| · bound / (N - n)` hit before step `n`.
* **The target of a chain step**, over any `Rate × Capacity`. `InTarget history y`: the capacity
  of `y` is `0` (the capacity of every starting state) or the capacity of an earlier output;
  `chainTarget history`, the states in the target; `card_chainTarget_le`: at most
  `(|history| + 1) |Rate|` of them.
* **The staged cells.** `stagedParameter parameter domain`, the parameter of a seed derivation
  when the key derivation's output has parameter `parameter` (`keyTag` for the key derivation
  itself); `stagedCell parameter domain seed`, its padded block; `stagedCell_injective`: the
  slot parser reads the domain off the cell, so distinct derivations have distinct cells.
* **The chains of the derivations.** The steps are round-major: step `t` is round `t /
  |KeygenDomain|` of the derivation `stepDomain t`, the key derivation at index `0`
  (`domainOfIndex`, `stepOf`). `chainParameter φ seed`, the parameter read off the key
  derivation's output block; `chainInput φ seed t`, the state entering step `t`: the round's
  iterate of `φ` on the derivation's cell at that parameter; `chainNext seed`, the next input
  from the history (round `0` reads the cell at the parameter read off the output of step `0`,
  a later round the output of the same derivation's previous round). `explore_chainNext`: the
  exploration records the chains; `hiddenPosition_eq_chain`: the hidden positions of a table are
  the capacities of the chains' outputs.
* **A bad table hits.** `Hit φ seed t`: the output of step `t` has capacity `0` or the capacity
  of an earlier output; `exists_hit_of_not_good`: a table outside the good set hits at some step
  `t < |KeygenDomain| · derivationBlocks`; `hitsAt_of_hit`: the first hit is at a fresh input
  (a repeated input would be a capacity collision one round earlier, or two round-`0` cells of
  distinct derivations, which are distinct); so `hitsBefore_of_exists_hit` and
  `hitsBefore_of_not_good`: the permutation of a bad table hits before step `n`,
  `n = |KeygenDomain| · derivationBlocks`.
* **The count.** `badPermutations seed`, the permutations hitting before step `n`;
  `card_badPermutations_mul_le`: at most `n · |Perm| · n |RateBits| / (|SpongeState| - n)` of
  them; `card_not_goodSeedStage_le` and `card_not_goodSeedStage_mul_le`: the bad tables, counted
  through the bijection `inner ↦ spongePerm keys inner` at every key, seed and slots, are at most
  the same fraction of the slotted tables.
* **The fraction.** `fraction_not_goodSeedStage_le`: in `ℝ≥0∞`, the bad fraction is at most
  `n² |RateBits| / (|SpongeState| - n)`; `fraction_not_goodSeedStage_keccak`: at Keccak's sizes,
  `n² / 2^511` as long as `n ≤ 2^1599`.
* **The chains against public cells.** The honest calls with public inputs (the tweakable
  hashes of key generation) read `rateKey` at the capacities of their own one-block rounds; a
  table is good against a list `cells` of such cells when, moreover, no hidden position is one
  of those capacities (`GoodSeedStageAgainst`). The exploration with the public cells first
  (`nextWith`, `publicExplore`, `explore_nextWith_add`) records them as pinned points, and a
  table outside the good set hits (`HitWith`, `hitsAt_of_hitWith`: the first hit is at a fresh
  input, since no public cell is a staged cell, `hitsBefore_of_not_goodAgainst`); the count
  is the same with `n' = |cells| + n` steps (`card_not_goodAgainst_mul_le`,
  `fraction_not_goodAgainst_le`, `fraction_not_goodAgainst_keccak`: `n'² / 2^511` for
  `n' ≤ 2^1599`). The list of key generation's cells, and that they are no staged cells, are
  to be supplied by the characterization of its queries.

**A note on the proofs.** The cardinalities of `RateBits`, `SpongeState`, `Equiv.Perm
SpongeState`, `SpongeKeys` and `KeygenDomain` are numbers the kernel must never try to normalize:
a rewrite with a generic algebra lemma on a product of them can make the kernel unfold the
cardinality as a natural-number literal, which does not terminate. The arithmetic on these
numbers is therefore done with `Nat.mul_le_mul_left` and the like or in separate lemmas over
plain variables (`seedStage_count_arith`, `fraction_arith`), and the powers `2^1600`, `2^1088`
enter only symbolically. Likewise, a membership statement `x ∈ univ.filter p` at the concrete
types (`SpongeState`, `SlottedTable`) must never be the expected type of a term or the type of a
named local hypothesis: the elaborator and a linter reduce such a type, which unfolds the
universe of `SpongeState` (a set of `2^1600` bit vectors the reduction tries to enumerate). Such
memberships are therefore rewritten with `mem_filter`, `mem_univ` and the like before any term
is elaborated against them, or proved once over abstract types (`card_chainTarget_le`,
`card_filter_le_card_filter_of_imp`) and instantiated.

**What is not here.** The charge of the `capacityKeyOut` and `rateKey` cells of the seed
derivations and the disclosure schedule are later parts of S3. The public evaluation of the
honest algorithms is in `Quantum/PublicEvaluation.lean`.

**Status.** This file states no security bound: it counts tables. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

namespace leanSphincs.Quantum

/-! ## Exploring a permutation adaptively -/

section explore

variable {Point : Type} [Fintype Point] [DecidableEq Point]

/-- The inputs of a history. -/
def inputs (history : List (Point × Point)) : Finset Point := (history.map Prod.fst).toFinset

theorem mem_inputs {history : List (Point × Point)} {x : Point} :
    x ∈ inputs history ↔ ∃ pair ∈ history, pair.1 = x := by
  rw [inputs, List.mem_toFinset, List.mem_map]

theorem card_inputs_le (history : List (Point × Point)) : #(inputs history) ≤ history.length :=
  (List.toFinset_card_le _).trans (by rw [List.length_map])

/-- **The adaptive exploration of a permutation**: `t` steps, each input computed by `next` from
the history so far and recorded with its image. -/
def explore (next : List (Point × Point) → Point) (π : Equiv.Perm Point) :
    ℕ → List (Point × Point)
  | 0 => []
  | t + 1 => explore next π t ++ [(next (explore next π t), π (next (explore next π t)))]

theorem length_explore (next : List (Point × Point) → Point) (π : Equiv.Perm Point) :
    ∀ t : ℕ, (explore next π t).length = t
  | 0 => rfl
  | t + 1 => by
    rw [explore, List.length_append, length_explore next π t, List.length_singleton]

theorem mem_inputs_explore_succ (next : List (Point × Point) → Point) (π : Equiv.Perm Point)
    (t : ℕ) {x : Point} :
    x ∈ inputs (explore next π (t + 1)) ↔
      x ∈ inputs (explore next π t) ∨ x = next (explore next π t) := by
  rw [mem_inputs, mem_inputs]
  constructor
  · rintro ⟨pair, hpair, rfl⟩
    rcases List.mem_append.1 hpair with h | h
    · exact Or.inl ⟨pair, h, rfl⟩
    · exact Or.inr (congrArg Prod.fst (List.mem_singleton.1 h))
  · rintro (⟨pair, hpair, rfl⟩ | rfl)
    · exact ⟨pair, List.mem_append_left _ hpair, rfl⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

/-- Two permutations that agree on the inputs of a history explore it alike. -/
theorem explore_eq_of_agree (next : List (Point × Point) → Point) {π σ : Equiv.Perm Point} :
    ∀ t : ℕ, (∀ x ∈ inputs (explore next π t), σ x = π x) → explore next σ t = explore next π t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := explore_eq_of_agree next t fun x hx ↦
      h x ((mem_inputs_explore_succ next π t).2 (Or.inl hx))
    show explore next σ t ++ [_] = explore next π t ++ [_]
    rw [ih, h _ ((mem_inputs_explore_succ next π t).2 (Or.inr rfl))]

/-- **A hit at step `t`**: the input of step `t` is fresh (not an input of the history) and its
image lies in the target of the history. The predicates of this section are decided classically,
so that no count ever evaluates an equality of sponge states. -/
def HitsAt (next : List (Point × Point) → Point)
    (target : List (Point × Point) → Finset Point) (t : ℕ) (π : Equiv.Perm Point) : Prop :=
  next (explore next π t) ∉ inputs (explore next π t) ∧
    π (next (explore next π t)) ∈ target (explore next π t)

/-- A hit at some step `t < n`. -/
def HitsBefore (next : List (Point × Point) → Point)
    (target : List (Point × Point) → Finset Point) (n : ℕ) (π : Equiv.Perm Point) : Prop :=
  ∃ t < n, HitsAt next target t π

open scoped Classical in

open scoped Classical in
/-- **The permutations hitting at step `t`** number at most `|Perm| · bound / (N - t)`, `bound` a
bound on the targets of the histories of length `t`: on each history (a fiber of the exploration),
the image of the fresh input is spread evenly over the unused points. -/
theorem card_hitsAt_mul_le (next : List (Point × Point) → Point)
    (target : List (Point × Point) → Finset Point) (t bound : ℕ)
    (hbound : ∀ history : List (Point × Point), history.length = t → #(target history) ≤ bound) :
    #(univ.filter fun π ↦ HitsAt next target t π) * (Fintype.card Point - t) ≤
      Fintype.card (Equiv.Perm Point) * bound := by
  have hfiber : ∀ history : List (Point × Point),
      #((univ.filter fun π ↦ HitsAt next target t π).filter fun π ↦ explore next π t = history) *
          (Fintype.card Point - t) ≤
        #(univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history) * bound := by
    intro history
    by_cases hlength : history.length = t
    · by_cases hfresh : next history ∈ inputs history
      · have hempty : ((univ.filter fun π ↦ HitsAt next target t π).filter
            fun π ↦ explore next π t = history) = ∅ := by
          rw [filter_eq_empty_iff]
          intro π hπ hhistory
          rw [mem_filter] at hπ
          exact hπ.2.1 (hhistory ▸ hfresh)
        rw [hempty, card_empty, zero_mul]
        exact Nat.zero_le _
      · have key := card_filter_image_mem_mul_le
          (univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history) (inputs history)
          hfresh (fun _ ↦ target history) bound
          (fun π hπ σ hσ ↦ by
            rw [mem_filter] at hπ ⊢
            refine ⟨mem_univ _, ?_⟩
            rw [← hπ.2]
            exact explore_eq_of_agree next t fun x hx ↦ hσ x (hπ.2 ▸ hx))
          (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ hbound history hlength)
        have heq : ((univ.filter fun π ↦ HitsAt next target t π).filter
            fun π ↦ explore next π t = history) =
            (univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history).filter
              fun π ↦ π (next history) ∈ target history := by
          ext π
          rw [mem_filter, mem_filter, mem_filter, mem_filter]
          constructor
          · intro h
            obtain ⟨⟨_, hhit⟩, hhistory⟩ := h
            obtain ⟨_, hmem⟩ := hhit
            rw [hhistory] at hmem
            exact ⟨⟨mem_univ _, hhistory⟩, hmem⟩
          · intro h
            obtain ⟨⟨_, hhistory⟩, hmem⟩ := h
            refine ⟨⟨mem_univ _, ?_, ?_⟩, hhistory⟩
            · rw [hhistory]
              exact hfresh
            · rw [hhistory]
              exact hmem
        rw [heq]
        refine le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left ?_ _)) key
        exact (card_inputs_le history).trans hlength.le
    · have hempty : (univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history) = ∅ := by
        rw [filter_eq_empty_iff]
        intro π _ hhistory
        exact hlength (hhistory ▸ length_explore next π t)
      have hsub : ((univ.filter fun π ↦ HitsAt next target t π).filter
          fun π ↦ explore next π t = history) ⊆
          univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history := by
        intro π hπ
        rw [mem_filter] at hπ ⊢
        exact ⟨mem_univ _, hπ.2⟩
      have hzero := card_le_card hsub
      rw [hempty, card_empty] at hzero
      rw [Nat.le_zero.1 hzero, hempty, card_empty, zero_mul, zero_mul]
  have hmaps : ∀ s : Finset (Equiv.Perm Point),
      (s : Set (Equiv.Perm Point)).MapsTo (fun π ↦ explore next π t)
        (univ.image fun π : Equiv.Perm Point ↦ explore next π t) :=
    fun _ π _ ↦ mem_image_of_mem _ (mem_univ π)
  calc #(univ.filter fun π ↦ HitsAt next target t π) * (Fintype.card Point - t)
      = (∑ history ∈ univ.image (fun π : Equiv.Perm Point ↦ explore next π t),
          #((univ.filter fun π ↦ HitsAt next target t π).filter
            fun π ↦ explore next π t = history)) * (Fintype.card Point - t) := by
        rw [← card_eq_sum_card_fiberwise (hmaps _)]
    _ = ∑ history ∈ univ.image (fun π : Equiv.Perm Point ↦ explore next π t),
          #((univ.filter fun π ↦ HitsAt next target t π).filter
            fun π ↦ explore next π t = history) * (Fintype.card Point - t) := sum_mul _ _ _
    _ ≤ ∑ history ∈ univ.image (fun π : Equiv.Perm Point ↦ explore next π t),
          #(univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history) * bound :=
        sum_le_sum fun history _ ↦ hfiber history
    _ = (∑ history ∈ univ.image (fun π : Equiv.Perm Point ↦ explore next π t),
          #(univ.filter fun π : Equiv.Perm Point ↦ explore next π t = history)) * bound :=
        (sum_mul _ _ _).symm
    _ = Fintype.card (Equiv.Perm Point) * bound := by
        rw [← card_eq_sum_card_fiberwise (hmaps univ), card_univ]

open scoped Classical in
/-- The permutations hitting at some step `t < n`, by the union bound. -/
theorem card_hitsBefore_le (next : List (Point × Point) → Point)
    (target : List (Point × Point) → Finset Point) (n : ℕ) :
    #(univ.filter fun π : Equiv.Perm Point ↦ HitsBefore next target n π) ≤
      ∑ t ∈ range n, #(univ.filter fun π ↦ HitsAt next target t π) := by
  have hunion : (univ.filter fun π : Equiv.Perm Point ↦ HitsBefore next target n π) =
      (range n).biUnion fun t ↦ univ.filter fun π ↦ HitsAt next target t π := by
    ext π
    rw [mem_filter, mem_biUnion]
    simp only [mem_filter, mem_univ, true_and, mem_range, HitsBefore]
  rw [hunion]
  exact card_biUnion_le

open scoped Classical in
/-- **The permutations hitting at some step `t < n`** number at most
`n · |Perm| · bound / (N - n)`. -/
theorem card_hitsBefore_mul_le (next : List (Point × Point) → Point)
    (target : List (Point × Point) → Finset Point) (n bound : ℕ)
    (hbound : ∀ t < n, ∀ history : List (Point × Point), history.length = t →
      #(target history) ≤ bound) :
    #(univ.filter fun π : Equiv.Perm Point ↦ HitsBefore next target n π) *
        (Fintype.card Point - n) ≤
      n * (Fintype.card (Equiv.Perm Point) * bound) := by
  calc #(univ.filter fun π : Equiv.Perm Point ↦ HitsBefore next target n π) *
        (Fintype.card Point - n)
      ≤ (∑ t ∈ range n, #(univ.filter fun π ↦ HitsAt next target t π)) *
          (Fintype.card Point - n) :=
        Nat.mul_le_mul_right _ (card_hitsBefore_le next target n)
    _ = ∑ t ∈ range n, #(univ.filter fun π ↦ HitsAt next target t π) *
          (Fintype.card Point - n) := sum_mul _ _ _
    _ ≤ ∑ _t ∈ range n, Fintype.card (Equiv.Perm Point) * bound :=
        sum_le_sum fun t ht ↦ (Nat.mul_le_mul_left _
          (Nat.sub_le_sub_left (mem_range.1 ht).le _)).trans
          (card_hitsAt_mul_le next target t bound (hbound t (mem_range.1 ht)))
    _ = n * (Fintype.card (Equiv.Perm Point) * bound) := by
        rw [sum_const, card_range, smul_eq_mul]

/-- A filter by a weaker predicate is at least as large (stated so that it applies at the
concrete types without ever elaborating a membership statement; see the note on the proofs in
the module docstring). -/
theorem card_filter_le_card_filter_of_imp (p q : Point → Prop) [DecidablePred p]
    [DecidablePred q] (h : ∀ point, p point → q point) :
    #(univ.filter p) ≤ #(univ.filter q) :=
  card_le_card (monotone_filter_right _ fun point _ hp ↦ h point hp)

end explore

/-! ## The target of a chain step -/

section target

variable {Rate Capacity : Type} [Fintype Rate] [Fintype Capacity] [DecidableEq Capacity]
  [Zero Capacity]

/-- **A state in the target of a history**: its capacity is `0` (the capacity of every starting
state) or the capacity of an earlier output. -/
def InTarget (history : List ((Rate × Capacity) × (Rate × Capacity))) (y : Rate × Capacity) :
    Prop :=
  y.2 = 0 ∨ ∃ pair ∈ history, pair.2.2 = y.2

open scoped Classical in
/-- **The target of a step**: the states in the target of the history. -/
noncomputable def chainTarget (history : List ((Rate × Capacity) × (Rate × Capacity))) :
    Finset (Rate × Capacity) :=
  univ.filter fun y ↦ InTarget history y

open scoped Classical in
/-- A target holds at most `(|history| + 1) |Rate|` states: `|Rate|` per capacity. -/
theorem card_chainTarget_le (history : List ((Rate × Capacity) × (Rate × Capacity))) :
    #(chainTarget history) ≤ (history.length + 1) * Fintype.card Rate := by
  have hsub : chainTarget history ⊆
      (insert (0 : Capacity) (history.map fun pair ↦ pair.2.2).toFinset).biUnion
        fun capacity ↦ univ.image fun rate : Rate ↦ (rate, capacity) := by
    intro y hy
    obtain ⟨rate, capacity⟩ := y
    rw [chainTarget, mem_filter] at hy
    obtain ⟨-, hy⟩ := hy
    rw [InTarget] at hy
    simp only [mem_biUnion, mem_insert, mem_image, mem_univ, true_and, List.mem_toFinset,
      List.mem_map]
    refine ⟨capacity, ?_, rate, rfl⟩
    rcases hy with h | ⟨pair, hpair, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨pair, hpair, h⟩
  calc #(chainTarget history)
      ≤ #((insert (0 : Capacity) (history.map fun pair ↦ pair.2.2).toFinset).biUnion
          fun capacity ↦ univ.image fun rate : Rate ↦ (rate, capacity)) := card_le_card hsub
    _ ≤ ∑ capacity ∈ insert (0 : Capacity) (history.map fun pair ↦ pair.2.2).toFinset,
          #(univ.image fun rate : Rate ↦ (rate, capacity)) := card_biUnion_le
    _ = ∑ _capacity ∈ insert (0 : Capacity) (history.map fun pair ↦ pair.2.2).toFinset,
          Fintype.card Rate :=
        sum_congr rfl fun capacity _ ↦ by
          rw [card_image_of_injective _ fun rate rate' h ↦ (Prod.mk.inj h).1, card_univ]
    _ = #(insert (0 : Capacity) (history.map fun pair ↦ pair.2.2).toFinset) *
          Fintype.card Rate := by rw [sum_const, smul_eq_mul]
    _ ≤ (history.length + 1) * Fintype.card Rate := by
        refine Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (Nat.succ_le_succ ?_))
        exact (List.toFinset_card_le _).trans (by rw [List.length_map])

end target

variable [Params]

/-! ## The staged cells -/

/-- **The parameter of a seed derivation** given the parameter of the key derivation's output:
`keyTag` for the key derivation itself and `parameter` for every other derivation
(`HonestTable.keygenParameter` as a function of the table's parameter alone). -/
def stagedParameter (parameter : PublicParameter) : KeygenDomain → PublicParameter
  | .keys => keyTag
  | _ => parameter

theorem HonestTable.keygenParameter_eq (L : HonestTable) (domain : KeygenDomain) :
    L.keygenParameter domain = stagedParameter L.parameter domain := by
  cases domain <;> rfl

/-- **The staged cell** of a seed derivation: its padded block when the key derivation's output
has parameter `parameter`. -/
def stagedCell (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    RateBits :=
  derivationCell (stagedParameter parameter domain) domain seed

theorem HonestTable.seedCell_eq_stagedCell (L : HonestTable) (domain : KeygenDomain) :
    L.seedCell domain = stagedCell L.parameter domain L.seed := by
  rw [seedCell_eq, keygenParameter_eq]
  rfl

theorem slotPadding_keygen_ne_zero (domain : KeygenDomain) : slotPadding (.keygen domain) ≠ 0 := by
  cases domain <;> exact shakePadFirst_ne_zero

/-- The slot parser reads the domain off a staged cell, at a public key with that parameter. -/
theorem slotOf_stagedCell (pk : PublicKey) (domain : KeygenDomain) (seed : MasterSeed) :
    slotOf pk [stagedCell pk.parameter domain seed] = some (.keygen domain) := by
  by_cases hkeys : domain = .keys
  · subst hkeys
    have h := slotOf_keygenHashInput_keys (Equiv.refl SpongeState) pk
      (slotPadding_keygen_ne_zero .keys) seed
    rw [spongeTail_blocks_of_lt _ _ _ (by rw [length_keygenHashInput, hashBytes_eq]; decide)] at h
    exact h
  · have h := slotOf_keygenHashInput (Equiv.refl SpongeState) pk
      (slotPadding_keygen_ne_zero domain) domain hkeys seed
    rw [spongeTail_blocks_of_lt _ _ _ (by rw [length_keygenHashInput, hashBytes_eq]; decide)] at h
    cases domain
    · exact h
    · exact h
    · exact h
    · exact absurd rfl hkeys

/-- **The staged cells of distinct derivations are distinct** (the slot parser reads the domain
off the cell). -/
theorem stagedCell_injective (parameter : PublicParameter) (seed : MasterSeed) :
    Function.Injective (fun domain ↦ stagedCell parameter domain seed) := by
  intro domain domain' h
  have h₁ := slotOf_stagedCell ⟨0, parameter⟩ domain seed
  have h₂ := slotOf_stagedCell ⟨0, parameter⟩ domain' seed
  simp only at h
  rw [h, h₂] at h₁
  exact (by simpa using h₁ : domain' = domain).symm

/-! ## The chains of the derivations -/

/-- The number of seed derivations. -/
abbrev domainCount : ℕ := Fintype.card HiddenDomain

/-- The key derivation as a hidden derivation. -/
def keysDomain : HiddenDomain := ⟨.keys, reachable_keys⟩

theorem domainCount_pos : 0 < domainCount := Fintype.card_pos_iff.2 ⟨keysDomain⟩

/-- An enumeration of the hidden derivations with the key derivation at index `0`. -/
noncomputable def domainOfIndex : Fin domainCount ≃ HiddenDomain :=
  (Equiv.swap ⟨0, domainCount_pos⟩ (Fintype.equivFin HiddenDomain keysDomain)).trans
    (Fintype.equivFin HiddenDomain).symm

theorem domainOfIndex_zero : domainOfIndex ⟨0, domainCount_pos⟩ = keysDomain := by
  show (Fintype.equivFin HiddenDomain).symm
    (Equiv.swap ⟨0, domainCount_pos⟩ (Fintype.equivFin HiddenDomain keysDomain)
      ⟨0, domainCount_pos⟩) = _
  rw [Equiv.swap_apply_left, Equiv.symm_apply_apply]

/-- The squeeze round of step `t`. -/
def stepRound (t : ℕ) : ℕ := t / domainCount

/-- The derivation of step `t`. -/
noncomputable def stepDomain (t : ℕ) : HiddenDomain :=
  domainOfIndex ⟨t % domainCount, Nat.mod_lt _ domainCount_pos⟩

/-- The step of squeeze round `round` of a derivation. -/
noncomputable def stepOf (domain : HiddenDomain) (round : ℕ) : ℕ :=
  (domainOfIndex.symm domain).val + round * domainCount

theorem stepRound_stepOf (domain : HiddenDomain) (round : ℕ) :
    stepRound (stepOf domain round) = round := by
  rw [stepRound, stepOf, Nat.add_mul_div_right _ _ domainCount_pos,
    Nat.div_eq_of_lt (domainOfIndex.symm domain).isLt, zero_add]

theorem stepDomain_eq (t : ℕ) (index : Fin domainCount) (h : t % domainCount = index.val) :
    stepDomain t = domainOfIndex index := by
  rw [stepDomain]
  congr 1
  exact Fin.ext h

theorem stepDomain_stepOf (domain : HiddenDomain) (round : ℕ) :
    stepDomain (stepOf domain round) = domain := by
  rw [stepDomain_eq _ (domainOfIndex.symm domain)
    (by rw [stepOf, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (domainOfIndex.symm domain).isLt])]
  exact domainOfIndex.apply_symm_apply domain

theorem stepOf_lt (domain : HiddenDomain) {round : ℕ} (hround : round < derivationBlocks) :
    stepOf domain round < domainCount * derivationBlocks := by
  rw [stepOf]
  calc (domainOfIndex.symm domain).val + round * domainCount
      < domainCount + round * domainCount :=
        Nat.add_lt_add_right (domainOfIndex.symm domain).isLt _
    _ = (round + 1) * domainCount := by ring
    _ ≤ derivationBlocks * domainCount := Nat.mul_le_mul_right _ hround
    _ = domainCount * derivationBlocks := Nat.mul_comm _ _

theorem stepOf_injective {domain domain' : HiddenDomain} {round round' : ℕ}
    (h : stepOf domain round = stepOf domain' round') : domain = domain' ∧ round = round' := by
  have hdomain := stepDomain_stepOf domain round
  have hround := stepRound_stepOf domain round
  rw [h, stepDomain_stepOf] at hdomain
  rw [h, stepRound_stepOf] at hround
  exact ⟨hdomain.symm, hround.symm⟩

theorem stepDomain_eq_of_lt {s t : ℕ} (hs : s < domainCount) (ht : t < domainCount)
    (h : stepDomain s = stepDomain t) : s = t := by
  have := Fin.mk.inj (domainOfIndex.injective h)
  rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at this

theorem stepDomain_sub {t : ℕ} (ht : domainCount ≤ t) :
    stepDomain (t - domainCount) = stepDomain t := by
  rw [stepDomain, stepDomain]
  congr 1
  exact Fin.ext (Nat.mod_eq_sub_mod ht).symm

theorem stepRound_sub {t : ℕ} (ht : domainCount ≤ t) :
    stepRound t = stepRound (t - domainCount) + 1 :=
  Nat.div_eq_sub_div domainCount_pos ht

/-- **The parameter a permutation and a seed determine**: read off the key derivation's output
block, the rate of the permutation's image of the key cell. -/
def chainParameter (φ : Equiv.Perm SpongeState) (seed : MasterSeed) : PublicParameter :=
  slotParameter (φ (keyCell seed, 0)).1

/-- **The state entering step `t`**: the round's iterate of `φ` on the cell of the step's
derivation at the parameter `φ` and the seed determine. -/
noncomputable def chainInput (φ : Equiv.Perm SpongeState) (seed : MasterSeed) (t : ℕ) :
    SpongeState :=
  φ^[stepRound t] (stagedCell (chainParameter φ seed) (stepDomain t).1 seed, 0)

theorem chainInput_of_lt (φ : Equiv.Perm SpongeState) (seed : MasterSeed) {t : ℕ}
    (ht : t < domainCount) :
    chainInput φ seed t = (stagedCell (chainParameter φ seed) (stepDomain t).1 seed, 0) := by
  rw [chainInput, stepRound, Nat.div_eq_of_lt ht, Function.iterate_zero_apply]

theorem chainInput_of_ge (φ : Equiv.Perm SpongeState) (seed : MasterSeed) {t : ℕ}
    (ht : domainCount ≤ t) : chainInput φ seed t = φ (chainInput φ seed (t - domainCount)) := by
  rw [chainInput, chainInput, stepRound_sub ht, stepDomain_sub ht, Function.iterate_succ_apply']

theorem snd_chainInput_of_lt (φ : Equiv.Perm SpongeState) (seed : MasterSeed) {t : ℕ}
    (ht : t < domainCount) : (chainInput φ seed t).2 = 0 := by
  rw [chainInput_of_lt φ seed ht]

theorem snd_chainInput_of_ge (φ : Equiv.Perm SpongeState) (seed : MasterSeed) {t : ℕ}
    (ht : domainCount ≤ t) :
    (chainInput φ seed t).2 = (φ (chainInput φ seed (t - domainCount))).2 := by
  rw [chainInput_of_ge φ seed ht]

/-- The default pair of states of a lookup beyond a history. -/
def zeroPair : SpongeState × SpongeState := ((0, 0), (0, 0))

/-- **The next input from the history.** Round `0` (the first `|HiddenDomain|` steps) reads the
cell of the step's derivation at the parameter read off the output of step `0`, the key
derivation's output block (the key derivation's own cell carries `keyTag` and needs no
parameter); a later round reads the output of the same derivation's previous round. -/
noncomputable def chainNext (seed : MasterSeed) (history : List (SpongeState × SpongeState)) :
    SpongeState :=
  if h : history.length < domainCount then
    (stagedCell (slotParameter (history.getD 0 zeroPair).2.1)
      (domainOfIndex ⟨history.length, h⟩).1 seed, 0)
  else (history.getD (history.length - domainCount) zeroPair).2

theorem chainNext_of_lt (seed : MasterSeed) {history : List (SpongeState × SpongeState)}
    (h : history.length < domainCount) :
    chainNext seed history =
      (stagedCell (slotParameter (history.getD 0 zeroPair).2.1)
        (domainOfIndex ⟨history.length, h⟩).1 seed, 0) := by
  rw [chainNext, dite_eq_left h]

theorem chainNext_of_not_lt (seed : MasterSeed) {history : List (SpongeState × SpongeState)}
    (h : ¬ history.length < domainCount) :
    chainNext seed history = (history.getD (history.length - domainCount) zeroPair).2 := by
  rw [chainNext, dite_eq_right h]

theorem getD_map_range_of_lt {α : Type} (f : ℕ → α) (default : α) {s t : ℕ} (hs : s < t) :
    ((List.range t).map f).getD s default = f s := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs]
  rfl

theorem stagedCell_keys (parameter : PublicParameter) (seed : MasterSeed) :
    stagedCell parameter .keys seed = keyCell seed :=
  rfl

/-- The next input from the recorded chains is the chain's state. -/
theorem chainNext_map_range (φ : Equiv.Perm SpongeState) (seed : MasterSeed) (t : ℕ) :
    chainNext seed ((List.range t).map fun s ↦ (chainInput φ seed s, φ (chainInput φ seed s))) =
      chainInput φ seed t := by
  have hlength : ((List.range t).map fun s ↦ (chainInput φ seed s, φ (chainInput φ seed s))).length
      = t := by
    rw [List.length_map, List.length_range]
  have hkeys : (stepDomain 0).1 = .keys :=
    congrArg Subtype.val
      ((stepDomain_eq 0 ⟨0, domainCount_pos⟩ (Nat.zero_mod _)).trans domainOfIndex_zero)
  by_cases ht : t < domainCount
  · have hlt : ((List.range t).map fun s ↦ (chainInput φ seed s, φ (chainInput φ seed s))).length <
        domainCount := by
      rw [hlength]
      exact ht
    rw [chainNext_of_lt seed hlt, chainInput_of_lt φ seed ht,
      ← stepDomain_eq t ⟨_, hlt⟩ (by rw [Nat.mod_eq_of_lt ht]; exact hlength.symm)]
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · rw [hkeys, stagedCell_keys, stagedCell_keys]
    · rw [getD_map_range_of_lt _ _ hpos, chainInput_of_lt φ seed domainCount_pos, hkeys,
        stagedCell_keys]
      rfl
  · have hpos := domainCount_pos
    rw [chainNext_of_not_lt seed (by rw [hlength]; exact ht), hlength,
      getD_map_range_of_lt _ _ (by omega), chainInput_of_ge φ seed (not_lt.1 ht)]

/-- **The exploration records the chains**: step `s` records the state entering it and its
image. -/
theorem explore_chainNext (φ : Equiv.Perm SpongeState) (seed : MasterSeed) :
    ∀ t : ℕ, explore (chainNext seed) φ t =
      (List.range t).map fun s ↦ (chainInput φ seed s, φ (chainInput φ seed s))
  | 0 => rfl
  | t + 1 => by
    rw [explore, explore_chainNext φ seed t, chainNext_map_range, List.range_succ, List.map_append,
      List.map_singleton]

theorem chainNext_explore (φ : Equiv.Perm SpongeState) (seed : MasterSeed) (t : ℕ) :
    chainNext seed (explore (chainNext seed) φ t) = chainInput φ seed t := by
  rw [explore_chainNext, chainNext_map_range]

theorem mem_explore_chainNext (φ : Equiv.Perm SpongeState) (seed : MasterSeed) (t : ℕ)
    {pair : SpongeState × SpongeState} :
    pair ∈ explore (chainNext seed) φ t ↔
      ∃ s < t, pair = (chainInput φ seed s, φ (chainInput φ seed s)) := by
  rw [explore_chainNext, List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, List.mem_range.1 hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, List.mem_range.2 hs, rfl⟩

theorem mem_inputs_explore_chainNext (φ : Equiv.Perm SpongeState) (seed : MasterSeed) (t : ℕ)
    {x : SpongeState} :
    x ∈ inputs (explore (chainNext seed) φ t) ↔ ∃ s < t, x = chainInput φ seed s := by
  rw [mem_inputs]
  constructor
  · rintro ⟨pair, hpair, rfl⟩
    obtain ⟨s, hs, rfl⟩ := (mem_explore_chainNext φ seed t).1 hpair
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, (mem_explore_chainNext φ seed t).2 ⟨s, hs, rfl⟩, rfl⟩

/-! ## A bad table hits -/

/-- **A hit at step `t`**: the output of step `t` has capacity `0` or the capacity of an earlier
output. -/
def Hit (φ : Equiv.Perm SpongeState) (seed : MasterSeed) (t : ℕ) : Prop :=
  (φ (chainInput φ seed t)).2 = 0 ∨
    ∃ s < t, (φ (chainInput φ seed s)).2 = (φ (chainInput φ seed t)).2

open scoped Classical in
theorem mem_chainTarget_iff_hit (φ : Equiv.Perm SpongeState) (seed : MasterSeed) (t : ℕ) :
    φ (chainInput φ seed t) ∈ chainTarget (explore (chainNext seed) φ t) ↔ Hit φ seed t := by
  rw [chainTarget, mem_filter, Hit, InTarget]
  simp only [mem_univ, true_and]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨pair, hpair, h⟩
    obtain ⟨s, hs, rfl⟩ := (mem_explore_chainNext φ seed t).1 hpair
    exact ⟨s, hs, h⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨_, (mem_explore_chainNext φ seed t).2 ⟨s, hs, rfl⟩, h⟩

/-- **The first hit is at a fresh input.** A repeated input at round `0` would be the cell of
another derivation (distinct); a repeated input at a later round would be a hit one round
earlier. -/
theorem chainInput_notMem_of_first (φ : Equiv.Perm SpongeState) (seed : MasterSeed) {t : ℕ}
  (hfirst : ∀ s < t, ¬ Hit φ seed s) :
  chainInput φ seed t ∉ inputs (explore (chainNext seed) φ t) := by
  intro hmem
  obtain ⟨s, hs, heq⟩ := (mem_inputs_explore_chainNext φ seed t).1 hmem
  by_cases ht : t < domainCount
  · by_cases hs' : s < domainCount
    · rw [chainInput_of_lt φ seed ht, chainInput_of_lt φ seed hs'] at heq
      have hdomain := stagedCell_injective (chainParameter φ seed) seed (Prod.mk.inj heq).1
      exact hs.ne' (stepDomain_eq_of_lt ht hs' (Subtype.ext hdomain))
    · exact absurd hs (not_lt.2 (ht.le.trans (not_lt.1 hs')))
  · have ht' := not_lt.1 ht
    have hpos := domainCount_pos
    have h0 := snd_chainInput_of_ge φ seed ht'
    rw [heq] at h0
    by_cases hs' : s < domainCount
    · have hzero : (φ (chainInput φ seed (t - domainCount))).2 = 0 :=
        h0.symm.trans (snd_chainInput_of_lt φ seed hs')
      exact hfirst (t - domainCount) (by omega) (Or.inl hzero)
    · have h1 := snd_chainInput_of_ge φ seed (not_lt.1 hs')
      have h2 : (φ (chainInput φ seed (s - domainCount))).2 =
          (φ (chainInput φ seed (t - domainCount))).2 := h1.symm.trans h0
      have h3 : s - domainCount < t - domainCount := by omega
      have h4 : Hit φ seed (t - domainCount) := Or.inr ⟨s - domainCount, h3, h2⟩
      have h5 : t - domainCount < t := by omega
      exact hfirst (t - domainCount) h5 h4

theorem hitsAt_of_hit (φ : Equiv.Perm SpongeState) (seed : MasterSeed) {t : ℕ}
    (hhit : Hit φ seed t) (hfirst : ∀ s < t, ¬ Hit φ seed s) :
    HitsAt (chainNext seed) chainTarget t φ := by
  refine ⟨?_, ?_⟩
  · rw [chainNext_explore]
    exact chainInput_notMem_of_first φ seed hfirst
  · rw [chainNext_explore, mem_chainTarget_iff_hit]
    exact hhit

theorem hitsBefore_of_exists_hit (φ : Equiv.Perm SpongeState) (seed : MasterSeed) {n : ℕ}
    (h : ∃ t < n, Hit φ seed t) : HitsBefore (chainNext seed) chainTarget n φ := by
  classical
  obtain ⟨t, ht, hhit⟩ := h
  have hex : ∃ t, Hit φ seed t := ⟨t, hhit⟩
  exact ⟨Nat.find hex, (Nat.find_le hhit).trans_lt ht,
    hitsAt_of_hit φ seed (Nat.find_spec hex) fun s hs ↦ Nat.find_min hex hs⟩

/-- The parameter of a table is the parameter its permutation and seed determine. -/
theorem chainParameter_decomposedTable (θ : SlottedTable) :
    chainParameter (spongePerm θ.1.1 θ.1.2.1) θ.1.2.2 = (decomposedTable θ.1).parameter := by
  rw [← slotParameter_honestOutput, chainParameter, honestOutput, zero_add, Function.iterate_one]
  rfl

/-- **The hidden positions of a table are the capacities of the chains' outputs.** -/
theorem hiddenPosition_eq_chain (θ : SlottedTable) (domain : HiddenDomain) (round : ℕ) :
    hiddenPosition θ domain.1 round =
      (spongePerm θ.1.1 θ.1.2.1
        (chainInput (spongePerm θ.1.1 θ.1.2.1) θ.1.2.2 (stepOf domain round))).2 := by
  rw [hiddenPosition, chainInput, stepRound_stepOf, stepDomain_stepOf,
    chainParameter_decomposedTable, ← decomposedTable_seed, ← HonestTable.seedCell_eq_stagedCell]
  exact (congrArg Prod.snd (spongePerm_apply_round θ.1.1 θ.1.2.1 _)).symm

/-- **A table outside the good set hits** at some step `t < |KeygenDomain| · derivationBlocks`. -/
theorem exists_hit_of_not_good (θ : SlottedTable) (h : ¬ GoodSeedStage θ) :
    ∃ t < domainCount * derivationBlocks, Hit (spongePerm θ.1.1 θ.1.2.1) θ.1.2.2 t := by
  rw [GoodSeedStage, Function.not_injective_iff] at h
  obtain ⟨⟨domain, round⟩, ⟨domain', round'⟩, heq, hne⟩ := h
  simp only [hiddenPosition_eq_chain] at heq
  have hstep : stepOf domain round.val ≠ stepOf domain' round'.val := fun hstep ↦ by
    obtain ⟨h1, h2⟩ := stepOf_injective hstep
    exact hne (by rw [h1, Fin.ext h2])
  rcases lt_or_gt_of_ne hstep with hlt | hgt
  · exact ⟨stepOf domain' round'.val, stepOf_lt domain' round'.isLt,
      Or.inr ⟨stepOf domain round.val, hlt, heq⟩⟩
  · exact ⟨stepOf domain round.val, stepOf_lt domain round.isLt,
      Or.inr ⟨stepOf domain' round'.val, hgt, heq.symm⟩⟩

/-! ## Counting the bad tables -/

open scoped Classical in
/-- **The bad permutations at a seed**: those hitting at some step. -/
noncomputable def badPermutations (seed : MasterSeed) : Finset (Equiv.Perm SpongeState) :=
  univ.filter fun φ ↦ HitsBefore (chainNext seed) chainTarget (domainCount * derivationBlocks) φ

/-- A bad table's permutation hits before step `|KeygenDomain| · derivationBlocks`. -/
theorem hitsBefore_of_not_good (θ : SlottedTable) (h : ¬ GoodSeedStage θ) :
    HitsBefore (chainNext θ.1.2.2) chainTarget (domainCount * derivationBlocks)
      (spongePerm θ.1.1 θ.1.2.1) :=
  hitsBefore_of_exists_hit _ _ (exists_hit_of_not_good θ h)

/-- **The bad permutations at a seed** number at most `n · |Perm| · n |RateBits| / (N - n)`,
`n = |KeygenDomain| · derivationBlocks` and `N = |SpongeState|`. -/
theorem card_badPermutations_mul_le (seed : MasterSeed) :
    #(badPermutations seed) * (Fintype.card SpongeState - domainCount * derivationBlocks) ≤
      domainCount * derivationBlocks * (Fintype.card (Equiv.Perm SpongeState) *
        (domainCount * derivationBlocks * Fintype.card RateBits)) :=
  card_hitsBefore_mul_le (chainNext seed) chainTarget (domainCount * derivationBlocks)
    (domainCount * derivationBlocks * Fintype.card RateBits) fun t ht history hlength ↦
      (card_chainTarget_le history).trans (Nat.mul_le_mul_right _ (by omega))

open scoped Classical in
/-- The bad tables, counted through the bijection `inner ↦ spongePerm keys inner` at every key,
seed and slots. -/
theorem card_not_goodSeedStage_le :
    #(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) ≤
      Fintype.card DerivationSlots *
        (Fintype.card (SpongeKeys RateBits CapacityBits) * ∑ seed, #(badPermutations seed)) := by
  have hsub : #(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) ≤
      #(univ.filter fun θ : SlottedTable ↦ HitsBefore (chainNext θ.1.2.2) chainTarget
        (domainCount * derivationBlocks) (spongePerm θ.1.1 θ.1.2.1)) :=
    card_filter_le_card_filter_of_imp _ _ fun θ hbad ↦ hitsBefore_of_not_good θ hbad
  have hprod : (univ.filter fun θ : SlottedTable ↦ HitsBefore (chainNext θ.1.2.2) chainTarget
      (domainCount * derivationBlocks) (spongePerm θ.1.1 θ.1.2.1)) =
      (univ.filter fun table : DecomposedTable ↦ HitsBefore (chainNext table.2.2) chainTarget
        (domainCount * derivationBlocks) (spongePerm table.1 table.2.1)) ×ˢ
        (univ : Finset DerivationSlots) := by
    rw [← univ_product_univ]
    exact filter_product_left (s := univ) (t := univ) fun table : DecomposedTable ↦
      HitsBefore (chainNext table.2.2) chainTarget (domainCount * derivationBlocks)
        (spongePerm table.1 table.2.1)
  refine hsub.trans (le_of_eq ?_)
  rw [hprod]
  have hinner : ∀ keys : SpongeKeys RateBits CapacityBits,
      (∑ pair : Equiv.Perm SpongeState × MasterSeed,
        if HitsBefore (chainNext pair.2) chainTarget (domainCount * derivationBlocks)
          (spongePerm keys pair.1) then 1 else 0) =
      ∑ seed, #(badPermutations seed) := by
    intro keys
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun seed _ ↦ ?_
    rw [Fintype.sum_equiv (spongePermEquivOfKeys keys)
      (fun inner ↦ if HitsBefore (chainNext seed) chainTarget (domainCount * derivationBlocks)
        (spongePerm keys inner) then 1 else 0)
      (fun φ ↦ if HitsBefore (chainNext seed) chainTarget (domainCount * derivationBlocks) φ
        then 1 else 0) (fun _ ↦ rfl), badPermutations, card_filter]
  rw [card_product, card_univ, card_filter, Fintype.sum_prod_type,
    sum_congr rfl fun keys _ ↦ hinner keys, sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_comm _ _

/-- The arithmetic of `card_not_goodSeedStage_mul_le`, over plain variables. -/
theorem seedStage_count_arith (bad slots keys seeds perms gap n rate total : ℕ)
    (hbad : bad ≤ slots * (keys * total))
    (htotal : total * gap ≤ seeds * (n * (perms * (n * rate)))) :
    bad * gap ≤ keys * (perms * seeds) * slots * (n * (n * rate)) := by
  calc bad * gap ≤ slots * (keys * total) * gap := Nat.mul_le_mul_right _ hbad
    _ = slots * keys * (total * gap) := by ring
    _ ≤ slots * keys * (seeds * (n * (perms * (n * rate)))) := Nat.mul_le_mul_left _ htotal
    _ = _ := by ring

/-- **The bad fraction of the seed stage, as a count**:
`#bad · (N - n) ≤ |SlottedTable| · n² |RateBits|`, `n = |KeygenDomain| · derivationBlocks` and
`N = |SpongeState|`. -/
theorem card_not_goodSeedStage_mul_le :
    #(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) *
        (Fintype.card SpongeState - domainCount * derivationBlocks) ≤
      Fintype.card SlottedTable * (domainCount * derivationBlocks *
        (domainCount * derivationBlocks * Fintype.card RateBits)) := by
  have htotal : (∑ seed, #(badPermutations seed)) *
      (Fintype.card SpongeState - domainCount * derivationBlocks) ≤
      Fintype.card MasterSeed * (domainCount * derivationBlocks *
        (Fintype.card (Equiv.Perm SpongeState) *
          (domainCount * derivationBlocks * Fintype.card RateBits))) := by
    rw [sum_mul]
    refine (sum_le_sum fun seed _ ↦ card_badPermutations_mul_le seed).trans (le_of_eq ?_)
    rw [sum_const, card_univ, smul_eq_mul]
  rw [show Fintype.card SlottedTable = Fintype.card (SpongeKeys RateBits CapacityBits) *
      (Fintype.card (Equiv.Perm SpongeState) * Fintype.card MasterSeed) *
        Fintype.card DerivationSlots by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]]
  exact seedStage_count_arith _ _ _ _ _ _ _ _ _ card_not_goodSeedStage_le htotal

/-- **The bad fraction of the seed stage.** The fraction of the slotted tables outside the good
set of the seed stage is at most `n² |RateBits| / (|SpongeState| - n)`, `n = |KeygenDomain| ·
derivationBlocks`. -/
theorem fraction_not_goodSeedStage_le
    (hn : domainCount * derivationBlocks < Fintype.card SpongeState) :
    (#(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) : ℝ≥0∞) /
        Fintype.card SlottedTable ≤
      (domainCount * derivationBlocks *
          (domainCount * derivationBlocks * Fintype.card RateBits) : ℕ) /
        ((Fintype.card SpongeState - domainCount * derivationBlocks : ℕ) : ℝ≥0∞) :=
  natCast_div_le_natCast_div (Nat.sub_ne_zero_of_lt hn) card_not_goodSeedStage_mul_le

theorem card_spongeState : Fintype.card SpongeState = 2 ^ 1600 := by
  rw [Fintype.card_prod, card_rateBits, card_capacityBits, ← pow_add]
  exact congrArg (2 ^ ·) rfl

/-- A fraction `m · rate / gap` is at most `m / 2^511` when `rate · 2^511 ≤ gap`, over plain
variables (so that no power is evaluated). -/
theorem fraction_arith (m rate gap : ℕ) (hgap : rate * 2 ^ 511 ≤ gap) :
    ((m * rate : ℕ) : ℝ≥0∞) / (gap : ℕ) ≤ (m : ℕ) / ((2 ^ 511 : ℕ) : ℝ≥0∞) :=
  natCast_div_le_natCast_div (pow_ne_zero _ two_ne_zero)
    (by rw [mul_assoc, mul_comm gap m]; exact Nat.mul_le_mul_left _ hgap)

/-- **The bad fraction of the seed stage at Keccak's sizes**: at most `n² / 2^511` for
`n = |KeygenDomain| · derivationBlocks ≤ 2^1599`. -/
theorem fraction_not_goodSeedStage_keccak (hn : domainCount * derivationBlocks ≤ 2 ^ 1599) :
    (#(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) : ℝ≥0∞) /
        Fintype.card SlottedTable ≤
      (domainCount * derivationBlocks * (domainCount * derivationBlocks) : ℕ) / 2 ^ 511 := by
  -- The powers are never evaluated: `2 ^ 1600` is split through a variable exponent.
  have hsucc : (1600 : ℕ) = 1599 + 1 := rfl
  have hpow : ∀ k : ℕ, (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := fun k ↦ pow_succ 2 k
  have hadd : (1599 : ℕ) = rateBits + 511 := rfl
  have hsplit : (2 : ℕ) ^ rateBits * 2 ^ 511 = 2 ^ 1599 := by rw [hadd, pow_add]
  have hlt : domainCount * derivationBlocks < Fintype.card SpongeState := by
    rw [card_spongeState, hsucc, hpow]
    have := Nat.one_le_two_pow (n := 1599)
    omega
  have hgap : Fintype.card RateBits * 2 ^ 511 ≤
      Fintype.card SpongeState - domainCount * derivationBlocks := by
    rw [card_rateBits, hsplit, card_spongeState, hsucc, hpow]
    omega
  refine (fraction_not_goodSeedStage_le hlt).trans ?_
  have h := fraction_arith (domainCount * derivationBlocks * (domainCount * derivationBlocks))
    (Fintype.card RateBits) (Fintype.card SpongeState - domainCount * derivationBlocks) hgap
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.mul_assoc] at h
  exact h

/-! ## The chains against public cells -/

section publicCells

variable (cells : List RateBits) (seed : MasterSeed)

/-- **The next input with the public cells first**: step `i < |cells|` enters the `i`-th public
cell (at capacity `0`), the later steps follow the chains. -/
noncomputable def nextWith (history : List (SpongeState × SpongeState)) : SpongeState :=
  if history.length < cells.length then (cells.getD history.length 0, 0)
  else chainNext seed (history.drop cells.length)

/-- The exploration of the public cells: each with its image. -/
def publicExplore (φ : Equiv.Perm SpongeState) : List (SpongeState × SpongeState) :=
  (List.range cells.length).map fun i ↦ ((cells.getD i 0, 0), φ (cells.getD i 0, 0))

theorem length_publicExplore (φ : Equiv.Perm SpongeState) :
    (publicExplore cells φ).length = cells.length := by
  rw [publicExplore, List.length_map, List.length_range]

theorem explore_nextWith_le (φ : Equiv.Perm SpongeState) :
    ∀ i ≤ cells.length, explore (nextWith cells seed) φ i =
      (List.range i).map fun j ↦ ((cells.getD j 0, 0), φ (cells.getD j 0, 0))
  | 0, _ => rfl
  | i + 1, h => by
    have hnext : nextWith cells seed (explore (nextWith cells seed) φ i) = (cells.getD i 0, 0) := by
      rw [nextWith, explore_nextWith_le φ i (Nat.le_of_succ_le h)]
      rw [ite_eq_left (by rw [List.length_map, List.length_range]; omega)]
      simp only [List.length_map, List.length_range]
    rw [explore, hnext, explore_nextWith_le φ i (Nat.le_of_succ_le h), List.range_succ,
      List.map_append, List.map_singleton]

theorem nextWith_append_explore (φ : Equiv.Perm SpongeState) (t : ℕ) :
    nextWith cells seed (publicExplore cells φ ++ explore (chainNext seed) φ t) =
      chainInput φ seed t := by
  rw [nextWith, ite_eq_right (by rw [List.length_append, length_publicExplore]; omega),
    List.drop_left' (length_publicExplore cells φ), chainNext_explore]

/-- The exploration with the public cells first is the public cells, then the chains. -/
theorem explore_nextWith_add (φ : Equiv.Perm SpongeState) :
    ∀ t : ℕ, explore (nextWith cells seed) φ (cells.length + t) =
      publicExplore cells φ ++ explore (chainNext seed) φ t
  | 0 => by
    rw [Nat.add_zero, explore_nextWith_le cells seed φ _ le_rfl]
    show _ = publicExplore cells φ ++ []
    rw [List.append_nil, publicExplore]
  | t + 1 => by
    rw [Nat.add_succ, explore, explore_nextWith_add φ t, nextWith_append_explore, explore,
      chainNext_explore, List.append_assoc]

/-- **A hit against the public cells at step `t`**: a hit, or the output's capacity is the one a
public cell's round reads. -/
def HitWith (φ : Equiv.Perm SpongeState) (t : ℕ) : Prop :=
  Hit φ seed t ∨ ∃ cell ∈ cells, (φ (cell, 0)).2 = (φ (chainInput φ seed t)).2

theorem mem_publicExplore_of_mem (φ : Equiv.Perm SpongeState) {cell : RateBits}
    (hcell : cell ∈ cells) : ((cell, 0), φ (cell, 0)) ∈ publicExplore cells φ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hcell
  refine List.mem_map.2 ⟨i, List.mem_range.2 hi, ?_⟩
  rw [List.getD_eq_getElem _ _ hi]

theorem getD_mem_of_lt {i : ℕ} (hi : i < cells.length) : cells.getD i 0 ∈ cells := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

open scoped Classical in
theorem mem_chainTarget_iff_hitWith (φ : Equiv.Perm SpongeState) (t : ℕ) :
    φ (chainInput φ seed t) ∈
        chainTarget (publicExplore cells φ ++ explore (chainNext seed) φ t) ↔
      HitWith cells seed φ t := by
  rw [chainTarget, mem_filter]
  simp only [mem_univ, true_and]
  rw [InTarget, HitWith, Hit]
  constructor
  · rintro (h | ⟨pair, hpair, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_append.1 hpair with hpub | hchain
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hpub
        exact Or.inr ⟨_, getD_mem_of_lt cells (List.mem_range.1 hi), h⟩
      · obtain ⟨s, hs, rfl⟩ := (mem_explore_chainNext φ seed t).1 hchain
        exact Or.inl (Or.inr ⟨s, hs, h⟩)
  · rintro ((h | ⟨s, hs, h⟩) | ⟨cell, hcell, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, List.mem_append_right _ ((mem_explore_chainNext φ seed t).2 ⟨s, hs, rfl⟩),
        h⟩
    · exact Or.inr ⟨_, List.mem_append_left _ (mem_publicExplore_of_mem cells φ hcell), h⟩

/-- **The first hit against the public cells is at a fresh input.** A chain's input at round `0`
is a staged cell, which no public cell is; a repeated input at a later round is a hit one round
earlier; a repeated chain input is as for the chains alone. -/
theorem hitsAt_of_hitWith
    (hcells : ∀ cell ∈ cells, ∀ parameter domain, cell ≠ stagedCell parameter domain seed)
    (φ : Equiv.Perm SpongeState) {t : ℕ} (hhit : HitWith cells seed φ t)
    (hfirst : ∀ s < t, ¬ HitWith cells seed φ s) :
    HitsAt (nextWith cells seed) chainTarget (cells.length + t) φ := by
  rw [HitsAt, explore_nextWith_add, nextWith_append_explore, mem_chainTarget_iff_hitWith]
  refine ⟨?_, hhit⟩
  intro hmem
  obtain ⟨pair, hpair, heq⟩ := mem_inputs.1 hmem
  rcases List.mem_append.1 hpair with hpub | hchain
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hpub
    have hcell : cells.getD i 0 ∈ cells := getD_mem_of_lt cells (List.mem_range.1 hi)
    by_cases ht : t < domainCount
    · rw [chainInput_of_lt φ seed ht] at heq
      exact hcells _ hcell _ _ (Prod.mk.inj heq).1
    · have hpos := domainCount_pos
      have h0 := snd_chainInput_of_ge φ seed (not_lt.1 ht)
      have hzero : (φ (chainInput φ seed (t - domainCount))).2 = 0 := by
        rw [← h0, ← heq]
      exact hfirst (t - domainCount) (by omega) (Or.inl (Or.inl hzero))
  · exact chainInput_notMem_of_first φ seed (fun s hs h ↦ hfirst s hs (Or.inl h))
      (mem_inputs.2 ⟨pair, hchain, heq⟩)

theorem hitsBefore_of_exists_hitWith
    (hcells : ∀ cell ∈ cells, ∀ parameter domain, cell ≠ stagedCell parameter domain seed)
    (φ : Equiv.Perm SpongeState) {n : ℕ} (h : ∃ t < n, HitWith cells seed φ t) :
    HitsBefore (nextWith cells seed) chainTarget (cells.length + n) φ := by
  classical
  obtain ⟨t, ht, hhit⟩ := h
  have hex : ∃ t, HitWith cells seed φ t := ⟨t, hhit⟩
  have hle : Nat.find hex ≤ t := Nat.find_le hhit
  refine ⟨cells.length + Nat.find hex, by omega, ?_⟩
  exact hitsAt_of_hitWith cells seed hcells φ (Nat.find_spec hex) fun s hs ↦ Nat.find_min hex hs

end publicCells

/-- **The good set against public cells**: the good set of the seed stage, and no hidden position
is the capacity a public cell's one-block round reads `rateKey` at. -/
def GoodSeedStageAgainst (θ : SlottedTable) (cells : List RateBits) : Prop :=
  GoodSeedStage θ ∧ ∀ cell ∈ cells, ∀ (domain : HiddenDomain) (k : Fin derivationBlocks),
    hiddenPosition θ domain.1 k.val ≠ roundCapacity θ.1.1 θ.1.2.1 (cell, 0)

noncomputable instance (θ : SlottedTable) (cells : List RateBits) :
    Decidable (GoodSeedStageAgainst θ cells) :=
  open scoped Classical in inferInstance

/-- **A table outside the good set against public cells hits** at some step. -/
theorem exists_hitWith_of_not_goodAgainst (θ : SlottedTable) (cells : List RateBits)
    (h : ¬ GoodSeedStageAgainst θ cells) :
    ∃ t < domainCount * derivationBlocks,
      HitWith cells θ.1.2.2 (spongePerm θ.1.1 θ.1.2.1) t := by
  rw [GoodSeedStageAgainst, not_and_or] at h
  rcases h with h | h
  · obtain ⟨t, ht, hhit⟩ := exists_hit_of_not_good θ h
    exact ⟨t, ht, Or.inl hhit⟩
  · simp only [not_forall, not_not] at h
    obtain ⟨cell, hcell, domain, k, heq⟩ := h
    refine ⟨stepOf domain k.val, stepOf_lt domain k.isLt, Or.inr ⟨cell, hcell, ?_⟩⟩
    rw [← hiddenPosition_eq_chain, heq, spongePerm_apply_round]

open scoped Classical in
/-- **The bad permutations at a seed, against public cells**: those hitting at some step of the
exploration with the public cells first. -/
noncomputable def badPermutationsAgainst (cells : List RateBits) (seed : MasterSeed) :
    Finset (Equiv.Perm SpongeState) :=
  univ.filter fun φ ↦
    HitsBefore (nextWith cells seed) chainTarget (cells.length + domainCount * derivationBlocks) φ

/-- A bad table's permutation hits before step `|cells| + |KeygenDomain| · derivationBlocks`. -/
theorem hitsBefore_of_not_goodAgainst (θ : SlottedTable) (cells : List RateBits)
    (hcells : ∀ cell ∈ cells, ∀ parameter domain seed, cell ≠ stagedCell parameter domain seed)
    (h : ¬ GoodSeedStageAgainst θ cells) :
    HitsBefore (nextWith cells θ.1.2.2) chainTarget
      (cells.length + domainCount * derivationBlocks) (spongePerm θ.1.1 θ.1.2.1) :=
  hitsBefore_of_exists_hitWith cells θ.1.2.2 (fun cell hcell parameter domain ↦
    hcells cell hcell parameter domain θ.1.2.2) _ (exists_hitWith_of_not_goodAgainst θ cells h)

/-- **The bad permutations at a seed, against public cells**, number at most
`n' · |Perm| · n' |RateBits| / (N - n')`, `n' = |cells| + |KeygenDomain| · derivationBlocks`. -/
theorem card_badPermutationsAgainst_mul_le (cells : List RateBits) (seed : MasterSeed) :
    #(badPermutationsAgainst cells seed) *
        (Fintype.card SpongeState - (cells.length + domainCount * derivationBlocks)) ≤
      (cells.length + domainCount * derivationBlocks) * (Fintype.card (Equiv.Perm SpongeState) *
        ((cells.length + domainCount * derivationBlocks) * Fintype.card RateBits)) :=
  card_hitsBefore_mul_le (nextWith cells seed) chainTarget _ _ fun t ht history hlength ↦
    (card_chainTarget_le history).trans (Nat.mul_le_mul_right _ (by omega))

open scoped Classical in
/-- The bad tables against public cells, counted through the bijection
`inner ↦ spongePerm keys inner` at every key, seed and slots. -/
theorem card_not_goodAgainst_le (cells : List RateBits)
    (hcells : ∀ cell ∈ cells, ∀ parameter domain seed, cell ≠ stagedCell parameter domain seed) :
    #(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStageAgainst θ cells) ≤
      Fintype.card DerivationSlots *
        (Fintype.card (SpongeKeys RateBits CapacityBits) *
          ∑ seed, #(badPermutationsAgainst cells seed)) := by
  have hsub : #(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStageAgainst θ cells) ≤
      #(univ.filter fun θ : SlottedTable ↦ HitsBefore (nextWith cells θ.1.2.2) chainTarget
        (cells.length + domainCount * derivationBlocks) (spongePerm θ.1.1 θ.1.2.1)) :=
    card_filter_le_card_filter_of_imp _ _ fun θ hbad ↦
      hitsBefore_of_not_goodAgainst θ cells hcells hbad
  have hprod : (univ.filter fun θ : SlottedTable ↦ HitsBefore (nextWith cells θ.1.2.2)
      chainTarget (cells.length + domainCount * derivationBlocks) (spongePerm θ.1.1 θ.1.2.1)) =
      (univ.filter fun table : DecomposedTable ↦ HitsBefore (nextWith cells table.2.2)
        chainTarget (cells.length + domainCount * derivationBlocks)
        (spongePerm table.1 table.2.1)) ×ˢ (univ : Finset DerivationSlots) := by
    rw [← univ_product_univ]
    exact filter_product_left (s := univ) (t := univ) fun table : DecomposedTable ↦
      HitsBefore (nextWith cells table.2.2) chainTarget
        (cells.length + domainCount * derivationBlocks) (spongePerm table.1 table.2.1)
  refine hsub.trans (le_of_eq ?_)
  rw [hprod]
  have hinner : ∀ keys : SpongeKeys RateBits CapacityBits,
      (∑ pair : Equiv.Perm SpongeState × MasterSeed,
        if HitsBefore (nextWith cells pair.2) chainTarget
          (cells.length + domainCount * derivationBlocks) (spongePerm keys pair.1)
        then 1 else 0) =
      ∑ seed, #(badPermutationsAgainst cells seed) := by
    intro keys
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun seed _ ↦ ?_
    rw [Fintype.sum_equiv (spongePermEquivOfKeys keys)
      (fun inner ↦ if HitsBefore (nextWith cells seed) chainTarget
        (cells.length + domainCount * derivationBlocks) (spongePerm keys inner) then 1 else 0)
      (fun φ ↦ if HitsBefore (nextWith cells seed) chainTarget
        (cells.length + domainCount * derivationBlocks) φ then 1 else 0) (fun _ ↦ rfl),
      badPermutationsAgainst, card_filter]
  rw [card_product, card_univ, card_filter, Fintype.sum_prod_type,
    sum_congr rfl fun keys _ ↦ hinner keys, sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_comm _ _

/-- **The bad fraction against public cells, as a count**:
`#bad · (N - n') ≤ |SlottedTable| · n'² |RateBits|`, `n' = |cells| + |KeygenDomain| ·
derivationBlocks` and `N = |SpongeState|`. -/
theorem card_not_goodAgainst_mul_le (cells : List RateBits)
    (hcells : ∀ cell ∈ cells, ∀ parameter domain seed, cell ≠ stagedCell parameter domain seed) :
    #(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStageAgainst θ cells) *
        (Fintype.card SpongeState - (cells.length + domainCount * derivationBlocks)) ≤
      Fintype.card SlottedTable * ((cells.length + domainCount * derivationBlocks) *
        ((cells.length + domainCount * derivationBlocks) * Fintype.card RateBits)) := by
  have htotal : (∑ seed, #(badPermutationsAgainst cells seed)) *
      (Fintype.card SpongeState - (cells.length + domainCount * derivationBlocks)) ≤
      Fintype.card MasterSeed * ((cells.length + domainCount * derivationBlocks) *
        (Fintype.card (Equiv.Perm SpongeState) *
          ((cells.length + domainCount * derivationBlocks) * Fintype.card RateBits))) := by
    rw [sum_mul]
    refine (sum_le_sum fun seed _ ↦ card_badPermutationsAgainst_mul_le cells seed).trans
      (le_of_eq ?_)
    rw [sum_const, card_univ, smul_eq_mul]
  rw [show Fintype.card SlottedTable = Fintype.card (SpongeKeys RateBits CapacityBits) *
      (Fintype.card (Equiv.Perm SpongeState) * Fintype.card MasterSeed) *
        Fintype.card DerivationSlots by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]]
  exact seedStage_count_arith _ _ _ _ _ _ _ _ _ (card_not_goodAgainst_le cells hcells) htotal

/-- **The bad fraction against public cells**: at most `n'² |RateBits| / (|SpongeState| - n')`,
`n' = |cells| + |KeygenDomain| · derivationBlocks`. -/
theorem fraction_not_goodAgainst_le (cells : List RateBits)
    (hcells : ∀ cell ∈ cells, ∀ parameter domain seed, cell ≠ stagedCell parameter domain seed)
    (hn : cells.length + domainCount * derivationBlocks < Fintype.card SpongeState) :
    (#(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStageAgainst θ cells) : ℝ≥0∞) /
        Fintype.card SlottedTable ≤
      ((cells.length + domainCount * derivationBlocks) *
          ((cells.length + domainCount * derivationBlocks) * Fintype.card RateBits) : ℕ) /
        ((Fintype.card SpongeState - (cells.length + domainCount * derivationBlocks) : ℕ) :
          ℝ≥0∞) :=
  natCast_div_le_natCast_div (Nat.sub_ne_zero_of_lt hn) (card_not_goodAgainst_mul_le cells hcells)

/-- **The bad fraction against public cells at Keccak's sizes**: at most `n'² / 2^511` for
`n' = |cells| + |KeygenDomain| · derivationBlocks ≤ 2^1599`. -/
theorem fraction_not_goodAgainst_keccak (cells : List RateBits)
    (hcells : ∀ cell ∈ cells, ∀ parameter domain seed, cell ≠ stagedCell parameter domain seed)
    (hn : cells.length + domainCount * derivationBlocks ≤ 2 ^ 1599) :
    (#(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStageAgainst θ cells) : ℝ≥0∞) /
        Fintype.card SlottedTable ≤
      ((cells.length + domainCount * derivationBlocks) *
        (cells.length + domainCount * derivationBlocks) : ℕ) / 2 ^ 511 := by
  have hsucc : (1600 : ℕ) = 1599 + 1 := rfl
  have hpow : ∀ k : ℕ, (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := fun k ↦ pow_succ 2 k
  have hadd : (1599 : ℕ) = rateBits + 511 := rfl
  have hsplit : (2 : ℕ) ^ rateBits * 2 ^ 511 = 2 ^ 1599 := by rw [hadd, pow_add]
  have hlt : cells.length + domainCount * derivationBlocks < Fintype.card SpongeState := by
    rw [card_spongeState, hsucc, hpow]
    have := Nat.one_le_two_pow (n := 1599)
    omega
  have hgap : Fintype.card RateBits * 2 ^ 511 ≤
      Fintype.card SpongeState - (cells.length + domainCount * derivationBlocks) := by
    rw [card_rateBits, hsplit, card_spongeState, hsucc, hpow]
    omega
  refine (fraction_not_goodAgainst_le cells hcells hlt).trans ?_
  have h := fraction_arith ((cells.length + domainCount * derivationBlocks) *
    (cells.length + domainCount * derivationBlocks)) (Fintype.card RateBits) _ hgap
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.mul_assoc] at h
  exact h

end leanSphincs.Quantum

end
