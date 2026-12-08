module

public import Quantum.PrfStage
public import Quantum.KeccakBounds

@[expose] public section

/-!
# The hidden positions of one-block cells: fibers and collisions

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 7: the count behind the lazily
sampled randomizers. The `SK.prf` stage (`Quantum/PrfStage.lean`) hides, with `SK.prf`, the
`capacityKeyIn` entries at the cells holding it; the position at which a one-block cell `x`
reads `rateKey` is then `positionOf π k' x κ = z' + k' x'` for `(x', z') = π (x, κ)`, with `κ`
the cell's entry, hidden and uniform. This file counts, for fixed public tables `π` and `k'`,
the keys sending a cell to a position: the **fiber condition** `GoodFibers π k' bound` (no cell
has more than `bound` keys sending it to one position), which a uniform `k'` fails for at most
a `|Rate| · |Capacity| / bound!` fraction of the tables, and under which two cells collide for
at most a `bound / |Capacity|` fraction of their key pairs, and a cell lands in a set of
positions `T` for at most a `|T| · bound / |Capacity|` fraction of its keys. The count is
message-independent: it holds for every pair of cells, so for the randomizer cells of any two
messages, whatever the adversary chooses.

* **Positions and fibers.** `positionOf π k' x κ`; `roundCapacity_eq_positionOf`: the capacity a
  one-block round reads `rateKey` at, at the table's own entry; `positionFiber π k' x y`, the
  keys sending `x` to `y`; `fst_ne_of_mem_positionFiber`: two keys of one fiber send the cell to
  distinct rates (so `k'` is pinned at as many rates as the fiber has keys).
* **The fiber condition** `GoodFibers π k' bound`; `card_filter_agree_le`: the tables agreeing
  with a given one on `#T` rates number at most `|Capacity| ^ (|Rate| - #T)`;
  `card_not_goodFibers_mul_le`: the tables `k'` violating the condition, times
  `|Capacity| ^ bound`, number at most `|Rate| · |Capacity| · C(|Capacity|, bound)` times all
  tables, by the union bound over the cell, the position and the `bound`-subsets of a fiber;
  `card_not_goodFibers_mul_factorial_le`: so, times `bound!`, at most `|Rate| · |Capacity|` times
  all tables.
* **Collisions under the condition.** `card_collision_le`: the key pairs sending two cells to one
  position number at most `|Capacity| · bound`; `card_mem_le`: the keys sending a cell into `T`
  number at most `|T| · bound`.
* **At Keccak's sizes.** `fraction_not_goodFibers_keccak`: a uniform `capacityKeyOut` fails
  `GoodFibers π k' 320` for at most a `2^-448` fraction of the tables, for every `π`
  (`2^1600 / 320! ≤ 2^1600 / 2^2048`, `factorial_320_ge`).
* **The randomizer cells.** `randomizerPosition θ message`: the position of a message's
  randomizer cell; `randomizerPosition_eq_positionOf`: it is `positionOf` of the cell at the
  hidden entry `κ` of the cell's suffix (`prfReparam_kappa`), and the cells of two messages are
  `prfCell prf suffix` at distinct suffixes (`randomizerSuffix_injective`).
  `card_kappa_collision_le`, `card_kappa_mem_le`: over the hidden κ-slots, the positions of two
  randomizer cells collide for at most a `bound / |CapacityBits|` fraction, and one lands in `T`
  for at most `|T| · bound / |CapacityBits|`, when the public tables satisfy the fiber condition.

**A note on the proofs.** As in `Quantum/SeedStageFraction.lean`, no membership in a universe
of the concrete types is ever elaborated against, and the large cardinalities are never
normalized: the concrete statements are cardinal inequalities proved by instantiating the
generic lemmas, and the powers enter symbolically.

**Status.** This file counts tables: no security bound is stated. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.Quantum

/-! ## Positions and fibers -/

section fibers

variable {Rate Capacity : Type} [Fintype Rate] [Fintype Capacity] [DecidableEq Rate]
  [DecidableEq Capacity] [AddCommGroup Capacity]

/-- **The position a one-block cell reads `rateKey` at**: the cell `x` enters `π` with the
capacity `κ`, and the output capacity is shifted by `capacityKeyOut` at the output rate. -/
def positionOf (π : Equiv.Perm (Rate × Capacity)) (capacityKeyOut : Rate → Capacity) (x : Rate)
    (κ : Capacity) : Capacity :=
  (π (x, κ)).2 + capacityKeyOut (π (x, κ)).1

/-- A one-block round at the table's own entry reads `rateKey` at `positionOf`. -/
theorem roundCapacity_eq_positionOf (keys : SpongeKeys Rate Capacity)
    (inner : Equiv.Perm (Rate × Capacity)) (x : Rate) :
    roundCapacity keys inner (x, 0) =
      positionOf inner keys.capacityKeyOut x (keys.capacityKeyIn x) := by
  rw [roundCapacity, positionOf, zero_add]

/-- The keys sending the cell `x` to the position `y`. -/
def positionFiber (π : Equiv.Perm (Rate × Capacity)) (capacityKeyOut : Rate → Capacity) (x : Rate)
    (y : Capacity) : Finset Capacity :=
  univ.filter fun κ ↦ positionOf π capacityKeyOut x κ = y

theorem mem_positionFiber (π : Equiv.Perm (Rate × Capacity)) (capacityKeyOut : Rate → Capacity)
    (x : Rate) (y κ : Capacity) :
    κ ∈ positionFiber π capacityKeyOut x y ↔ positionOf π capacityKeyOut x κ = y := by
  rw [positionFiber, mem_filter, and_iff_right (mem_univ _)]

/-- Two keys of one fiber send the cell to distinct rates: at one rate the positions would
differ by the capacities, which differ since `π` is injective. -/
theorem fst_ne_of_mem_positionFiber {π : Equiv.Perm (Rate × Capacity)}
    {capacityKeyOut : Rate → Capacity} {x : Rate} {y κ κ' : Capacity}
    (hκ : κ ∈ positionFiber π capacityKeyOut x y) (hκ' : κ' ∈ positionFiber π capacityKeyOut x y)
    (hne : κ ≠ κ') : (π (x, κ)).1 ≠ (π (x, κ')).1 := by
  intro heq
  rw [mem_positionFiber, positionOf] at hκ hκ'
  rw [heq] at hκ
  have hcap : (π (x, κ)).2 = (π (x, κ')).2 := add_right_cancel (hκ.trans hκ'.symm)
  exact hne (Prod.mk.inj (π.injective (Prod.ext heq hcap))).2

/-- **The fiber condition**: no cell has more than `bound` keys sending it to one position. -/
def GoodFibers (π : Equiv.Perm (Rate × Capacity)) (capacityKeyOut : Rate → Capacity)
    (bound : ℕ) : Prop :=
  ∀ x y, #(positionFiber π capacityKeyOut x y) ≤ bound

/-! ## The tail of the fiber condition -/

/-- The tables agreeing with `target` on the rates of `T` number at most
`|Capacity| ^ (|Rate| - #T)`: such a table is determined by its values off `T`. -/
theorem card_filter_agree_le (T : Finset Rate) (target : Rate → Capacity) :
    #(univ.filter fun k' : Rate → Capacity ↦ ∀ r ∈ T, k' r = target r) ≤
      Fintype.card Capacity ^ (Fintype.card Rate - #T) := by
  classical
  have hinj : Set.InjOn (fun k' : Rate → Capacity ↦ fun r : {r // r ∉ T} ↦ k' r.1)
      (univ.filter fun k' : Rate → Capacity ↦ ∀ r ∈ T, k' r = target r) := by
    intro k' hk' k'' hk'' heq
    funext r
    by_cases hr : r ∈ T
    · rw [(mem_filter.1 hk').2 r hr, (mem_filter.1 hk'').2 r hr]
    · exact congrFun heq ⟨r, hr⟩
  calc #(univ.filter fun k' : Rate → Capacity ↦ ∀ r ∈ T, k' r = target r)
      ≤ #(univ : Finset ({r // r ∉ T} → Capacity)) :=
        card_le_card_of_injOn _ (fun _ _ ↦ mem_univ _) hinj
    _ = Fintype.card Capacity ^ (Fintype.card Rate - #T) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]

/-- The tables sending every key of `S` from the cell `x` to the position `y`. -/
def pinnedTables (π : Equiv.Perm (Rate × Capacity)) (x : Rate) (y : Capacity)
    (S : Finset Capacity) : Finset (Rate → Capacity) :=
  univ.filter fun k' ↦ ∀ κ ∈ S, positionOf π k' x κ = y

/-- The pinned tables number at most `|Capacity| ^ (|Rate| - #S)`: they agree on the `#S`
distinct rates the keys of `S` send the cell to. -/
theorem card_pinnedTables_le (π : Equiv.Perm (Rate × Capacity)) (x : Rate) (y : Capacity)
    (S : Finset Capacity) :
    #(pinnedTables π x y S) ≤ Fintype.card Capacity ^ (Fintype.card Rate - #S) := by
  classical
  rcases (pinnedTables π x y S).eq_empty_or_nonempty with hempty | ⟨k₀, hk₀⟩
  · rw [hempty, card_empty]
    exact Nat.zero_le _
  have hk₀' : ∀ κ ∈ S, κ ∈ positionFiber π k₀ x y := fun κ hκ ↦
    (mem_positionFiber _ _ _ _ _).2 ((mem_filter.1 hk₀).2 κ hκ)
  have hinj : Set.InjOn (fun κ ↦ (π (x, κ)).1) S := fun κ hκ κ' hκ' heq ↦ by
    by_contra hne
    exact fst_ne_of_mem_positionFiber (hk₀' κ hκ) (hk₀' κ' hκ') hne heq
  have hcard : #(S.image fun κ ↦ (π (x, κ)).1) = #S := card_image_of_injOn hinj
  -- the target: the value forced at the rate of each key of `S`
  have hsub : pinnedTables π x y S ⊆
      univ.filter fun k' : Rate → Capacity ↦
        ∀ r ∈ S.image fun κ ↦ (π (x, κ)).1, k' r = k₀ r := by
    intro k' hk'
    rw [mem_filter]
    refine ⟨mem_univ _, fun r hr ↦ ?_⟩
    obtain ⟨κ, hκ, rfl⟩ := mem_image.1 hr
    have h1 := (mem_filter.1 hk').2 κ hκ
    have h2 := (mem_filter.1 hk₀).2 κ hκ
    rw [positionOf] at h1 h2
    exact add_left_cancel (h1.trans h2.symm)
  exact (card_le_card hsub).trans (hcard ▸ card_filter_agree_le _ _)

/-- A table violating the fiber condition is pinned at some cell, position and `bound`-subset. -/
theorem exists_pinned_of_not_goodFibers {π : Equiv.Perm (Rate × Capacity)}
    {k' : Rate → Capacity} {bound : ℕ} (h : ¬ GoodFibers π k' bound) :
    ∃ x y, ∃ S ∈ powersetCard bound (univ : Finset Capacity), k' ∈ pinnedTables π x y S := by
  classical
  simp only [GoodFibers, not_forall, not_le] at h
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hxy.le
  refine ⟨x, y, S, mem_powersetCard.2 ⟨subset_univ _, hcard⟩, ?_⟩
  rw [pinnedTables, mem_filter]
  exact ⟨mem_univ _, fun κ hκ ↦ (mem_positionFiber _ _ _ _ _).1 (hS hκ)⟩

open scoped Classical in
/-- **The tail of the fiber condition**: the tables violating it, times `|Capacity| ^ bound`,
number at most `|Rate| · |Capacity| · C(|Capacity|, bound)` times all tables. -/
theorem card_not_goodFibers_mul_le (π : Equiv.Perm (Rate × Capacity)) (bound : ℕ)
    (hbound : bound ≤ Fintype.card Rate) :
    #(univ.filter fun k' : Rate → Capacity ↦ ¬ GoodFibers π k' bound) *
        Fintype.card Capacity ^ bound ≤
      Fintype.card Rate * Fintype.card Capacity * (Fintype.card Capacity).choose bound *
        Fintype.card (Rate → Capacity) := by
  classical
  have hsub : (univ.filter fun k' : Rate → Capacity ↦ ¬ GoodFibers π k' bound) ⊆
      (univ : Finset Rate).biUnion fun x ↦ (univ : Finset Capacity).biUnion fun y ↦
        (powersetCard bound (univ : Finset Capacity)).biUnion fun S ↦ pinnedTables π x y S := by
    intro k' hk'
    obtain ⟨x, y, S, hS, hmem⟩ := exists_pinned_of_not_goodFibers (mem_filter.1 hk').2
    exact mem_biUnion.2 ⟨x, mem_univ _, mem_biUnion.2 ⟨y, mem_univ _, mem_biUnion.2 ⟨S, hS, hmem⟩⟩⟩
  have hcount : #(univ.filter fun k' : Rate → Capacity ↦ ¬ GoodFibers π k' bound) ≤
      Fintype.card Rate * Fintype.card Capacity * (Fintype.card Capacity).choose bound *
        Fintype.card Capacity ^ (Fintype.card Rate - bound) := by
    refine (card_le_card hsub).trans ?_
    calc #((univ : Finset Rate).biUnion fun x ↦ (univ : Finset Capacity).biUnion fun y ↦
          (powersetCard bound (univ : Finset Capacity)).biUnion fun S ↦ pinnedTables π x y S)
        ≤ ∑ x : Rate, #((univ : Finset Capacity).biUnion fun y ↦
            (powersetCard bound (univ : Finset Capacity)).biUnion fun S ↦ pinnedTables π x y S) :=
          card_biUnion_le
      _ ≤ ∑ x : Rate, ∑ y : Capacity,
            #((powersetCard bound (univ : Finset Capacity)).biUnion fun S ↦
              pinnedTables π x y S) :=
          sum_le_sum fun x _ ↦ card_biUnion_le
      _ ≤ ∑ x : Rate, ∑ y : Capacity, ∑ S ∈ powersetCard bound (univ : Finset Capacity),
            #(pinnedTables π x y S) :=
          sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ card_biUnion_le
      _ ≤ ∑ x : Rate, ∑ y : Capacity, ∑ S ∈ powersetCard bound (univ : Finset Capacity),
            Fintype.card Capacity ^ (Fintype.card Rate - bound) :=
          sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun S hS ↦
            (card_pinnedTables_le π x y S).trans (by rw [(mem_powersetCard.1 hS).2])
      _ = Fintype.card Rate * Fintype.card Capacity * (Fintype.card Capacity).choose bound *
            Fintype.card Capacity ^ (Fintype.card Rate - bound) := by
          simp only [sum_const, card_univ, card_powersetCard, smul_eq_mul]
          ring
  calc #(univ.filter fun k' : Rate → Capacity ↦ ¬ GoodFibers π k' bound) *
        Fintype.card Capacity ^ bound
      ≤ Fintype.card Rate * Fintype.card Capacity * (Fintype.card Capacity).choose bound *
          Fintype.card Capacity ^ (Fintype.card Rate - bound) * Fintype.card Capacity ^ bound :=
        Nat.mul_le_mul_right _ hcount
    _ = Fintype.card Rate * Fintype.card Capacity * (Fintype.card Capacity).choose bound *
          Fintype.card (Rate → Capacity) := by
        rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hbound, Fintype.card_fun]

open scoped Classical in
/-- The tail with the factorial: times `bound!`, at most `|Rate| · |Capacity|` times all tables
(`bound! · C(n, bound) ≤ n ^ bound`). -/
theorem card_not_goodFibers_mul_factorial_le (π : Equiv.Perm (Rate × Capacity)) (bound : ℕ)
    (hbound : bound ≤ Fintype.card Rate) :
    #(univ.filter fun k' : Rate → Capacity ↦ ¬ GoodFibers π k' bound) * bound.factorial ≤
      Fintype.card Rate * Fintype.card Capacity * Fintype.card (Rate → Capacity) := by
  classical
  have h := card_not_goodFibers_mul_le π bound hbound
  have hchoose : bound.factorial * (Fintype.card Capacity).choose bound ≤
      Fintype.card Capacity ^ bound := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  rcases Nat.lt_or_ge (Fintype.card Capacity) bound with hlt | hle
  swap
  · have hpos : 0 < (Fintype.card Capacity).choose bound := Nat.choose_pos hle
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc #(univ.filter fun k' : Rate → Capacity ↦ ¬ GoodFibers π k' bound) * bound.factorial *
          (Fintype.card Capacity).choose bound
        = #(univ.filter fun k' : Rate → Capacity ↦ ¬ GoodFibers π k' bound) *
            (bound.factorial * (Fintype.card Capacity).choose bound) := by ring
      _ ≤ #(univ.filter fun k' : Rate → Capacity ↦ ¬ GoodFibers π k' bound) *
            Fintype.card Capacity ^ bound := Nat.mul_le_mul_left _ hchoose
      _ ≤ Fintype.card Rate * Fintype.card Capacity * (Fintype.card Capacity).choose bound *
            Fintype.card (Rate → Capacity) := h
      _ = Fintype.card Rate * Fintype.card Capacity * Fintype.card (Rate → Capacity) *
            (Fintype.card Capacity).choose bound := by ring
  · -- no fiber has more than `|Capacity| < bound` keys: no table is bad
    have hempty : (univ.filter fun k' : Rate → Capacity ↦ ¬ GoodFibers π k' bound) = ∅ :=
      filter_eq_empty_iff.2 fun k' _ hbad ↦
        hbad fun x y ↦ (card_le_univ _).trans hlt.le
    rw [hempty, card_empty, Nat.zero_mul]
    exact Nat.zero_le _

/-! ## Collisions under the fiber condition -/

/-- **Two cells collide for few key pairs**: a set `B` of pairs `(κ, κ')` sending `x` and `x'`
to one position has at most `|Capacity| · bound` elements. (The set is an argument, so that the
lemma applies at the concrete types without elaborating a membership statement there.) -/
theorem card_collision_le {π : Equiv.Perm (Rate × Capacity)} {k' : Rate → Capacity} {bound : ℕ}
    (hgood : GoodFibers π k' bound) (x x' : Rate) (B : Finset (Capacity × Capacity))
    (hB : ∀ pair ∈ B, positionOf π k' x pair.1 = positionOf π k' x' pair.2) :
    #B ≤ Fintype.card Capacity * bound := by
  classical
  have hsub : B ⊆ (univ : Finset Capacity).biUnion fun κ ↦
      (positionFiber π k' x' (positionOf π k' x κ)).image fun κ' ↦ (κ, κ') := by
    intro pair hpair
    refine mem_biUnion.2 ⟨pair.1, mem_univ _, mem_image.2 ⟨pair.2, ?_, rfl⟩⟩
    exact (mem_positionFiber _ _ _ _ _).2 (hB pair hpair).symm
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ κ, #((positionFiber π k' x' (positionOf π k' x κ)).image fun κ' ↦ (κ, κ'))
      ≤ ∑ _κ : Capacity, bound :=
        sum_le_sum fun κ _ ↦ card_image_le.trans (hgood _ _)
    _ = Fintype.card Capacity * bound := by rw [sum_const, card_univ, smul_eq_mul]

/-- **A cell lands in a set of positions for few keys**: a set `B` of keys sending `x` into `T`
has at most `|T| · bound` elements. -/
theorem card_mem_le {π : Equiv.Perm (Rate × Capacity)} {k' : Rate → Capacity} {bound : ℕ}
    (hgood : GoodFibers π k' bound) (x : Rate) (T : Finset Capacity) (B : Finset Capacity)
    (hB : ∀ κ ∈ B, positionOf π k' x κ ∈ T) : #B ≤ #T * bound := by
  classical
  have hsub : B ⊆ T.biUnion fun y ↦ positionFiber π k' x y := by
    intro κ hκ
    exact mem_biUnion.2 ⟨_, hB κ hκ, (mem_positionFiber _ _ _ _ _).2 rfl⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ y ∈ T, #(positionFiber π k' x y) ≤ ∑ _y ∈ T, bound := sum_le_sum fun y _ ↦ hgood x y
    _ = #T * bound := by rw [sum_const, smul_eq_mul]

end fibers

/-! ## Coordinates of a uniform family -/

section coordinates

variable {S D : Type} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]

/-- A set `A` of families `v : S → D` whose coordinates at `s` lie in `B` has at most
`#B · |D| ^ (|S| - 1)` elements. -/
theorem card_coordinate_le (s : S) (A : Finset (S → D)) (B : Finset D)
    (hAB : ∀ v ∈ A, v s ∈ B) : #A ≤ #B * Fintype.card D ^ (Fintype.card S - 1) := by
  have hinj : Set.InjOn (fun v : S → D ↦ (v s, fun r : {r // r ≠ s} ↦ v r.1)) A := by
    intro v _ v' _ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    funext r
    by_cases hr : r = s
    · subst hr; exact h1
    · exact congrFun h2 ⟨r, hr⟩
  calc #A ≤ #(B ×ˢ (univ : Finset ({r // r ≠ s} → D))) :=
        card_le_card_of_injOn _ (fun v hv ↦ mem_product.2 ⟨hAB v hv, mem_univ _⟩) hinj
    _ = #B * Fintype.card D ^ (Fintype.card S - 1) := by
        rw [card_product, card_univ, Fintype.card_fun,
          show Fintype.card {r // r ≠ s} = Fintype.card S - 1 by simp]

/-- A set `A` of families `v : S → D` whose coordinate pairs at `s ≠ s'` lie in `B` has at most
`#B · |D| ^ (|S| - 2)` elements. -/
theorem card_pair_le {s s' : S} (hne : s ≠ s') (A : Finset (S → D)) (B : Finset (D × D))
    (hAB : ∀ v ∈ A, (v s, v s') ∈ B) : #A ≤ #B * Fintype.card D ^ (Fintype.card S - 2) := by
  have hinj : Set.InjOn (fun v : S → D ↦ ((v s, v s'), fun r : {r // r ≠ s ∧ r ≠ s'} ↦ v r.1))
      A := by
    intro v _ v' _ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    funext r
    by_cases hs : r = s
    · subst hs; exact (Prod.mk.inj h1).1
    by_cases hs' : r = s'
    · subst hs'; exact (Prod.mk.inj h1).2
    exact congrFun h2 ⟨r, hs, hs'⟩
  have hcard : Fintype.card {r // r ≠ s ∧ r ≠ s'} = Fintype.card S - 2 := by
    rw [Fintype.card_subtype, show (univ.filter fun r : S ↦ r ≠ s ∧ r ≠ s') = univ \ {s, s'} by
      ext r; simp [not_or], card_sdiff_of_subset (subset_univ _), card_univ, card_pair hne]
  calc #A ≤ #(B ×ˢ (univ : Finset ({r // r ≠ s ∧ r ≠ s'} → D))) :=
        card_le_card_of_injOn _ (fun v hv ↦ mem_product.2 ⟨hAB v hv, mem_univ _⟩) hinj
    _ = #B * Fintype.card D ^ (Fintype.card S - 2) := by
        rw [card_product, card_univ, Fintype.card_fun, hcard]

end coordinates

/-! ## At Keccak's sizes -/

/-- `2 ^ n ≠ 0`, stated with the power instance of the file, so that its instances at a
concrete `n` are those of the statements (no unfolding of a large power). -/
theorem two_pow_ne_zero (n : ℕ) : (2 : ℕ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero

/-- The arithmetic of `fraction_not_goodFibers_keccak`: from `bad · F ≤ B · total` and
`B · c ≤ F`, `bad · c ≤ total`. -/
theorem fibers_arith (bad total B F c : ℕ) (h : bad * F ≤ B * total) (hF : B * c ≤ F)
    (hB : B ≠ 0) : bad * c ≤ total := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hB)
  calc B * (bad * c) = bad * (B * c) := by ring
    _ ≤ bad * F := Nat.mul_le_mul_left _ hF
    _ ≤ B * total := h

/-- `320! ≥ 2^2048` (`65536 ^ 128 = 2 ^ 2048`). -/
theorem factorial_320_ge : (65536 : ℕ) ^ 128 ≤ Nat.factorial 320 := by
  norm_num [Nat.factorial]

theorem two_pow_2048_eq : (2 : ℕ) ^ 2048 = 65536 ^ 128 := by
  rw [show (65536 : ℕ) = 2 ^ 16 from rfl, ← pow_mul]

variable [Params]

/-- A fraction `n / m` is at most `2^-448` when `n · 2^448 ≤ m`, over plain variables. -/
theorem fraction_of_mul_two_pow_le (n m : ℕ) (h : n * 2 ^ 448 ≤ m) :
    (n : ℝ≥0∞) / m ≤ (2 ^ 448 : ℝ≥0∞)⁻¹ := by
  have hdiv : (n : ℝ≥0∞) / m ≤ ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 448 : ℕ) : ℝ≥0∞) :=
    natCast_div_le_natCast_div (two_pow_ne_zero 448) (by rw [Nat.mul_one]; exact h)
  rwa [Nat.cast_one, one_div, Nat.cast_pow, Nat.cast_ofNat] at hdiv

open scoped Classical in
/-- **The fiber condition at Keccak's sizes**, as a count: the tables `capacityKeyOut` failing
`GoodFibers π k' 320`, times `2^448`, are at most all tables, for every inner permutation. -/
theorem card_not_goodFibers_keccak_mul_le (π : Equiv.Perm SpongeState) :
    #(univ.filter fun k' : RateBits → CapacityBits ↦ ¬ GoodFibers π k' 320) * 2 ^ 448 ≤
      Fintype.card (RateBits → CapacityBits) := by
  have hbound : 320 ≤ Fintype.card RateBits := by
    rw [card_rateBits]
    exact (show 320 ≤ rateBits by decide).trans (Nat.lt_two_pow_self (n := rateBits)).le
  have h := card_not_goodFibers_mul_factorial_le π 320 hbound
  -- The equations between powers are stated with the file's instances and proved by the
  -- algebra lemmas, never rewritten with those lemmas directly: the kernel would otherwise
  -- compare the two instance paths by evaluating the powers.
  have hsplit : (2 : ℕ) ^ (rateBits + capacityBits) = 2 ^ rateBits * 2 ^ capacityBits :=
    pow_add 2 rateBits capacityBits
  rw [card_rateBits, card_capacityBits, ← hsplit] at h
  have hpow : (2 : ℕ) ^ (rateBits + capacityBits) * 2 ^ 448 = 2 ^ 2048 := by
    have h1 : (2 : ℕ) ^ (rateBits + capacityBits + 448) =
        2 ^ (rateBits + capacityBits) * 2 ^ 448 :=
      pow_add 2 _ 448
    rw [← h1, show rateBits + capacityBits + 448 = 2048 from rfl]
  have hfact := factorial_320_ge
  rw [← two_pow_2048_eq, ← hpow] at hfact
  -- `#bad · 2^448 · 2^1600 ≤ #bad · 320! ≤ 2^1600 · |tables|`, so `#bad · 2^448 ≤ |tables|`
  exact fibers_arith _ _ _ _ _ h hfact (two_pow_ne_zero _)

open scoped Classical in
/-- **The fiber condition at Keccak's sizes**: for every inner permutation, a uniform
`capacityKeyOut` fails `GoodFibers π k' 320` for at most a `2^-448` fraction of the tables. -/
theorem fraction_not_goodFibers_keccak (π : Equiv.Perm SpongeState) :
    (#(univ.filter fun k' : RateBits → CapacityBits ↦ ¬ GoodFibers π k' 320) : ℝ≥0∞) /
        Fintype.card (RateBits → CapacityBits) ≤
      (2 ^ 448 : ℝ≥0∞)⁻¹ :=
  fraction_of_mul_two_pow_le _ _ (card_not_goodFibers_keccak_mul_le π)

/-! ## The randomizer cells -/

/-- The suffix of a message's randomizer cell: the cell with the randomizer key removed. -/
noncomputable def randomizerSuffix (θ : PrfTable) (message : Message) : PrfSuffix :=
  (cellSplit ((decomposedTable θ.1.1).randomizerCell message)).2

/-- A randomizer cell is the cell of `SK.prf` at its suffix. -/
theorem randomizerCell_eq_prfCell (θ : PrfTable) (message : Message) :
    (decomposedTable θ.1.1).randomizerCell message =
      prfCell (tablePrf θ) (randomizerSuffix θ message) := by
  rw [randomizerSuffix, tablePrf_eq, ← HonestTable.randomizerCell_mem_prfKeyCells,
    prfCell_prfOf]

/-- Distinct messages have distinct randomizer cells. -/
theorem HonestTable.randomizerCell_injective (L : HonestTable) :
    Function.Injective L.randomizerCell := by
  intro message message' h
  have hslot := L.honestCell_injective (L.honestCell_randomizer message)
    (by rw [L.honestCell_randomizer message', h])
  exact Slot.randomizer.inj hslot

/-- Distinct messages have distinct suffixes (their cells are distinct). -/
theorem randomizerSuffix_injective (θ : PrfTable) :
    Function.Injective (randomizerSuffix θ) := by
  intro message message' h
  have hcell := congrArg (prfCell (tablePrf θ)) h
  rw [← randomizerCell_eq_prfCell, ← randomizerCell_eq_prfCell] at hcell
  exact HonestTable.randomizerCell_injective _ hcell

/-- **The position of a message's randomizer cell**: the capacity its one round reads `rateKey`
at. -/
def randomizerPosition (θ : PrfTable) (message : Message) : CapacityBits :=
  roundCapacity θ.1.1.1 θ.1.1.2.1 ((decomposedTable θ.1.1).randomizerCell message, 0)

/-- The position is `positionOf` of the cell at the hidden entry of its suffix. -/
theorem randomizerPosition_eq_positionOf (θ : PrfTable) (message : Message) :
    randomizerPosition θ message =
      positionOf θ.1.1.2.1 θ.1.1.1.capacityKeyOut
        (prfCell (tablePrf θ) (randomizerSuffix θ message))
        ((prfReparam θ).2.2 (randomizerSuffix θ message)) := by
  rw [randomizerPosition, roundCapacity_eq_positionOf, randomizerCell_eq_prfCell,
    prfReparam_kappa]

theorem card_prfSuffix : Fintype.card PrfSuffix = 2 ^ (rateBits - hashOutputBits) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem two_le_card_prfSuffix : 2 ≤ Fintype.card PrfSuffix := by
  rw [card_prfSuffix]
  exact Nat.one_lt_two_pow (by decide)

/-- The arithmetic of `card_kappa_collision_le`, over plain variables (so that no large
cardinality is normalized). -/
theorem kappa_collision_arith (n pairs c bound m : ℕ) (hm : 2 ≤ m)
    (hn : n ≤ pairs * c ^ (m - 2)) (hpairs : pairs ≤ c * bound) : n * c ≤ bound * c ^ m := by
  calc n * c ≤ pairs * c ^ (m - 2) * c := Nat.mul_le_mul_right _ hn
    _ ≤ c * bound * c ^ (m - 2) * c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpairs)
    _ = bound * (c ^ (m - 2) * c ^ 2) := by ring
    _ = bound * c ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]

/-- The arithmetic of `card_kappa_mem_le`, over plain variables. -/
theorem kappa_mem_arith (n keys c t bound m : ℕ) (hm : 1 ≤ m) (hn : n ≤ keys * c ^ (m - 1))
    (hkeys : keys ≤ t * bound) : n * c ≤ t * bound * c ^ m := by
  calc n * c ≤ keys * c ^ (m - 1) * c := Nat.mul_le_mul_right _ hn
    _ ≤ t * bound * c ^ (m - 1) * c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkeys)
    _ = t * bound * c ^ m := by rw [Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]

/-- **Two randomizer cells collide for few κ-slots**: when the public tables satisfy the fiber
condition, the positions of the cells of two distinct messages agree for at most a
`bound / |CapacityBits|` fraction of the κ-slots, whatever the messages. -/
theorem card_kappa_collision_le (θ : PrfTable) {bound : ℕ}
    (hgood : GoodFibers θ.1.1.2.1 θ.1.1.1.capacityKeyOut bound) {message message' : Message}
    (hne : message ≠ message') :
    #(univ.filter fun κ : KappaSlots ↦
        positionOf θ.1.1.2.1 θ.1.1.1.capacityKeyOut
            (prfCell (tablePrf θ) (randomizerSuffix θ message)) (κ (randomizerSuffix θ message)) =
          positionOf θ.1.1.2.1 θ.1.1.1.capacityKeyOut
            (prfCell (tablePrf θ) (randomizerSuffix θ message'))
            (κ (randomizerSuffix θ message'))) * Fintype.card CapacityBits ≤
      bound * Fintype.card KappaSlots := by
  have hsuffix : randomizerSuffix θ message ≠ randomizerSuffix θ message' :=
    fun h ↦ hne (randomizerSuffix_injective θ h)
  -- the sets are passed to the generic lemmas, and the memberships rewritten, never elaborated
  -- against (see the note on the proofs)
  have hpairs := card_collision_le hgood (prfCell (tablePrf θ) (randomizerSuffix θ message))
    (prfCell (tablePrf θ) (randomizerSuffix θ message'))
    (univ.filter fun pair : CapacityBits × CapacityBits ↦
      positionOf θ.1.1.2.1 θ.1.1.1.capacityKeyOut
          (prfCell (tablePrf θ) (randomizerSuffix θ message)) pair.1 =
        positionOf θ.1.1.2.1 θ.1.1.1.capacityKeyOut
          (prfCell (tablePrf θ) (randomizerSuffix θ message')) pair.2)
    (by intro pair; simp only [mem_filter, mem_univ, true_and]; exact id)
  have h := card_pair_le hsuffix
    (univ.filter fun κ : KappaSlots ↦
      positionOf θ.1.1.2.1 θ.1.1.1.capacityKeyOut
          (prfCell (tablePrf θ) (randomizerSuffix θ message)) (κ (randomizerSuffix θ message)) =
        positionOf θ.1.1.2.1 θ.1.1.1.capacityKeyOut
          (prfCell (tablePrf θ) (randomizerSuffix θ message'))
          (κ (randomizerSuffix θ message')))
    (univ.filter fun pair : CapacityBits × CapacityBits ↦
      positionOf θ.1.1.2.1 θ.1.1.1.capacityKeyOut
          (prfCell (tablePrf θ) (randomizerSuffix θ message)) pair.1 =
        positionOf θ.1.1.2.1 θ.1.1.1.capacityKeyOut
          (prfCell (tablePrf θ) (randomizerSuffix θ message')) pair.2)
    (by intro κ; simp only [mem_filter, mem_univ, true_and]; exact id)
  rw [show Fintype.card KappaSlots = Fintype.card CapacityBits ^ Fintype.card PrfSuffix from
    Fintype.card_fun]
  exact kappa_collision_arith _ _ _ _ _ two_le_card_prfSuffix h hpairs

/-- **A randomizer cell lands in a set of positions for few κ-slots**: at most a
`|T| · bound / |CapacityBits|` fraction, whatever the message. -/
theorem card_kappa_mem_le (θ : PrfTable) {bound : ℕ}
    (hgood : GoodFibers θ.1.1.2.1 θ.1.1.1.capacityKeyOut bound) (message : Message)
    (T : Finset CapacityBits) :
    #(univ.filter fun κ : KappaSlots ↦
        positionOf θ.1.1.2.1 θ.1.1.1.capacityKeyOut
          (prfCell (tablePrf θ) (randomizerSuffix θ message))
          (κ (randomizerSuffix θ message)) ∈ T) *
        Fintype.card CapacityBits ≤
      #T * bound * Fintype.card KappaSlots := by
  have hmem := card_mem_le hgood (prfCell (tablePrf θ) (randomizerSuffix θ message)) T
    (univ.filter fun a : CapacityBits ↦ positionOf θ.1.1.2.1 θ.1.1.1.capacityKeyOut
      (prfCell (tablePrf θ) (randomizerSuffix θ message)) a ∈ T)
    (by intro a; simp only [mem_filter, mem_univ, true_and]; exact id)
  have h := card_coordinate_le (randomizerSuffix θ message)
    (univ.filter fun κ : KappaSlots ↦
      positionOf θ.1.1.2.1 θ.1.1.1.capacityKeyOut
        (prfCell (tablePrf θ) (randomizerSuffix θ message)) (κ (randomizerSuffix θ message)) ∈ T)
    (univ.filter fun a : CapacityBits ↦ positionOf θ.1.1.2.1 θ.1.1.1.capacityKeyOut
      (prfCell (tablePrf θ) (randomizerSuffix θ message)) a ∈ T)
    (by intro κ; simp only [mem_filter, mem_univ, true_and]; exact id)
  rw [show Fintype.card KappaSlots = Fintype.card CapacityBits ^ Fintype.card PrfSuffix from
    Fintype.card_fun]
  exact kappa_mem_arith _ _ _ _ _ _ (Nat.le_of_succ_le two_le_card_prfSuffix) h hmem

end leanSphincs.Quantum

end
