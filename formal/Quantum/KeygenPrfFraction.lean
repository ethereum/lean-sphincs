module

public import Quantum.KeygenLazy

@[expose] public section

/-!
# The bad fraction of key generation at the `SK.prf` stage

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 11. `Quantum/KeygenLazy.lean` reduces
the lazily-good conditions of a lazy family `F` (the rest of key generation, or the honest calls)
to the bad event `PrfBad F θ m` of the stage: a public round of the family's computation at a
cell of `SK.prf`, or reading `rateKey` at the randomizer position of a signed message. This file
counts the tables with κ-slots at which it happens, through the reparametrization
`prfReparam : PrfTable ≃ PrfPublic × (HashOutput × KappaSlots)`: the public rounds are a function
of the public part, at most `F.roundBound` of them (`length_publicRounds_le`), so at a fixed
public part

* `SK.prf` is the randomizer key of one of at most `F.roundBound` rounds for at most
  `F.roundBound` of the `2^256` values of `SK.prf` (`card_filter_prfHit_le`);
* for a fixed `SK.prf` and a signed message, its randomizer position (a function of the κ-slot
  at the message's suffix) is one of the at most `F.roundBound` round capacities for at most
  a `320 · F.roundBound / 2^512` fraction of the κ-slots, when the public part satisfies the
  fiber condition `GoodFibers` at the bound `320` (`card_filter_positionHit_le`, from
  `Quantum/CellPositions.lean`), which a uniform `capacityKeyOut` fails for at most a `2^-448`
  fraction of the public parts (`card_filter_not_goodFibers_prfPublic_mul_le`).

**`fraction_prfBad_le`**: the tables at which `PrfBad F θ m` holds are at most a
`F.roundBound / 2^256 + |m| · 320 · F.roundBound / 2^512 + 2^-448` fraction. With the family's
bad fraction at the seed stage, **`fraction_not_lazyGood_le`**: the tables at which some query of
the family's computation is not lazily good are at most that much more; for key generation
(`fraction_keygen_not_lazyGood_le`, with `Quantum/RoundCounts.lean`'s `2^104 / 2^511` and
`keygenRoundBound`).

The counts over the κ-slots and over `SK.prf` are stated through generic lemmas over abstract
finite types and instantiated, so that no membership in a filter over the concrete types is
ever elaborated (see the note on the proofs in `Quantum/SeedStageFraction.lean`).

**Status.** This file states no security bound: it counts tables. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

namespace leanSphincs.Quantum

/-! ## Counting over abstract finite types -/

section generic

variable {α β K : Type} [Fintype K]

/-- An event implying that a function takes its value on a list has at most as many instances
as the list has elements. -/
theorem card_filter_exists_eq_le [Fintype β] [DecidableEq β] (l : List α) (f : α → β)
    (P : β → Prop) [DecidablePred P] (hP : ∀ b, P b → ∃ a ∈ l, f a = b) :
    #(univ.filter P) ≤ l.length := by
  have hsub : (univ.filter P) ⊆ (l.map f).toFinset := by
    intro b
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_map]
    exact hP b
  exact (card_le_card hsub).trans ((List.toFinset_card_le _).trans (by rw [List.length_map]))

/-- An event implying a union over a finite index set of events is at most their sum. -/
theorem card_filter_exists_le [DecidableEq K] {ι : Type} (s : Finset ι) (q : ι → K → Prop)
    [∀ i k, Decidable (q i k)] (P : K → Prop) [DecidablePred P]
    (hP : ∀ k, P k → ∃ i ∈ s, q i k) :
    #(univ.filter P) ≤ ∑ i ∈ s, #(univ.filter fun k ↦ q i k) := by
  have hsub : (univ.filter P) ⊆ s.biUnion fun i ↦ univ.filter fun k ↦ q i k := by
    intro k
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact hP k
  exact (card_le_card hsub).trans card_biUnion_le

/-- An event implying one of three is at most their sum. -/
theorem card_filter_le_add_three [DecidableEq K] (F A B C : K → Prop) [DecidablePred F]
    [DecidablePred A] [DecidablePred B] [DecidablePred C] (h : ∀ k, F k → A k ∨ B k ∨ C k) :
    #(univ.filter F) ≤ #(univ.filter A) + #(univ.filter B) + #(univ.filter C) := by
  calc #(univ.filter F) ≤ #(univ.filter fun k ↦ (A k ∨ B k) ∨ C k) :=
        card_filter_le_card_filter_of_imp _ _ fun k hk ↦ (or_assoc.2 (h k hk))
    _ ≤ #(univ.filter fun k ↦ A k ∨ B k) + #(univ.filter C) := by
        rw [filter_or]
        exact card_union_le _ _
    _ ≤ #(univ.filter A) + #(univ.filter B) + #(univ.filter C) := by
        rw [filter_or]
        exact Nat.add_le_add_right (card_union_le _ _) _

theorem card_filter_and_left_le [DecidableEq K] (p q : K → Prop) [DecidablePred p]
    [DecidablePred q] :
    #(univ.filter fun k ↦ p k ∧ q k) ≤ #(univ.filter p) :=
  card_filter_le_card_filter_of_imp _ _ fun _ h ↦ h.1

theorem card_filter_eq_zero_of_forall (p : K → Prop) [DecidablePred p] (h : ∀ k, ¬ p k) :
    #(univ.filter p) = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun k _ ↦ h k

end generic

section triple

variable {P H K : Type} [Fintype P] [Fintype H] [Fintype K]

/-! The lemmas of this section take the event on the product as one predicate `F` with a
pointwise description, so that instantiating them at the concrete types assigns `F` directly
(a composite predicate `fun x ↦ f x.1 x.2.1` is no unification pattern and makes the unifier
unfold the finite-type instances of the concrete types). -/

theorem card_filter_triple (F : P × H × K → Prop) [DecidablePred F] (f : P → H → K → Prop)
    [∀ p h k, Decidable (f p h k)] (hF : ∀ x, F x ↔ f x.1 x.2.1 x.2.2) :
    #(univ.filter F) = ∑ p, ∑ h, ∑ k, if f p h k then 1 else 0 := by
  rw [filter_congr fun x _ ↦ hF x, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- A count of an event on the first two coordinates. -/
theorem card_filter_fst_snd_le (F : P × H × K → Prop) [DecidablePred F] (f : P → H → Prop)
    [∀ p h, Decidable (f p h)] (hF : ∀ x, F x ↔ f x.1 x.2.1) {bound : ℕ}
    (hbound : ∀ p, #(univ.filter fun h ↦ f p h) ≤ bound) :
    #(univ.filter F) ≤ Fintype.card P * (bound * Fintype.card K) := by
  rw [card_filter_triple F (fun p h _ ↦ f p h) hF]
  have hinner : ∀ p, (∑ h, ∑ _k : K, if f p h then 1 else 0) ≤ bound * Fintype.card K := by
    intro p
    calc (∑ h, ∑ _k : K, if f p h then 1 else 0)
        = ∑ h, (if f p h then 1 else 0) * Fintype.card K := by
          refine sum_congr rfl fun h _ ↦ ?_
          rw [sum_const, card_univ, smul_eq_mul, Nat.mul_comm]
      _ = #(univ.filter fun h ↦ f p h) * Fintype.card K := by rw [← sum_mul, card_filter]
      _ ≤ bound * Fintype.card K := Nat.mul_le_mul_right _ (hbound p)
  calc (∑ p, ∑ h, ∑ _k : K, if f p h then 1 else 0)
      ≤ ∑ _p : P, bound * Fintype.card K := sum_le_sum fun p _ ↦ hinner p
    _ = Fintype.card P * (bound * Fintype.card K) := by rw [sum_const, card_univ, smul_eq_mul]

/-- A count of an event on the first coordinate. -/
theorem card_filter_fst_triple_eq (F : P × H × K → Prop) [DecidablePred F] (f : P → Prop)
    [DecidablePred f] (hF : ∀ x, F x ↔ f x.1) :
    #(univ.filter F) = #(univ.filter f) * (Fintype.card H * Fintype.card K) := by
  rw [card_filter_triple F (fun p _ _ ↦ f p) hF, card_filter, sum_mul]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_const, card_univ, smul_eq_mul, sum_const, card_univ, smul_eq_mul]
  ring

/-- A count of an event on all three coordinates, by the last one, scaled by `c`. -/
theorem card_filter_triple_mul_le (F : P × H × K → Prop) [DecidablePred F]
    (f : P → H → K → Prop) [∀ p h k, Decidable (f p h k)] (hF : ∀ x, F x ↔ f x.1 x.2.1 x.2.2)
    {c bound : ℕ} (hbound : ∀ p h, #(univ.filter fun k ↦ f p h k) * c ≤ bound) :
    #(univ.filter F) * c ≤ Fintype.card P * (Fintype.card H * bound) := by
  rw [card_filter_triple F f hF, sum_mul]
  calc (∑ p, (∑ h, ∑ k, if f p h k then 1 else 0) * c)
      = ∑ p, ∑ h, #(univ.filter fun k ↦ f p h k) * c := by
        refine sum_congr rfl fun p _ ↦ ?_
        rw [sum_mul]
        refine sum_congr rfl fun h _ ↦ ?_
        rw [card_filter]
    _ ≤ ∑ _p : P, ∑ _h : H, bound := sum_le_sum fun p _ ↦ sum_le_sum fun h _ ↦ hbound p h
    _ = Fintype.card P * (Fintype.card H * bound) := by
        rw [sum_const, card_univ, smul_eq_mul, sum_const, card_univ, smul_eq_mul]

/-- A count of an event on the middle coordinate. -/
theorem card_filter_middle_eq (F : P × H × K → Prop) [DecidablePred F] (g : H → Prop)
    [DecidablePred g] (hF : ∀ x, F x ↔ g x.2.1) :
    #(univ.filter F) = Fintype.card P * (#(univ.filter g) * Fintype.card K) := by
  rw [card_filter_triple F (fun _ h _ ↦ g h) hF, card_filter]
  calc (∑ _p : P, ∑ h, ∑ _k : K, if g h then 1 else 0)
      = ∑ _p : P, ∑ h, (if g h then 1 else 0) * Fintype.card K := by
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun h _ ↦ ?_
        rw [sum_const, card_univ, smul_eq_mul, Nat.mul_comm]
    _ = Fintype.card P * ((∑ h, if g h then 1 else 0) * Fintype.card K) := by
        rw [sum_const, card_univ, smul_eq_mul, sum_mul]

/-- A count of an event on the first two coordinates, as a sum over the second. -/
theorem card_filter_fst_snd_eq (F : P × H × K → Prop) [DecidablePred F] (f : P → H → Prop)
    [∀ p h, Decidable (f p h)] (hF : ∀ x, F x ↔ f x.1 x.2.1) :
    #(univ.filter F) = (∑ h, #(univ.filter fun p ↦ f p h)) * Fintype.card K := by
  rw [card_filter_triple F (fun p h _ ↦ f p h) hF, sum_comm, sum_mul]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [card_filter, sum_mul]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_const, card_univ, smul_eq_mul, Nat.mul_comm]

/-- A count transported along an equivalence. -/
theorem card_filter_equiv_eq {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (F : A → Prop)
    [DecidablePred F] (G : B → Prop) [DecidablePred G] (h : ∀ a, F a ↔ G (e a)) :
    #(univ.filter F) = #(univ.filter G) := by
  rw [card_filter, card_filter]
  refine Fintype.sum_equiv e (fun a ↦ if F a then 1 else 0) (fun b ↦ if G b then 1 else 0)
    fun a ↦ ?_
  by_cases ha : F a
  · rw [ite_eq_left ha, ite_eq_left ((h a).1 ha)]
  · rw [ite_eq_right ha, ite_eq_right (mt (h a).2 ha)]

end triple

variable [Params]

instance instFintypePrfCoordinates : Fintype (PrfPublic × HashOutput × KappaSlots) :=
  instFintypeProd _ _

/-! ## The public rounds are few -/

theorem length_flatMap_le_of_le {α β : Type} (f g : α → List β)
    (h : ∀ t, (f t).length ≤ (g t).length) :
    ∀ l : List α, (l.flatMap f).length ≤ (l.flatMap g).length
  | [] => le_rfl
  | t :: rest => by
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
    exact Nat.add_le_add (h t) (length_flatMap_le_of_le f g h rest)

theorem length_keccakRoundsOf_le (φ : Equiv.Perm SpongeState) (t : SchemeHashSpec.Domain) :
    (keccakRoundsOf φ t).length ≤ (roundsOf φ t).length := by
  cases t with
  | inl input => exact le_rfl
  | inr pair => exact Nat.zero_le _

variable (F : LazyFamily)

/-- **The public rounds of a family are at most its bound.** -/
theorem length_publicRounds_le (p : PrfPublic) :
    (publicRounds F p).length ≤ F.roundBound :=
  (length_flatMap_le_of_le _ _ (length_keccakRoundsOf_le (spongePerm p.1 p.2.1)) _).trans
    (F.rounds (spongePerm p.1 p.2.1) (publicHashes (toPublicTable p 0))
      (publicParameter (toPublicTable p 0)) p.2.2.1 0)

/-! ## The bad event in the coordinates of the reparametrization -/

/-- The suffix of a message's randomizer cell at a public part and a value of `SK.prf`. -/
noncomputable def suffixOf (p : PrfPublic) (prf : HashOutput) (message : Message) : PrfSuffix :=
  (cellSplit (blockBits (padBlock padFirst
    (randomizerHashInput prf (publicParameter (toPublicTable p 0)) message)))).2

theorem randomizerSuffix_eq (θ : PrfTable) (message : Message) :
    randomizerSuffix θ message = suffixOf (prfReparam θ).1 (tablePrf θ) message := by
  rw [randomizerSuffix, suffixOf, HonestTable.randomizerCell, tablePrf_eq,
    publicParameter_prfReparam]

/-- **`SK.prf` is the randomizer key of a public round.** -/
noncomputable def PrfHit (p : PrfPublic) (prf : HashOutput) : Prop :=
  ∃ x ∈ publicRounds F p, prfOf x.1 = prf

noncomputable instance (p : PrfPublic) (prf : HashOutput) : Decidable (PrfHit F p prf) := by
  unfold PrfHit
  infer_instance

/-- **A signed message's randomizer position is a public round capacity.** -/
noncomputable def PositionHit (m : Finset Message) (p : PrfPublic) (prf : HashOutput)
    (κ : KappaSlots) : Prop :=
  ∃ message ∈ m, ∃ x ∈ publicRounds F p,
    positionOf p.2.1 p.1.capacityKeyOut (prfCell prf (suffixOf p prf message))
      (κ (suffixOf p prf message)) = roundCapacity p.1 p.2.1 x

noncomputable instance (m : Finset Message) (p : PrfPublic) (prf : HashOutput) (κ : KappaSlots) :
    Decidable (PositionHit F m p prf κ) := by
  unfold PositionHit
  infer_instance

theorem prfBad_iff (θ : PrfTable) (m : Finset Message) :
    PrfBad F θ m ↔
      PrfHit F (prfReparam θ).1 (prfReparam θ).2.1 ∨
        PositionHit F m (prfReparam θ).1 (prfReparam θ).2.1 (prfReparam θ).2.2 := by
  rw [PrfBad, PrfHit, PositionHit, prfReparam_prf]
  refine or_congr Iff.rfl ?_
  refine exists_congr fun message ↦ and_congr_right fun _ ↦ exists_congr fun x ↦
    and_congr_right fun _ ↦ ?_
  rw [randomizerPosition_eq_positionOf, prfReparam_inner, prfReparam_capacityKeyOut,
    randomizerSuffix_eq]
  exact eq_comm

noncomputable instance (θ : PrfTable) (m : Finset Message) : Decidable (PrfBad F θ m) :=
  decidable_of_iff _ (prfBad_iff F θ m).symm

/-! ## The counts -/

/-- At a fixed public part, `SK.prf` is a public round's randomizer key for at most as many
values as there are rounds. -/
theorem card_filter_prfHit_le (p : PrfPublic) :
    #(univ.filter fun prf : HashOutput ↦ PrfHit F p prf) ≤ F.roundBound :=
  (card_filter_exists_eq_le (publicRounds F p) (fun x ↦ prfOf x.1) _ fun _ h ↦ h).trans
    (length_publicRounds_le F p)

/-- The capacities the public rounds read, as a finite set. -/
noncomputable def capacitiesOf (p : PrfPublic) : Finset CapacityBits :=
  ((publicRounds F p).map fun x ↦ roundCapacity p.1 p.2.1 x).toFinset

theorem card_capacitiesOf_le (p : PrfPublic) : #(capacitiesOf F p) ≤ F.roundBound :=
  (List.toFinset_card_le _).trans
    (by rw [List.length_map]; exact length_publicRounds_le F p)

/-- `card_kappa_mem_le` of `Quantum/CellPositions.lean` at a cell and a suffix. -/
theorem card_filter_kappa_mem_le {inner : Equiv.Perm SpongeState}
    {capacityKeyOut : RateBits → CapacityBits} {bound : ℕ}
    (hgood : GoodFibers inner capacityKeyOut bound) (cell : RateBits) (suffix : PrfSuffix)
    (T : Finset CapacityBits) :
    #(univ.filter fun κ : KappaSlots ↦ positionOf inner capacityKeyOut cell (κ suffix) ∈ T) *
        Fintype.card CapacityBits ≤
      #T * bound * Fintype.card KappaSlots := by
  have hmem := card_mem_le hgood cell T
    (univ.filter fun a : CapacityBits ↦ positionOf inner capacityKeyOut cell a ∈ T)
    (by intro a; simp only [mem_filter, mem_univ, true_and]; exact id)
  have h := card_coordinate_le suffix
    (univ.filter fun κ : KappaSlots ↦ positionOf inner capacityKeyOut cell (κ suffix) ∈ T)
    (univ.filter fun a : CapacityBits ↦ positionOf inner capacityKeyOut cell a ∈ T)
    (by intro κ; simp only [mem_filter, mem_univ, true_and]; exact id)
  rw [show Fintype.card KappaSlots = Fintype.card CapacityBits ^ Fintype.card PrfSuffix from
    Fintype.card_fun]
  exact kappa_mem_arith _ _ _ _ _ _ (Nat.le_of_succ_le two_le_card_prfSuffix) h hmem

/-- At a fixed public part satisfying the fiber condition and a fixed `SK.prf`, the κ-slots at
which a signed message's position is a public round capacity. -/
theorem card_filter_positionHit_le (m : Finset Message) (p : PrfPublic) (prf : HashOutput)
    (hgood : GoodFibers p.2.1 p.1.capacityKeyOut 320) :
    #(univ.filter fun κ : KappaSlots ↦ PositionHit F m p prf κ) * Fintype.card CapacityBits ≤
      #m * (F.roundBound * 320) * Fintype.card KappaSlots := by
  have hunion := card_filter_exists_le (K := KappaSlots) m (fun message κ ↦
    ∃ x ∈ publicRounds F p,
      positionOf p.2.1 p.1.capacityKeyOut (prfCell prf (suffixOf p prf message))
        (κ (suffixOf p prf message)) = roundCapacity p.1 p.2.1 x)
    (fun κ ↦ PositionHit F m p prf κ) fun _ h ↦ h
  have hmessage : ∀ message, #(univ.filter fun κ : KappaSlots ↦ ∃ x ∈ publicRounds F p,
      positionOf p.2.1 p.1.capacityKeyOut (prfCell prf (suffixOf p prf message))
        (κ (suffixOf p prf message)) = roundCapacity p.1 p.2.1 x) ≤
      #(univ.filter fun κ : KappaSlots ↦
        positionOf p.2.1 p.1.capacityKeyOut (prfCell prf (suffixOf p prf message))
          (κ (suffixOf p prf message)) ∈ capacitiesOf F p) := by
    intro message
    refine card_filter_le_card_filter_of_imp _ _ fun κ h ↦ ?_
    obtain ⟨x, hx, heq⟩ := h
    rw [heq, capacitiesOf, List.mem_toFinset]
    exact List.mem_map.2 ⟨x, hx, rfl⟩
  calc #(univ.filter fun κ : KappaSlots ↦ PositionHit F m p prf κ) * Fintype.card CapacityBits
      ≤ (∑ message ∈ m, #(univ.filter fun κ : KappaSlots ↦
          positionOf p.2.1 p.1.capacityKeyOut (prfCell prf (suffixOf p prf message))
            (κ (suffixOf p prf message)) ∈ capacitiesOf F p)) * Fintype.card CapacityBits :=
        Nat.mul_le_mul_right _ (hunion.trans (sum_le_sum fun message _ ↦ hmessage message))
    _ = ∑ message ∈ m, #(univ.filter fun κ : KappaSlots ↦
          positionOf p.2.1 p.1.capacityKeyOut (prfCell prf (suffixOf p prf message))
            (κ (suffixOf p prf message)) ∈ capacitiesOf F p) * Fintype.card CapacityBits :=
        sum_mul _ _ _
    _ ≤ ∑ _message ∈ m, #(capacitiesOf F p) * 320 * Fintype.card KappaSlots :=
        sum_le_sum fun message _ ↦ card_filter_kappa_mem_le hgood _ _ _
    _ ≤ ∑ _message ∈ m, F.roundBound * 320 * Fintype.card KappaSlots :=
        sum_le_sum fun _ _ ↦
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_capacitiesOf_le F p))
    _ = #m * (F.roundBound * 320) * Fintype.card KappaSlots := by
        rw [sum_const, smul_eq_mul]
        ring

/-- The arithmetic of the fiber count, over plain variables. -/
theorem fibers_sum_arith (n a b c : ℕ) : n * (a * (a * b) * c) = a * (a * b) * (n * c) := by
  ring

theorem fibers_count_arith (a b c y F : ℕ) (hF : F * y ≤ a) :
    a * (F * b) * c * y ≤ a * (a * b) * c := by
  calc a * (F * b) * c * y = a * ((F * y) * b) * c := by ring
    _ ≤ a * (a * b) * c :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hF))

open scoped Classical in
/-- **The public parts failing the fiber condition** at the bound `320` are at most a `2^-448`
fraction: `capacityKeyOut` is a uniform coordinate of the public part. -/
theorem card_filter_not_goodFibers_prfPublic_mul_le :
    #(univ.filter fun p : PrfPublic ↦ ¬ GoodFibers p.2.1 p.1.capacityKeyOut 320) * 2 ^ 448 ≤
      Fintype.card PrfPublic := by
  -- The public part is the keys, the inner permutation and the rest.
  have hsplit : #(univ.filter fun p : PrfPublic ↦ ¬ GoodFibers p.2.1 p.1.capacityKeyOut 320) =
      (∑ inner : Equiv.Perm SpongeState,
        #(univ.filter fun keys : SpongeKeys RateBits CapacityBits ↦
          ¬ GoodFibers inner keys.capacityKeyOut 320)) *
        Fintype.card (MasterSeed × (KeyFront × KeyRest) × OtherSlots) :=
    by
      refine card_filter_fst_snd_eq
        (fun p : PrfPublic ↦ ¬ GoodFibers p.2.1 p.1.capacityKeyOut 320)
        (fun keys inner ↦ ¬ GoodFibers inner keys.capacityKeyOut 320) ?_
      intro x
      exact Iff.rfl
  -- At a fixed inner permutation, the keys failing it are counted by `capacityKeyOut`.
  have hkeys : ∀ inner : Equiv.Perm SpongeState,
      #(univ.filter fun keys : SpongeKeys RateBits CapacityBits ↦
        ¬ GoodFibers inner keys.capacityKeyOut 320) =
      Fintype.card (RateBits → CapacityBits) *
        (#(univ.filter fun k' : RateBits → CapacityBits ↦ ¬ GoodFibers inner k' 320) *
          Fintype.card (CapacityBits → RateBits)) := by
    intro inner
    rw [card_filter_equiv_eq SpongeKeys.equivProd
      (fun keys : SpongeKeys RateBits CapacityBits ↦ ¬ GoodFibers inner keys.capacityKeyOut 320)
      (fun t : (RateBits → CapacityBits) × (RateBits → CapacityBits) × (CapacityBits → RateBits) ↦
        ¬ GoodFibers inner t.2.1 320) (by intro keys; exact Iff.rfl)]
    refine card_filter_middle_eq
      (fun t : (RateBits → CapacityBits) × (RateBits → CapacityBits) × (CapacityBits → RateBits) ↦
        ¬ GoodFibers inner t.2.1 320)
      (fun k' : RateBits → CapacityBits ↦ ¬ GoodFibers inner k' 320) ?_
    intro t
    exact Iff.rfl
  have hcard : Fintype.card (SpongeKeys RateBits CapacityBits) =
      Fintype.card (RateBits → CapacityBits) *
        (Fintype.card (RateBits → CapacityBits) * Fintype.card (CapacityBits → RateBits)) := by
    rw [Fintype.card_congr SpongeKeys.equivProd, Fintype.card_prod, Fintype.card_prod]
  have hPrfPublic : Fintype.card PrfPublic =
      Fintype.card (SpongeKeys RateBits CapacityBits) * (Fintype.card (Equiv.Perm SpongeState) *
        Fintype.card (MasterSeed × (KeyFront × KeyRest) × OtherSlots)) := by
    rw [Fintype.card_prod (SpongeKeys RateBits CapacityBits), Fintype.card_prod (Equiv.Perm _)]
  rw [hsplit, hPrfPublic, hcard, sum_congr rfl fun inner _ ↦ hkeys inner]
  -- Bound every inner permutation's count.
  have hbound : ∀ inner : Equiv.Perm SpongeState,
      #(univ.filter fun k' : RateBits → CapacityBits ↦ ¬ GoodFibers inner k' 320) * 2 ^ 448 ≤
        Fintype.card (RateBits → CapacityBits) :=
    card_not_goodFibers_keccak_mul_le
  -- Replace the counts by their common bound: the sum is at most `|Perm|` times the maximum.
  calc (∑ inner : Equiv.Perm SpongeState, Fintype.card (RateBits → CapacityBits) *
        (#(univ.filter fun k' : RateBits → CapacityBits ↦ ¬ GoodFibers inner k' 320) *
          Fintype.card (CapacityBits → RateBits))) *
        Fintype.card (MasterSeed × (KeyFront × KeyRest) × OtherSlots) * 2 ^ 448
      = ∑ inner : Equiv.Perm SpongeState, Fintype.card (RateBits → CapacityBits) *
          (#(univ.filter fun k' : RateBits → CapacityBits ↦ ¬ GoodFibers inner k' 320) *
            Fintype.card (CapacityBits → RateBits)) *
          Fintype.card (MasterSeed × (KeyFront × KeyRest) × OtherSlots) * 2 ^ 448 := by
        rw [sum_mul, sum_mul]
    _ ≤ ∑ _inner : Equiv.Perm SpongeState, Fintype.card (RateBits → CapacityBits) *
          (Fintype.card (RateBits → CapacityBits) * Fintype.card (CapacityBits → RateBits)) *
          Fintype.card (MasterSeed × (KeyFront × KeyRest) × OtherSlots) :=
        sum_le_sum fun inner _ ↦ fibers_count_arith _ _ _ _ _ (hbound inner)
    _ = Fintype.card (RateBits → CapacityBits) *
          (Fintype.card (RateBits → CapacityBits) * Fintype.card (CapacityBits → RateBits)) *
          (Fintype.card (Equiv.Perm SpongeState) *
            Fintype.card (MasterSeed × (KeyFront × KeyRest) × OtherSlots)) := by
        rw [sum_const, card_univ, smul_eq_mul]
        exact fibers_sum_arith _ _ _ _

/-! ## The bad fraction -/

theorem card_prfTable_eq :
    Fintype.card PrfTable =
      Fintype.card PrfPublic * (Fintype.card HashOutput * Fintype.card KappaSlots) := by
  rw [Fintype.card_congr prfReparam, Fintype.card_prod, Fintype.card_prod HashOutput KappaSlots]

/-- The bad tables, counted in the coordinates of the reparametrization. -/
theorem card_filter_prfBad_eq (m : Finset Message) :
    #(univ.filter fun θ : PrfTable ↦ PrfBad F θ m) =
      #(univ.filter fun x : PrfPublic × HashOutput × KappaSlots ↦
        PrfHit F x.1 x.2.1 ∨ PositionHit F m x.1 x.2.1 x.2.2) :=
  card_filter_equiv_eq prfReparam (fun θ ↦ PrfBad F θ m)
    (fun x ↦ PrfHit F x.1 x.2.1 ∨ PositionHit F m x.1 x.2.1 x.2.2) (prfBad_iff F · m)

open scoped Classical in
/-- **The tables with the bad event of the stage**: a `SK.prf` hit, a position hit under the
fiber condition, or a public part failing the fiber condition. -/
theorem card_filter_prfBad_le (m : Finset Message) :
    #(univ.filter fun θ : PrfTable ↦ PrfBad F θ m) ≤
      #(univ.filter fun x : PrfPublic × HashOutput × KappaSlots ↦ PrfHit F x.1 x.2.1) +
        #(univ.filter fun x : PrfPublic × HashOutput × KappaSlots ↦
          PositionHit F m x.1 x.2.1 x.2.2 ∧ GoodFibers x.1.2.1 x.1.1.capacityKeyOut 320) +
        #(univ.filter fun x : PrfPublic × HashOutput × KappaSlots ↦
          ¬ GoodFibers x.1.2.1 x.1.1.capacityKeyOut 320) := by
  rw [card_filter_prfBad_eq F]
  refine card_filter_le_add_three
    (fun x : PrfPublic × HashOutput × KappaSlots ↦
      PrfHit F x.1 x.2.1 ∨ PositionHit F m x.1 x.2.1 x.2.2)
    (fun x : PrfPublic × HashOutput × KappaSlots ↦ PrfHit F x.1 x.2.1)
    (fun x : PrfPublic × HashOutput × KappaSlots ↦
      PositionHit F m x.1 x.2.1 x.2.2 ∧ GoodFibers x.1.2.1 x.1.1.capacityKeyOut 320)
    (fun x : PrfPublic × HashOutput × KappaSlots ↦ ¬ GoodFibers x.1.2.1 x.1.1.capacityKeyOut 320)
    fun x h ↦ ?_
  rcases h with h | h
  · exact Or.inl h
  · by_cases hgood : GoodFibers x.1.2.1 x.1.1.capacityKeyOut 320
    · exact Or.inr (Or.inl ⟨h, hgood⟩)
    · exact Or.inr (Or.inr hgood)

/-- The arithmetic of the three terms, over plain variables. -/
theorem prfBad_arith (a b c p h k n s x y : ℕ) (hh : h ≠ 0) (hs : s ≠ 0) (hy : y ≠ 0)
    (ha : a ≤ p * (n * k)) (hb : b * s ≤ p * (h * (x * k))) (hc : c * y ≤ p * (h * k)) :
    ((a + b + c : ℕ) : ℝ≥0∞) / (p * (h * k) : ℕ) ≤
      (n : ℕ) / (h : ℕ) + (x : ℕ) / (s : ℕ) + ((1 : ℕ) : ℝ≥0∞) / (y : ℕ) := by
  rw [Nat.cast_add, Nat.cast_add, ENNReal.add_div, ENNReal.add_div]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine natCast_div_le_natCast_div hh ?_
    calc a * h ≤ p * (n * k) * h := Nat.mul_le_mul_right _ ha
      _ = p * (h * k) * n := by ring
  · refine natCast_div_le_natCast_div hs ?_
    calc b * s ≤ p * (h * (x * k)) := hb
      _ = p * (h * k) * x := by ring
  · refine natCast_div_le_natCast_div hy ?_
    rw [Nat.mul_one]
    exact hc

theorem fibers_total_arith (f h k y : ℕ) : f * (h * k) * y = f * y * (h * k) := by ring

open scoped Classical in
/-- **The bad fraction of the stage for key generation**: at most
`keygenRoundBound / 2^256 + |m| · 320 · keygenRoundBound / 2^capacityBits + 2^-448`
(`capacityBits = 512`). -/
theorem fraction_prfBad_le (m : Finset Message) :
    (#(univ.filter fun θ : PrfTable ↦ PrfBad F θ m) : ℝ≥0∞) / Fintype.card PrfTable ≤
      (F.roundBound : ℕ) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        ((#m * (F.roundBound * 320) : ℕ) : ℝ≥0∞) / ((2 ^ capacityBits : ℕ) : ℝ≥0∞) +
        ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 448 : ℕ) : ℝ≥0∞) := by
  have ha : #(univ.filter fun x : PrfPublic × HashOutput × KappaSlots ↦ PrfHit F x.1 x.2.1) ≤
      Fintype.card PrfPublic * (F.roundBound * Fintype.card KappaSlots) :=
    by
      refine card_filter_fst_snd_le
        (fun x : PrfPublic × HashOutput × KappaSlots ↦ PrfHit F x.1 x.2.1)
        (fun p prf ↦ PrfHit F p prf) ?_ (card_filter_prfHit_le F)
      intro x
      exact Iff.rfl
  have hb : #(univ.filter fun x : PrfPublic × HashOutput × KappaSlots ↦
      PositionHit F m x.1 x.2.1 x.2.2 ∧ GoodFibers x.1.2.1 x.1.1.capacityKeyOut 320) *
        Fintype.card CapacityBits ≤
      Fintype.card PrfPublic * (Fintype.card HashOutput *
        (#m * (F.roundBound * 320) * Fintype.card KappaSlots)) :=
    card_filter_triple_mul_le
      (fun x : PrfPublic × HashOutput × KappaSlots ↦
        PositionHit F m x.1 x.2.1 x.2.2 ∧ GoodFibers x.1.2.1 x.1.1.capacityKeyOut 320)
      (fun p prf κ ↦ PositionHit F m p prf κ ∧ GoodFibers p.2.1 p.1.capacityKeyOut 320)
      (by intro x; exact Iff.rfl) fun p prf ↦ by
        by_cases hgood : GoodFibers p.2.1 p.1.capacityKeyOut 320
        · exact (Nat.mul_le_mul_right _ (card_filter_and_left_le _ _)).trans
            (card_filter_positionHit_le F m p prf hgood)
        · rw [card_filter_eq_zero_of_forall _ fun κ h ↦ hgood h.2, Nat.zero_mul]
          exact Nat.zero_le _
  have hc : #(univ.filter fun x : PrfPublic × HashOutput × KappaSlots ↦
      ¬ GoodFibers x.1.2.1 x.1.1.capacityKeyOut 320) =
      #(univ.filter fun p : PrfPublic ↦ ¬ GoodFibers p.2.1 p.1.capacityKeyOut 320) *
        (Fintype.card HashOutput * Fintype.card KappaSlots) :=
    by
      refine card_filter_fst_triple_eq
        (fun x : PrfPublic × HashOutput × KappaSlots ↦
          ¬ GoodFibers x.1.2.1 x.1.1.capacityKeyOut 320)
        (fun p : PrfPublic ↦ ¬ GoodFibers p.2.1 p.1.capacityKeyOut 320) ?_
      intro x
      exact Iff.rfl
  have hc' := card_filter_not_goodFibers_prfPublic_mul_le
  rw [card_prfTable_eq, card_hashOutput]
  rw [card_hashOutput] at hb hc
  rw [card_capacityBits] at hb
  refine (ENNReal.div_le_div_right (Nat.cast_le.2 (card_filter_prfBad_le F m)) _).trans ?_
  refine prfBad_arith _ _ _ _ _ _ _ _ _ _ (two_pow_ne_zero 256) (two_pow_ne_zero capacityBits)
    (two_pow_ne_zero 448) ha hb ?_
  rw [hc, fibers_total_arith]
  exact Nat.mul_le_mul_right _ hc'

/-! ## The lazy challenger's key generation -/

section pair

variable {A B : Type} [Fintype A] [Fintype B]

/-- A count of an event on the first coordinate of a pair. -/
theorem card_filter_fst_pair_eq (F : A × B → Prop) [DecidablePred F] (f : A → Prop)
    [DecidablePred f] (hF : ∀ x, F x ↔ f x.1) :
    #(univ.filter F) = #(univ.filter f) * Fintype.card B := by
  rw [filter_congr fun x _ ↦ hF x, card_filter, Fintype.sum_prod_type, card_filter, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  show (∑ _y : B, if f a then 1 else 0) = _
  rw [sum_const, card_univ, smul_eq_mul, Nat.mul_comm]

end pair

/-- The arithmetic of the two fractions, over plain variables. -/
theorem lazy_keygen_arith (a b s k : ℕ) (hk : k ≠ 0) (x : ℝ≥0∞)
    (ha : (a : ℝ≥0∞) / s ≤ x) (y : ℝ≥0∞) (hb : (b : ℝ≥0∞) / (s * k : ℕ) ≤ y) :
    ((a * k + b : ℕ) : ℝ≥0∞) / (s * k : ℕ) ≤ x + y := by
  rw [Nat.cast_add, ENNReal.add_div]
  refine add_le_add (le_trans (le_of_eq ?_) ha) hb
  rw [Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_right _ _ (by exact_mod_cast hk)
    (ENNReal.natCast_ne_top k)]

open scoped Classical in
/-- **The tables at which some query of a family's computation is not lazily good** are at
most the family's bad fraction for the seed stage added to the bad fraction of the `SK.prf`
stage: `x + F.roundBound / 2^256 + |m| · 320 · F.roundBound / 2^capacityBits + 2^-448`. -/
theorem fraction_not_lazyGood_le (m : Finset Message) {x : ℝ≥0∞}
    (hx : (#(univ.filter (BadTable F.full)) : ℝ≥0∞) / Fintype.card SlottedTable ≤ x) :
    (#(univ.filter fun θ : PrfTable ↦ ¬ ∀ t ∈ queries (decomposedTable θ.1.1).hashes
        (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0), LazyGoodQuery θ m t) :
          ℝ≥0∞) / Fintype.card PrfTable ≤
      x + ((F.roundBound : ℕ) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
          ((#m * (F.roundBound * 320) : ℕ) : ℝ≥0∞) / ((2 ^ capacityBits : ℕ) : ℝ≥0∞) +
          ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 448 : ℕ) : ℝ≥0∞)) := by
  have hsub : #(univ.filter fun θ : PrfTable ↦ ¬ ∀ t ∈ queries (decomposedTable θ.1.1).hashes
      (F.rest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0), LazyGoodQuery θ m t) ≤
      #(univ.filter fun θ : PrfTable ↦ BadTable F.full θ.1) +
        #(univ.filter fun θ : PrfTable ↦ PrfBad F θ m) := by
    calc _ ≤ #(univ.filter fun θ : PrfTable ↦ BadTable F.full θ.1 ∨ PrfBad F θ m) :=
          card_filter_le_card_filter_of_imp _ _ fun θ h ↦ by
            by_contra hnot
            rw [not_or] at hnot
            exact h (lazyGoodQuery F hnot.1 hnot.2)
      _ ≤ _ := by
          rw [filter_or]
          exact card_union_le _ _
  have hseed : #(univ.filter fun θ : PrfTable ↦ BadTable F.full θ.1) =
      #(univ.filter fun θ : SlottedTable ↦ BadTable F.full θ) * Fintype.card KappaSlots :=
    card_filter_fst_pair_eq (fun θ : PrfTable ↦ BadTable F.full θ.1) (BadTable F.full)
      fun _ ↦ Iff.rfl
  have hprf := fraction_prfBad_le F m
  rw [show Fintype.card PrfTable = Fintype.card SlottedTable * Fintype.card KappaSlots from
    Fintype.card_prod _ _] at hprf ⊢
  refine (ENNReal.div_le_div_right (Nat.cast_le.2 hsub) _).trans ?_
  rw [hseed]
  exact lazy_keygen_arith _ _ _ _ Fintype.card_ne_zero _ hx _ hprf

open scoped Classical in
/-- **The tables at which some query of the rest of key generation is not lazily good** are at
most a `2^104 / 2^511 + keygenRoundBound / 2^256 + |m| · 320 · keygenRoundBound / 2^capacityBits
+ 2^-448` fraction: the bad tables of the seed stage for key generation, and the bad event of
the `SK.prf` stage. -/
theorem fraction_keygen_not_lazyGood_le (m : Finset Message) :
    (#(univ.filter fun θ : PrfTable ↦ ¬ ∀ t ∈ queries (decomposedTable θ.1.1).hashes
        (keygenRest (decomposedTable θ.1.1).parameter θ.1.1.2.2 0), LazyGoodQuery θ m t) :
          ℝ≥0∞) / Fintype.card PrfTable ≤
      ((2 ^ 104 : ℕ) : ℝ≥0∞) / 2 ^ 511 +
        ((keygenRoundBound : ℕ) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
          ((#m * (keygenRoundBound * 320) : ℕ) : ℝ≥0∞) / ((2 ^ capacityBits : ℕ) : ℝ≥0∞) +
          ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 448 : ℕ) : ℝ≥0∞)) :=
  fraction_not_lazyGood_le keygenFamily m fraction_badTable_keygen_le

end leanSphincs.Quantum
