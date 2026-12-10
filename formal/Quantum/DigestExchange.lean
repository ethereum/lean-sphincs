module

public import Quantum.RandomizerExchange
public import Quantum.WalkLanding

@[expose] public section

/-!
# The digest exchange: the digest cells of the signed messages' attempts into slots

Slice S5 of `quantum-security/qrpm-design.md` (§3.5, §3.8), part 4: the table's digest cells at
the signed messages' attempts are a uniform stream. The walk of `Quantum/WalkLanding.lean` lands
uniformly on a uniform stream of attempt outputs; this file shows that the honest table supplies
such a stream. The digest call of a message `M` at the attempt `R_0 + i` is one block, so its
output is the inner rate of its round plus `rateKey` at the capacity the round reads (its
**position**). The positions of all attempts of all signed messages are, on the good tables,
pairwise distinct, no hidden position of the seed stage, no position of a signed message's
randomizer cell, and their cells hold not `SK.prf`; there, `rateKey` at the positions is
untouched by the earlier stages, and the exchange of those values with fresh **digest slots** is
a bijection of the tables with slots under which each slot takes the honest output rate of its
attempt. The exchange is the randomizer exchange of `Quantum/RandomizerExchange.lean` once more,
with the labels `(j, i)` of the `i`-th attempt of the `j`-th signed message: it covers every
attempt of every signed message, whether the walk reaches it or not, since which attempt lands
depends on the values while the positions do not.

The positions depend on the public parameter (read off the key slot), the root (a parameter of
the exchange, as the signed messages are: the honest root at the table on the good set), the
randomizer slots (`R_0` is read off the signed message's slot) and the message. They do not
depend on `rateKey`, so the exchange at a state's positions is inverted at the same positions,
which makes it a bijection for every root and every list of messages.

* **The honest digest cells.** `digestPosition θ message randomness`, `digestShift`: the
  position and the inner rate of the digest cell of a message at a randomness;
  `digestOutput_eq_rateOutput`: the honest digest output is the first `256` bits of the inner
  rate plus `rateKey` at the position. `attemptRandomness start i`: the randomness `start + i`
  of the `i`-th attempt.
* **The digest cells at a state.** `DigestState`, a state of the `SK.prf` stage with randomizer
  slots; `DigestState.walkStart`, the `R_0` of a message read off its slot;
  `DigestState.digestCell`, `DigestState.position`, `DigestState.shift` at a root.
* **The exchange.** `DigestSlots`, a fresh rate per signature and attempt;
  `digestExchange d root messages`: at a state, the exchange of `rateKey` at the positions of the
  attempts of the messages with their slots, shifted by the inner rates, when the positions are
  distinct; `digestReparam root messages : DigestState × DigestSlots ≃ …`, a bijection for every
  root and every list of messages.
* **The transfer.** `randomizedState θ rslots m`: the exchanged state of the randomizer
  exchange with its exchanged slots, as a state; `exchangedDigestState`, `exchangedDigestSlots`:
  the image of a table with randomizer slots and digest slots; `GoodDigestTable m root messages
  θ`: the conditions above; `rateOutput_exchangedDigestSlots`: on a good table, the slot of an
  attempt of a signed message holds its honest digest output; `honestLandings_eq_of_good`: the
  signer's landings are the walks on the streams the exchanged slots hold.
* **The mean price.** `equalFibers_rateOutput`, `equalFibers_streamOf`: the first `256` bits of
  uniform slots are a uniform stream of hash outputs; `mean_price_honestLandings_le`: over any
  set of good tables with randomizer and digest slots, the sum of the prices of the signer's
  landings' disclosures, divided by the number of all tables with slots, is at most the coverage
  probability.

**What is not here.** The fraction of tables that are not good (the collisions among the digest
positions, with the hidden positions and with the randomizer positions, and the digest cells
holding `SK.prf`), the Jensen step from the mean price to the mean of its square root, and the
comparison of the honest and the lazy challengers at the level of the game, where the
adversary's choice of the signed messages and the root enter.

**Status.** This file states no security bound: it is a bijection of tables and its
bookkeeping. No theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open leanSphincs.Keccak (rate padFirst padBlock)

namespace leanSphincs.Quantum

/-! ## Equal fibers and means, continued -/

/-- An injective map is injective on the subtype of a finite set. -/
theorem injective_subtype_of_injective {A B : Type} {f : A → B} (hf : Function.Injective f)
    (S : Finset A) : Function.Injective fun a : {a // a ∈ S} ↦ f a.1 :=
  fun _ _ h ↦ Subtype.ext (hf h)

section fibers

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
  [DecidableEq C]

/-- The first projection of a product has equal fibers. -/
theorem equalFibers_prodFst (A B : Type*) [Fintype A] [DecidableEq A] [Fintype B] :
    EqualFibers (Prod.fst : A × B → A) (Fintype.card B) := by
  intro a
  rw [show (univ.filter fun p : A × B ↦ p.1 = a) = {a} ×ˢ univ by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]]
  rw [card_product, card_singleton, one_mul, card_univ]

/-- A bijection after a map with equal fibers keeps the fibers. -/
theorem EqualFibers.comp_equiv {f : A → B} {c : ℕ} (hf : EqualFibers f c) (e : B ≃ C) :
    EqualFibers (e ∘ f) c := by
  have h := hf.comp (EqualFibers.of_equiv e)
  rwa [mul_one] at h

/-- A bijection before a map with equal fibers keeps the fibers. -/
theorem EqualFibers.equiv_comp (e : C ≃ A) {f : A → B} {c : ℕ} (hf : EqualFibers f c) :
    EqualFibers (f ∘ e) c := by
  have h := (EqualFibers.of_equiv e).comp hf
  rwa [one_mul] at h

/-- Equal fibers, coordinate by coordinate over a finite type. -/
theorem EqualFibers.pi_fintype {J : Type*} [Fintype J] [DecidableEq J] {f : A → B} {c : ℕ}
    (hf : EqualFibers f c) :
    EqualFibers (fun q : J → A ↦ f ∘ q) (c ^ Fintype.card J) := by
  intro b
  have h : (univ.filter fun q : J → A ↦ f ∘ q = b) =
      Fintype.piFinset fun j ↦ univ.filter fun a ↦ f a = b j := by
    ext q
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff,
      Function.comp_apply]
  rw [h, Fintype.card_piFinset, prod_congr rfl fun j _ ↦ hf (b j), prod_const, card_univ]

/-- **A mean through a map with equal fibers is the mean**: the mean of `φ ∘ f` over `A` is the
mean of `φ` over `B`, so a bound on the latter bounds the former. (Stated over abstract types:
at the concrete types, rewriting the cardinalities would make Lean evaluate them.) -/
theorem mean_comp_le_of_equalFibers {f : A → B} {c : ℕ} (hf : EqualFibers f c) (hc : 0 < c)
    (φ : B → ℚ) {bound : ℚ} (h : (∑ b, φ b) / Fintype.card B ≤ bound) :
    (∑ a, φ (f a)) / Fintype.card A ≤ bound := by
  rw [hf.sum_comp, ← hf.card_mul, nsmul_eq_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (by exact_mod_cast hc.ne')]
  exact h

end fibers

/-- **A sum over a good set, through a bijection onto a product whose second factor carries the
value**: if on `G` the value `g` is `ψ` of the second coordinate of the image, and the mean of
`ψ` is at most `bound`, the sum of `g` over `G` is at most `bound` times the number of all
elements. (Over abstract types, for the reason above.) -/
theorem sum_le_mul_card_of_equiv {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty Z] (e : X ≃ Y × Z) (ψ : Z → ℚ) (hψ : ∀ z, 0 ≤ ψ z) {bound : ℚ}
    (h : (∑ z, ψ z) / Fintype.card Z ≤ bound) (G : Finset X) (g : X → ℚ)
    (hG : ∀ x ∈ G, g x = ψ (e x).2) :
    ∑ x ∈ G, g x ≤ bound * Fintype.card X := by
  rw [div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)] at h
  calc ∑ x ∈ G, g x = ∑ x ∈ G, ψ (e x).2 := sum_congr rfl hG
    _ ≤ ∑ x, ψ (e x).2 := sum_le_univ_sum_of_nonneg fun x ↦ hψ _
    _ = ∑ y : Y × Z, ψ y.2 := Equiv.sum_comp e fun y ↦ ψ y.2
    _ = ∑ _y : Y, ∑ z, ψ z := Fintype.sum_prod_type _
    _ = Fintype.card Y • ∑ z, ψ z := by rw [sum_const, card_univ]
    _ ≤ Fintype.card Y • (bound * Fintype.card Z) := nsmul_le_nsmul_right h _
    _ = bound * Fintype.card X := by
        rw [Fintype.card_congr e, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
        ring

theorem price_nonneg {I K F : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype F] [DecidableEq F] (S : Disclosures I K F) : 0 ≤ price S := by
  rw [price]
  positivity

variable [Params]

/-! ## The honest digest cells -/

/-- The randomness of the `i`-th attempt of a walk from `start`: `start + i`. -/
def attemptRandomness (start : Randomness) (i : Fin digestAttemptLimit) : Randomness :=
  start + BitVec.ofNat digestBits i.val

/-- **The position of a digest cell of the table**: the capacity its one round reads `rateKey`
at. -/
def digestPosition (θ : PrfTable) (message : Message) (randomness : Randomness) :
    CapacityBits :=
  roundCapacity θ.1.1.1 θ.1.1.2.1 ((decomposedTable θ.1.1).digestCell message randomness, 0)

/-- **The inner rate of a digest cell of the table**: what its round adds `rateKey` to. -/
def digestShift (θ : PrfTable) (message : Message) (randomness : Randomness) : RateBits :=
  roundRate θ.1.1.1 θ.1.1.2.1 ((decomposedTable θ.1.1).digestCell message randomness, 0)

/-- The honest digest output rate: the inner rate plus `rateKey` at the position. -/
theorem spongeOutput_digestCell (θ : PrfTable) (message : Message) (randomness : Randomness) :
    spongeOutput (spongePerm θ.1.1.1 θ.1.1.2.1)
        [(decomposedTable θ.1.1).digestCell message randomness] =
      digestShift θ message randomness + θ.1.1.1.rateKey (digestPosition θ message randomness) := by
  rw [spongeOutput_spongePerm_singleton, digestShift, digestPosition, roundRate_zero,
    roundCapacity_zero]
  rfl

/-- **The honest digest output of a message at a randomness**: the first `256` bits of the inner
rate plus `rateKey` at the position. -/
theorem digestOutput_eq_rateOutput (θ : PrfTable) (message : Message) (randomness : Randomness) :
    (decomposedTable θ.1.1).digestOutput message randomness =
      rateOutput hashOutputBits (by decide)
        (digestShift θ message randomness +
          θ.1.1.1.rateKey (digestPosition θ message randomness)) := by
  rw [SeededHashes.digestOutput, HonestTable.keccakValue_of_lt _ _
    (by rw [length_messageDigestInput, hashBytes_eq]; decide), decomposedTable_view,
    ← HonestTable.digestCell, spongeOutput_digestCell]

/-! ## The digest cells at a state -/

/-- **A state of the `SK.prf` stage with randomizer slots**: the data the digest positions are
read off (with the root). -/
abbrev DigestState : Type := PrfState × RandomizerSlots

/-- **The digest slots**: a fresh rate per signature and attempt, drawn uniformly; a digest
output is read off its first `256` bits, as off the output rate of its call. -/
abbrev DigestSlots : Type := Fin signatureLimit × Fin digestAttemptLimit → RateBits

namespace DigestState

variable (d : DigestState) (root : Digest)

/-- `R_0` of a message at a state: the first `n` bytes of its randomizer slot. -/
def walkStart (message : Message) : Randomness :=
  truncateHashBE (rateOutput hashOutputBits (by decide) (d.2 message))

/-- **The digest cell of the `i`-th attempt of a message at a state, at a root**: the padded
digest input at the attempt's randomness, the state's parameter and the root. -/
def digestCell (message : Message) (i : Fin digestAttemptLimit) : RateBits :=
  blockBits (padBlock padFirst (messageDigestInput (PrfState.parameter d.1) root message
    (attemptRandomness (d.walkStart message) i)))

/-- **The position of the cell**: `positionOf` at the state's `capacityKeyIn` of the cell. -/
def position (message : Message) (i : Fin digestAttemptLimit) : CapacityBits :=
  positionOf d.1.1.2.1 d.1.1.1.capacityKeyOut (d.digestCell root message i)
    (d.1.1.1.capacityKeyIn (d.digestCell root message i))

/-- **The inner rate of the cell**: what its round adds `rateKey` to. -/
def shift (message : Message) (i : Fin digestAttemptLimit) : RateBits :=
  (d.1.1.2.1 (d.digestCell root message i, d.1.1.1.capacityKeyIn (d.digestCell root message i))).1

/-- A state with another `rateKey`. -/
def withRateKey (rateKey : CapacityBits → RateBits) : DigestState :=
  (d.1.withRateKey rateKey, d.2)

theorem position_withRateKey (rateKey : CapacityBits → RateBits) (message : Message)
    (i : Fin digestAttemptLimit) :
    (d.withRateKey rateKey).position root message i = d.position root message i :=
  rfl

theorem shift_withRateKey (rateKey : CapacityBits → RateBits) (message : Message)
    (i : Fin digestAttemptLimit) :
    (d.withRateKey rateKey).shift root message i = d.shift root message i :=
  rfl

theorem withRateKey_withRateKey (rateKey rateKey' : CapacityBits → RateBits) :
    (d.withRateKey rateKey).withRateKey rateKey' = d.withRateKey rateKey' :=
  rfl

theorem withRateKey_rateKey : d.withRateKey d.1.1.1.rateKey = d :=
  rfl

theorem rateKey_withRateKey (rateKey : CapacityBits → RateBits) :
    (d.withRateKey rateKey).1.1.1.rateKey = rateKey :=
  rfl

end DigestState

/-! ## The exchange at the digest cells of the signed messages' attempts -/

/-- The label of an attempt: the `i`-th attempt of the `j`-th signed message. -/
abbrev AttemptLabel : Type := Fin signatureLimit × Fin digestAttemptLimit

/-- The position of a labelled attempt at a state. -/
def labelPosition (d : DigestState) (root : Digest) (messages : Fin signatureLimit → Message)
    (label : AttemptLabel) : CapacityBits :=
  d.position root (messages label.1) label.2

/-- The inner rate of a labelled attempt at a state. -/
def labelShift (d : DigestState) (root : Digest) (messages : Fin signatureLimit → Message)
    (label : AttemptLabel) : RateBits :=
  d.shift root (messages label.1) label.2

/-- **The digest exchange at a state, for the messages, at a root**: `rateKey` at the position
of each attempt of each message takes the attempt's slot, and the slot takes the honest digest
output rate (the inner rate plus the entry), when the positions are distinct; nothing moves
otherwise. -/
noncomputable def digestExchange (d : DigestState) (root : Digest)
    (messages : Fin signatureLimit → Message) :
    (CapacityBits → RateBits) × DigestSlots ≃ (CapacityBits → RateBits) × DigestSlots :=
  open scoped Classical in
  if hposition : Function.Injective (labelPosition d root messages) then
    exchangeWithin univ (labelPosition d root messages)
      (injective_subtype_of_injective hposition univ) (labelShift d root messages)
  else Equiv.refl _

section exchanged

variable (d : DigestState) (root : Digest) (messages : Fin signatureLimit → Message)
  (hposition : Function.Injective (labelPosition d root messages))
include hposition

theorem digestExchange_of_injective :
    digestExchange d root messages =
      exchangeWithin univ (labelPosition d root messages)
        (injective_subtype_of_injective hposition univ) (labelShift d root messages) := by
  rw [digestExchange, dite_eq_left hposition]

theorem digestExchange_fst_of_notMem (pair : (CapacityBits → RateBits) × DigestSlots)
    {capacity : CapacityBits}
    (hcapacity : ∀ label, labelPosition d root messages label ≠ capacity) :
    (digestExchange d root messages pair).1 capacity = pair.1 capacity := by
  rw [digestExchange_of_injective d root messages hposition,
    exchangeWithin_fst_of_notMem _ _ _ _ _ fun label _ ↦ hcapacity label]

theorem digestExchange_fst_position (pair : (CapacityBits → RateBits) × DigestSlots)
    (label : AttemptLabel) :
    (digestExchange d root messages pair).1 (labelPosition d root messages label) =
      pair.2 label := by
  rw [digestExchange_of_injective d root messages hposition,
    exchangeWithin_fst_position _ _ _ _ _ (mem_univ label)]

theorem digestExchange_snd (pair : (CapacityBits → RateBits) × DigestSlots) (label : AttemptLabel) :
    (digestExchange d root messages pair).2 label =
      labelShift d root messages label + pair.1 (labelPosition d root messages label) := by
  rw [digestExchange_of_injective d root messages hposition,
    exchangeWithin_snd_of_mem _ _ _ _ _ (mem_univ label)]

end exchanged

theorem digestExchange_withRateKey (d : DigestState) (rateKey : CapacityBits → RateBits)
    (root : Digest) (messages : Fin signatureLimit → Message) :
    digestExchange (d.withRateKey rateKey) root messages = digestExchange d root messages :=
  rfl

/-- **The digest reparametrization at a root, for the messages**: the exchange at the state's
positions, on its `rateKey` and the slots. A bijection for every root and every list of
messages. -/
noncomputable def digestReparam (root : Digest) (messages : Fin signatureLimit → Message) :
    DigestState × DigestSlots ≃ DigestState × DigestSlots where
  toFun pair :=
    (pair.1.withRateKey (digestExchange pair.1 root messages (pair.1.1.1.1.rateKey, pair.2)).1,
      (digestExchange pair.1 root messages (pair.1.1.1.1.rateKey, pair.2)).2)
  invFun pair :=
    (pair.1.withRateKey
        ((digestExchange pair.1 root messages).symm (pair.1.1.1.1.rateKey, pair.2)).1,
      ((digestExchange pair.1 root messages).symm (pair.1.1.1.1.rateKey, pair.2)).2)
  left_inv pair := by
    obtain ⟨d, slots⟩ := pair
    simp only [digestExchange_withRateKey, DigestState.withRateKey_withRateKey,
      DigestState.rateKey_withRateKey, Prod.mk.eta, Equiv.symm_apply_apply,
      DigestState.withRateKey_rateKey]
  right_inv pair := by
    obtain ⟨d, slots⟩ := pair
    simp only [digestExchange_withRateKey, DigestState.withRateKey_withRateKey,
      DigestState.rateKey_withRateKey, Prod.mk.eta, Equiv.apply_symm_apply,
      DigestState.withRateKey_rateKey]

/-! ## The exchanged digest slots of a table hold the honest digest outputs -/

section transfer

variable (θ : PrfTable) (rslots : RandomizerSlots) (m : Finset Message) (dslots : DigestSlots)
  (root : Digest) (messages : Fin signatureLimit → Message)

/-- **The randomized state** of a table with randomizer slots, for the messages of `m`: the
exchanged state of the randomizer exchange with its exchanged slots. -/
noncomputable def randomizedState : DigestState :=
  (exchangedState θ rslots m, exchangedSlots θ rslots m)

/-- **The exchanged digest state** of a table with randomizer slots and digest slots, for the
messages, at a root: the randomized state with `rateKey` exchanged at the positions of the
messages' attempts. -/
noncomputable def exchangedDigestState : DigestState :=
  (digestReparam root messages (randomizedState θ rslots m, dslots)).1

/-- **The exchanged digest slots**: the honest digest output rates of the messages' attempts. -/
noncomputable def exchangedDigestSlots : DigestSlots :=
  (digestReparam root messages (randomizedState θ rslots m, dslots)).2

theorem exchangedDigestState_eq :
    exchangedDigestState θ rslots m dslots root messages =
      (randomizedState θ rslots m).withRateKey
        (digestExchange (randomizedState θ rslots m) root messages
          ((randomizedState θ rslots m).1.1.1.rateKey, dslots)).1 :=
  rfl

theorem exchangedDigestSlots_eq :
    exchangedDigestSlots θ rslots m dslots root messages =
      (digestExchange (randomizedState θ rslots m) root messages
        ((randomizedState θ rslots m).1.1.1.rateKey, dslots)).2 :=
  rfl

/-- The honest digest cell of a labelled attempt: the cell of the `i`-th attempt of the `j`-th
message's walk from its honest `R_0`. -/
def honestDigestCell (label : AttemptLabel) : RateBits :=
  (decomposedTable θ.1.1).digestCell (messages label.1)
    (attemptRandomness ((decomposedTable θ.1.1).walkStart (messages label.1)) label.2)

/-- The honest position of a labelled attempt. -/
def honestDigestPosition (label : AttemptLabel) : CapacityBits :=
  roundCapacity θ.1.1.1 θ.1.1.2.1 (honestDigestCell θ messages label, 0)

/-- The honest inner rate of a labelled attempt. -/
def honestDigestShift (label : AttemptLabel) : RateBits :=
  roundRate θ.1.1.1 θ.1.1.2.1 (honestDigestCell θ messages label, 0)

theorem honestDigestPosition_eq (label : AttemptLabel) :
    honestDigestPosition θ messages label =
      digestPosition θ (messages label.1)
        (attemptRandomness ((decomposedTable θ.1.1).walkStart (messages label.1)) label.2) :=
  rfl

theorem honestDigestShift_eq (label : AttemptLabel) :
    honestDigestShift θ messages label =
      digestShift θ (messages label.1)
        (attemptRandomness ((decomposedTable θ.1.1).walkStart (messages label.1)) label.2) :=
  rfl

end transfer

/-- **A table is good for the randomizer exchange** of the messages of `m` at a root: the seed
stage is good, the randomizer positions of `m` are distinct and no hidden position, the messages
are in `m`, and the table's root is the root. These are the conditions of
`Quantum/RandomizerExchange.lean` under which the randomized state of the table reads off its
honest `R_0`, with the root the digest cells are formed at. -/
structure GoodRandomizerTable (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (θ : PrfTable) : Prop where
  seedStage : GoodSeedStage θ.1
  randomizer_injective :
    Function.Injective fun message : {message // message ∈ m} ↦ randomizerPosition θ message.1
  randomizer_notHidden : ∀ message ∈ m, NotHidden θ.1 (randomizerPosition θ message)
  mem : ∀ j, messages j ∈ m
  root_eq : (decomposedTable θ.1.1).root = root

/-- **A table is good for the digest exchange** of the messages at a root, relative to the
messages of `m` (those of the randomizer exchange): good for the randomizer exchange, and the
digest positions of the messages' attempts are pairwise distinct, no hidden position, no
randomizer position of `m`, and their cells hold not `SK.prf`. -/
structure GoodDigestTable (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (θ : PrfTable) : Prop
    extends GoodRandomizerTable m root messages θ where
  digest_injective : Function.Injective (honestDigestPosition θ messages)
  digest_notHidden : ∀ label, NotHidden θ.1 (honestDigestPosition θ messages label)
  digest_ne_randomizer : ∀ label, ∀ message ∈ m,
    randomizerPosition θ message ≠ honestDigestPosition θ messages label
  digest_notMem_prfKeyCells : ∀ label, honestDigestCell θ messages label ∉ prfKeyCells (tablePrf θ)

section transfer

variable (θ : PrfTable) (rslots : RandomizerSlots) (m : Finset Message) (dslots : DigestSlots)
  (root : Digest) (messages : Fin signatureLimit → Message)

/-- The parameter at the randomized state is the table's. -/
theorem randomizedState_parameter :
    PrfState.parameter (randomizedState θ rslots m).1 = (decomposedTable θ.1.1).parameter := by
  rw [show PrfState.parameter (randomizedState θ rslots m).1 = PrfState.parameter (prfReparam θ)
    from rfl, PrfState.parameter_prfReparam]

variable (hθ : GoodRandomizerTable m root messages θ)
include hθ

/-- **`R_0` at the randomized state is the honest one** for a message of `m`. -/
theorem randomizedState_walkStart {message : Message} (hmessage : message ∈ m) :
    (randomizedState θ rslots m).walkStart message =
      (decomposedTable θ.1.1).walkStart message := by
  rw [DigestState.walkStart, SeededHashes.walkStart]
  change truncateHashBE (rateOutput _ _ (exchangedSlots θ rslots m message)) = _
  rw [rateOutput_exchangedSlots_of_mem θ rslots m hθ.randomizer_injective hθ.seedStage hmessage
    (hθ.randomizer_notHidden message hmessage)]

/-- **The digest cell of a labelled attempt at the randomized state is the honest one.** -/
theorem randomizedState_digestCell (label : AttemptLabel) :
    (randomizedState θ rslots m).digestCell root (messages label.1) label.2 =
      honestDigestCell θ messages label := by
  rw [DigestState.digestCell, honestDigestCell, HonestTable.digestCell, randomizedState_parameter,
    randomizedState_walkStart θ rslots m root messages hθ (hθ.mem label.1), hθ.root_eq]

/-- **The position of a labelled attempt at the randomized state is the honest one**, when
its cell holds not `SK.prf`. -/
theorem randomizedState_position (label : AttemptLabel)
    (hcell : honestDigestCell θ messages label ∉ prfKeyCells (tablePrf θ)) :
    labelPosition (randomizedState θ rslots m) root messages label =
      honestDigestPosition θ messages label := by
  rw [labelPosition, DigestState.position, honestDigestPosition, roundCapacity_eq_positionOf,
    randomizedState_digestCell θ rslots m root messages hθ label]
  change positionOf (prfReparam θ).1.2.1 (prfReparam θ).1.1.capacityKeyOut _
    ((prfReparam θ).1.1.capacityKeyIn _) = _
  rw [prfReparam_inner, prfReparam_capacityKeyOut, prfReparam_capacityKeyIn_of_notMem θ hcell]

/-- **The inner rate of a labelled attempt at the randomized state is the honest one**, when
its cell holds not `SK.prf`. -/
theorem randomizedState_shift (label : AttemptLabel)
    (hcell : honestDigestCell θ messages label ∉ prfKeyCells (tablePrf θ)) :
    labelShift (randomizedState θ rslots m) root messages label =
      honestDigestShift θ messages label := by
  rw [labelShift, DigestState.shift, honestDigestShift, roundRate_zero,
    randomizedState_digestCell θ rslots m root messages hθ label]
  change ((prfReparam θ).1.2.1 (_, (prfReparam θ).1.1.capacityKeyIn _)).1 = _
  rw [prfReparam_inner, prfReparam_capacityKeyIn_of_notMem θ hcell]

end transfer

section transfer

variable (θ : PrfTable) (rslots : RandomizerSlots) (m : Finset Message) (dslots : DigestSlots)
  (root : Digest) (messages : Fin signatureLimit → Message)
  (hθ : GoodDigestTable m root messages θ)
include hθ

theorem labelPosition_randomizedState_injective :
    Function.Injective (labelPosition (randomizedState θ rslots m) root messages) := by
  rw [show labelPosition (randomizedState θ rslots m) root messages =
    honestDigestPosition θ messages from
    funext fun label ↦ randomizedState_position θ rslots m root messages
      hθ.toGoodRandomizerTable label (hθ.digest_notMem_prfKeyCells label)]
  exact hθ.digest_injective

/-- `rateKey` is unchanged off the honest digest positions of the messages' attempts. -/
theorem exchangedDigestState_rateKey_of_notMem {capacity : CapacityBits}
    (hcapacity : ∀ label, honestDigestPosition θ messages label ≠ capacity) :
    (exchangedDigestState θ rslots m dslots root messages).1.1.1.rateKey capacity =
      (exchangedState θ rslots m).1.1.rateKey capacity := by
  rw [exchangedDigestState_eq, DigestState.rateKey_withRateKey,
    digestExchange_fst_of_notMem _ _ _
      (labelPosition_randomizedState_injective θ rslots m root messages hθ) _ fun label ↦ by
        rw [randomizedState_position θ rslots m root messages hθ.toGoodRandomizerTable label
          (hθ.digest_notMem_prfKeyCells label)]
        exact hcapacity label]
  rfl

/-- **The exchanged digest slot of a labelled attempt holds its honest output rate**: the honest
inner rate plus the table's `rateKey` at the honest position. -/
theorem exchangedDigestSlots_eq_honest (label : AttemptLabel) :
    exchangedDigestSlots θ rslots m dslots root messages label =
      honestDigestShift θ messages label +
        θ.1.1.1.rateKey (honestDigestPosition θ messages label) := by
  rw [exchangedDigestSlots_eq,
    digestExchange_snd _ _ _ (labelPosition_randomizedState_injective θ rslots m root messages hθ),
    randomizedState_shift θ rslots m root messages hθ.toGoodRandomizerTable label
      (hθ.digest_notMem_prfKeyCells label),
    randomizedState_position θ rslots m root messages hθ.toGoodRandomizerTable label
      (hθ.digest_notMem_prfKeyCells label)]
  congr 1
  change (exchangedState θ rslots m).1.1.rateKey _ = _
  rw [exchangedState_rateKey_of_notMem θ rslots m hθ.randomizer_injective
    (hθ.digest_ne_randomizer label), prfReparam_rateKey,
    seedStage_rateKey_of_notMem hθ.seedStage (hθ.digest_notHidden label)]

/-- **The exchanged digest slot of a labelled attempt holds its honest digest output.** -/
theorem rateOutput_exchangedDigestSlots (label : AttemptLabel) :
    rateOutput hashOutputBits (by decide)
        (exchangedDigestSlots θ rslots m dslots root messages label) =
      (decomposedTable θ.1.1).digestOutput (messages label.1)
        (attemptRandomness ((decomposedTable θ.1.1).walkStart (messages label.1)) label.2) := by
  rw [exchangedDigestSlots_eq_honest θ rslots m dslots root messages hθ label,
    digestOutput_eq_rateOutput]
  rfl

end transfer

/-! ## The signer's landings as walks on the exchanged slots -/

/-- **The honest stream of a message's walk**: its digest outputs at the attempts from its
`R_0`. -/
def honestStream (L : SeededHashes) (messages : Fin signatureLimit → Message)
    (j : Fin signatureLimit) (i : Fin digestAttemptLimit) : HashOutput :=
  L.digestOutput (messages j) (attemptRandomness (L.walkStart (messages j)) i)

/-- **The signer's landings** of a list of messages: the first landing of each message's walk
on its honest stream, as a kept landing. -/
def honestLandings (L : SeededHashes) (messages : Fin signatureLimit → Message)
    (j : Fin signatureLimit) : Option (Landing (Fin (2 ^ subtreeHeight)) FTree FLeaf) :=
  walkValue attemptLanding (honestStream L messages j)

/-- The signer's landing of a message is the walk on its honest stream, with the randomness of
the landing attempt and the index embedded. -/
theorem landing_eq_honestStream (L : SeededHashes) (messages : Fin signatureLimit → Message)
    (j : Fin signatureLimit) :
    L.landing (messages j) =
      (walkLanding attemptLanding (honestStream L messages j)).map fun p ↦
        (attemptRandomness (L.walkStart (messages j)) p.1, keptIndex p.2.1) :=
  L.landing_eq (messages j)

/-- The stream a list of digest slots holds: the first `256` bits of each slot. -/
def streamOf (dslots : DigestSlots) (j : Fin signatureLimit) (i : Fin digestAttemptLimit) :
    HashOutput :=
  rateOutput hashOutputBits (by decide) (dslots (j, i))

/-- **On a good table, the honest streams of the messages are those the exchanged digest slots
hold.** -/
theorem honestStream_eq_of_good (θ : PrfTable) (rslots : RandomizerSlots) (m : Finset Message)
    (dslots : DigestSlots) (root : Digest) (messages : Fin signatureLimit → Message)
    (hθ : GoodDigestTable m root messages θ) :
    honestStream (decomposedTable θ.1.1).toSeededHashes messages =
      streamOf (exchangedDigestSlots θ rslots m dslots root messages) := by
  funext j i
  rw [streamOf, rateOutput_exchangedDigestSlots θ rslots m dslots root messages hθ (j, i)]
  rfl

/-! ## The mean price of the signer's landings over the good tables -/

/-- **The first `256` bits of a uniform rate are uniform**: every hash output is read off
`2^832` rates. -/
theorem equalFibers_rateOutput :
    EqualFibers (rateOutput hashOutputBits (by decide)) (Fintype.card PrfSuffix) := by
  have h : rateOutput hashOutputBits (by decide) =
      (bitsEquiv hashOutputBits).symm ∘ Prod.fst ∘ cellSplit := by
    funext rate
    rfl
  rw [h]
  exact ((equalFibers_prodFst (Fin hashOutputBits → ZMod 2) PrfSuffix).equiv_comp
    cellSplit).comp_equiv (bitsEquiv hashOutputBits).symm

/-- **The streams of uniform digest slots are uniform.** -/
theorem equalFibers_streamOf :
    EqualFibers streamOf (Fintype.card PrfSuffix ^ Fintype.card AttemptLabel) := by
  have h : streamOf = (Equiv.curry (Fin signatureLimit) (Fin digestAttemptLimit) HashOutput) ∘
      fun dslots : DigestSlots ↦ rateOutput hashOutputBits (by decide) ∘ dslots := by
    funext dslots j i
    rfl
  rw [h]
  exact (equalFibers_rateOutput.pi_fintype (J := AttemptLabel)).comp_equiv
    (Equiv.curry (Fin signatureLimit) (Fin digestAttemptLimit) HashOutput)

/-- **The mean price of the walks on the streams of uniform digest slots** is at most the
coverage probability. -/
theorem mean_price_streamOf_le :
    (∑ dslots : DigestSlots, price (keptDisclosures (disclosedSome fun j ↦
        walkValue attemptLanding (streamOf dslots j)))) / Fintype.card DigestSlots ≤
      coverageProbability :=
  mean_comp_le_of_equalFibers equalFibers_streamOf (pow_pos Fintype.card_pos _)
    (fun streams ↦ price (keptDisclosures (disclosedSome fun j ↦
      walkValue attemptLanding (streams j))))
    mean_price_signerWalks_le

/-- The states are a finite type (the instances of this and the next two declarations are given
explicitly, as in `Quantum/RandomizerExchange.lean`). -/
instance instFintypeDigestState : Fintype DigestState := instFintypeProd _ _

/-- The states with digest slots are a finite type. -/
instance instFintypeDigestStateSlots : Fintype (DigestState × DigestSlots) :=
  instFintypeProd _ _

/-- The tables with randomizer slots and digest slots are a finite type. -/
instance instFintypeTableSlots : Fintype ((PrfTable × RandomizerSlots) × DigestSlots) :=
  instFintypeProd _ _

/-- **The composed reparametrization**: the `SK.prf` stage, the randomizer exchange for the
messages of `m`, then the digest exchange for the messages at the root. -/
noncomputable def digestComposedReparam (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) :
    (PrfTable × RandomizerSlots) × DigestSlots ≃ DigestState × DigestSlots :=
  (Equiv.prodCongr
    ((Equiv.prodCongr prfReparam (Equiv.refl RandomizerSlots)).trans (randomizerReparam m))
    (Equiv.refl DigestSlots)).trans (digestReparam root messages)

theorem digestComposedReparam_apply (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) (x : (PrfTable × RandomizerSlots) × DigestSlots) :
    digestComposedReparam m root messages x =
      (exchangedDigestState x.1.1 x.1.2 m x.2 root messages,
        exchangedDigestSlots x.1.1 x.1.2 m x.2 root messages) :=
  rfl

/-- **The sum of the prices of the signer's landings over good tables**: over any set of tables
with randomizer slots and digest slots that are good for the digest exchange of the messages at
the root, the sum of the prices of the disclosures of the signer's landings, embedded in all
indices, is at most the coverage probability times the number of all tables with slots. -/
theorem sum_price_honestLandings_le (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message)
    (G : Finset ((PrfTable × RandomizerSlots) × DigestSlots))
    (hG : ∀ x ∈ G, GoodDigestTable m root messages x.1.1) :
    ∑ x ∈ G, price (keptDisclosures (disclosedSome
        (honestLandings (decomposedTable x.1.1.1.1).toSeededHashes messages))) ≤
      coverageProbability * Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) :=
  sum_le_mul_card_of_equiv (digestComposedReparam m root messages)
    (fun dslots ↦ price (keptDisclosures (disclosedSome fun j ↦
      walkValue attemptLanding (streamOf dslots j))))
    (fun _ ↦ price_nonneg _) mean_price_streamOf_le G _ fun x hx ↦ by
      rw [digestComposedReparam_apply]
      change price (keptDisclosures (disclosedSome fun j ↦ walkValue attemptLanding
        (honestStream (decomposedTable x.1.1.1.1).toSeededHashes messages j))) = _
      rw [honestStream_eq_of_good x.1.1 x.1.2 m x.2 root messages (hG x hx)]

/-- **The mean price of the signer's landings over the good tables**, the sum over any set of
good tables with slots divided by the number of all tables with slots, is at most the coverage
probability. -/
theorem mean_price_honestLandings_le (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message)
    (G : Finset ((PrfTable × RandomizerSlots) × DigestSlots))
    (hG : ∀ x ∈ G, GoodDigestTable m root messages x.1.1) :
    (∑ x ∈ G, price (keptDisclosures (disclosedSome
        (honestLandings (decomposedTable x.1.1.1.1).toSeededHashes messages)))) /
      Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) ≤ coverageProbability := by
  rw [div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
  exact sum_price_honestLandings_le m root messages G hG

end leanSphincs.Quantum

end
