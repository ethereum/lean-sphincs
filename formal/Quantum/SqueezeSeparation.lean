module

public import Quantum.HybridNumbers

@[expose] public section

/-!
# The separation of the squeeze slots

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 7 (a)): two of the three parts of
the separation condition `Separated` of `Quantum/HonestLogCells.lean`, the first part of the
admissibility condition. A squeeze slot is a slot of a squeeze round of an honest SHAKE256
call, whose input is a seed derivation: its address fields are a `KeygenDomain`'s, its
occurrence the first, its round at least one (`exists_keygenDomain_of_mem_squeezeSlots`). So
**no squeeze slot is a slot of a round of the pool** (`separated_slots`, for every coins: a
pool round has the fields of a `HashDomain` in range, which `domainOfFields` tells apart), and
the squeeze slots lie in the potential squeeze slots, a set of slots not depending on the coins
(`potentialSqueezeSlots`, at most `|KeygenDomain| · maxRounds` of them). **The squeeze cells of
distinct squeeze slots are distinct** unless two distinct rate coins at potential previous
slots agree (`squeezeCollides_of_not_injOn`), which happens for a `2^-rateBits` fraction of
the coins per pair (`card_filter_rateKey_eq_mul_le`, by the one-coordinate count of
`Quantum/HeadBadFraction.lean`), hence for at most a `(|KeygenDomain| · maxRounds)² /
2^rateBits` fraction in all (`card_filter_squeezeCollides_mul_le`), at most `2^-772` at
Keccak's sizes under the parameter admits (`fraction_squeezeCollides_le`). The third part,
that no squeeze cell is a `capacityKeyIn` cell of the pool, is not counted here (§7 item 7
(a)).

Status: no security theorem is proved here.
-/

open Finset
open scoped ENNReal
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

/-- A predicate forcing one value holds for at most one element. -/
theorem card_filter_le_one_of_forall_eq {α : Type} [Fintype α] [DecidableEq α] (c : α)
    (p : α → Prop) [DecidablePred p] (hp : ∀ x, p x → x = c) : #(univ.filter p) ≤ 1 := by
  refine (Finset.card_le_card (filter_subset_filter_of_imp univ p (fun x ↦ x = c) hp)).trans ?_
  rw [Finset.filter_eq']
  split_ifs <;> simp

open SufCma

variable [Params]

/-! ## The shape of a squeeze slot -/

/-- **A squeeze slot has the address fields of a `KeygenDomain`, the first occurrence and a
round at least one.** -/
theorem exists_keygenDomain_of_mem_squeezeSlots (seed : MasterSeed) (coins : Coins)
    {slot : CoinSlot} (h : slot ∈ squeezeSlots seed coins) :
    ∃ domain : KeygenDomain, slot.1 = keygenDomainFields domain ∧
      slot.2.2 = firstOccurrence ∧ 1 ≤ slot.2.1.val := by
  obtain ⟨call, hcall, k, _, hmax, rfl⟩ := (mem_squeezeSlots_iff seed coins slot).1 h
  obtain ⟨t, ht, hshake⟩ := List.mem_filterMap.1 hcall
  rcases t with input | call'
  · cases hshake
  · cases hshake
    obtain ⟨parameter, domain, hinput⟩ := exists_keygenHashInput_of_mem_queries coins seed ht
    refine ⟨domain, ?_, ?_, ?_⟩
    · show slotFields call.1 = keygenDomainFields domain
      rw [hinput, slotFields_keygenHashInput]
    · show occurrenceOf call.1 = firstOccurrence
      rw [hinput, occurrenceOf_keygenHashInput]
      rfl
    · show 1 ≤ absorbedCount call + k
      unfold absorbedCount
      rw [hinput, length_blocks_keygenHashInput]
      omega

/-- **No squeeze slot is a slot of a round of the pool**: the third part of `Separated`, at
every coins. -/
theorem separated_slots (seed : MasterSeed) (coins : Coins) :
    ∀ slot ∈ squeezeSlots seed coins, ∀ input ∈ honestPool (coinSeeded seed coins),
      ∀ round < (blocks padFirst input).length, ∀ h : round < maxRounds,
        coinIndexOf input round h ≠ slot := by
  intro slot hslot input hin round _ h heq
  obtain ⟨domain, hfields, _, _⟩ := exists_keygenDomain_of_mem_squeezeSlots seed coins hslot
  obtain ⟨domain', payload, hrange, _, rfl⟩ :=
    exists_tweakable_of_mem_honestPool (coinSeeded seed coins) hin
  have hslotFields : slotFields (tweakableHashInput _ domain' payload) = slot.1 :=
    congrArg Prod.fst heq
  rw [slotFields_tweakableHashInput, hfields] at hslotFields
  have := domainOfFields_hashDomainFields domain' hrange
  rw [hslotFields, domainOfFields_keygenDomainFields] at this
  cases this

/-! ## The potential squeeze slots -/

/-- **The potential squeeze slots**: the slots with the fields of a `KeygenDomain` at the first
occurrence, at any round; a set not depending on the coins. -/
noncomputable def potentialSqueezeSlots : Finset CoinSlot :=
  (univ : Finset (KeygenDomain × Fin maxRounds)).image fun p ↦
    (keygenDomainFields p.1, p.2, firstOccurrence)

theorem squeezeSlots_subset_potential (seed : MasterSeed) (coins : Coins) :
    squeezeSlots seed coins ⊆ potentialSqueezeSlots := by
  intro slot hslot
  obtain ⟨domain, hfields, hocc, _⟩ := exists_keygenDomain_of_mem_squeezeSlots seed coins hslot
  refine Finset.mem_image.2 ⟨(domain, slot.2.1), by simp, ?_⟩
  obtain ⟨fields, round, occurrence⟩ := slot
  simp only at hfields hocc
  rw [hfields, hocc]

theorem card_potentialSqueezeSlots_le :
    potentialSqueezeSlots.card ≤ Fintype.card KeygenDomain * maxRounds := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- The previous slots of distinct slots at rounds at least one, with the same fields and
occurrence, are distinct. -/
theorem prevSlot_injective_of_one_le {slot slot' : CoinSlot} (h : 1 ≤ slot.2.1.val)
    (h' : 1 ≤ slot'.2.1.val) (heq : prevSlot slot = prevSlot slot') : slot = slot' := by
  obtain ⟨fields, round, occurrence⟩ := slot
  obtain ⟨fields', round', occurrence'⟩ := slot'
  simp only [prevSlot, Prod.mk.injEq, Fin.mk.injEq] at heq
  obtain ⟨rfl, hround, rfl⟩ := heq
  simp only at h h'
  rw [Fin.ext (by omega : round.val = round'.val)]

/-! ## The collision of two rate coins -/

/-- **The rate coins at the previous slots of two potential squeeze slots collide.** -/
def SqueezeCollides (coins : Coins) : Prop :=
  ∃ s ∈ potentialSqueezeSlots, ∃ s' ∈ potentialSqueezeSlots, s ≠ s' ∧ 1 ≤ s.2.1.val ∧
    1 ≤ s'.2.1.val ∧ coins ⟨.rateKey, prevSlot s⟩ = coins ⟨.rateKey, prevSlot s'⟩

/-- **The squeeze cells of distinct squeeze slots are distinct unless two rate coins
collide.** -/
theorem squeezeCollides_of_not_injOn (seed : MasterSeed) (coins : Coins)
    (h : ¬ ∀ slot ∈ squeezeSlots seed coins, ∀ slot' ∈ squeezeSlots seed coins,
      squeezeCell coins slot = squeezeCell coins slot' → slot = slot') : SqueezeCollides coins := by
  push Not at h
  obtain ⟨slot, hslot, slot', hslot', heq, hne⟩ := h
  obtain ⟨_, _, _, hone⟩ := exists_keygenDomain_of_mem_squeezeSlots seed coins hslot
  obtain ⟨_, _, _, hone'⟩ := exists_keygenDomain_of_mem_squeezeSlots seed coins hslot'
  exact ⟨slot, squeezeSlots_subset_potential seed coins hslot, slot',
    squeezeSlots_subset_potential seed coins hslot', hne, hone, hone', heq⟩

open scoped Classical in
/-- **Two distinct rate coins agree for a `2^-rateBits` fraction of the coins.** -/
theorem card_filter_rateKey_eq_mul_le {s s' : CoinSlot} (hne : s ≠ s') :
    #(univ.filter fun coins : Coins ↦ coins ⟨.rateKey, s⟩ = coins ⟨.rateKey, s'⟩) *
      2 ^ rateBits ≤ Fintype.card Coins := by
  have hname : (⟨.rateKey, s'⟩ : CoinName) ≠ ⟨.rateKey, s⟩ := fun h ↦
    hne (eq_of_heq (Sigma.mk.inj_iff.1 h).2).symm
  have h := card_filter_and_mul_le_update (Slot := CoinName)
    (Value := fun name ↦ SpongeKind.Val name.1) ⟨.rateKey, s⟩ (fun _ ↦ True)
    (fun coins ↦ coins ⟨.rateKey, s⟩ = coins ⟨.rateKey, s'⟩) (fun _ _ ↦ Iff.rfl) 1
    (fun coins _ ↦ card_filter_le_one_of_forall_eq (coins ⟨.rateKey, s'⟩) _ fun v hv ↦ by
      simpa only [Function.update_self, Function.update_of_ne hname] using hv)
  rw [card_val_rateKey] at h
  simp only [true_and, Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.card_univ,
    mul_one] at h
  exact h

open scoped Classical in
/-- **The coins at which two rate coins at potential previous slots collide**: at most a
`(|KeygenDomain| · maxRounds)² / 2^rateBits` fraction. -/
theorem card_filter_squeezeCollides_mul_le :
    #(univ.filter SqueezeCollides) * 2 ^ rateBits ≤
      (Fintype.card KeygenDomain * maxRounds) ^ 2 * Fintype.card Coins := by
  calc #(univ.filter SqueezeCollides) * 2 ^ rateBits
      ≤ (∑ p ∈ potentialSqueezeSlots ×ˢ potentialSqueezeSlots,
          #(univ.filter fun coins : Coins ↦ p.1 ≠ p.2 ∧ 1 ≤ p.1.2.1.val ∧ 1 ≤ p.2.2.1.val ∧
            coins ⟨.rateKey, prevSlot p.1⟩ = coins ⟨.rateKey, prevSlot p.2⟩)) *
          2 ^ rateBits := by
        refine Nat.mul_le_mul_right _ (@card_filter_exists_le Coins _ (Classical.decEq _)
          (CoinSlot × CoinSlot) (potentialSqueezeSlots ×ˢ potentialSqueezeSlots)
          (fun p coins ↦ p.1 ≠ p.2 ∧ 1 ≤ p.1.2.1.val ∧ 1 ≤ p.2.2.1.val ∧
            coins ⟨.rateKey, prevSlot p.1⟩ = coins ⟨.rateKey, prevSlot p.2⟩) inferInstance
          SqueezeCollides inferInstance fun coins hcoins ↦ ?_)
        obtain ⟨s, hs, s', hs', hne, hone, hone', heq⟩ := hcoins
        exact ⟨(s, s'), Finset.mem_product.2 ⟨hs, hs'⟩, hne, hone, hone', heq⟩
    _ = ∑ p ∈ potentialSqueezeSlots ×ˢ potentialSqueezeSlots,
          #(univ.filter fun coins : Coins ↦ p.1 ≠ p.2 ∧ 1 ≤ p.1.2.1.val ∧ 1 ≤ p.2.2.1.val ∧
            coins ⟨.rateKey, prevSlot p.1⟩ = coins ⟨.rateKey, prevSlot p.2⟩) * 2 ^ rateBits :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _p ∈ potentialSqueezeSlots ×ˢ potentialSqueezeSlots, Fintype.card Coins := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        by_cases hp : p.1 ≠ p.2 ∧ 1 ≤ p.1.2.1.val ∧ 1 ≤ p.2.2.1.val
        · obtain ⟨hne, hone, hone'⟩ := hp
          refine (Nat.mul_le_mul_right _ (Finset.card_le_card (filter_subset_filter_of_imp univ _
            (fun coins : Coins ↦ coins ⟨.rateKey, prevSlot p.1⟩ = coins ⟨.rateKey, prevSlot p.2⟩)
            fun coins h ↦ h.2.2.2))).trans
            (card_filter_rateKey_eq_mul_le fun h ↦ hne (prevSlot_injective_of_one_le hone hone' h))
        · refine le_of_eq_of_le ?_ (Nat.zero_le _)
          rw [card_filter_eq_zero_of_forall _ fun coins h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩, zero_mul]
    _ = potentialSqueezeSlots.card ^ 2 * Fintype.card Coins := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product, ← sq]
    _ ≤ (Fintype.card KeygenDomain * maxRounds) ^ 2 * Fintype.card Coins :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card_potentialSqueezeSlots_le 2)

/-! ## The numbers -/

/-- The seed derivations' domains number at most `2^69` under the parameter admits. -/
theorem card_keygenDomain_le : Fintype.card KeygenDomain ≤ 2 ^ 69 := by
  rw [card_keygenDomain_eq]
  have h3 : 2 ^ maxLayerHeight ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) maxLayerHeight_le_32
  calc numLayers * (2 ^ totalHeight * 2 ^ maxLayerHeight) + (2 ^ totalHeight * forsTrees + (1 + 1))
      ≤ 6 * (2 ^ 34 * 2 ^ 32) + (2 ^ 34 * 2 ^ 6 + (1 + 1)) :=
        Nat.add_le_add (Nat.mul_le_mul numLayers_le_six (Nat.mul_le_mul two_pow_totalHeight_le h3))
          (Nat.add_le_add_right (Nat.mul_le_mul two_pow_totalHeight_le forsTrees_le_two_pow) _)
    _ ≤ 2 ^ 69 := by norm_num

/-- The rounds number at most `2^89` under the parameter admits. -/
theorem maxRounds_le : maxRounds ≤ 2 ^ 89 := by
  calc maxRounds = honestRoundBound + 1 := rfl
    _ ≤ 2 ^ 88 + 1 := Nat.add_le_add_right honestRoundBound_le _
    _ ≤ 2 ^ 89 := by norm_num

open scoped Classical in
/-- **The collision fraction at Keccak's sizes**: at most `2^-772`. -/
theorem fraction_squeezeCollides_le :
    (#(univ.filter SqueezeCollides) : ℝ≥0∞) ≤ Fintype.card Coins * ((2 : ℝ≥0∞) ^ 772)⁻¹ := by
  have hKD : (Fintype.card KeygenDomain * maxRounds) ^ 2 ≤ 2 ^ 316 := by
    calc (Fintype.card KeygenDomain * maxRounds) ^ 2
        ≤ (2 ^ 69 * 2 ^ 89) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul card_keygenDomain_le maxRounds_le) 2
      _ = 2 ^ 316 := by rw [← pow_add, ← pow_mul]
  have h : (#(univ.filter SqueezeCollides) : ℝ≥0∞) * 2 ^ rateBits ≤
      2 ^ 316 * Fintype.card Coins := by
    have h := (Nat.cast_le (α := ℝ≥0∞)).2
      (card_filter_squeezeCollides_mul_le.trans (Nat.mul_le_mul_right _ hKD))
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [rateBits_eq] at h
  calc (#(univ.filter SqueezeCollides) : ℝ≥0∞)
      = #(univ.filter SqueezeCollides) * 2 ^ (772 + 316) * ((2 : ℝ≥0∞) ^ (772 + 316))⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero)
          (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), mul_one]
    _ ≤ 2 ^ 316 * Fintype.card Coins * ((2 : ℝ≥0∞) ^ (772 + 316))⁻¹ := mul_le_mul' h le_rfl
    _ = Fintype.card Coins * (((2 : ℝ≥0∞) ^ (772 + 316))⁻¹ * 2 ^ 316) := by
        rw [mul_comm ((2 : ℝ≥0∞) ^ 316) (Fintype.card Coins : ℝ≥0∞), mul_assoc,
          mul_comm ((2 : ℝ≥0∞) ^ 316)]
    _ = Fintype.card Coins * ((2 : ℝ≥0∞) ^ 772)⁻¹ := by rw [two_pow_inv_mul]

end leanSphincs.Quantum

end
