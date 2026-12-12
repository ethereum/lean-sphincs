module

public import Quantum.SqueezeCellsFraction
public import Quantum.AdmissibleHybrid

@[expose] public section

/-!
# The collisions of the cells of the honest rounds

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 7 (a)), towards the fraction of
the coins that are not clean. Clean coins have an ideal history whose cells are distinct
(`idealHistory_cells_nodup`); the converse (an ideal history with distinct cells and the
honest occurrences in sequence is the path of the honest calls) is the bridge still to be
written, and this file counts the collisions it leaves. The three cells of an honest round are
explicit in the coins (`cells_of_mem_idealRecords`): the `capacityKeyIn` cell is the rate
entering the round (`rateEntering`, the rate coin of the round before shifted by the block), the
`capacityKeyOut` cell is the rate the inner permutation leaves at the rate entering and the
round's `capacityKeyIn` coin, and the `rateKey` cell is the round's `capacityKeyOut` coin. Under
distinct indices, two records of the ideal history with one cell are two distinct honest
rounds with equal cells of one kind (`CellCollision`, `cellCollision_of_not_nodup`). The
`capacityKeyOut` coins of two distinct honest slots agree for a `2^-capacityBits` fraction per
pair (`card_filter_keyOutCollision_mul_le`); the rates the permutation leaves at two distinct
honest rounds agree, under the fibre condition `GoodHonestFibers K`, for a `K / 2^capacityBits`
fraction per pair (`card_filter_permCollision_mul_le`, by resetting the round's `capacityKeyIn`
coin, which nothing reads); both are `honestRoundBound² K / 2^512` in all
(`card_filter_cellCollision_le`). The collisions of the rates entering (the `capacityKeyIn`
cells: head blocks, shifted unread coins of the Keccak-256 rounds, and the read coins of the
squeeze rounds) are left as the event `RateCollision`, to be counted with
`Quantum/FreshReads.lean` and the resets of `Quantum/HeadBadFraction.lean`.

Status: no security theorem is proved here.
-/

open Finset OracleComp OracleSpec
open scoped ENNReal
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

/-- A function into a finite set of targets, each hit at most `K` times, lands in a set of
`n` targets at most `n · K` times. -/
theorem card_filter_mem_le_of_forall {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (S : Finset β) (K : ℕ) (h : ∀ y, #(univ.filter fun v ↦ f v = y) ≤ K) :
    #(univ.filter fun v ↦ f v ∈ S) ≤ S.card * K := by
  have hsub : univ.filter (fun v ↦ f v ∈ S) ⊆
      S.biUnion fun y ↦ univ.filter fun v ↦ f v = y := by
    intro v hv
    rw [Finset.mem_filter] at hv
    refine Finset.mem_biUnion.2 ⟨f v, hv.2, ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ y ∈ S, #(univ.filter fun v ↦ f v = y) ≤ ∑ _y ∈ S, K := Finset.sum_le_sum fun y _ ↦ h y
    _ = S.card * K := by rw [Finset.sum_const, smul_eq_mul]

open SufCma

variable [Params]

/-! ## The cells of an honest round -/

omit [Params] in
/-- The cardinality of the capacity values. -/
theorem card_val_capacityKeyIn : Fintype.card (SpongeKind.Val .capacityKeyIn) = 2 ^ capacityBits :=
  (Fintype.card_congr (Equiv.refl _)).trans card_capacityBits

omit [Params] in
theorem card_val_capacityKeyOut :
    Fintype.card (SpongeKind.Val .capacityKeyOut) = 2 ^ capacityBits :=
  (Fintype.card_congr (Equiv.refl _)).trans card_capacityBits

omit [Params] in
theorem add_add_neg_cancel {G : Type} [AddCommGroup G] (a b : G) : a + (b + -a) = b := by abel

/-- **The rate the inner permutation leaves at an honest round**: at the rate entering and the
round's `capacityKeyIn` coin. -/
def permRate (π : Equiv.Perm SpongeState) (coins : Coins) (tr : SchemeHashSpec.Domain × ℕ)
    (h : tr.2 < maxRounds) : RateBits :=
  (π (rateEntering coins tr, coins ⟨.capacityKeyIn, coinIndexOf (inputOf' tr.1) tr.2 h⟩)).1

/-- **The three cells of an ideal record** of an honest query: at the record's round `i`, the
`capacityKeyIn` cell is the rate entering, the `capacityKeyOut` cell the rate the permutation
leaves, the `rateKey` cell the round's `capacityKeyOut` coin; the record's index is the round's
slot. -/
theorem cells_of_mem_idealRecords (π : Equiv.Perm SpongeState) (coins : Coins)
    (t : SchemeHashSpec.Domain) (hle : idealRoundCount t ≤ maxRounds)
    {record : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    (h : record ∈ idealRecords π coins t) :
    ∃ i < idealRoundCount t, ∃ hr : i < maxRounds,
      (record.1.index = ⟨.capacityKeyIn, coinIndexOf (inputOf' t) i hr⟩ ∧
          record.1.cell = ⟨.capacityKeyIn, rateEntering coins (t, i)⟩) ∨
        (record.1.index = ⟨.capacityKeyOut, coinIndexOf (inputOf' t) i hr⟩ ∧
          record.1.cell = ⟨.capacityKeyOut, permRate π coins (t, i) hr⟩) ∨
        (record.1.index = ⟨.rateKey, coinIndexOf (inputOf' t) i hr⟩ ∧
          record.1.cell = ⟨.rateKey, coins ⟨.capacityKeyOut, coinIndexOf (inputOf' t) i hr⟩⟩) := by
  obtain ⟨i, hi, hr, hmem⟩ := (mem_idealRecords_iff π coins t hle record).1 h
  rw [length_blocksOf] at hi
  refine ⟨i, hi, hr, ?_⟩
  have hblock : (blocksOf t)[i]'(by rw [length_blocksOf]; exact hi) = (blocksOf t).getD i 0 :=
    (List.getD_eq_getElem _ _ _).symm
  have hrate : (stateBefore coins (inputOf' t) 0 0 i).1 + (blocksOf t)[i]'(by
      rw [length_blocksOf]; exact hi) = rateEntering coins (t, i) := by
    rw [hblock]
    rfl
  rw [idealRound_eq] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, by simp only [keyInRecord, Visit.cell, hrate]⟩
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    simp only [keyOutRecord, permutedState, Visit.cell, permRate, add_add_neg_cancel, hrate]
  · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    simp only [rateKeyRecord, Visit.cell, add_add_neg_cancel]

/-! ## The collisions -/

/-- **A collision of the cells of two distinct honest rounds**: equal rates entering, equal
rates the permutation leaves, or equal `capacityKeyOut` coins. -/
def CellCollision (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) : Prop :=
  ∃ tr ∈ queryRounds seed coins, ∃ tr' ∈ queryRounds seed coins, ∃ h : tr.2 < maxRounds,
    ∃ h' : tr'.2 < maxRounds,
      coinIndexOf (inputOf' tr.1) tr.2 h ≠ coinIndexOf (inputOf' tr'.1) tr'.2 h' ∧
        (rateEntering coins tr = rateEntering coins tr' ∨
          permRate π coins tr h = permRate π coins tr' h' ∨
          coins ⟨.capacityKeyOut, coinIndexOf (inputOf' tr.1) tr.2 h⟩ =
            coins ⟨.capacityKeyOut, coinIndexOf (inputOf' tr'.1) tr'.2 h'⟩)

/-- A record of the ideal history is a record of an honest query. -/
theorem exists_query_of_mem_idealHistory {π : Equiv.Perm SpongeState} {seed : MasterSeed}
    {coins : Coins} {record : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    (h : record ∈ idealHistory π seed coins) :
    ∃ t ∈ queries (coinHashes coins) (honestCallsOf seed), record ∈ idealRecords π coins t :=
  List.mem_flatMap.1 h

/-- **Under distinct indices, an ideal history whose cells repeat has a collision.** -/
theorem cellCollision_of_not_nodup (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (coins : Coins) (hnodup : IndicesNodup seed coins)
    (h : ¬ (History.cells (idealHistory π seed coins)).Nodup) : CellCollision π seed coins := by
  have hind : (idealHistory π seed coins).indices.Nodup := by
    rw [indices_idealHistory_eq]
    exact hnodup
  unfold History.cells at h
  unfold History.indices at hind
  rw [List.nodup_iff_injective_getElem] at h hind
  unfold Function.Injective at h
  push Not at h
  obtain ⟨p, q, hpq, hne⟩ := h
  simp only [List.getElem_map] at hpq
  have hpos : p ≠ q := fun heq ↦ hne (by
    have := congrArg (fun i : Fin _ ↦ i.val) heq
    exact Fin.ext (by simpa [List.length_map] using this))
  have hp : p.val < (idealHistory π seed coins).length := by
    simpa [List.length_map] using p.isLt
  have hq : q.val < (idealHistory π seed coins).length := by
    simpa [List.length_map] using q.isLt
  have hidx : (idealHistory π seed coins)[p.val].1.index ≠
      (idealHistory π seed coins)[q.val].1.index :=
    fun heq ↦ hpos (by
      have := @hind ⟨p.val, by simpa [List.length_map] using hp⟩
        ⟨q.val, by simpa [List.length_map] using hq⟩ (by simpa using heq)
      exact Fin.ext (by simpa using congrArg Fin.val this))
  obtain ⟨t, ht, hrec⟩ := exists_query_of_mem_idealHistory (List.getElem_mem hp)
  obtain ⟨t', ht', hrec'⟩ := exists_query_of_mem_idealHistory (List.getElem_mem hq)
  obtain ⟨i, hi, hr, hcase⟩ := cells_of_mem_idealRecords π coins t
    (idealRoundCount_le_maxRounds π seed coins ht) hrec
  obtain ⟨i', hi', hr', hcase'⟩ := cells_of_mem_idealRecords π coins t'
    (idealRoundCount_le_maxRounds π seed coins ht') hrec'
  refine ⟨(t, i), (mem_queryRounds_iff seed coins t i).2 ⟨ht, hi⟩, (t', i'),
    (mem_queryRounds_iff seed coins t' i').2 ⟨ht', hi'⟩, hr, hr', ?_⟩
  rcases hcase with ⟨hind₁, hcell₁⟩ | ⟨hind₁, hcell₁⟩ | ⟨hind₁, hcell₁⟩ <;>
    rcases hcase' with ⟨hind₂, hcell₂⟩ | ⟨hind₂, hcell₂⟩ | ⟨hind₂, hcell₂⟩ <;>
    rw [hcell₁, hcell₂] at hpq <;> rw [hind₁, hind₂] at hidx <;>
    first
    | exact absurd (Sigma.mk.inj_iff.1 hpq).1 (by decide)
    | refine ⟨fun heq ↦ hidx (by rw [heq]), ?_⟩
      first
      | exact Or.inl (eq_of_heq (Sigma.mk.inj_iff.1 hpq).2)
      | exact Or.inr (Or.inl (eq_of_heq (Sigma.mk.inj_iff.1 hpq).2))
      | exact Or.inr (Or.inr (eq_of_heq (Sigma.mk.inj_iff.1 hpq).2))

/-! ## The three kinds of collision -/

/-- **A collision of the rates entering two distinct honest rounds.** -/
def RateCollision (seed : MasterSeed) (coins : Coins) : Prop :=
  ∃ tr ∈ queryRounds seed coins, ∃ tr' ∈ queryRounds seed coins, ∃ h : tr.2 < maxRounds,
    ∃ h' : tr'.2 < maxRounds,
      coinIndexOf (inputOf' tr.1) tr.2 h ≠ coinIndexOf (inputOf' tr'.1) tr'.2 h' ∧
        rateEntering coins tr = rateEntering coins tr'

/-- **A collision of the rates the permutation leaves at two distinct honest rounds.** -/
def PermCollision (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) : Prop :=
  ∃ tr ∈ queryRounds seed coins, ∃ tr' ∈ queryRounds seed coins, ∃ h : tr.2 < maxRounds,
    ∃ h' : tr'.2 < maxRounds,
      coinIndexOf (inputOf' tr.1) tr.2 h ≠ coinIndexOf (inputOf' tr'.1) tr'.2 h' ∧
        permRate π coins tr h = permRate π coins tr' h'

/-- **A collision of the `capacityKeyOut` coins of two distinct honest slots.** -/
def KeyOutCollision (seed : MasterSeed) (coins : Coins) : Prop :=
  ∃ s ∈ honestSlots seed coins, ∃ s' ∈ honestSlots seed coins, s ≠ s' ∧
    coins ⟨.capacityKeyOut, s⟩ = coins ⟨.capacityKeyOut, s'⟩

/-- The slot of an honest round is an honest slot. -/
theorem mem_honestSlots_of_mem_queryRounds {seed : MasterSeed} {coins : Coins}
    {tr : SchemeHashSpec.Domain × ℕ} (h : tr ∈ queryRounds seed coins) (hmax : tr.2 < maxRounds) :
    coinIndexOf (inputOf' tr.1) tr.2 hmax ∈ honestSlots seed coins := by
  obtain ⟨t, r⟩ := tr
  obtain ⟨ht, hr⟩ := (mem_queryRounds_iff seed coins t r).1 h
  exact (mem_honestSlots_iff seed coins _).2 ⟨t, ht, r, hr, hmax, rfl⟩

theorem cellCollision_imp {π : Equiv.Perm SpongeState} {seed : MasterSeed} {coins : Coins}
    (h : CellCollision π seed coins) :
    RateCollision seed coins ∨ PermCollision π seed coins ∨ KeyOutCollision seed coins := by
  obtain ⟨tr, htr, tr', htr', h₁, h₂, hne, hrate | hperm | hout⟩ := h
  · exact Or.inl ⟨tr, htr, tr', htr', h₁, h₂, hne, hrate⟩
  · exact Or.inr (Or.inl ⟨tr, htr, tr', htr', h₁, h₂, hne, hperm⟩)
  · exact Or.inr (Or.inr ⟨_, mem_honestSlots_of_mem_queryRounds htr h₁, _,
      mem_honestSlots_of_mem_queryRounds htr' h₂, hne, hout⟩)

/-! ## The `capacityKeyOut` coins -/

theorem setKeyOut_capacityKeyOut_self (coins : Coins) (s : CoinSlot) (v : CapacityBits) :
    setKeyOut coins s v ⟨.capacityKeyOut, s⟩ = v :=
  Function.update_self _ _ _

theorem setKeyOut_capacityKeyOut_of_ne (coins : Coins) (s : CoinSlot) (v : CapacityBits)
    {s' : CoinSlot} (h : s' ≠ s) :
    setKeyOut coins s v ⟨.capacityKeyOut, s'⟩ = coins ⟨.capacityKeyOut, s'⟩ :=
  Function.update_of_ne (by simp [h]) _ _

open scoped Classical in
/-- **Two distinct honest slots have equal `capacityKeyOut` coins for at most a
`honestRoundBound² / 2^capacityBits` fraction of the coins.** -/
theorem card_filter_keyOutCollision_mul_le (seed : MasterSeed) :
    #(univ.filter fun coins : Coins ↦ KeyOutCollision seed coins) * 2 ^ capacityBits ≤
      Fintype.card Coins * honestRoundBound ^ 2 := by
  have hslot : ∀ s : CoinSlot,
      #(univ.filter fun coins : Coins ↦ s ∈ honestSlots seed coins ∧
        ∃ s' ∈ honestSlots seed coins, s' ≠ s ∧
          coins ⟨.capacityKeyOut, s⟩ = coins ⟨.capacityKeyOut, s'⟩) * 2 ^ capacityBits ≤
      #(univ.filter fun coins : Coins ↦ s ∈ honestSlots seed coins) * honestRoundBound := by
    intro s
    have h := card_filter_and_mul_le_update (Slot := CoinName)
      (Value := fun name ↦ SpongeKind.Val name.1) ⟨.capacityKeyOut, s⟩
      (fun coins ↦ s ∈ honestSlots seed coins)
      (fun coins ↦ ∃ s' ∈ honestSlots seed coins, s' ≠ s ∧
        coins ⟨.capacityKeyOut, s⟩ = coins ⟨.capacityKeyOut, s'⟩)
      (fun coins v ↦ by rw [show Function.update coins ⟨.capacityKeyOut, s⟩ v = setKeyOut coins s v
        from rfl, honestSlots_setKeyOut]) honestRoundBound (fun coins _ ↦ ?_)
    · rwa [card_val_capacityKeyOut] at h
    · refine (Finset.card_le_card (filter_subset_filter_of_imp univ _ (fun v : CapacityBits ↦
        v ∈ (honestSlots seed coins).image fun s' ↦ coins ⟨.capacityKeyOut, s'⟩)
        fun v hv ↦ ?_)).trans ?_
      · obtain ⟨s', hs', hne, heq⟩ := hv
        rw [show Function.update coins ⟨.capacityKeyOut, s⟩ v = setKeyOut coins s v from rfl,
          honestSlots_setKeyOut] at hs'
        rw [show Function.update coins ⟨.capacityKeyOut, s⟩ v = setKeyOut coins s v from rfl,
          setKeyOut_capacityKeyOut_self, setKeyOut_capacityKeyOut_of_ne coins s v hne] at heq
        exact Finset.mem_image.2 ⟨s', hs', heq.symm⟩
      · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Finset.card_image_le.trans (card_honestSlots_le seed coins)
  calc #(univ.filter fun coins : Coins ↦ KeyOutCollision seed coins) * 2 ^ capacityBits
      ≤ (∑ s : CoinSlot, #(univ.filter fun coins : Coins ↦ s ∈ honestSlots seed coins ∧
          ∃ s' ∈ honestSlots seed coins, s' ≠ s ∧
            coins ⟨.capacityKeyOut, s⟩ = coins ⟨.capacityKeyOut, s'⟩)) * 2 ^ capacityBits :=
        Nat.mul_le_mul_right _ (@card_filter_exists_le Coins _ (Classical.decEq _) CoinSlot univ
          (fun s coins ↦ s ∈ honestSlots seed coins ∧ ∃ s' ∈ honestSlots seed coins, s' ≠ s ∧
            coins ⟨.capacityKeyOut, s⟩ = coins ⟨.capacityKeyOut, s'⟩) inferInstance
          (fun coins ↦ KeyOutCollision seed coins) inferInstance fun coins hcoins ↦ by
            obtain ⟨s, hs, s', hs', hne, heq⟩ := hcoins
            exact ⟨s, by simp, hs, s', hs', hne.symm, heq⟩)
    _ = ∑ s : CoinSlot, #(univ.filter fun coins : Coins ↦ s ∈ honestSlots seed coins ∧
          ∃ s' ∈ honestSlots seed coins, s' ≠ s ∧
            coins ⟨.capacityKeyOut, s⟩ = coins ⟨.capacityKeyOut, s'⟩) * 2 ^ capacityBits :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ s : CoinSlot, #(univ.filter fun coins : Coins ↦ s ∈ honestSlots seed coins) *
          honestRoundBound := Finset.sum_le_sum fun s _ ↦ hslot s
    _ = (∑ coins : Coins, #(univ.filter fun s : CoinSlot ↦ s ∈ honestSlots seed coins)) *
          honestRoundBound := by
        rw [← Finset.sum_mul]
        refine congrArg (· * honestRoundBound) ?_
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ (∑ _coins : Coins, honestRoundBound) * honestRoundBound := by
        refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun coins _ ↦ ?_)
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact card_honestSlots_le seed coins
    _ = Fintype.card Coins * honestRoundBound ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, sq, mul_assoc]

/-! ## The rates the permutation leaves -/

/-- **The rates the permutation leaves at the honest rounds**, as a finite set. -/
noncomputable def permRates (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) :
    Finset RateBits :=
  (queryRounds seed coins).toFinset.image fun tr ↦
    if h : tr.2 < maxRounds then permRate π coins tr h else 0

theorem card_permRates_le (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) :
    (permRates π seed coins).card ≤ honestRoundBound :=
  Finset.card_image_le.trans
    ((List.toFinset_card_le _).trans (length_queryRounds_le seed coins))

theorem permRate_mem_permRates (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
    {tr : SchemeHashSpec.Domain × ℕ} (htr : tr ∈ queryRounds seed coins) (h : tr.2 < maxRounds) :
    permRate π coins tr h ∈ permRates π seed coins :=
  Finset.mem_image.2 ⟨tr, List.mem_toFinset.2 htr, by rw [dite_eq_left h]⟩

/-- **The rates the permutation leaves at a given slot's round and at the other rounds are
invariant under a change of the slot's `capacityKeyIn` coin, except through that coin.** -/
theorem permRate_setKeyIn (π : Equiv.Perm SpongeState) (coins : Coins) (s : CoinSlot)
    (v : CapacityBits) (tr : SchemeHashSpec.Domain × ℕ) (h : tr.2 < maxRounds) :
    permRate π (setKeyIn coins s v) tr h =
      (π (rateEntering coins tr, setKeyIn coins s v ⟨.capacityKeyIn,
        coinIndexOf (inputOf' tr.1) tr.2 h⟩)).1 := by
  unfold permRate
  rw [rateEntering_setKeyIn]

/-- The honest-round condition at a slot: distinct indices, good fibres, an honest slot. -/
def FibreSlot (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) (K : ℕ)
    (s : CoinSlot) : Prop :=
  IndicesNodup seed coins ∧ GoodHonestFibers π seed coins K ∧ s ∈ honestSlots seed coins

theorem fibreSlot_setKeyIn_iff (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
    (K : ℕ) (s : CoinSlot) (v : CapacityBits) :
    FibreSlot π seed (setKeyIn coins s v) K s ↔ FibreSlot π seed coins K s := by
  unfold FibreSlot
  rw [indicesNodup_setKeyIn_iff, goodHonestFibers_setKeyIn_iff, honestSlots_setKeyIn]

/-- **The permutation-rate collision at a slot**: the slot's round and another honest round
with equal rates the permutation leaves. -/
def PermHit (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) (s : CoinSlot) :
    Prop :=
  ∃ tr ∈ queryRounds seed coins, ∃ h : tr.2 < maxRounds, coinIndexOf (inputOf' tr.1) tr.2 h = s ∧
    ∃ tr' ∈ queryRounds seed coins, ∃ h' : tr'.2 < maxRounds,
      coinIndexOf (inputOf' tr'.1) tr'.2 h' ≠ s ∧ permRate π coins tr h = permRate π coins tr' h'

open scoped Classical in
/-- **At a slot under the fibre condition, the permutation-rate collision holds for at most
`honestRoundBound · K` values of the slot's `capacityKeyIn` coin.** -/
theorem card_filter_permHit_le {π : Equiv.Perm SpongeState} {seed : MasterSeed} {coins : Coins}
    {K : ℕ} {s : CoinSlot} (h : FibreSlot π seed coins K s) :
    #(univ.filter fun v : CapacityBits ↦ PermHit π seed (setKeyIn coins s v) s) ≤
      honestRoundBound * K := by
  obtain ⟨hnodup, hfibres, _⟩ := h
  by_cases hex : ∃ tr₀ ∈ queryRounds seed coins, ∃ h₀ : tr₀.2 < maxRounds,
      coinIndexOf (inputOf' tr₀.1) tr₀.2 h₀ = s
  · obtain ⟨tr₀, htr₀, h₀, hs₀⟩ := hex
    refine (Finset.card_le_card (filter_subset_filter_of_imp univ _ (fun v : CapacityBits ↦
      (π (rateEntering coins tr₀, v)).1 ∈ permRates π seed coins) fun v hv ↦ ?_)).trans ?_
    · obtain ⟨tr, htr, h, hs, tr', htr', h', hne, heq⟩ := hv
      rw [queryRounds_setKeyIn] at htr htr'
      obtain ⟨t, r⟩ := tr
      obtain ⟨t₀, r₀⟩ := tr₀
      obtain ⟨ht, hr⟩ := (mem_queryRounds_iff seed coins t r).1 htr
      obtain ⟨ht₀, hr₀⟩ := (mem_queryRounds_iff seed coins t₀ r₀).1 htr₀
      obtain ⟨rfl, rfl⟩ := round_eq_of_coinIndexOf_eq hnodup ht ht₀ hr hr₀ (hs.trans hs₀.symm)
      rw [permRate_setKeyIn, permRate_setKeyIn, hs, setKeyIn_capacityKeyIn_self,
        setKeyIn_capacityKeyIn_of_ne coins s v hne] at heq
      rw [heq]
      exact permRate_mem_permRates π seed coins htr' h'
    · refine (card_filter_mem_le_of_forall _ _ K fun y ↦ hfibres.1 tr₀ htr₀ y).trans ?_
      exact Nat.mul_le_mul_right _ (card_permRates_le π seed coins)
  · refine le_of_eq_of_le ?_ (Nat.zero_le _)
    refine card_filter_eq_zero_of_forall _ fun v hv ↦ ?_
    obtain ⟨tr, htr, h, hs, _⟩ := hv
    rw [queryRounds_setKeyIn] at htr
    exact hex ⟨tr, htr, h, hs⟩

open scoped Classical in
/-- **Two distinct honest rounds have equal rates the permutation leaves, under distinct
indices and the fibre condition, for at most a `honestRoundBound² K / 2^capacityBits` fraction
of the coins.** -/
theorem card_filter_permCollision_mul_le (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (K : ℕ) :
    #(univ.filter fun coins : Coins ↦ IndicesNodup seed coins ∧ GoodHonestFibers π seed coins K ∧
        PermCollision π seed coins) * 2 ^ capacityBits ≤
      Fintype.card Coins * (honestRoundBound ^ 2 * K) := by
  have hslot : ∀ s : CoinSlot,
      #(univ.filter fun coins : Coins ↦ FibreSlot π seed coins K s ∧ PermHit π seed coins s) *
        2 ^ capacityBits ≤
      #(univ.filter fun coins : Coins ↦ FibreSlot π seed coins K s) * (honestRoundBound * K) := by
    intro s
    have h := card_filter_and_mul_le_update (Slot := CoinName)
      (Value := fun name ↦ SpongeKind.Val name.1) ⟨.capacityKeyIn, s⟩
      (fun coins ↦ FibreSlot π seed coins K s) (fun coins ↦ PermHit π seed coins s)
      (fun coins v ↦ fibreSlot_setKeyIn_iff π seed coins K s v) (honestRoundBound * K)
      (fun coins hU ↦ card_filter_permHit_le hU)
    rwa [card_val_capacityKeyIn] at h
  calc #(univ.filter fun coins : Coins ↦ IndicesNodup seed coins ∧
          GoodHonestFibers π seed coins K ∧ PermCollision π seed coins) * 2 ^ capacityBits
      ≤ (∑ s : CoinSlot, #(univ.filter fun coins : Coins ↦
          FibreSlot π seed coins K s ∧ PermHit π seed coins s)) * 2 ^ capacityBits :=
        Nat.mul_le_mul_right _ (@card_filter_exists_le Coins _ (Classical.decEq _) CoinSlot univ
          (fun s coins ↦ FibreSlot π seed coins K s ∧ PermHit π seed coins s) inferInstance
          (fun coins ↦ IndicesNodup seed coins ∧ GoodHonestFibers π seed coins K ∧
            PermCollision π seed coins) inferInstance fun coins hcoins ↦ by
            obtain ⟨hnodup, hfibres, tr, htr, tr', htr', h, h', hne, heq⟩ := hcoins
            exact ⟨_, by simp, ⟨hnodup, hfibres, mem_honestSlots_of_mem_queryRounds htr h⟩,
              tr, htr, h, rfl, tr', htr', h', hne.symm, heq⟩)
    _ = ∑ s : CoinSlot, #(univ.filter fun coins : Coins ↦
          FibreSlot π seed coins K s ∧ PermHit π seed coins s) * 2 ^ capacityBits :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ s : CoinSlot, #(univ.filter fun coins : Coins ↦ FibreSlot π seed coins K s) *
          (honestRoundBound * K) := Finset.sum_le_sum fun s _ ↦ hslot s
    _ = (∑ coins : Coins, #(univ.filter fun s : CoinSlot ↦ FibreSlot π seed coins K s)) *
          (honestRoundBound * K) := by
        rw [← Finset.sum_mul]
        refine congrArg (· * (honestRoundBound * K)) ?_
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ (∑ _coins : Coins, honestRoundBound) * (honestRoundBound * K) := by
        refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun coins _ ↦ ?_)
        refine (Finset.card_le_card (filter_subset_filter_of_imp univ _
          (fun s ↦ s ∈ honestSlots seed coins) fun s hs ↦ hs.2.2)).trans ?_
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact card_honestSlots_le seed coins
    _ = Fintype.card Coins * (honestRoundBound ^ 2 * K) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, sq]
        ring

/-! ## The collisions, counted but for the rates entering -/

open scoped Classical in
/-- **The coins with distinct indices and good fibres whose ideal history repeats a cell**: at
most the coins with a collision of the rates entering, plus a `honestRoundBound² (K + 1) /
2^capacityBits` fraction. -/
theorem card_filter_not_cellsNodup_le (π : Equiv.Perm SpongeState) (seed : MasterSeed) (K : ℕ) :
    (#(univ.filter fun coins : Coins ↦ IndicesNodup seed coins ∧
        GoodHonestFibers π seed coins K ∧
        ¬ (History.cells (idealHistory π seed coins)).Nodup) : ℝ≥0∞) ≤
      #(univ.filter fun coins : Coins ↦ IndicesNodup seed coins ∧ RateCollision seed coins) +
        Fintype.card Coins * ((honestRoundBound ^ 2 * (K + 1) : ℕ) *
          ((2 : ℝ≥0∞) ^ capacityBits)⁻¹) := by
  have h3 := @card_filter_le_add_three Coins _ (Classical.decEq _)
    (fun coins ↦ IndicesNodup seed coins ∧ GoodHonestFibers π seed coins K ∧
      ¬ (History.cells (idealHistory π seed coins)).Nodup)
    (fun coins ↦ IndicesNodup seed coins ∧ RateCollision seed coins)
    (fun coins ↦ IndicesNodup seed coins ∧ GoodHonestFibers π seed coins K ∧
      PermCollision π seed coins)
    (fun coins ↦ KeyOutCollision seed coins) inferInstance inferInstance inferInstance
    inferInstance fun coins ⟨hnodup, hfibres, hcells⟩ ↦ by
      rcases cellCollision_imp (cellCollision_of_not_nodup π seed coins hnodup hcells) with
        h | h | h
      · exact Or.inl ⟨hnodup, h⟩
      · exact Or.inr (Or.inl ⟨hnodup, hfibres, h⟩)
      · exact Or.inr (Or.inr h)
  have h3' := (Nat.cast_le (α := ℝ≥0∞)).2 h3
  rw [Nat.cast_add, Nat.cast_add] at h3'
  have hB' := (Nat.cast_le (α := ℝ≥0∞)).2 (card_filter_permCollision_mul_le π seed K)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hB'
  have hB := le_mul_inv_of_mul_le hB'
  have hC' := (Nat.cast_le (α := ℝ≥0∞)).2 (card_filter_keyOutCollision_mul_le seed)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hC'
  have hC := le_mul_inv_of_mul_le hC'
  refine h3'.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add hB hC).trans (le_of_eq ?_))
  push_cast
  ring

end leanSphincs.Quantum

end
