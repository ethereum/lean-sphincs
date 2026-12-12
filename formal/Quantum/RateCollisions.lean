module

public import Quantum.RateCells

@[expose] public section

/-!
# The collisions of the rates entering

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 7 (a)): the event `RateCollision`
of `Quantum/CellCollisions.lean` counted. Two distinct honest rounds with one rate entering are,
under distinct indices, never two head cells (`slot_eq_of_head_eq`, `Quantum/RateCells.lean`);
if one of them is a later round of a Keccak-256 query, its rate coin is read by no answer and
determined by the other cell (`UnreadHit`, reset by `Quantum/HeadBadFraction.lean`'s count:
`honestRoundBound² / 2^rateBits`); otherwise one of them is a later round of a seed derivation
whose rate coin is fresh at the derivation's query (`Quantum/FreshReads.lean`), and the other
cell is a cell of a query up to that one (a function of the queries up to it and of the other
coins), the head cell of the key derivation, or a head cell of a later query, which carries the
parameter (`FreshHit`, `freshHit_or_unreadHit_of_rateCollision`): `honestRoundBound ·
(honestRoundBound + 1) / 2^rateBits + honestRoundBound / 2^(8 · hashBytes)`
(`card_filter_rateCollision_le`). With the two counted kinds, **the coins with distinct indices
and good fibres whose ideal history repeats a cell are at most a `honestRoundBound² (K + 1) /
2^capacityBits + (2 honestRoundBound² + honestRoundBound) / 2^rateBits + honestRoundBound /
2^(8 · hashBytes)` fraction** (`fraction_not_cellsNodup_le`).

Status: no security theorem is proved here.
-/

open Finset OracleComp OracleSpec
open scoped ENNReal
open leanSphincs.Keccak (padFirst shakePadFirst padBlock)

namespace leanSphincs.Quantum

/-! ## Prefixes of lists -/

section prefixes

variable {α : Type} {l l' : List α} {j : ℕ}

theorem lt_length_of_take_succ_eq (h : l'.take (j + 1) = l.take (j + 1)) (hj : j < l.length) :
    j < l'.length := by
  have := congrArg List.length h
  rw [List.length_take, List.length_take] at this
  omega

theorem getElem_eq_of_take_succ_eq (h : l'.take (j + 1) = l.take (j + 1)) (hj : j < l.length)
    (hj' : j < l'.length) : l'[j] = l[j] := by
  have := congrArg (fun l ↦ l[j]?) h
  simp only [List.getElem?_take_of_lt (Nat.lt_succ_self j), List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hj'] at this
  exact Option.some.inj this

theorem take_eq_of_take_succ_eq (h : l'.take (j + 1) = l.take (j + 1)) :
    l'.take j = l.take j := by
  have := congrArg (List.take j) h
  rwa [List.take_take, List.take_take, min_eq_left (Nat.le_succ j)] at this

end prefixes

open SufCma

variable [Params]

/-! ## The honest rounds under a reset -/

/-- The rate entering round `0` does not change with any coin. -/
theorem rateEntering_zero_setRateKey (coins : Coins) (s : CoinSlot) (v : RateBits)
    (t : SchemeHashSpec.Domain) :
    rateEntering (setRateKey coins s v) (t, 0) = rateEntering coins (t, 0) := by
  rw [rateEntering_zero, rateEntering_zero]

/-- The rate entering a later round does not change with the rate coin of a slot other than
the round before's. -/
theorem rateEntering_succ_setRateKey (coins : Coins) (s : CoinSlot) (v : RateBits)
    (t : SchemeHashSpec.Domain) (i : ℕ) (h : i < maxRounds)
    (hne : coinIndexOf (inputOf' t) i h ≠ s) :
    rateEntering (setRateKey coins s v) (t, i + 1) = rateEntering coins (t, i + 1) := by
  rw [rateEntering_succ _ _ _ h, rateEntering_succ _ _ _ h, setRateKey_rateKey_of_ne coins s v hne]

/-- The rates entering the honest rounds, as a finite set. -/
noncomputable def rateEnterings (seed : MasterSeed) (coins : Coins) : Finset RateBits :=
  (queryRounds seed coins).toFinset.image (rateEntering coins)

theorem card_rateEnterings_le (seed : MasterSeed) (coins : Coins) :
    (rateEnterings seed coins).card ≤ honestRoundBound :=
  Finset.card_image_le.trans
    ((List.toFinset_card_le _).trans (length_queryRounds_le seed coins))

/-! ## The honest SHAKE256 calls with their parameter -/

/-- **An honest SHAKE256 call is a seed derivation at the parameter, or the key derivation.** -/
theorem keygenHashInput_of_mem_queries (coins : Coins) (seed : MasterSeed) {input : HashInput}
    {read : ShakeRead} (h : (.inr (input, read) : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed)) :
    (∃ domain : KeygenDomain,
        input = keygenHashInput (coinSeeded seed coins).parameter domain seed) ∨
      input = keygenHashInput keyTag .keys seed := by
  by_cases hkeys : (.inr (input, read) : SchemeHashSpec.Domain) =
      .inr (keygenHashInput keyTag .keys seed, .keys)
  · exact Or.inr (Prod.mk.inj (Sum.inr.inj hkeys)).1
  · have hshape := (coinSeeded seed coins).shaped_honestCallsOf_of_ne (m := ∅) h hkeys
    cases hshape with
    | derivation read' domain _ _ => exact Or.inl ⟨domain, rfl⟩

/-- The head cell of the key derivation. -/
def keysHead (seed : MasterSeed) : RateBits :=
  blockBits (padBlock shakePadFirst (keygenHashInput keyTag .keys seed))

/-- **The head cell of an honest query carries the parameter or is the key derivation's.** -/
theorem head_carries_or_keys (coins : Coins) (seed : MasterSeed) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed)) :
    CarriesParameter (coinSeeded seed coins).parameter ((blocksOf t).getD 0 0) ∨
      (blocksOf t).getD 0 0 = keysHead seed := by
  rcases t with input | ⟨input, read⟩
  · obtain ⟨domain, payload, _, _, rfl⟩ := exists_tweakable_of_mem_honestPool
      (coinSeeded seed coins) (List.mem_filterMap.2 ⟨_, ht, rfl⟩)
    refine Or.inl ?_
    obtain ⟨rest, hrest⟩ := blocks_eq_headBlock_cons (tweakableHashInput _ domain payload)
    show CarriesParameter _ ((blocks padFirst _).getD 0 0)
    rw [hrest, List.getD_cons_zero]
    exact carriesParameter_headBlock _ _ _
  · rcases keygenHashInput_of_mem_queries coins seed ht with ⟨domain, rfl⟩ | rfl
    · rw [blocksOf_inr_getD_zero]
      exact Or.inl (carriesParameter_shakeHead _ _ _)
    · rw [blocksOf_inr_getD_zero]
      exact Or.inr rfl

/-! ## The prefix condition at a query -/

/-- **A slot of a query at position `j` has fields and occurrence no earlier query has**, under
distinct indices. -/
theorem prefix_cond_of_nodup {seed : MasterSeed} {coins : Coins} (hnodup : IndicesNodup seed coins)
    {j : ℕ} (hj : j < (queries (coinHashes coins) (honestCallsOf seed)).length)
    (a : CoinSlot) (hfields : a.1 = slotFields (inputOf' (queries (coinHashes coins)
      (honestCallsOf seed))[j])) (hocc : a.2.2 = occurrenceOf (inputOf'
      (queries (coinHashes coins) (honestCallsOf seed))[j])) :
    ∀ t ∈ (queries (coinHashes coins) (honestCallsOf seed)).take j,
      slotFields (inputOf' t) ≠ a.1 ∨ occurrenceOf (inputOf' t) ≠ a.2.2 := by
  intro t ht
  by_contra hcontra
  push Not at hcontra
  obtain ⟨hf, ho⟩ := hcontra
  have ht' := List.mem_of_mem_take ht
  have heq := query_eq_of_fields_eq hnodup ht' (List.getElem_mem hj) (hf.trans hfields)
    (ho.trans hocc)
  obtain ⟨j', hj', hgetj⟩ := List.mem_take_iff_getElem.1 ht
  have hnodup' := queries_nodup_of_indicesNodup hnodup
  have : j' = j := hnodup'.getElem_inj_iff.1 (hgetj.trans heq)
  omega

/-! ## The events -/

/-- **A collision at an unread coin**: the rate entering a later round of a Keccak-256 query
whose rate coin is at the slot equals the rate entering another honest round. -/
def UnreadHit (seed : MasterSeed) (coins : Coins) (a : CoinSlot) : Prop :=
  ∃ input : HashInput, (.inl input : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed) ∧
    ∃ i, i + 1 < idealRoundCount (.inl input) ∧ ∃ hmax : i < maxRounds,
      coinIndexOf input i hmax = a ∧ ∃ tr' ∈ queryRounds seed coins, tr' ≠ (.inl input, i + 1) ∧
        rateEntering coins (.inl input, i + 1) = rateEntering coins tr'

/-- The honest rounds of the queries up to the `j`-th. -/
noncomputable def prefixRounds (seed : MasterSeed) (coins : Coins) (j : ℕ) :
    Finset (SchemeHashSpec.Domain × ℕ) :=
  (((queries (coinHashes coins) (honestCallsOf seed)).take (j + 1)).flatMap fun t ↦
    (List.range (idealRoundCount t)).map fun i ↦ (t, i)).toFinset

theorem mem_prefixRounds_iff (seed : MasterSeed) (coins : Coins) (j : ℕ)
    (tr : SchemeHashSpec.Domain × ℕ) :
    tr ∈ prefixRounds seed coins j ↔
      tr.1 ∈ (queries (coinHashes coins) (honestCallsOf seed)).take (j + 1) ∧
        tr.2 < idealRoundCount tr.1 := by
  obtain ⟨t, i⟩ := tr
  simp only [prefixRounds, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨t', ht', i', hi', rfl, rfl⟩
    exact ⟨ht', hi'⟩
  · rintro ⟨ht, hi⟩
    exact ⟨t, ht, i, hi, rfl, rfl⟩

theorem prefixRounds_subset (seed : MasterSeed) (coins : Coins) (j : ℕ) :
    prefixRounds seed coins j ⊆ (queryRounds seed coins).toFinset := by
  intro tr htr
  obtain ⟨t, i⟩ := tr
  obtain ⟨ht, hi⟩ := (mem_prefixRounds_iff seed coins j (t, i)).1 htr
  exact List.mem_toFinset.2 ((mem_queryRounds_iff seed coins t i).2 ⟨List.mem_of_mem_take ht, hi⟩)

/-- **A collision at a fresh coin**: the rate entering a later round of a derivation at position
`j`, whose rate coin is at the slot, equals the rate entering a round of a query up to the
`j`-th, or the rate coin is the key derivation's head cell, or carries the parameter. -/
def FreshHit (seed : MasterSeed) (coins : Coins) (a : CoinSlot) : Prop :=
  (∃ j, ∃ hj : j < (queries (coinHashes coins) (honestCallsOf seed)).length,
    (∃ (input : HashInput) (read : ShakeRead),
      (queries (coinHashes coins) (honestCallsOf seed))[j] = .inr (input, read) ∧
      ∃ i, i + 1 < idealRoundCount (.inr (input, read)) ∧ ∃ hmax : i < maxRounds,
        coinIndexOf input i hmax = a ∧
        (∃ tr' ∈ prefixRounds seed coins j, tr' ≠ (.inr (input, read), i + 1) ∧
          rateEntering coins (.inr (input, read), i + 1) = rateEntering coins tr')) ∧
    (∀ t ∈ (queries (coinHashes coins) (honestCallsOf seed)).take j,
      slotFields (inputOf' t) ≠ a.1 ∨ occurrenceOf (inputOf' t) ≠ a.2.2)) ∨
  coins ⟨.rateKey, a⟩ = keysHead seed ∨
  CarriesParameter (coinSeeded seed coins).parameter (coins ⟨.rateKey, a⟩)

/-! ## The count at an unread coin -/

open scoped Classical in
/-- **At a pool slot no answer reads, the rate entering the next round equals another round's
for at most `honestRoundBound` values of the coin.** -/
theorem card_filter_unreadHit_le {seed : MasterSeed} {coins : Coins} {a : CoinSlot}
    (h : PoolUnread seed coins a) :
    #(univ.filter fun v : RateBits ↦ UnreadHit seed (setRateKey coins a v) a) ≤
      honestRoundBound := by
  obtain ⟨hnodup, _, hunread⟩ := h
  by_cases hex : ∃ input : HashInput, (.inl input : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed) ∧
      ∃ i, i + 1 < idealRoundCount (.inl input) ∧ ∃ hmax : i < maxRounds,
        coinIndexOf input i hmax = a
  · obtain ⟨input₀, ht₀, i₀, hi₀, hmax₀, hs₀⟩ := hex
    refine (Finset.card_le_card (filter_subset_filter_of_imp univ _ (fun v : RateBits ↦
      v ∈ (rateEnterings seed coins).image fun c ↦ c - (blocksOf (.inl input₀)).getD (i₀ + 1) 0)
      fun v hv ↦ ?_)).trans ?_
    · obtain ⟨input, ht, i, hi, hmax, hs, tr', htr', hne, heq⟩ := hv
      rw [queries_coinHashes_setRateKey hunread] at ht
      rw [queryRounds_setRateKey seed coins a hunread] at htr'
      obtain ⟨heq', rfl⟩ := round_eq_of_coinIndexOf_eq hnodup ht ht₀
        (show i < idealRoundCount (.inl input) by omega)
        (show i₀ < idealRoundCount (.inl input₀) by omega) (hs.trans hs₀.symm)
      cases heq'
      rw [rateEntering_succ _ _ _ hmax] at heq
      simp only [inputOf'] at heq
      rw [hs, setRateKey_self] at heq
      have hother : rateEntering (setRateKey coins a v) tr' = rateEntering coins tr' := by
        obtain ⟨t', i'⟩ := tr'
        cases i' with
        | zero => exact rateEntering_zero_setRateKey coins a v t'
        | succ k' =>
          obtain ⟨ht', hi'⟩ := (mem_queryRounds_iff seed coins t' (k' + 1)).1 htr'
          have hmax' : k' < maxRounds :=
            lt_of_lt_of_le (by omega) (idealRoundCount_le_maxRounds 1 seed coins ht')
          refine rateEntering_succ_setRateKey coins a v t' k' hmax' fun hk ↦ hne ?_
          obtain ⟨rfl, rfl⟩ := round_eq_of_coinIndexOf_eq hnodup ht' ht (by omega)
            (by omega) (hk.trans hs.symm)
          rfl
      rw [hother] at heq
      refine Finset.mem_image.2 ⟨rateEntering coins tr', Finset.mem_image.2
        ⟨tr', List.mem_toFinset.2 htr', rfl⟩, ?_⟩
      exact (eq_sub_of_add_eq heq).symm
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.card_image_le.trans (card_rateEnterings_le seed coins)
  · refine le_of_eq_of_le ?_ (Nat.zero_le _)
    refine card_filter_eq_zero_of_forall _ fun v hv ↦ ?_
    obtain ⟨input, ht, i, hi, hmax, hs, _⟩ := hv
    rw [queries_coinHashes_setRateKey hunread] at ht
    exact hex ⟨input, ht, i, hi, hmax, hs⟩

open scoped Classical in
/-- **The coins at which an unread coin collides**: at most a `honestRoundBound² / 2^rateBits`
fraction. -/
theorem card_filter_unreadHit_mul_le (seed : MasterSeed) :
    #(univ.filter fun coins : Coins ↦ ∃ a, PoolUnread seed coins a ∧ UnreadHit seed coins a) *
      2 ^ rateBits ≤ Fintype.card Coins * honestRoundBound ^ 2 := by
  have hslot : ∀ a : CoinSlot,
      #(univ.filter fun coins : Coins ↦ PoolUnread seed coins a ∧ UnreadHit seed coins a) *
        2 ^ rateBits ≤ #(univ.filter fun coins : Coins ↦ PoolUnread seed coins a) *
          honestRoundBound := by
    intro a
    have h := card_filter_and_mul_le_update (Slot := CoinName)
      (Value := fun name ↦ SpongeKind.Val name.1) ⟨.rateKey, a⟩
      (fun coins ↦ PoolUnread seed coins a) (fun coins ↦ UnreadHit seed coins a)
      (fun coins v ↦ poolUnread_setRateKey_iff seed coins a v) honestRoundBound
      (fun coins hU ↦ card_filter_unreadHit_le hU)
    rwa [card_val_rateKey] at h
  calc #(univ.filter fun coins : Coins ↦ ∃ a, PoolUnread seed coins a ∧ UnreadHit seed coins a) *
        2 ^ rateBits
      ≤ (∑ a : CoinSlot, #(univ.filter fun coins : Coins ↦
          PoolUnread seed coins a ∧ UnreadHit seed coins a)) * 2 ^ rateBits :=
        Nat.mul_le_mul_right _ (@card_filter_exists_le Coins _ (Classical.decEq _) CoinSlot univ
          (fun a coins ↦ PoolUnread seed coins a ∧ UnreadHit seed coins a) inferInstance
          (fun coins ↦ ∃ a, PoolUnread seed coins a ∧ UnreadHit seed coins a) inferInstance
          fun coins hcoins ↦ by
            obtain ⟨a, ha⟩ := hcoins
            exact ⟨a, by simp, ha⟩)
    _ = ∑ a : CoinSlot, #(univ.filter fun coins : Coins ↦
          PoolUnread seed coins a ∧ UnreadHit seed coins a) * 2 ^ rateBits :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ a : CoinSlot, #(univ.filter fun coins : Coins ↦ PoolUnread seed coins a) *
          honestRoundBound := Finset.sum_le_sum fun a _ ↦ hslot a
    _ = (∑ coins : Coins, #(univ.filter fun a : CoinSlot ↦ PoolUnread seed coins a)) *
          honestRoundBound := by
        rw [← Finset.sum_mul]
        refine congrArg (· * honestRoundBound) ?_
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ (∑ _coins : Coins, honestRoundBound) * honestRoundBound := by
        refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun coins _ ↦ ?_)
        refine (Finset.card_le_card (filter_subset_filter_of_imp univ _
          (fun a ↦ a ∈ honestSlots seed coins) fun a ha ↦ ha.2.1)).trans ?_
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact card_honestSlots_le seed coins
    _ = Fintype.card Coins * honestRoundBound ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, sq, mul_assoc]

/-! ## The count at a fresh coin -/

/-- The position of a slot's query is determined: two positions whose queries hold the slot's
fields and occurrence and whose earlier queries do not are one position. -/
theorem position_unique (seed : MasterSeed) (coins : Coins) (a : CoinSlot) {j j' : ℕ}
    (hj : j < (queries (coinHashes coins) (honestCallsOf seed)).length)
    (hj' : j' < (queries (coinHashes coins) (honestCallsOf seed)).length)
    (hmem : a ∈ querySlots (queries (coinHashes coins) (honestCallsOf seed))[j])
    (hmem' : a ∈ querySlots (queries (coinHashes coins) (honestCallsOf seed))[j'])
    (hprefix : ∀ t ∈ (queries (coinHashes coins) (honestCallsOf seed)).take j,
      slotFields (inputOf' t) ≠ a.1 ∨ occurrenceOf (inputOf' t) ≠ a.2.2)
    (hprefix' : ∀ t ∈ (queries (coinHashes coins) (honestCallsOf seed)).take j',
      slotFields (inputOf' t) ≠ a.1 ∨ occurrenceOf (inputOf' t) ≠ a.2.2) : j = j' := by
  have hslot : ∀ {k : ℕ} (hk : k < (queries (coinHashes coins) (honestCallsOf seed)).length),
      a ∈ querySlots (queries (coinHashes coins) (honestCallsOf seed))[k] →
      slotFields (inputOf' (queries (coinHashes coins) (honestCallsOf seed))[k]) = a.1 ∧
        occurrenceOf (inputOf' (queries (coinHashes coins) (honestCallsOf seed))[k]) = a.2.2 := by
    intro k hk hk'
    obtain ⟨r, _, h, rfl⟩ := (mem_querySlots_iff _ _).1 hk'
    exact ⟨rfl, rfl⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := hprefix' _ (List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩)
    obtain ⟨hf, ho⟩ := hslot hj hmem
    rcases this with h | h
    · exact h hf
    · exact h ho
  · have := hprefix _ (List.mem_take_iff_getElem.2 ⟨j', by omega, rfl⟩)
    obtain ⟨hf, ho⟩ := hslot hj' hmem'
    rcases this with h | h
    · exact h hf
    · exact h ho

open scoped Classical in
/-- **At a slot fresh at its query and outside the base, the fresh collision holds for at most
`honestRoundBound + 1 + 2^(rateBits - 8 · hashBytes)` values of the coin.** -/
theorem card_filter_freshHit_le {seed : MasterSeed} {coins : Coins} {a : CoinSlot}
    (hfresh : FreshAt seed coins a) (hbase : (⟨.rateKey, a⟩ : CoinName) ∉ base) :
    #(univ.filter fun v : RateBits ↦ FreshHit seed (setRateKey coins a v) a) ≤
      honestRoundBound + 1 + 2 ^ (rateBits - 8 * hashBytes) := by
  obtain ⟨j₀, hj₀, hmem₀, hprefix₀⟩ := hfresh
  refine (Finset.card_le_card (filter_subset_filter_of_imp univ _ (fun v : RateBits ↦
    v ∈ (prefixRounds seed coins j₀).image (rateEntering coins) ∨ v = keysHead seed ∨
      CarriesParameter (coinSeeded seed coins).parameter v) fun v hv ↦ ?_)).trans ?_
  · have htake := queries_take_setRateKey seed coins a v j₀ hprefix₀
    have hlen₀ :
        j₀ < (queries (coinHashes (setRateKey coins a v)) (honestCallsOf seed)).length :=
      lt_length_of_take_succ_eq htake hj₀
    have hget₀ : (queries (coinHashes (setRateKey coins a v)) (honestCallsOf seed))[j₀]'hlen₀ =
        (queries (coinHashes coins) (honestCallsOf seed))[j₀]'hj₀ :=
      getElem_eq_of_take_succ_eq htake hj₀ hlen₀
    have hprefix₀' : ∀ t ∈ (queries (coinHashes (setRateKey coins a v)) (honestCallsOf seed)).take
        j₀, slotFields (inputOf' t) ≠ a.1 ∨ occurrenceOf (inputOf' t) ≠ a.2.2 := by
      intro t ht
      refine hprefix₀ t ?_
      rw [← take_eq_of_take_succ_eq htake]
      exact ht
    have hpre : prefixRounds seed (setRateKey coins a v) j₀ = prefixRounds seed coins j₀ := by
      unfold prefixRounds
      rw [htake]
    rcases hv with ⟨j, hj, ⟨input, read, hget, i, hi, hmax, hs, tr', htr', hne, heq⟩, hprefix⟩ |
      hkeys | hcarries
    · refine Or.inl ?_
      have hmemj : a ∈ querySlots ((queries (coinHashes (setRateKey coins a v))
          (honestCallsOf seed))[j]'hj) := by
        rw [hget]
        exact (mem_querySlots_iff _ _).2 ⟨i, by omega, hmax, hs.symm⟩
      have hjj : j = j₀ :=
        position_unique seed (setRateKey coins a v) a hj hlen₀ hmemj
          (by rw [hget₀]; exact hmem₀) hprefix hprefix₀'
      subst j
      rw [hget₀] at hget
      have htq : (.inr (input, read) : SchemeHashSpec.Domain) ∈
          queries (coinHashes coins) (honestCallsOf seed) := by
        rw [← hget]
        exact List.getElem_mem hj₀
      have hform : ∃ (parameter : PublicParameter) (domain : KeygenDomain),
          input = keygenHashInput parameter domain seed := by
        rcases keygenHashInput_of_mem_queries coins seed htq with ⟨domain, h⟩ | h
        · exact ⟨_, domain, h⟩
        · exact ⟨_, _, h⟩
      obtain ⟨parameter, domain, rfl⟩ := hform
      rw [hpre] at htr'
      rw [rateEntering_succ _ _ _ hmax] at heq
      simp only [inputOf'] at heq
      rw [hs, setRateKey_self, blocksOf_inr_getD_succ, add_zero] at heq
      have hother : rateEntering (setRateKey coins a v) tr' = rateEntering coins tr' := by
        obtain ⟨t', k'⟩ := tr'
        obtain ⟨ht', hk'⟩ := (mem_prefixRounds_iff seed coins j₀ (t', k')).1 htr'
        cases k' with
        | zero => exact rateEntering_zero_setRateKey coins a v t'
        | succ k =>
          have ht'' := List.mem_of_mem_take ht'
          have hmax' : k < maxRounds :=
            lt_of_lt_of_le (by omega) (idealRoundCount_le_maxRounds 1 seed coins ht'')
          refine rateEntering_succ_setRateKey coins a v t' k hmax' fun hk ↦ ?_
          obtain ⟨j', hj', hgetj'⟩ := List.mem_take_iff_getElem.1 ht'
          by_cases hlt : j' < j₀
          · have := hprefix₀ t' (List.mem_take_iff_getElem.2 ⟨j', by omega, hgetj'⟩)
            rcases this with h | h
            · exact h (by rw [← hk]; rfl)
            · exact h (by rw [← hk]; rfl)
          · have hj'' : j' = j₀ := by omega
            subst hj''
            rw [hget] at hgetj'
            subst hgetj'
            refine hne ?_
            have hk' : k = i := by
              have := congrArg (fun q : CoinSlot ↦ q.2.1.val) (hk.trans hs.symm)
              simpa [coinIndexOf] using this
            rw [hk']
      rw [hother] at heq
      exact Finset.mem_image.2 ⟨tr', htr', heq.symm⟩
    · exact Or.inr (Or.inl (by rwa [setRateKey_self] at hkeys))
    · refine Or.inr (Or.inr ?_)
      rwa [parameter_coinSeeded_setRateKey_seed seed coins hbase, setRateKey_self] at hcarries
  · refine (card_filter_le_add_three (K := RateBits) _
      (fun v : RateBits ↦ v ∈ (prefixRounds seed coins j₀).image (rateEntering coins))
      (fun v : RateBits ↦ v = keysHead seed)
      (fun v : RateBits ↦ CarriesParameter (coinSeeded seed coins).parameter v)
      fun v hv ↦ hv).trans ?_
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.card_image_le.trans
        ((Finset.card_le_card (prefixRounds_subset seed coins j₀)).trans
          ((List.toFinset_card_le _).trans (length_queryRounds_le seed coins)))
    · exact card_filter_le_one_of_forall_eq (keysHead seed) _ fun v hv ↦ hv
    · exact card_filter_le_of_le_carriesParameter (coinSeeded seed coins).parameter 0 _
        fun v hv ↦ by rwa [add_zero]

open scoped Classical in
/-- **The coins at which a fresh coin collides**: at most a `honestRoundBound · (honestRoundBound
+ 1 + 2^(rateBits - 8 · hashBytes)) / 2^rateBits` fraction. -/
theorem card_filter_freshHit_mul_le (seed : MasterSeed) :
    #(univ.filter fun coins : Coins ↦ ∃ a, (FreshAt seed coins a ∧
        (⟨.rateKey, a⟩ : CoinName) ∉ base) ∧ FreshHit seed coins a) * 2 ^ rateBits ≤
      Fintype.card Coins * (honestRoundBound *
        (honestRoundBound + 1 + 2 ^ (rateBits - 8 * hashBytes))) := by
  have hslot : ∀ a : CoinSlot,
      #(univ.filter fun coins : Coins ↦ (FreshAt seed coins a ∧
        (⟨.rateKey, a⟩ : CoinName) ∉ base) ∧ FreshHit seed coins a) * 2 ^ rateBits ≤
      #(univ.filter fun coins : Coins ↦ FreshAt seed coins a ∧
        (⟨.rateKey, a⟩ : CoinName) ∉ base) *
        (honestRoundBound + 1 + 2 ^ (rateBits - 8 * hashBytes)) := by
    intro a
    have h := card_filter_and_mul_le_update (Slot := CoinName)
      (Value := fun name ↦ SpongeKind.Val name.1) ⟨.rateKey, a⟩
      (fun coins ↦ FreshAt seed coins a ∧ (⟨.rateKey, a⟩ : CoinName) ∉ base)
      (fun coins ↦ FreshHit seed coins a)
      (fun coins v ↦ and_congr_left fun _ ↦ freshAt_setRateKey_iff seed coins a v)
      (honestRoundBound + 1 + 2 ^ (rateBits - 8 * hashBytes))
      (fun coins hU ↦ card_filter_freshHit_le hU.1 hU.2)
    rwa [card_val_rateKey] at h
  calc #(univ.filter fun coins : Coins ↦ ∃ a, (FreshAt seed coins a ∧
          (⟨.rateKey, a⟩ : CoinName) ∉ base) ∧ FreshHit seed coins a) * 2 ^ rateBits
      ≤ (∑ a : CoinSlot, #(univ.filter fun coins : Coins ↦ (FreshAt seed coins a ∧
          (⟨.rateKey, a⟩ : CoinName) ∉ base) ∧ FreshHit seed coins a)) * 2 ^ rateBits :=
        Nat.mul_le_mul_right _ (@card_filter_exists_le Coins _ (Classical.decEq _) CoinSlot univ
          (fun a coins ↦ (FreshAt seed coins a ∧ (⟨.rateKey, a⟩ : CoinName) ∉ base) ∧
            FreshHit seed coins a) inferInstance
          (fun coins ↦ ∃ a, (FreshAt seed coins a ∧ (⟨.rateKey, a⟩ : CoinName) ∉ base) ∧
            FreshHit seed coins a) inferInstance fun coins hcoins ↦ by
            obtain ⟨a, ha⟩ := hcoins
            exact ⟨a, by simp, ha⟩)
    _ = ∑ a : CoinSlot, #(univ.filter fun coins : Coins ↦ (FreshAt seed coins a ∧
          (⟨.rateKey, a⟩ : CoinName) ∉ base) ∧ FreshHit seed coins a) * 2 ^ rateBits :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ a : CoinSlot, #(univ.filter fun coins : Coins ↦ FreshAt seed coins a ∧
          (⟨.rateKey, a⟩ : CoinName) ∉ base) *
          (honestRoundBound + 1 + 2 ^ (rateBits - 8 * hashBytes)) :=
        Finset.sum_le_sum fun a _ ↦ hslot a
    _ = (∑ coins : Coins, #(univ.filter fun a : CoinSlot ↦ FreshAt seed coins a ∧
          (⟨.rateKey, a⟩ : CoinName) ∉ base)) *
          (honestRoundBound + 1 + 2 ^ (rateBits - 8 * hashBytes)) := by
        rw [← Finset.sum_mul]
        refine congrArg (· * (honestRoundBound + 1 + 2 ^ (rateBits - 8 * hashBytes))) ?_
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ (∑ _coins : Coins, honestRoundBound) *
          (honestRoundBound + 1 + 2 ^ (rateBits - 8 * hashBytes)) := by
        refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun coins _ ↦ ?_)
        refine (Finset.card_le_card (filter_subset_filter_of_imp univ _
          (fun a ↦ a ∈ honestSlots seed coins) fun a ha ↦ mem_honestSlots_of_freshAt ha.1)).trans
          ?_
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact card_honestSlots_le seed coins
    _ = Fintype.card Coins * (honestRoundBound *
          (honestRoundBound + 1 + 2 ^ (rateBits - 8 * hashBytes))) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]

/-! ## The reduction -/

/-- A collision at a later round of a derivation: at a fresh coin, or at the unread coin of the
partner's round. -/
theorem freshHit_or_unreadHit_of_inr {seed : MasterSeed} {coins : Coins}
    (hnodup : IndicesNodup seed coins) {input : HashInput} {read : ShakeRead}
    (ht : (.inr (input, read) : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed)) {k : ℕ}
    (hk : k + 1 < idealRoundCount (.inr (input, read))) (hmax : k < maxRounds)
    {tr' : SchemeHashSpec.Domain × ℕ} (htr' : tr' ∈ queryRounds seed coins)
    (hne : tr' ≠ (.inr (input, read), k + 1))
    (heq : rateEntering coins (.inr (input, read), k + 1) = rateEntering coins tr') :
    (∃ a, (FreshAt seed coins a ∧ (⟨.rateKey, a⟩ : CoinName) ∉ base) ∧ FreshHit seed coins a) ∨
      ∃ a, PoolUnread seed coins a ∧ UnreadHit seed coins a := by
  obtain ⟨t', k'⟩ := tr'
  obtain ⟨ht', hk'⟩ := (mem_queryRounds_iff seed coins t' k').1 htr'
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 ht
  obtain ⟨j', hj', hget'⟩ := List.mem_iff_getElem.1 ht'
  have hfresh := freshAt_of_succ_lt hnodup ht hk hmax
  have hprefixj := prefix_cond_of_nodup hnodup hj (coinIndexOf input k hmax)
    (by rw [hget]; rfl) (by rw [hget]; rfl)
  by_cases hle : j' ≤ j
  · -- the partner is a round of a query up to the derivation's
    refine Or.inl ⟨coinIndexOf input k hmax, hfresh, ?_⟩
    unfold FreshHit
    refine Or.inl ⟨j, hj, ⟨input, read, hget, k, hk, hmax, rfl, (t', k'), ?_, hne, heq⟩, hprefixj⟩
    exact (mem_prefixRounds_iff seed coins j (t', k')).2
      ⟨List.mem_take_iff_getElem.2 ⟨j', by omega, hget'⟩, hk'⟩
  · push Not at hle
    cases k' with
    | zero =>
      -- a head cell of a later query: it carries the parameter or is the key derivation's
      refine Or.inl ⟨coinIndexOf input k hmax, hfresh, ?_⟩
      have hform : ∃ (parameter : PublicParameter) (domain : KeygenDomain),
          input = keygenHashInput parameter domain seed := by
        rcases keygenHashInput_of_mem_queries coins seed ht with ⟨domain, h⟩ | h
        · exact ⟨_, domain, h⟩
        · exact ⟨_, _, h⟩
      obtain ⟨parameter, domain, rfl⟩ := hform
      rw [rateEntering_succ _ _ _ hmax, blocksOf_inr_getD_succ, add_zero, rateEntering_zero] at heq
      unfold FreshHit
      rcases head_carries_or_keys coins seed ht' with hcarries | hkeys
      · exact Or.inr (Or.inr (heq ▸ hcarries))
      · exact Or.inr (Or.inl (heq.trans hkeys))
    | succ k₁ =>
      have hmax₁ : k₁ < maxRounds :=
        lt_of_lt_of_le (by omega) (idealRoundCount_le_maxRounds 1 seed coins ht')
      rcases t' with input' | ⟨input', read'⟩
      · -- a later round of a Keccak-256 query: its coin is unread
        exact Or.inr ⟨coinIndexOf input' k₁ hmax₁, ⟨hnodup, (mem_honestSlots_iff seed coins _).2
          ⟨.inl input', ht', k₁, by omega, hmax₁, rfl⟩, unread_of_succ_lt hnodup ht' hk' hmax₁⟩,
          input', ht', k₁, hk', hmax₁, rfl, (.inr (input, read), k + 1),
          (mem_queryRounds_iff seed coins _ _).2 ⟨ht, hk⟩, fun h ↦ hne h.symm, heq.symm⟩
      · -- a later round of a later derivation: its coin is fresh, ours in its prefix
        have hfresh' := freshAt_of_succ_lt hnodup ht' hk' hmax₁
        have hprefixj' := prefix_cond_of_nodup hnodup hj' (coinIndexOf input' k₁ hmax₁)
          (by rw [hget']; rfl) (by rw [hget']; rfl)
        refine Or.inl ⟨coinIndexOf input' k₁ hmax₁, hfresh', ?_⟩
        unfold FreshHit
        refine Or.inl ⟨j', hj', ⟨input', read', hget', k₁, hk', hmax₁, rfl,
          (.inr (input, read), k + 1), ?_, fun h ↦ hne h.symm, heq.symm⟩, hprefixj'⟩
        exact (mem_prefixRounds_iff seed coins j' _).2
          ⟨List.mem_take_iff_getElem.2 ⟨j, by omega, hget⟩, hk⟩

/-- **A collision of the rates entering is a collision at an unread coin or at a fresh
coin**, under distinct indices. -/
theorem rateCollision_imp {seed : MasterSeed} {coins : Coins} (hnodup : IndicesNodup seed coins)
    (h : RateCollision seed coins) :
    (∃ a, PoolUnread seed coins a ∧ UnreadHit seed coins a) ∨
      ∃ a, (FreshAt seed coins a ∧ (⟨.rateKey, a⟩ : CoinName) ∉ base) ∧ FreshHit seed coins a := by
  obtain ⟨tr, htr, tr', htr', hm, hm', hslot, heq⟩ := h
  have hne : tr ≠ tr' := fun h ↦ hslot (by subst h; rfl)
  obtain ⟨t, i⟩ := tr
  obtain ⟨t', i'⟩ := tr'
  obtain ⟨ht, hi⟩ := (mem_queryRounds_iff seed coins t i).1 htr
  obtain ⟨ht', hi'⟩ := (mem_queryRounds_iff seed coins t' i').1 htr'
  -- a later round of a Keccak-256 query on either side
  by_cases hkec : (∃ input k, t = .inl input ∧ i = k + 1) ∨
      ∃ input' k', t' = .inl input' ∧ i' = k' + 1
  · rcases hkec with ⟨input, k, rfl, rfl⟩ | ⟨input', k', rfl, rfl⟩
    · have hmax : k < maxRounds := by omega
      exact Or.inl ⟨coinIndexOf input k hmax, ⟨hnodup, (mem_honestSlots_iff seed coins _).2
        ⟨.inl input, ht, k, by omega, hmax, rfl⟩, unread_of_succ_lt hnodup ht hi hmax⟩, input, ht,
        k, hi, hmax, rfl, (t', i'), htr', hne.symm, heq⟩
    · have hmax' : k' < maxRounds := by omega
      exact Or.inl ⟨coinIndexOf input' k' hmax', ⟨hnodup, (mem_honestSlots_iff seed coins _).2
        ⟨.inl input', ht', k', by omega, hmax', rfl⟩, unread_of_succ_lt hnodup ht' hi' hmax'⟩,
        input', ht', k', hi', hmax', rfl, (t, i), htr, hne, heq.symm⟩
  · push Not at hkec
    obtain ⟨hk1, hk2⟩ := hkec
    -- both heads, or a later round of a derivation on one side
    cases i with
    | zero =>
      cases i' with
      | zero =>
        exfalso
        rw [rateEntering_zero, rateEntering_zero] at heq
        exact hslot (slot_eq_of_head_eq ht ht' heq)
      | succ k' =>
        rcases t' with input' | ⟨input', read'⟩
        · exact absurd rfl (hk2 input' k' rfl)
        · have hmax' : k' < maxRounds := by omega
          rcases freshHit_or_unreadHit_of_inr hnodup ht' hi' hmax' htr hne heq.symm with
            h | h
          · exact Or.inr h
          · exact Or.inl h
    | succ k =>
      rcases t with input | ⟨input, read⟩
      · exact absurd rfl (hk1 input k rfl)
      · have hmax : k < maxRounds := by omega
        rcases freshHit_or_unreadHit_of_inr hnodup ht hi hmax htr' hne.symm heq with h | h
        · exact Or.inr h
        · exact Or.inl h

/-! ## The fraction -/

open scoped Classical in
/-- **The coins with distinct indices at which two rates entering collide**: at most a
`honestRoundBound² / 2^rateBits + honestRoundBound (honestRoundBound + 1 + 2^(rateBits - 8 ·
hashBytes)) / 2^rateBits` fraction. -/
theorem fraction_rateCollision_le (seed : MasterSeed) :
    (#(univ.filter fun coins : Coins ↦ IndicesNodup seed coins ∧ RateCollision seed coins) :
        ℝ≥0∞) ≤
      Fintype.card Coins * ((honestRoundBound ^ 2 : ℕ) * ((2 : ℝ≥0∞) ^ rateBits)⁻¹ +
        (honestRoundBound * (honestRoundBound + 1 + 2 ^ (rateBits - 8 * hashBytes)) : ℕ) *
          ((2 : ℝ≥0∞) ^ rateBits)⁻¹) := by
  have h3 := @card_filter_le_add_three Coins _ (Classical.decEq _)
    (fun coins ↦ IndicesNodup seed coins ∧ RateCollision seed coins)
    (fun coins ↦ ∃ a, PoolUnread seed coins a ∧ UnreadHit seed coins a)
    (fun coins ↦ ∃ a, (FreshAt seed coins a ∧ (⟨.rateKey, a⟩ : CoinName) ∉ base) ∧
      FreshHit seed coins a)
    (fun _ ↦ False) inferInstance inferInstance inferInstance inferInstance
    fun coins hcoins ↦ by
      rcases rateCollision_imp hcoins.1 hcoins.2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  rw [card_filter_eq_zero_of_forall (fun _ : Coins ↦ False) fun _ h ↦ h, add_zero] at h3
  have h3' := (Nat.cast_le (α := ℝ≥0∞)).2 h3
  rw [Nat.cast_add] at h3'
  have hA' := (Nat.cast_le (α := ℝ≥0∞)).2 (card_filter_unreadHit_mul_le seed)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at hA'
  have hA := le_mul_inv_of_mul_le hA'
  have hB' := (Nat.cast_le (α := ℝ≥0∞)).2 (card_filter_freshHit_mul_le seed)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at hB'
  have hB := le_mul_inv_of_mul_le hB'
  refine h3'.trans ((add_le_add hA hB).trans (le_of_eq ?_))
  ring

open scoped Classical in
/-- **The coins with distinct indices and good fibres whose ideal history repeats a cell**: at
most a `honestRoundBound² (K + 1) / 2^capacityBits + (2 honestRoundBound² + honestRoundBound) /
2^rateBits + honestRoundBound · 2^(rateBits - 8 · hashBytes) / 2^rateBits` fraction. -/
theorem fraction_not_cellsNodup_le (π : Equiv.Perm SpongeState) (seed : MasterSeed) (K : ℕ) :
    (#(univ.filter fun coins : Coins ↦ IndicesNodup seed coins ∧
        GoodHonestFibers π seed coins K ∧
        ¬ (History.cells (idealHistory π seed coins)).Nodup) : ℝ≥0∞) ≤
      Fintype.card Coins * ((honestRoundBound ^ 2 * (K + 1) : ℕ) *
          ((2 : ℝ≥0∞) ^ capacityBits)⁻¹ +
        ((2 * honestRoundBound ^ 2 + honestRoundBound +
          honestRoundBound * 2 ^ (rateBits - 8 * hashBytes) : ℕ) *
          ((2 : ℝ≥0∞) ^ rateBits)⁻¹)) := by
  refine (card_filter_not_cellsNodup_le π seed K).trans ?_
  refine (add_le_add (fraction_rateCollision_le seed) le_rfl).trans (le_of_eq ?_)
  push_cast
  ring

/-- The terms of `fraction_not_cellsNodup_le` at Keccak's sizes: at most `(K + 1) 2^-336 +
2^-55` under `honestRoundBound ≤ 2^88`. -/
theorem cellsNodup_terms_le (K : ℕ) :
    (honestRoundBound ^ 2 * (K + 1) : ℕ) * ((2 : ℝ≥0∞) ^ capacityBits)⁻¹ +
      ((2 * honestRoundBound ^ 2 + honestRoundBound +
        honestRoundBound * 2 ^ (rateBits - 8 * hashBytes) : ℕ) * ((2 : ℝ≥0∞) ^ rateBits)⁻¹) ≤
      (K + 1) * ((2 : ℝ≥0∞) ^ 336)⁻¹ + ((2 : ℝ≥0∞) ^ 55)⁻¹ := by
  have hround : (honestRoundBound : ℝ≥0∞) ≤ 2 ^ 88 := by exact_mod_cast honestRoundBound_le
  have hcap : (2 : ℝ≥0∞) ^ capacityBits = 2 ^ (336 + 176) := rfl
  have hrate : (2 : ℝ≥0∞) ^ rateBits = 2 ^ (55 + 1033) := by rw [rateBits_eq]
  have hpow : ((2 : ℝ≥0∞) ^ (rateBits - 8 * hashBytes) : ℝ≥0∞) = 2 ^ 944 := by
    rw [rateBits_eq, hashBytes_eq]
  refine add_le_add ?_ ?_
  · calc ((honestRoundBound ^ 2 * (K + 1) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ capacityBits)⁻¹
        = (K + 1) * ((2 : ℝ≥0∞) ^ (336 + 176))⁻¹ * (honestRoundBound : ℝ≥0∞) ^ 2 := by
          push_cast
          rw [hcap, mul_right_comm, mul_comm, ← mul_assoc, mul_right_comm]
      _ ≤ (K + 1) * ((2 : ℝ≥0∞) ^ (336 + 176))⁻¹ * (2 ^ 88) ^ 2 :=
          mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hround 2)
      _ = (K + 1) * ((2 : ℝ≥0∞) ^ 336)⁻¹ := by
          rw [← pow_mul, show (88 * 2 : ℕ) = 176 from rfl, mul_assoc, two_pow_inv_mul 336 176]
  · calc ((2 * honestRoundBound ^ 2 + honestRoundBound +
          honestRoundBound * 2 ^ (rateBits - 8 * hashBytes) : ℕ) : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ rateBits)⁻¹
        = (2 * (honestRoundBound : ℝ≥0∞) ^ 2 + honestRoundBound + honestRoundBound * 2 ^ 944) *
          ((2 : ℝ≥0∞) ^ (55 + 1033))⁻¹ := by
          push_cast
          rw [hrate, hpow]
      _ ≤ (2 * ((2 : ℝ≥0∞) ^ 88) ^ 2 + 2 ^ 88 + 2 ^ 88 * 2 ^ 944) *
          ((2 : ℝ≥0∞) ^ (55 + 1033))⁻¹ :=
          mul_le_mul' (add_le_add (add_le_add (mul_le_mul' le_rfl
            (pow_le_pow_left₀ zero_le hround 2)) hround) (mul_le_mul' hround le_rfl)) le_rfl
      _ ≤ (2 : ℝ≥0∞) ^ 1033 * ((2 : ℝ≥0∞) ^ (55 + 1033))⁻¹ := by
          refine mul_le_mul' ?_ le_rfl
          rw [← pow_mul, ← pow_add, show (88 * 2 : ℕ) = 176 from rfl,
            show (88 + 944 : ℕ) = 1032 from rfl]
          calc (2 : ℝ≥0∞) * 2 ^ 176 + 2 ^ 88 + 2 ^ 1032
              ≤ 2 ^ 1031 + 2 ^ 1031 + 2 ^ 1032 :=
                add_le_add (add_le_add (by
                  rw [← pow_succ']
                  exact pow_le_pow_right₀ one_le_two (by norm_num))
                  (pow_le_pow_right₀ one_le_two (by norm_num))) le_rfl
            _ = 2 ^ 1032 + 2 ^ 1032 := by rw [← two_mul, ← pow_succ']
            _ = 2 ^ 1033 := by rw [← two_mul, ← pow_succ']
      _ = ((2 : ℝ≥0∞) ^ 55)⁻¹ := by rw [mul_comm, two_pow_inv_mul 55 1033]

open scoped Classical in
/-- **The coins with distinct indices and good fibres whose ideal history repeats a cell, at
Keccak's sizes**: at most a `(K + 1) 2^-336 + 2^-55` fraction under the parameter admits. -/
theorem fraction_not_cellsNodup_numeric (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (K : ℕ) :
    (#(univ.filter fun coins : Coins ↦ IndicesNodup seed coins ∧
        GoodHonestFibers π seed coins K ∧
        ¬ (History.cells (idealHistory π seed coins)).Nodup) : ℝ≥0∞) ≤
      Fintype.card Coins * ((K + 1) * ((2 : ℝ≥0∞) ^ 336)⁻¹ + ((2 : ℝ≥0∞) ^ 55)⁻¹) :=
  (fraction_not_cellsNodup_le π seed K).trans (mul_le_mul' le_rfl (cellsNodup_terms_le K))

end leanSphincs.Quantum

end
