module

public import Quantum.IdealProvenance
public import Quantum.HonestLogCells
public import Quantum.CoinReads

@[expose] public section

/-!
# The slots of the honest rounds are distinct

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6), towards the sources of the
hidden cells. The indices of the ideal history depend on the honest query list alone
(`honestIndices`, `indices_idealHistory_eq`), so their distinctness (`IndicesNodup`, which clean
coins have: `indicesNodup_of_clean`) does not change with the `capacityKeyIn` and
`capacityKeyOut` coins, nor with the rate coin of a round no answer reads. Under it two honest
rounds at one slot are one round (`round_eq_of_coinIndexOf_eq`), two honest queries with the
address fields and occurrence of one slot are one query (`query_eq_of_fields_eq`), and the rate
coin of a round before the read rounds of its query is read by no answer
(`unread_of_lt_readStart`). The honest rounds (`queryRounds`, at most `honestRoundBound` many)
are gathered by slot (`roundsAt`), with at most as many rounds over all slots as honest rounds
(`sum_length_roundsAt_le`).

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The indices of the ideal records -/

/-- The indices of the records of a round at a slot: the three kinds. -/
def roundIndices (index : CoinSlot) : List CoinName :=
  [⟨.capacityKeyIn, index⟩, ⟨.capacityKeyOut, index⟩, ⟨.rateKey, index⟩]

/-- The indices of the records of an absorption from a round: the three kinds at each round
below the bound on the rounds. -/
def absorbIndices (input : HashInput) : ℕ → List RateBits → List CoinName
  | _, [] => []
  | round, _ :: rest =>
    if h : round < maxRounds then
      roundIndices (coinIndexOf input round h) ++ absorbIndices input (round + 1) rest
    else []

theorem map_index_idealRound (π : Equiv.Perm SpongeState) (coins : Coins) (index : CoinSlot)
    (state : SpongeState) (block : RateBits) :
    (idealRound π coins index state block).map (fun record ↦ record.1.index) =
      roundIndices index :=
  rfl

/-- **The indices of an absorption depend on the input, the round and the blocks alone.** -/
theorem map_index_idealAbsorb (π : Equiv.Perm SpongeState) (coins : Coins) (input : HashInput) :
    ∀ (state : SpongeState) (round : ℕ) (blocks : List RateBits),
      (idealAbsorb π coins input state round blocks).map (fun record ↦ record.1.index) =
        absorbIndices input round blocks
  | _, _, [] => rfl
  | state, round, block :: rest => by
    simp only [idealAbsorb, absorbIndices]
    by_cases h : round < maxRounds
    · rw [dite_eq_left h, dite_eq_left h, List.map_append, map_index_idealRound,
        map_index_idealAbsorb π coins input _ _ rest]
    · rw [dite_eq_right h, dite_eq_right h]
      rfl

/-- The indices of the ideal records of a query. -/
def queryIndices (t : SchemeHashSpec.Domain) : List CoinName :=
  absorbIndices (inputOf' t) 0 (blocksOf t)

theorem map_index_idealRecords (π : Equiv.Perm SpongeState) (coins : Coins)
    (t : SchemeHashSpec.Domain) :
    (idealRecords π coins t).map (fun record ↦ record.1.index) = queryIndices t := by
  rw [idealRecords_eq_idealAbsorb, map_index_idealAbsorb]
  rfl

/-- **The honest indices**: the indices of the ideal records of the honest queries. -/
noncomputable def honestIndices (seed : MasterSeed) (coins : Coins) : List CoinName :=
  (queries (coinHashes coins) (honestCallsOf seed)).flatMap queryIndices

/-- The indices of the ideal history are the honest indices. -/
theorem indices_idealHistory_eq (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) :
    (idealHistory π seed coins).indices = honestIndices seed coins := by
  simp only [History.indices, idealHistory, List.map_flatMap, honestIndices,
    map_index_idealRecords]

theorem mem_roundIndices_iff (index : CoinSlot) (name : CoinName) :
    name ∈ roundIndices index ↔ name.2 = index := by
  obtain ⟨kind, slot⟩ := name
  cases kind <;> simp [roundIndices]

theorem mem_absorbIndices_iff (input : HashInput) :
    ∀ (round : ℕ) (blocks : List RateBits) (name : CoinName),
      name ∈ absorbIndices input round blocks ↔
        ∃ r, round ≤ r ∧ r < round + blocks.length ∧
          ∃ h : r < maxRounds, name.2 = coinIndexOf input r h
  | _, [], name => by
    simp only [absorbIndices, List.not_mem_nil, List.length_nil, Nat.add_zero, false_iff]
    rintro ⟨r, hr, hr', -⟩
    omega
  | round, block :: rest, name => by
    simp only [absorbIndices, List.length_cons]
    by_cases h : round < maxRounds
    · rw [dite_eq_left h, List.mem_append, mem_roundIndices_iff,
        mem_absorbIndices_iff input (round + 1) rest name]
      constructor
      · rintro (heq | ⟨r, hr, hr', hmax, heq⟩)
        · exact ⟨round, le_rfl, by omega, h, heq⟩
        · exact ⟨r, by omega, by omega, hmax, heq⟩
      · rintro ⟨r, hr, hr', hmax, heq⟩
        by_cases hround : r = round
        · subst hround
          exact Or.inl heq
        · exact Or.inr ⟨r, by omega, by omega, hmax, heq⟩
    · rw [dite_eq_right h]
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨r, hr, -, hmax, -⟩
      omega

theorem mem_queryIndices_iff (t : SchemeHashSpec.Domain) (name : CoinName) :
    name ∈ queryIndices t ↔
      ∃ r < idealRoundCount t, ∃ h : r < maxRounds, name.2 = coinIndexOf (inputOf' t) r h := by
  rw [queryIndices, mem_absorbIndices_iff, length_blocksOf]
  constructor
  · rintro ⟨r, -, hr, h, heq⟩
    exact ⟨r, by omega, h, heq⟩
  · rintro ⟨r, hr, h, heq⟩
    exact ⟨r, Nat.zero_le _, by omega, h, heq⟩

/-! ## Distinct indices -/

/-- **Distinct indices**: the indices of the honest rounds are pairwise distinct. -/
def IndicesNodup (seed : MasterSeed) (coins : Coins) : Prop := (honestIndices seed coins).Nodup

/-- Clean coins have distinct indices. -/
theorem indicesNodup_of_clean (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
    (hclean : Clean π seed coins) : IndicesNodup seed coins := by
  rw [IndicesNodup, ← indices_idealHistory_eq π]
  exact indices_idealHistory_nodup π seed coins hclean

section invariance

variable (seed : MasterSeed) (coins : Coins) (s : CoinSlot)

theorem honestIndices_setKeyIn (v : CapacityBits) :
    honestIndices seed (setKeyIn coins s v) = honestIndices seed coins := by
  simp only [honestIndices, queries_coinHashes_setKeyIn]

theorem honestIndices_setKeyOut (v : CapacityBits) :
    honestIndices seed (setKeyOut coins s v) = honestIndices seed coins := by
  simp only [honestIndices, queries_coinHashes_setKeyOut]

theorem honestIndices_setRateKey (hs : Unread seed coins s) (v : RateBits) :
    honestIndices seed (setRateKey coins s v) = honestIndices seed coins := by
  simp only [honestIndices, queries_coinHashes_setRateKey hs v]

theorem indicesNodup_setKeyIn_iff (v : CapacityBits) :
    IndicesNodup seed (setKeyIn coins s v) ↔ IndicesNodup seed coins := by
  rw [IndicesNodup, IndicesNodup, honestIndices_setKeyIn]

theorem indicesNodup_setKeyOut_iff (v : CapacityBits) :
    IndicesNodup seed (setKeyOut coins s v) ↔ IndicesNodup seed coins := by
  rw [IndicesNodup, IndicesNodup, honestIndices_setKeyOut]

theorem indicesNodup_setRateKey_iff (hs : Unread seed coins s) (v : RateBits) :
    IndicesNodup seed (setRateKey coins s v) ↔ IndicesNodup seed coins := by
  rw [IndicesNodup, IndicesNodup, honestIndices_setRateKey seed coins s hs]

/-- Resetting a rate coin no answer reads keeps it unread, and conversely. -/
theorem unread_setRateKey_iff (v : RateBits) :
    Unread seed (setRateKey coins s v) s ↔ Unread seed coins s := by
  constructor
  · intro h
    have hself : setRateKey (setRateKey coins s v) s (coins ⟨.rateKey, s⟩) = coins := by
      simp only [setRateKey, Function.update_idem, Function.update_eq_self]
    have hq := queries_coinHashes_setRateKey h (coins ⟨.rateKey, s⟩)
    rw [hself] at hq
    unfold Unread
    rw [hq]
    exact h
  · intro h
    unfold Unread
    rw [queries_coinHashes_setRateKey h v]
    exact h

end invariance

/-! ## The honest rounds -/

/-- **The honest rounds**: the rounds of the honest queries under the coins, each with its
query. -/
noncomputable def queryRounds (seed : MasterSeed) (coins : Coins) :
    List (SchemeHashSpec.Domain × ℕ) :=
  (queries (coinHashes coins) (honestCallsOf seed)).flatMap fun t ↦
    (List.range (idealRoundCount t)).map fun r ↦ (t, r)

theorem mem_queryRounds_iff (seed : MasterSeed) (coins : Coins) (t : SchemeHashSpec.Domain)
    (r : ℕ) :
    (t, r) ∈ queryRounds seed coins ↔
      t ∈ queries (coinHashes coins) (honestCallsOf seed) ∧ r < idealRoundCount t := by
  simp only [queryRounds, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨t', ht', r', hr', rfl, rfl⟩
    exact ⟨ht', hr'⟩
  · rintro ⟨ht, hr⟩
    exact ⟨t, ht, r, hr, rfl, rfl⟩

/-- **The honest rounds are at most `honestRoundBound` many.** -/
theorem length_queryRounds_le (seed : MasterSeed) (coins : Coins) :
    (queryRounds seed coins).length ≤ honestRoundBound := by
  rw [queryRounds, List.length_flatMap]
  have h := roundsLE_honestCallsOf (φ := (1 : Equiv.Perm SpongeState)) (impl := coinHashes coins)
    seed
  rw [RoundsLE, roundsListWith, List.length_flatMap] at h
  refine (List.sum_le_sum fun t _ ↦ ?_).trans h
  rw [List.length_map, List.length_range, idealRoundCount_eq_length_roundsOf]

theorem zero_lt_idealRoundCount (t : SchemeHashSpec.Domain) : 0 < idealRoundCount t := by
  cases t with
  | inl input =>
    simp only [idealRoundCount, length_blocks]
    omega
  | inr call =>
    simp only [idealRoundCount, length_blocks]
    omega

/-- The slot of a round of a query, below the bound on the rounds. -/
def slotOfRound (tr : SchemeHashSpec.Domain × ℕ) : Option CoinSlot :=
  if h : tr.2 < maxRounds then some (coinIndexOf (inputOf' tr.1) tr.2 h) else none

/-- **The honest rounds at a slot.** -/
noncomputable def roundsAt (seed : MasterSeed) (coins : Coins) (s : CoinSlot) :
    List (SchemeHashSpec.Domain × ℕ) :=
  (queryRounds seed coins).filter fun tr ↦ slotOfRound tr = some s

theorem mem_roundsAt_iff (seed : MasterSeed) (coins : Coins) (s : CoinSlot)
    (t : SchemeHashSpec.Domain) (r : ℕ) :
    (t, r) ∈ roundsAt seed coins s ↔
      t ∈ queries (coinHashes coins) (honestCallsOf seed) ∧ r < idealRoundCount t ∧
        ∃ h : r < maxRounds, coinIndexOf (inputOf' t) r h = s := by
  simp only [roundsAt, List.mem_filter, mem_queryRounds_iff, slotOfRound, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ht, hr⟩, hs⟩
    by_cases h : r < maxRounds
    · rw [dite_eq_left h] at hs
      exact ⟨ht, hr, h, Option.some.inj hs⟩
    · rw [dite_eq_right h] at hs
      exact absurd hs (by simp)
  · rintro ⟨ht, hr, h, hs⟩
    exact ⟨⟨ht, hr⟩, by rw [dite_eq_left h, hs]⟩

/-- Filtering a list by the fibres of a partial map: the fibres together are at most the
list. -/
theorem sum_length_filter_eq_some_le {α β : Type*} [Fintype β] [DecidableEq β] (f : α → Option β) :
    ∀ l : List α, ∑ b, (l.filter fun a ↦ f a = some b).length ≤ l.length
  | [] => by simp
  | a :: l => by
    have ih := sum_length_filter_eq_some_le f l
    rw [List.length_cons]
    rcases hfa : f a with _ | b₀
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ ↦ ?_)) (ih.trans (Nat.le_succ _))
      simp [hfa]
    · calc ∑ b, ((a :: l).filter fun x ↦ f x = some b).length
          = ∑ b, ((l.filter fun x ↦ f x = some b).length + if b = b₀ then 1 else 0) :=
            Finset.sum_congr rfl fun b _ ↦ by
              by_cases hb : b = b₀
              · subst hb
                simp [hfa]
              · simp [hfa, hb, Ne.symm hb]
        _ = (∑ b, (l.filter fun x ↦ f x = some b).length) + 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ b₀ fun _ ↦ 1]
            simp
        _ ≤ l.length + 1 := Nat.add_le_add_right ih 1

/-- **The honest rounds over all slots are at most the honest rounds.** -/
theorem sum_length_roundsAt_le (seed : MasterSeed) (coins : Coins) :
    ∑ s, (roundsAt seed coins s).length ≤ honestRoundBound :=
  (sum_length_filter_eq_some_le slotOfRound (queryRounds seed coins)).trans
    (length_queryRounds_le seed coins)

section roundsInvariance

variable (seed : MasterSeed) (coins : Coins) (s : CoinSlot)

theorem queryRounds_setKeyIn (v : CapacityBits) :
    queryRounds seed (setKeyIn coins s v) = queryRounds seed coins := by
  simp only [queryRounds, queries_coinHashes_setKeyIn]

theorem queryRounds_setKeyOut (v : CapacityBits) :
    queryRounds seed (setKeyOut coins s v) = queryRounds seed coins := by
  simp only [queryRounds, queries_coinHashes_setKeyOut]

theorem queryRounds_setRateKey (hs : Unread seed coins s) (v : RateBits) :
    queryRounds seed (setRateKey coins s v) = queryRounds seed coins := by
  simp only [queryRounds, queries_coinHashes_setRateKey hs v]

theorem roundsAt_setKeyIn (v : CapacityBits) (s' : CoinSlot) :
    roundsAt seed (setKeyIn coins s v) s' = roundsAt seed coins s' := by
  simp only [roundsAt, queryRounds_setKeyIn]

theorem roundsAt_setKeyOut (v : CapacityBits) (s' : CoinSlot) :
    roundsAt seed (setKeyOut coins s v) s' = roundsAt seed coins s' := by
  simp only [roundsAt, queryRounds_setKeyOut]

theorem roundsAt_setRateKey (hs : Unread seed coins s) (v : RateBits) (s' : CoinSlot) :
    roundsAt seed (setRateKey coins s v) s' = roundsAt seed coins s' := by
  simp only [roundsAt, queryRounds_setRateKey seed coins s hs]

end roundsInvariance

/-! ## Uniqueness under distinct indices -/

section nodup

variable {seed : MasterSeed} {coins : Coins} (hnodup : IndicesNodup seed coins)
include hnodup

/-- **Two honest queries sharing an index are one query.** -/
theorem query_eq_of_mem_queryIndices {t t' : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed))
    (ht' : t' ∈ queries (coinHashes coins) (honestCallsOf seed)) {name : CoinName}
    (h : name ∈ queryIndices t) (h' : name ∈ queryIndices t') : t = t' := by
  by_contra hne
  have hmap : ((honestIndices seed coins).map id).Nodup := by
    rw [List.map_id]
    exact hnodup
  exact ne_of_nodup_flatMap hmap ht ht' hne h h' rfl

/-- **Two honest rounds at one slot are one round.** -/
theorem round_eq_of_coinIndexOf_eq {t t' : SchemeHashSpec.Domain} {r r' : ℕ}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed))
    (ht' : t' ∈ queries (coinHashes coins) (honestCallsOf seed))
    (hr : r < idealRoundCount t) (hr' : r' < idealRoundCount t') {hmax : r < maxRounds}
    {hmax' : r' < maxRounds}
    (h : coinIndexOf (inputOf' t) r hmax = coinIndexOf (inputOf' t') r' hmax') :
    t = t' ∧ r = r' := by
  refine ⟨query_eq_of_mem_queryIndices hnodup ht ht'
    (name := ⟨.capacityKeyIn, coinIndexOf (inputOf' t) r hmax⟩)
    ((mem_queryIndices_iff t _).2 ⟨r, hr, hmax, rfl⟩)
    ((mem_queryIndices_iff t' _).2 ⟨r', hr', hmax', h⟩), ?_⟩
  exact congrArg (fun slot : CoinSlot ↦ slot.2.1.val) h

/-- **Two honest queries with one slot's address fields and occurrence are one query.** -/
theorem query_eq_of_fields_eq {t t' : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed))
    (ht' : t' ∈ queries (coinHashes coins) (honestCallsOf seed))
    (hfields : slotFields (inputOf' t) = slotFields (inputOf' t'))
    (hocc : occurrenceOf (inputOf' t) = occurrenceOf (inputOf' t')) : t = t' :=
  (round_eq_of_coinIndexOf_eq hnodup ht ht' (zero_lt_idealRoundCount t)
    (zero_lt_idealRoundCount t') (hmax := zero_lt_maxRounds) (hmax' := zero_lt_maxRounds)
    (by simp only [coinIndexOf, hfields, hocc])).1

/-- **The rate coin of a round before the read rounds of its query is read by no answer.** -/
theorem unread_of_lt_readStart {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed)) {r : ℕ} (hr : r < readStart t)
    (hmax : r < maxRounds) : Unread seed coins (coinIndexOf (inputOf' t) r hmax) := by
  intro t' ht' hfields hocc
  obtain rfl := query_eq_of_fields_eq hnodup ht' ht hfields hocc
  exact hr

end nodup

end leanSphincs.Quantum
