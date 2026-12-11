module

public import Quantum.IdealProvenance
public import Quantum.SignerRounds
public import Quantum.CoinValues

@[expose] public section

/-!
# The coins the ideal answers read

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6), towards the sources of the
hidden cells. The ideal answer of a query reads the rate coins of its read rounds only: the last
round of a Keccak-256 query, the rounds from the last absorbed block on of a SHAKE256 query
(`coinHashes_eq_of_rateKey_agree`). So the honest query list, and with it the honest slots
(`honestSlots`, the slots of the rounds of the honest queries, at most `honestRoundBound` many),
do not change with the `capacityKeyIn` and `capacityKeyOut` coins, nor with the rate coin of a
round no answer reads (`queries_coinHashes_setRateKey`): these coins are the sources of the
hidden cells, and a source may be reset without moving the honest queries.

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The ideal states by round -/

section states

variable (coins : Coins)

theorem getElem?_idealStates (input : HashInput) (count k : ℕ) :
    (idealStates coins input count)[k]? =
      if k < count then some (idealState coins input k) else none := by
  rw [idealStates_eq_map coins input count, List.getElem?_map]
  by_cases hk : k < count
  · rw [List.getElem?_range hk]
    simp [hk]
  · rw [List.getElem?_eq_none (by simpa using hk)]
    simp [hk]

theorem getD_idealStates (input : HashInput) (count k : ℕ) :
    (idealStates coins input count).getD k 0 =
      if k < count then idealState coins input k else 0 := by
  rw [List.getD_eq_getElem?_getD, getElem?_idealStates]
  split_ifs <;> rfl

end states

/-! ## The read rounds -/

/-- **The first round an answer reads**: the last round of a Keccak-256 query, the last absorbed
block's round of a SHAKE256 query. -/
def readStart : SchemeHashSpec.Domain → ℕ
  | .inl input => (blocks padFirst input).length - 1
  | .inr (input, _) => (blocks shakePadFirst input).length - 1

/-- **The ideal answer of a query reads the rate coins of its rounds from `readStart` on
only.** -/
theorem coinHashes_eq_of_rateKey_agree (coins coins' : Coins) (t : SchemeHashSpec.Domain)
    (h : ∀ r, readStart t ≤ r → ∀ hr : r < maxRounds,
      coins' ⟨.rateKey, coinIndexOf (inputOf' t) r hr⟩ =
        coins ⟨.rateKey, coinIndexOf (inputOf' t) r hr⟩) :
    coinHashes coins' t = coinHashes coins t := by
  have hstate : ∀ r, readStart t ≤ r → (idealState coins' (inputOf' t) r).1 =
      (idealState coins (inputOf' t) r).1 := by
    intro r hr
    by_cases hmax : r < maxRounds
    · rw [idealState_fst_of_lt coins' _ hmax, idealState_fst_of_lt coins _ hmax, h r hr hmax]
    · rw [idealState_fst_of_le coins' _ (Nat.not_lt.mp hmax),
        idealState_fst_of_le coins _ (Nat.not_lt.mp hmax)]
  cases t with
  | inl input =>
    simp only [coinHashes]
    have hlen : (blocks padFirst input).length = input.length / 136 + 1 := length_blocks _ _
    rw [hlen, getLastD_idealStates, getLastD_idealStates]
    have h1 := hstate (readStart (.inl input)) (le_refl _)
    simp only [inputOf', readStart, hlen, Nat.add_sub_cancel] at h1
    rw [h1]
  | inr call =>
    obtain ⟨input, read⟩ := call
    simp only [coinHashes, squeezeStates]
    refine congrArg (fun g ↦ pure ((bitsEquiv shakeOutputBits).symm g)) (funext fun bit ↦ ?_)
    split_ifs with hbit
    · rw [getD_idealStates, getD_idealStates]
      split_ifs with hk
      · have h1 := hstate ((blocks shakePadFirst input).length - 1 + bit.val / rateBits)
          (Nat.le_add_right _ _)
        simp only [inputOf'] at h1
        rw [h1]
      · rfl
    · rfl

/-! ## Coins no answer reads -/

/-- The coins with the `capacityKeyOut` coin of a slot changed. -/
noncomputable def setKeyOut (coins : Coins) (s : CoinSlot) (v : CapacityBits) : Coins :=
  Function.update coins ⟨.capacityKeyOut, s⟩ v

/-- The coins with the rate coin of a slot changed. -/
noncomputable def setRateKey (coins : Coins) (s : CoinSlot) (v : RateBits) : Coins :=
  Function.update coins ⟨.rateKey, s⟩ v

theorem setKeyOut_rateKey (coins : Coins) (s : CoinSlot) (v : CapacityBits) (index : CoinSlot) :
    setKeyOut coins s v ⟨.rateKey, index⟩ = coins ⟨.rateKey, index⟩ :=
  Function.update_of_ne (by simp) _ _

theorem setRateKey_rateKey_of_ne (coins : Coins) (s : CoinSlot) (v : RateBits) {index : CoinSlot}
    (h : index ≠ s) : setRateKey coins s v ⟨.rateKey, index⟩ = coins ⟨.rateKey, index⟩ :=
  Function.update_of_ne (by simp [h]) _ _

/-- The ideal answers do not look at the `capacityKeyOut` coins. -/
theorem coinHashes_setKeyOut (coins : Coins) (s : CoinSlot) (v : CapacityBits) :
    coinHashes (setKeyOut coins s v) = coinHashes coins := by
  funext t
  exact coinHashes_eq_of_rateKey_agree coins _ t fun r _ hr ↦ setKeyOut_rateKey coins s v _

/-- **A slot no answer reads**: for every honest query at its fields and occurrence, its round
precedes the read rounds. -/
def Unread (seed : MasterSeed) (coins : Coins) (s : CoinSlot) : Prop :=
  ∀ t ∈ queries (coinHashes coins) (honestCallsOf seed),
    slotFields (inputOf' t) = s.1 → occurrenceOf (inputOf' t) = s.2.2 → s.2.1.val < readStart t

/-- The rate coin of a slot no answer reads leaves every honest answer alone. -/
theorem coinHashes_setRateKey_of_unread {seed : MasterSeed} {coins : Coins} {s : CoinSlot}
    (hs : Unread seed coins s) (v : RateBits) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed)) :
    coinHashes (setRateKey coins s v) t = coinHashes coins t := by
  refine coinHashes_eq_of_rateKey_agree coins _ t fun r hr hmax ↦ ?_
  refine setRateKey_rateKey_of_ne coins s v fun heq ↦ ?_
  have hfields : slotFields (inputOf' t) = s.1 := congrArg Prod.fst heq
  have hocc : occurrenceOf (inputOf' t) = s.2.2 := congrArg (fun q ↦ q.2.2) heq
  have hround : r = s.2.1.val := congrArg (fun q ↦ q.2.1.val) heq
  have := hs t ht hfields hocc
  omega

/-- **The honest query list does not change with the rate coin of a slot no answer reads.** -/
theorem queries_coinHashes_setRateKey {seed : MasterSeed} {coins : Coins} {s : CoinSlot}
    (hs : Unread seed coins s) (v : RateBits) :
    queries (coinHashes (setRateKey coins s v)) (honestCallsOf seed) =
      queries (coinHashes coins) (honestCallsOf seed) :=
  queries_eq_of_forall_mem_queries _ _ _ fun _ ht ↦ coinHashes_setRateKey_of_unread hs v ht

theorem queries_coinHashes_setKeyIn (seed : MasterSeed) (coins : Coins) (s : CoinSlot)
    (v : CapacityBits) :
    queries (coinHashes (setKeyIn coins s v)) (honestCallsOf seed) =
      queries (coinHashes coins) (honestCallsOf seed) := by
  rw [coinHashes_setKeyIn]

theorem queries_coinHashes_setKeyOut (seed : MasterSeed) (coins : Coins) (s : CoinSlot)
    (v : CapacityBits) :
    queries (coinHashes (setKeyOut coins s v)) (honestCallsOf seed) =
      queries (coinHashes coins) (honestCallsOf seed) := by
  rw [coinHashes_setKeyOut]

/-! ## The honest slots -/

/-- The slots of the rounds of a query. -/
def querySlots (t : SchemeHashSpec.Domain) : List CoinSlot :=
  (List.range (idealRoundCount t)).filterMap fun r ↦
    if h : r < maxRounds then some (coinIndexOf (inputOf' t) r h) else none

theorem mem_querySlots_iff (t : SchemeHashSpec.Domain) (s : CoinSlot) :
    s ∈ querySlots t ↔
      ∃ r < idealRoundCount t, ∃ h : r < maxRounds,
        s = coinIndexOf (inputOf' t) r h := by
  simp only [querySlots, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨r, hr, hs⟩
    by_cases h : r < maxRounds
    · rw [dite_eq_left h] at hs
      exact ⟨r, hr, h, (Option.some.inj hs).symm⟩
    · rw [dite_eq_right h] at hs
      exact absurd hs (by simp)
  · rintro ⟨r, hr, h, rfl⟩
    exact ⟨r, hr, by rw [dite_eq_left h]⟩

theorem length_querySlots_le (t : SchemeHashSpec.Domain) :
    (querySlots t).length ≤ idealRoundCount t :=
  (List.length_filterMap_le _ _).trans (by rw [List.length_range])

/-- **The honest slots**: the slots of the rounds of the honest queries under the coins. -/
noncomputable def honestSlots (seed : MasterSeed) (coins : Coins) : Finset CoinSlot :=
  ((queries (coinHashes coins) (honestCallsOf seed)).flatMap querySlots).toFinset

theorem mem_honestSlots_iff (seed : MasterSeed) (coins : Coins) (s : CoinSlot) :
    s ∈ honestSlots seed coins ↔ ∃ t ∈ queries (coinHashes coins) (honestCallsOf seed),
      ∃ r < idealRoundCount t, ∃ h : r < maxRounds, s = coinIndexOf (inputOf' t) r h := by
  simp only [honestSlots, List.mem_toFinset, List.mem_flatMap, mem_querySlots_iff]

/-- **The honest slots are at most `honestRoundBound` many.** -/
theorem card_honestSlots_le (seed : MasterSeed) (coins : Coins) :
    (honestSlots seed coins).card ≤ honestRoundBound := by
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_flatMap]
  have hle : ∀ t ∈ queries (coinHashes coins) (honestCallsOf seed),
      (querySlots t).length ≤ (roundsOf (1 : Equiv.Perm SpongeState) t).length := fun t _ ↦
    (length_querySlots_le t).trans (idealRoundCount_eq_length_roundsOf _ t).le
  refine (List.sum_le_sum hle).trans ?_
  have h := roundsLE_honestCallsOf (φ := (1 : Equiv.Perm SpongeState)) (impl := coinHashes coins)
    seed
  rw [RoundsLE, roundsListWith, List.length_flatMap] at h
  exact h

theorem honestSlots_setKeyIn (seed : MasterSeed) (coins : Coins) (s : CoinSlot)
    (v : CapacityBits) : honestSlots seed (setKeyIn coins s v) = honestSlots seed coins := by
  simp only [honestSlots, queries_coinHashes_setKeyIn]

theorem honestSlots_setKeyOut (seed : MasterSeed) (coins : Coins) (s : CoinSlot)
    (v : CapacityBits) : honestSlots seed (setKeyOut coins s v) = honestSlots seed coins := by
  simp only [honestSlots, queries_coinHashes_setKeyOut]

theorem honestSlots_setRateKey {seed : MasterSeed} {coins : Coins} {s : CoinSlot}
    (hs : Unread seed coins s) (v : RateBits) :
    honestSlots seed (setRateKey coins s v) = honestSlots seed coins := by
  simp only [honestSlots, queries_coinHashes_setRateKey hs v]

end leanSphincs.Quantum
