module

public import Quantum.TailTargets
public import Quantum.RateCollisions

@[expose] public section

/-!
# The intermediate ideal hits counted

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e); the per-tail target of
`quantum-security/OPEN-DECISIONS.md` §2). Only whole ideal tails of the pool inputs are exempt
from the target, so an honest path the signer programs could put the event at a proper prefix of
its tail. Along the ideal path that is an `IntermediateHit` (`intermediateHit_of_honestTail`,
`Quantum/TailTargets.lean`): an intermediate ideal rate of a pool input truncates to the coins'
target at its first block. The program cost (S5) excludes it on the good coins. That target is the hash value of the
pool input itself, so the condition is a collision of two rate coins of one Keccak-256 query: the
rate coin of a round before the last, which no answer reads, and the final one.

* `headTarget_coinPoolTable_eq`: the coins' target at the first block of a pool input is the
  truncation of its coin hash (a pool input is the canonical input of its address, or an encoding
  trial at an address without a position).
* `IntermediateCollision`, `intermediateCollision_of_intermediateHit`: the coin condition, a rate
  coin of a round before the last of a Keccak-256 honest query truncating to the query's hash
  value.
* `card_filter_intermediateCollisionAt_le`, `card_filter_intermediateCollision_mul_le`,
  `fraction_intermediateCollision_le`: resetting the unread coin leaves the honest queries and
  their answers alone, so at most `2^944` of its `2^rateBits` values collide; over the at most
  `honestRoundBound` honest slots, the coins with distinct indices and an intermediate collision
  are at most a `honestRoundBound · 2^944 / 2^rateBits = honestRoundBound · 2^-144` fraction.

**Status.** The count of the coin condition of the proper prefixes of the honest tails. The
program cost itself is a later part. No security bound is proved here.
-/

open Finset OracleComp OracleSpec
open scoped ENNReal
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum
open Security Security.Graph Security.PrunedGraph Security.TargetAssignment
open SufCma

variable [Params]

/-! ## The target at a pool input -/

section target

variable {π : Equiv.Perm SpongeState} {seed : MasterSeed} {coins : Coins}

/-- **The coins' target at the first block of a pool input is the truncation of its coin
hash.** -/
theorem headTarget_coinPoolTable_eq {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded seed coins)) {target : Digest}
    (h : headTarget (coinPoolTable π seed coins) (blockBits (firstBlock padFirst input)) =
      some target) :
    target = truncateHash (coinHashes coins (.inl input)).run := by
  let _ : ShakeTable := coinShakeTable coins
  rw [headTarget, blockBytes_blockBits _ (length_firstBlock _ _)] at h
  rcases SeededHashes.poolInput_of_mem_honestPool (coinSeeded seed coins) hin with
    ⟨domain, hs, rfl⟩ | ⟨lay, tree, leaf, counter, -, -, -, rfl⟩
  · rw [slotInput, fieldsOfBytes_firstBlock_tweakable] at h
    unfold coinPoolTable poolTable referenceTable at h
    split at h
    · simp at h
    rename_i position hposition
    obtain rfl := hashFields_injective position.domain_inRange
      (SeededHashes.inRange_of_inTable hs) ((positionAt_some_iff _ _).1 hposition)
    split_ifs at h with hpool
    · simp only [Option.map_some, Option.some.injEq] at h
      rw [← h]
      have hlabel := (coinSeeded seed coins).label_eq_valueAt
        (shakePrefix_coinShakeTable seed coins) hpool
      have htarget := (coinSeeded seed coins).target_eq_valueAt_slotOutput hs
      rw [SeededHashes.target_of_inTable _ hs, Option.some.injEq] at htarget
      exact hlabel.trans htarget.symm
    · rw [boundary_eq_none_of_inTable _ hs] at h
      simp at h
  · rw [SeededHashes.trialInput, fieldsOfBytes_firstBlock_tweakable] at h
    unfold coinPoolTable poolTable referenceTable at h
    split at h
    · simp at h
    rename_i position hposition
    exact absurd (congrArg TweakFields.type ((positionAt_some_iff _ _).1 hposition))
      (type_hashDomainFields_ne_seven (domain_ne_encoding position))

end target

/-! ## The coin condition -/

/-- **An intermediate collision**: the rate coin of a round before the last of a Keccak-256
honest query truncates to the query's hash value. -/
def IntermediateCollision (seed : MasterSeed) (coins : Coins) : Prop :=
  ∃ input : HashInput, (.inl input : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed) ∧
    ∃ i, i + 1 < idealRoundCount (.inl input) ∧ ∃ hmax : i < maxRounds,
      rateDigest (coins ⟨.rateKey, coinIndexOf input i hmax⟩) =
        truncateHash (coinHashes coins (.inl input)).run

/-- **An intermediate ideal hit is an intermediate collision.** -/
theorem intermediateCollision_of_intermediateHit {π : Equiv.Perm SpongeState} {seed : MasterSeed}
    {coins : Coins} (h : IntermediateHit π seed coins) : IntermediateCollision seed coins := by
  obtain ⟨input, hin, round, hround, htarget⟩ := h
  rw [honestPool_coinSeeded_seed coins 0 seed] at hin
  have hq : (.inl input : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed) := by
    obtain ⟨t, ht, hkeccak⟩ := List.mem_filterMap.1 hin
    cases t with
    | inl input' =>
      obtain rfl := Option.some.inj hkeccak
      exact ht
    | inr _ => simp [keccakInputOf] at hkeccak
  have hcount : idealRoundCount (.inl input) = (blocks padFirst input).length := rfl
  have hmax : round < maxRounds :=
    lt_of_lt_of_le (by omega) (idealRoundCount_le_maxRounds 1 seed coins hq)
  simp only [idealState, hmax, ↓reduceDIte] at htarget
  exact ⟨input, hq, round, hround, hmax, headTarget_coinPoolTable_eq hin htarget⟩

/-! ## The count -/

/-- An intermediate collision at the rate coin of a slot. -/
def IntermediateCollisionAt (seed : MasterSeed) (coins : Coins) (a : CoinSlot) : Prop :=
  ∃ input : HashInput, (.inl input : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed) ∧
    ∃ i, i + 1 < idealRoundCount (.inl input) ∧ ∃ hmax : i < maxRounds,
      coinIndexOf input i hmax = a ∧
        rateDigest (coins ⟨.rateKey, a⟩) = truncateHash (coinHashes coins (.inl input)).run

open scoped Classical in
/-- **At a pool slot no answer reads, at most `2^944` values of the rate coin collide**: the
honest queries and their answers do not change with it, and the query of the slot is unique. -/
theorem card_filter_intermediateCollisionAt_le {seed : MasterSeed} {coins : Coins} {a : CoinSlot}
    (h : PoolUnread seed coins a) :
    #(univ.filter fun v : RateBits ↦ IntermediateCollisionAt seed (setRateKey coins a v) a) ≤
      2 ^ 944 := by
  obtain ⟨hnodup, _, hunread⟩ := h
  by_cases hex : ∃ input : HashInput, (.inl input : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed) ∧
      ∃ i, i + 1 < idealRoundCount (.inl input) ∧ ∃ hmax : i < maxRounds,
        coinIndexOf input i hmax = a
  · obtain ⟨input₀, ht₀, i₀, hi₀, hmax₀, hs₀⟩ := hex
    refine (Finset.card_le_card (filter_subset_filter_of_imp univ _ (fun v : RateBits ↦
      rateDigest v = truncateHash (coinHashes coins (.inl input₀)).run) fun v hv ↦ ?_)).trans
      (card_fiber_rateDigest _).le
    obtain ⟨input, ht, i, hi, hmax, hs, heq⟩ := hv
    rw [queries_coinHashes_setRateKey hunread] at ht
    obtain ⟨heq', -⟩ := round_eq_of_coinIndexOf_eq hnodup ht ht₀
      (show i < idealRoundCount (.inl input) by omega)
      (show i₀ < idealRoundCount (.inl input₀) by omega) (hs.trans hs₀.symm)
    cases heq'
    rw [setRateKey_self, coinHashes_setRateKey_of_unread hunread v ht₀] at heq
    exact heq
  · refine le_of_eq_of_le ?_ (Nat.zero_le _)
    refine card_filter_eq_zero_of_forall _ fun v hv ↦ ?_
    obtain ⟨input, ht, i, hi, hmax, hs, _⟩ := hv
    rw [queries_coinHashes_setRateKey hunread] at ht
    exact hex ⟨input, ht, i, hi, hmax, hs⟩

/-- Under distinct indices, an intermediate collision is one at a pool slot no answer reads. -/
theorem exists_poolUnread_of_intermediateCollision {seed : MasterSeed} {coins : Coins}
    (hnodup : IndicesNodup seed coins) (h : IntermediateCollision seed coins) :
    ∃ a, PoolUnread seed coins a ∧ IntermediateCollisionAt seed coins a := by
  obtain ⟨input, ht, i, hi, hmax, heq⟩ := h
  refine ⟨coinIndexOf input i hmax, ⟨hnodup, ?_, unread_of_succ_lt hnodup ht hi hmax⟩,
    input, ht, i, hi, hmax, rfl, heq⟩
  exact (mem_honestSlots_iff seed coins _).2 ⟨_, ht, i, by omega, hmax, rfl⟩

open scoped Classical in
/-- **The coins with distinct indices and an intermediate collision**, counted:
`# · 2^rateBits ≤ |Coins| · honestRoundBound · 2^944`. -/
theorem card_filter_intermediateCollision_mul_le (seed : MasterSeed) :
    #(univ.filter fun coins : Coins ↦ IndicesNodup seed coins ∧ IntermediateCollision seed coins) *
      2 ^ rateBits ≤ Fintype.card Coins * (honestRoundBound * 2 ^ 944) := by
  have hslot : ∀ a : CoinSlot,
      #(univ.filter fun coins : Coins ↦ PoolUnread seed coins a ∧
        IntermediateCollisionAt seed coins a) * 2 ^ rateBits ≤
        #(univ.filter fun coins : Coins ↦ PoolUnread seed coins a) * 2 ^ 944 := by
    intro a
    have h := card_filter_and_mul_le_update (Slot := CoinName)
      (Value := fun name ↦ SpongeKind.Val name.1) ⟨.rateKey, a⟩
      (fun coins ↦ PoolUnread seed coins a) (fun coins ↦ IntermediateCollisionAt seed coins a)
      (fun coins v ↦ poolUnread_setRateKey_iff seed coins a v) (2 ^ 944)
      (fun coins hU ↦ card_filter_intermediateCollisionAt_le hU)
    rwa [card_val_rateKey] at h
  calc #(univ.filter fun coins : Coins ↦
          IndicesNodup seed coins ∧ IntermediateCollision seed coins) * 2 ^ rateBits
      ≤ (∑ a : CoinSlot, #(univ.filter fun coins : Coins ↦
          PoolUnread seed coins a ∧ IntermediateCollisionAt seed coins a)) * 2 ^ rateBits :=
        Nat.mul_le_mul_right _ (@card_filter_exists_le Coins _ (Classical.decEq _) CoinSlot univ
          (fun a coins ↦ PoolUnread seed coins a ∧ IntermediateCollisionAt seed coins a)
          inferInstance
          (fun coins ↦ IndicesNodup seed coins ∧ IntermediateCollision seed coins) inferInstance
          fun coins hcoins ↦ by
            obtain ⟨a, ha⟩ := exists_poolUnread_of_intermediateCollision hcoins.1 hcoins.2
            exact ⟨a, by simp, ha⟩)
    _ = ∑ a : CoinSlot, #(univ.filter fun coins : Coins ↦
          PoolUnread seed coins a ∧ IntermediateCollisionAt seed coins a) * 2 ^ rateBits :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ a : CoinSlot, #(univ.filter fun coins : Coins ↦ PoolUnread seed coins a) *
          2 ^ 944 := Finset.sum_le_sum fun a _ ↦ hslot a
    _ = (∑ coins : Coins, #(univ.filter fun a : CoinSlot ↦ PoolUnread seed coins a)) *
          2 ^ 944 := by
        rw [← Finset.sum_mul]
        refine congrArg (· * 2 ^ 944) ?_
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ (∑ _coins : Coins, honestRoundBound) * 2 ^ 944 := by
        refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun coins _ ↦ ?_)
        refine (Finset.card_le_card (filter_subset_filter_of_imp univ _
          (fun a ↦ a ∈ honestSlots seed coins) fun a ha ↦ ha.2.1)).trans ?_
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact card_honestSlots_le seed coins
    _ = Fintype.card Coins * (honestRoundBound * 2 ^ 944) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]

open scoped Classical in
/-- **The coins with distinct indices and an intermediate collision are at most a
`honestRoundBound · 2^-144` fraction.** -/
theorem fraction_intermediateCollision_le (seed : MasterSeed) :
    (#(univ.filter fun coins : Coins ↦ IndicesNodup seed coins ∧
        IntermediateCollision seed coins) : ℝ≥0∞) ≤
      Fintype.card Coins * ((honestRoundBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 144)⁻¹) := by
  have h := (Nat.cast_le (α := ℝ≥0∞)).2 (card_filter_intermediateCollision_mul_le seed)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat] at h
  refine (le_mul_inv_of_mul_le h).trans (le_of_eq ?_)
  have hsplit : ((2 : ℝ≥0∞) ^ rateBits) = 2 ^ 944 * 2 ^ 144 := by
    rw [← pow_add]
  rw [hsplit, ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
    (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
  have hcancel : ((2 : ℝ≥0∞) ^ 944) * ((2 : ℝ≥0∞) ^ 944)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  calc (Fintype.card Coins : ℝ≥0∞) * (honestRoundBound * 2 ^ 944) *
        (((2 : ℝ≥0∞) ^ 944)⁻¹ * ((2 : ℝ≥0∞) ^ 144)⁻¹)
      = Fintype.card Coins * (honestRoundBound * ((2 : ℝ≥0∞) ^ 144)⁻¹) *
          (((2 : ℝ≥0∞) ^ 944) * ((2 : ℝ≥0∞) ^ 944)⁻¹) := by
        have key : ∀ c r A B : ℝ≥0∞, c * (r * A) * (A⁻¹ * B) = c * (r * B) * (A * A⁻¹) := by
          intros
          ring
        exact key _ _ _ _
    _ = _ := by rw [hcancel, mul_one]

end leanSphincs.Quantum
