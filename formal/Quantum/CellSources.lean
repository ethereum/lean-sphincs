module

public import Quantum.SlotUniqueness
public import Quantum.SqueezeAveraging

@[expose] public section

/-!
# The sources of the hidden cells

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6): the coin-level half of the
adaptive bound of the sector weights. A hidden cell of the ideal history at reconstructed coins
(`Reconstructed`: the coins of the sum with the `capacityKeyIn` coins of the squeeze slots read
off the keys at the squeeze cells) that is neither a squeeze cell nor a head cell (`headCells`,
the first blocks of the honest queries) names a source coin of its query, and the source's value
lies in a set of candidates (`sourceValues`) computed from the cell, the other coins and the keys
(`exists_source`): the `capacityKeyIn` cell of a later round is the rate coin of the round before
plus the block, read by no answer (`unread_of_lt_readStart`); the `capacityKeyOut` cell of an
absorbing round is the inner permutation's rate at the round's `capacityKeyIn` coin, of a
squeeze round at the key the register carries at the squeeze cell plus the previous round's
`capacityKeyOut` coin; the `rateKey` cell is the round's `capacityKeyOut` coin. The candidates
do not change with the source coin (`sourceValues_setKeyIn`, `sourceValues_setKeyOut`,
`sourceValues_setRateKey`), and over all coin names they weigh at most `sourceRate K`
(`sum_card_sourceValues_le`) when the inner permutation's fibres over the rates of the honest
rounds are at most `K` (`GoodHonestFibers`, `FiberBound`).

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec Finset
open leanSphincs.Keccak (padFirst shakePadFirst)
open scoped ENNReal

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The rate entering a round -/

/-- **The rate entering a round of a query**: the rate coin of the round before it, `0` at
round `0`, plus the block. -/
def rateEntering (coins : Coins) (tr : SchemeHashSpec.Domain × ℕ) : RateBits :=
  (stateBefore coins (inputOf' tr.1) 0 0 tr.2).1 + (blocksOf tr.1).getD tr.2 0

theorem rateEntering_eq_of_rateKey_agree {coins coins' : Coins}
    (h : ∀ s, coins' ⟨.rateKey, s⟩ = coins ⟨.rateKey, s⟩) (tr : SchemeHashSpec.Domain × ℕ) :
    rateEntering coins' tr = rateEntering coins tr := by
  unfold rateEntering
  rw [stateBefore_zero, stateBefore_zero]
  by_cases h0 : tr.2 = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases hmax : tr.2 - 1 < maxRounds
    · rw [idealState_fst_of_lt coins' _ hmax, idealState_fst_of_lt coins _ hmax, h]
    · rw [idealState_fst_of_le coins' _ (Nat.not_lt.mp hmax),
        idealState_fst_of_le coins _ (Nat.not_lt.mp hmax)]

theorem rateEntering_setKeyIn (coins : Coins) (s : CoinSlot) (v : CapacityBits)
    (tr : SchemeHashSpec.Domain × ℕ) :
    rateEntering (setKeyIn coins s v) tr = rateEntering coins tr :=
  rateEntering_eq_of_rateKey_agree (fun _ ↦ by rw [setKeyIn_rateKey]) tr

theorem rateEntering_setKeyOut (coins : Coins) (s : CoinSlot) (v : CapacityBits)
    (tr : SchemeHashSpec.Domain × ℕ) :
    rateEntering (setKeyOut coins s v) tr = rateEntering coins tr :=
  rateEntering_eq_of_rateKey_agree (fun _ ↦ setKeyOut_rateKey coins s v _) tr

/-! ## The fibres of the inner permutation -/

/-- The size of the fibre of the rate the inner permutation leaves, over the capacities, at a
rate entering: the capacities `v` with `(π (x, v)).1 = y`. -/
def fiberCard (π : Equiv.Perm SpongeState) (x y : RateBits) : ℕ :=
  (univ.filter fun v : CapacityBits ↦ (π (x, v)).1 = y).card

/-- **A bounded fibre at a rate entering**: at most `K` capacities lead to any one rate. -/
def FiberBound (π : Equiv.Perm SpongeState) (x : RateBits) (K : ℕ) : Prop :=
  ∀ y, fiberCard π x y ≤ K

/-- **Good fibres of the honest rounds**: the fibres are bounded by `K` at the rate entering
every honest round and at the rate coin of every honest slot. -/
def GoodHonestFibers (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) (K : ℕ) :
    Prop :=
  (∀ tr ∈ queryRounds seed coins, FiberBound π (rateEntering coins tr) K) ∧
    ∀ s, roundsAt seed coins s ≠ [] → FiberBound π (coins ⟨.rateKey, s⟩) K

/-- A shifted fibre has the size of the fibre. -/
theorem card_filter_addLeft_eq_fiberCard (π : Equiv.Perm SpongeState) (x y : RateBits)
    (k : CapacityBits) :
    (univ.filter fun v : CapacityBits ↦ (π (x, k + v)).1 = y).card = fiberCard π x y :=
  Finset.card_equiv (Equiv.addLeft k) fun v ↦ by simp

/-! ## Head cells and reconstructed coins -/

/-- **The head cells**: the first blocks of the honest queries, the `capacityKeyIn` cells of
their rounds `0`. -/
def headCells (seed : MasterSeed) (coins : Coins) : Set RateBits :=
  {b | ∃ t ∈ queries (coinHashes coins) (honestCallsOf seed), b = (blocksOf t).getD 0 0}

/-- **Reconstructed coins**: coins agreeing with `coins` except at the `capacityKeyIn` coins of
the squeeze slots, where they carry the key `keys` reads at the squeeze cell, shifted by the
`capacityKeyOut` coin of the previous round. -/
structure Reconstructed (seed : MasterSeed) (coins : Coins) (keys : KeyTriple RateBits CapacityBits)
    (c : Coins) : Prop where
  /-- The `capacityKeyOut` coins agree. -/
  capacityKeyOut : ∀ s, c ⟨.capacityKeyOut, s⟩ = coins ⟨.capacityKeyOut, s⟩
  /-- The rate coins agree. -/
  rateKey : ∀ s, c ⟨.rateKey, s⟩ = coins ⟨.rateKey, s⟩
  /-- The `capacityKeyIn` coins agree off the squeeze slots. -/
  absorbed : ∀ s ∉ squeezeSlots seed coins, c ⟨.capacityKeyIn, s⟩ = coins ⟨.capacityKeyIn, s⟩
  /-- At a squeeze slot the `capacityKeyIn` coin is the key at the squeeze cell, shifted. -/
  squeeze : ∀ s ∈ squeezeSlots seed coins,
    c ⟨.capacityKeyIn, s⟩ = keys.1 (squeezeCell coins s) + coins ⟨.capacityKeyOut, prevSlot s⟩

/-- The coins the sector sets measure a basis state at are reconstructed. -/
theorem reconstructed_setKeysOn (seed : MasterSeed) (coins : Coins)
    (keys : KeyTriple RateBits CapacityBits) :
    Reconstructed seed coins keys (setKeysOn (squeezeSlots seed coins) coins fun s ↦
      keys.1 (squeezeCell coins s) + coins ⟨.capacityKeyOut, prevSlot s⟩) where
  capacityKeyOut _ := rfl
  rateKey _ := rfl
  absorbed s hs := by simp [setKeysOn, hs]
  squeeze s hs := by simp [setKeysOn, hs]

section reconstructed

variable {seed : MasterSeed} {coins : Coins} {keys : KeyTriple RateBits CapacityBits} {c : Coins}
  (hc : Reconstructed seed coins keys c)
include hc

theorem Reconstructed.coinHashes_eq : coinHashes c = coinHashes coins := by
  funext t
  exact coinHashes_eq_of_rateKey_agree coins c t fun _ _ _ ↦ hc.rateKey _

theorem Reconstructed.queries_eq :
    queries (coinHashes c) (honestCallsOf seed) =
      queries (coinHashes coins) (honestCallsOf seed) := by
  rw [hc.coinHashes_eq]

theorem Reconstructed.squeezeSlots_eq : squeezeSlots seed c = squeezeSlots seed coins := by
  simp only [squeezeSlots, shakeCalls, hc.coinHashes_eq]

theorem Reconstructed.squeezeCell_eq (s : CoinSlot) : squeezeCell c s = squeezeCell coins s :=
  hc.rateKey _

theorem Reconstructed.squeezeCells_eq : squeezeCells seed c = squeezeCells seed coins := by
  simp only [squeezeCells, hc.squeezeSlots_eq]
  exact Finset.image_congr fun slot _ ↦ hc.squeezeCell_eq slot

theorem Reconstructed.rateEntering_eq (tr : SchemeHashSpec.Domain × ℕ) :
    rateEntering c tr = rateEntering coins tr :=
  rateEntering_eq_of_rateKey_agree hc.rateKey tr

theorem Reconstructed.idealState_eq (input : HashInput) (r : ℕ) :
    idealState c input r = idealState coins input r := by
  by_cases h : r < maxRounds
  · simp only [idealState, dite_eq_left h, idealStateAfter, hc.rateKey, hc.capacityKeyOut]
  · simp only [idealState, dite_eq_right h]

theorem Reconstructed.stateBefore_eq (input : HashInput) (r : ℕ) :
    stateBefore c input 0 0 r = stateBefore coins input 0 0 r := by
  rw [stateBefore_zero, stateBefore_zero, hc.idealState_eq]

theorem Reconstructed.roundsAt_eq (s : CoinSlot) : roundsAt seed c s = roundsAt seed coins s := by
  simp only [roundsAt, queryRounds, hc.coinHashes_eq]

theorem Reconstructed.indicesNodup_iff : IndicesNodup seed c ↔ IndicesNodup seed coins := by
  simp only [IndicesNodup, honestIndices, hc.coinHashes_eq]

end reconstructed

/-! ## The source values -/

open scoped Classical in
/-- **The source values of a hidden cell at a coin name**: the candidates for the coin's value
under which the cell is a cell of the coin's round. The `capacityKeyIn` cell `x` sources the rate
coin of a round no answer reads, with the candidates `x` minus the block of the round after; the
`capacityKeyOut` cell `y` sources the `capacityKeyIn` coin of a round, with the fibre of `y` over
the rate entering the round, or the `capacityKeyOut` coin of a round followed by a squeeze round,
with the fibre of `y` at the rate coin of the round, shifted by the key at that cell; the
`rateKey` cell sources the `capacityKeyOut` coin of a round, with the cell itself. A fibre
larger than `K` is left out, so that the candidates weigh little whatever the coins. -/
noncomputable def sourceValues (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
    (keys : KeyTriple RateBits CapacityBits) (K : ℕ) :
    SpongeCell RateBits CapacityBits → (name : CoinName) → Finset (SpongeKind.Val name.1)
  | .capacityKeyIn x, ⟨.rateKey, s⟩ =>
    if Unread seed coins s then
      (roundsAt seed coins s).toFinset.image fun tr ↦ x + -(blocksOf tr.1).getD (tr.2 + 1) 0
    else ∅
  | .capacityKeyOut y, ⟨.capacityKeyIn, s⟩ =>
    (roundsAt seed coins s).toFinset.biUnion fun tr ↦
      if fiberCard π (rateEntering coins tr) y ≤ K then
        univ.filter fun v : CapacityBits ↦ (π (rateEntering coins tr, v)).1 = y
      else ∅
  | .capacityKeyOut y, ⟨.capacityKeyOut, s⟩ =>
    if roundsAt seed coins s = [] ∨ K < fiberCard π (coins ⟨.rateKey, s⟩) y then ∅ else
      univ.filter fun v : CapacityBits ↦
        (π (coins ⟨.rateKey, s⟩, keys.1 (coins ⟨.rateKey, s⟩) + v)).1 = y
  | .rateKey capacity, ⟨.capacityKeyOut, s⟩ =>
    if roundsAt seed coins s = [] then ∅ else {capacity}
  | _, _ => ∅

section values

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
  (keys : KeyTriple RateBits CapacityBits) (K : ℕ)

/-- The source values do not change with the `capacityKeyIn` coin of the name. -/
theorem sourceValues_setKeyIn (cell : SpongeCell RateBits CapacityBits) (s : CoinSlot)
    (v : CapacityBits) :
    sourceValues π seed (setKeyIn coins s v) keys K cell ⟨.capacityKeyIn, s⟩ =
      sourceValues π seed coins keys K cell ⟨.capacityKeyIn, s⟩ := by
  cases cell with
  | capacityKeyIn x => rfl
  | capacityKeyOut y =>
    show (roundsAt seed (setKeyIn coins s v) s).toFinset.biUnion _ = _
    simp only [roundsAt_setKeyIn, rateEntering_setKeyIn]
    rfl
  | rateKey capacity => rfl

/-- The source values do not change with the `capacityKeyOut` coin of the name. -/
theorem sourceValues_setKeyOut (cell : SpongeCell RateBits CapacityBits) (s : CoinSlot)
    (v : CapacityBits) :
    sourceValues π seed (setKeyOut coins s v) keys K cell ⟨.capacityKeyOut, s⟩ =
      sourceValues π seed coins keys K cell ⟨.capacityKeyOut, s⟩ := by
  cases cell with
  | capacityKeyIn x => rfl
  | capacityKeyOut y =>
    show (if roundsAt seed (setKeyOut coins s v) s = [] ∨ _ then ∅ else _) = _
    simp only [roundsAt_setKeyOut, setKeyOut_rateKey]
    rfl
  | rateKey capacity =>
    show (if roundsAt seed (setKeyOut coins s v) s = [] then ∅ else _) = _
    simp only [roundsAt_setKeyOut]
    rfl

open scoped Classical in
/-- The source values do not change with the rate coin of the name. -/
theorem sourceValues_setRateKey (cell : SpongeCell RateBits CapacityBits) (s : CoinSlot)
    (v : RateBits) :
    sourceValues π seed (setRateKey coins s v) keys K cell ⟨.rateKey, s⟩ =
      sourceValues π seed coins keys K cell ⟨.rateKey, s⟩ := by
  cases cell with
  | capacityKeyIn x =>
    show (if Unread seed (setRateKey coins s v) s then _ else ∅) = (if Unread seed coins s then _
      else ∅)
    by_cases hs : Unread seed coins s
    · rw [ite_eq_left ((unread_setRateKey_iff seed coins s v).2 hs), ite_eq_left hs,
        roundsAt_setRateKey seed coins s hs]
    · rw [ite_eq_right (fun h ↦ hs ((unread_setRateKey_iff seed coins s v).1 h)), ite_eq_right hs]
  | capacityKeyOut y => rfl
  | rateKey capacity => rfl

open scoped Classical in
/-- **The source values at a name are at most `K + 1` per honest round at its slot.** -/
theorem card_sourceValues_le (cell : SpongeCell RateBits CapacityBits) (kind : SpongeKind)
    (s : CoinSlot) :
    (sourceValues π seed coins keys K cell ⟨kind, s⟩).card ≤
      (roundsAt seed coins s).length * (K + 1) := by
  have hne : roundsAt seed coins s ≠ [] → 1 ≤ (roundsAt seed coins s).length := fun h ↦
    List.length_pos_of_ne_nil h
  have hempty : ∀ {α : Type} [Fintype α] [DecidableEq α], (∅ : Finset α).card ≤
      (roundsAt seed coins s).length * (K + 1) := fun {_} _ _ ↦ by simp
  cases cell with
  | capacityKeyIn x =>
    cases kind with
    | capacityKeyIn => exact hempty
    | capacityKeyOut => exact hempty
    | rateKey =>
      show (if Unread seed coins s then _ else (∅ : Finset RateBits)).card ≤ _
      split_ifs
      · exact Finset.card_image_le.trans ((List.toFinset_card_le _).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos K)))
      · exact hempty
  | capacityKeyOut y =>
    cases kind with
    | capacityKeyIn =>
      show ((roundsAt seed coins s).toFinset.biUnion _).card ≤ _
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum (g := fun _ : SchemeHashSpec.Domain × ℕ ↦ K)
        fun tr _ ↦ ?_).trans ?_
      · split_ifs with h
        · exact h
        · simp
      · rw [Finset.sum_const, smul_eq_mul]
        exact (Nat.mul_le_mul_right K (List.toFinset_card_le _)).trans
          (Nat.mul_le_mul_left _ (Nat.le_succ K))
    | capacityKeyOut =>
      show (if roundsAt seed coins s = [] ∨ _ then (∅ : Finset CapacityBits) else _).card ≤ _
      split_ifs with h
      · exact hempty
      · rw [card_filter_addLeft_eq_fiberCard]
        rw [not_or, Nat.not_lt] at h
        exact h.2.trans ((Nat.le_succ K).trans (Nat.le_mul_of_pos_left _ (hne h.1)))
    | rateKey => exact hempty
  | rateKey capacity =>
    cases kind with
    | capacityKeyIn => exact hempty
    | capacityKeyOut =>
      show (if roundsAt seed coins s = [] then (∅ : Finset CapacityBits) else {capacity}).card ≤ _
      split_ifs with h
      · exact hempty
      · rw [Finset.card_singleton]
        exact (hne h).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos K))
    | rateKey => exact hempty

end values

/-- **The source rate**: the weight of the source values over all coin names under good fibres
bounded by `K`: `K + 1` candidates per honest round at each of the three kinds, against the
values of the kind. -/
noncomputable def sourceRate (K : ℕ) : ℝ≥0∞ :=
  (K + 1) * ((Fintype.card CapacityBits : ℝ≥0∞)⁻¹ * honestRoundBound) +
    (K + 1) * ((Fintype.card CapacityBits : ℝ≥0∞)⁻¹ * honestRoundBound) +
    (K + 1) * ((Fintype.card RateBits : ℝ≥0∞)⁻¹ * honestRoundBound)

theorem sum_univ_spongeKind {M : Type*} [AddCommMonoid M] (g : SpongeKind → M) :
    ∑ kind, g kind = g .capacityKeyIn + g .capacityKeyOut + g .rateKey := by
  rw [show (univ : Finset SpongeKind) = {.capacityKeyIn, .capacityKeyOut, .rateKey} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

/-- **The source values over all coin names weigh at most the source rate.** -/
theorem sum_card_sourceValues_le (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
    (keys : KeyTriple RateBits CapacityBits) (K : ℕ) (cell : SpongeCell RateBits CapacityBits) :
    ∑ name : CoinName, ((sourceValues π seed coins keys K cell name).card : ℝ≥0∞) *
      (Fintype.card (SpongeKind.Val name.1) : ℝ≥0∞)⁻¹ ≤ sourceRate K := by
  have hlen : ∑ s, ((roundsAt seed coins s).length : ℝ≥0∞) ≤ honestRoundBound := by
    rw [← Nat.cast_sum]
    exact_mod_cast sum_length_roundsAt_le seed coins
  have hkind : ∀ kind : SpongeKind,
      ∑ s, ((sourceValues π seed coins keys K cell ⟨kind, s⟩).card : ℝ≥0∞) *
        (Fintype.card (SpongeKind.Val kind) : ℝ≥0∞)⁻¹ ≤
      (K + 1) * ((Fintype.card (SpongeKind.Val kind) : ℝ≥0∞)⁻¹ * honestRoundBound) :=
    fun kind ↦ by
      calc ∑ s, ((sourceValues π seed coins keys K cell ⟨kind, s⟩).card : ℝ≥0∞) *
            (Fintype.card (SpongeKind.Val kind) : ℝ≥0∞)⁻¹
          ≤ ∑ s, (((roundsAt seed coins s).length * (K + 1) : ℕ) : ℝ≥0∞) *
            (Fintype.card (SpongeKind.Val kind) : ℝ≥0∞)⁻¹ :=
            Finset.sum_le_sum fun s _ ↦
              mul_le_mul'
                (by exact_mod_cast card_sourceValues_le π seed coins keys K cell kind s) le_rfl
        _ = (K + 1) * ((Fintype.card (SpongeKind.Val kind) : ℝ≥0∞)⁻¹ *
            ∑ s, ((roundsAt seed coins s).length : ℝ≥0∞)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            push_cast
            ring
        _ ≤ (K + 1) * ((Fintype.card (SpongeKind.Val kind) : ℝ≥0∞)⁻¹ * honestRoundBound) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl hlen)
  rw [Fintype.sum_sigma, sum_univ_spongeKind]
  exact add_le_add (add_le_add (hkind .capacityKeyIn) (hkind .capacityKeyOut)) (hkind .rateKey)

/-! ## The squeeze rounds -/

/-- The block of a SHAKE256 query at or after its absorbed blocks is `0`. -/
theorem getElem_blocksOf_inr_of_le (call : HashInput × ShakeRead) {i : ℕ}
    (hle : absorbedCount call ≤ i) (hi : i < (blocksOf (.inr call)).length) :
    (blocksOf (.inr call))[i] = 0 := by
  simp only [blocksOf] at hi ⊢
  rw [List.getElem_append_right hle, List.getElem_replicate]

/-- A round of an honest SHAKE256 query at or after its absorbed blocks is a squeeze slot. -/
theorem mem_squeezeSlots_of_le {seed : MasterSeed} {coins : Coins} {call : HashInput × ShakeRead}
    (hcall : (.inr call : SchemeHashSpec.Domain) ∈ queries (coinHashes coins) (honestCallsOf seed))
    {i : ℕ} (hle : absorbedCount call ≤ i) (hi : i < idealRoundCount (.inr call))
    (hmax : i < maxRounds) : coinIndexOf call.1 i hmax ∈ squeezeSlots seed coins := by
  refine (mem_squeezeSlots_iff seed coins _).2 ⟨call, ?_, i - absorbedCount call, ?_, ?_, ?_⟩
  · simp only [shakeCalls, List.mem_filterMap]
    exact ⟨.inr call, hcall, rfl⟩
  · unfold absorbedCount at hle ⊢
    simp only [idealRoundCount] at hi
    omega
  · omega
  · exact coinIndexOf_congr _ (by omega) _ _

/-- One is at most the absorbed blocks of a call. -/
theorem one_le_absorbedCount (call : HashInput × ShakeRead) : 1 ≤ absorbedCount call := by
  simp only [absorbedCount, length_blocks]
  omega

section source

variable (π : Equiv.Perm SpongeState) {seed : MasterSeed} {coins : Coins}
  (hnodup : IndicesNodup seed coins) {keys : KeyTriple RateBits CapacityBits} {c : Coins}
  (hc : Reconstructed seed coins keys c) {K : ℕ} (hfib : GoodHonestFibers π seed coins K)
include hnodup

/-- A squeeze slot of a round of an honest query: the query is a SHAKE256 call and the round is
at or after its absorbed blocks. -/
theorem squeeze_of_mem_squeezeSlots {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed)) {i : ℕ} (hi : i < idealRoundCount t)
    (hmax : i < maxRounds) (hsq : coinIndexOf (inputOf' t) i hmax ∈ squeezeSlots seed coins) :
    ∃ call : HashInput × ShakeRead, t = .inr call ∧ absorbedCount call ≤ i := by
  obtain ⟨call, hcall, k, hk, h, heq⟩ := (mem_squeezeSlots_iff seed coins _).1 hsq
  have hcall' : (.inr call : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed) := by
    simp only [shakeCalls, List.mem_filterMap] at hcall
    obtain ⟨t', ht', hcall'⟩ := hcall
    cases t' with
    | inl _ => exact absurd hcall' (by simp [shakeCallOf])
    | inr call' =>
      obtain rfl := Option.some.inj hcall'
      exact ht'
  have hlt : absorbedCount call + k < idealRoundCount (.inr call) := by
    simp only [idealRoundCount, absorbedCount]
    omega
  obtain ⟨rfl, hik⟩ := round_eq_of_coinIndexOf_eq hnodup ht hcall' hi hlt heq
  exact ⟨call, rfl, by omega⟩

include hc hfib

open scoped Classical in
/-- **Every hidden cell off the squeeze cells and the head cells has a source.** A record of
the ideal history at reconstructed coins whose cell is neither a squeeze cell nor a head cell
is a record of an honest query, and one of the query's own coins has, under the coins of the
sum, a value among the source values of the cell at that name. -/
theorem exists_source {record : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    (hrec : record ∈ idealHistory π seed c)
    (hsq : ∀ s ∈ squeezeSlots seed coins, record.1.cell ≠ ⟨.capacityKeyIn, squeezeCell coins s⟩)
    (hhead : ∀ b ∈ headCells seed coins, record.1.cell ≠ ⟨.capacityKeyIn, b⟩) :
    ∃ t ∈ queries (coinHashes coins) (honestCallsOf seed), record ∈ idealRecords π c t ∧
      ∃ name ∈ ownCoins (slotFields (inputOf' t)) (occurrenceOf (inputOf' t)),
        coins name ∈ sourceValues π seed coins keys K (spongeCellOf record.1.cell) name := by
  obtain ⟨t, ht, hrec⟩ := List.mem_flatMap.1 hrec
  rw [hc.queries_eq] at ht
  refine ⟨t, ht, hrec, ?_⟩
  have hle : idealRoundCount t ≤ maxRounds := idealRoundCount_le_maxRounds π seed coins ht
  obtain ⟨i, hi, hmax, hround⟩ := (mem_idealRecords_iff π c t hle record).1 hrec
  have hi' : i < idealRoundCount t := by rwa [length_blocksOf] at hi
  have hti : (t, i) ∈ roundsAt seed coins (coinIndexOf (inputOf' t) i hmax) :=
    (mem_roundsAt_iff seed coins _ t i).2 ⟨ht, hi', hmax, rfl⟩
  have hgetD : (blocksOf t).getD i 0 = (blocksOf t)[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  rcases (mem_idealRound_iff π c _ _ _ record).1 hround with rfl | rfl | rfl
  · -- the `capacityKeyIn` cell: the rate coin of the round before plus the block
    change ∃ name ∈ _, coins name ∈ sourceValues π seed coins keys K
      (.capacityKeyIn ((stateBefore c (inputOf' t) 0 0 i).1 + (blocksOf t)[i])) name
    cases i with
    | zero =>
      exfalso
      refine hhead _ ⟨t, ht, rfl⟩ ?_
      change (⟨.capacityKeyIn, (stateBefore c (inputOf' t) 0 0 0).1 + (blocksOf t)[0]⟩ :
        Σ k, SpongeKind.Cell k) = _
      rw [stateBefore_zero, ite_eq_left rfl, Prod.fst_zero, zero_add, hgetD]
    | succ r =>
      have hr : r < maxRounds := Nat.lt_of_succ_lt hmax
      have hstate : (stateBefore c (inputOf' t) 0 0 (r + 1)).1 =
          coins ⟨.rateKey, coinIndexOf (inputOf' t) r hr⟩ := by
        rw [stateBefore_zero, ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel,
          idealState_fst_of_lt c _ hr, hc.rateKey]
      rw [hstate]
      -- the round before is read by no answer: the cell is not a squeeze cell
      have hunread : Unread seed coins (coinIndexOf (inputOf' t) r hr) := by
        refine unread_of_lt_readStart hnodup ht ?_ hr
        cases t with
        | inl input =>
          simp only [idealRoundCount] at hi'
          simp only [readStart]
          omega
        | inr call =>
          by_cases hlt : r + 1 < absorbedCount call
          · simp only [absorbedCount] at hlt
            simp only [readStart]
            omega
          · exfalso
            have hle' : absorbedCount call ≤ r + 1 := Nat.not_lt.mp hlt
            refine hsq _ (mem_squeezeSlots_of_le ht hle' hi' hmax) ?_
            change (⟨.capacityKeyIn, (stateBefore c (inputOf' (.inr call)) 0 0 (r + 1)).1 +
              (blocksOf (.inr call))[r + 1]⟩ : Σ k, SpongeKind.Cell k) = _
            rw [hstate, getElem_blocksOf_inr_of_le call hle' hi, add_zero, squeezeCell,
              prevSlot_coinIndexOf]
            rfl
      refine ⟨⟨.rateKey, coinIndexOf (inputOf' t) r hr⟩, mem_ownCoins _ _ _ ⟨r, hr⟩, ?_⟩
      change coins ⟨.rateKey, coinIndexOf (inputOf' t) r hr⟩ ∈
        if Unread seed coins (coinIndexOf (inputOf' t) r hr) then _ else ∅
      rw [ite_eq_left hunread]
      refine Finset.mem_image.2 ⟨(t, r), List.mem_toFinset.2 ((mem_roundsAt_iff seed coins _ t r).2
        ⟨ht, Nat.lt_of_succ_lt hi', hr, rfl⟩), ?_⟩
      change coins ⟨.rateKey, coinIndexOf (inputOf' t) r hr⟩ + (blocksOf t)[r + 1] +
        -(blocksOf t).getD (r + 1) 0 = _
      rw [hgetD, add_neg_cancel_right]
  · -- the `capacityKeyOut` cell: the inner permutation's rate at the round's key
    have hperm : permutedState π c (coinIndexOf (inputOf' t) i hmax)
        (stateBefore c (inputOf' t) 0 0 i) (blocksOf t)[i] = π (rateEntering coins (t, i),
          c ⟨.capacityKeyIn, coinIndexOf (inputOf' t) i hmax⟩) := by
      unfold permutedState
      refine congrArg π (Prod.ext ?_ ?_)
      · change (stateBefore c (inputOf' t) 0 0 i).1 + (blocksOf t)[i] = _
        rw [rateEntering, hgetD, hc.stateBefore_eq]
      · change (stateBefore c (inputOf' t) 0 0 i).2 +
          (c ⟨.capacityKeyIn, coinIndexOf (inputOf' t) i hmax⟩ +
            -(stateBefore c (inputOf' t) 0 0 i).2) = _
        rw [add_comm, neg_add_cancel_right]
    change ∃ name ∈ _, coins name ∈ sourceValues π seed coins keys K
      (.capacityKeyOut (permutedState π c (coinIndexOf (inputOf' t) i hmax)
        (stateBefore c (inputOf' t) 0 0 i) (blocksOf t)[i]).1) name
    rw [hperm]
    by_cases hsqz : coinIndexOf (inputOf' t) i hmax ∈ squeezeSlots seed coins
    · -- a squeeze round: the key at the squeeze cell plus the previous `capacityKeyOut` coin
      obtain ⟨call, rfl, hle'⟩ := squeeze_of_mem_squeezeSlots hnodup ht hi' hmax hsqz
      obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by have := one_le_absorbedCount call; omega⟩
      have hr : r < maxRounds := Nat.lt_of_succ_lt hmax
      have hprev : prevSlot (coinIndexOf (inputOf' (.inr call)) (r + 1) hmax) =
          coinIndexOf (inputOf' (.inr call)) r hr :=
        prevSlot_coinIndexOf _ r hmax
      have hkey : c ⟨.capacityKeyIn, coinIndexOf (inputOf' (.inr call)) (r + 1) hmax⟩ =
          keys.1 (coins ⟨.rateKey, coinIndexOf (inputOf' (.inr call)) r hr⟩) +
            coins ⟨.capacityKeyOut, coinIndexOf (inputOf' (.inr call)) r hr⟩ := by
        rw [hc.squeeze _ hsqz, squeezeCell, hprev]
      have hrate : rateEntering coins (.inr call, r + 1) =
          coins ⟨.rateKey, coinIndexOf (inputOf' (.inr call)) r hr⟩ := by
        rw [rateEntering, hgetD, getElem_blocksOf_inr_of_le call hle' hi, add_zero,
          stateBefore_zero, ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel,
          idealState_fst_of_lt coins _ hr]
      have hne : roundsAt seed coins (coinIndexOf (inputOf' (.inr call)) r hr) ≠ [] :=
        List.ne_nil_of_mem ((mem_roundsAt_iff seed coins _ _ r).2
          ⟨ht, Nat.lt_of_succ_lt hi', hr, rfl⟩)
      refine ⟨⟨.capacityKeyOut, coinIndexOf (inputOf' (.inr call)) r hr⟩,
        mem_ownCoins _ _ _ ⟨r, hr⟩, ?_⟩
      change coins ⟨.capacityKeyOut, coinIndexOf (inputOf' (.inr call)) r hr⟩ ∈
        if roundsAt seed coins (coinIndexOf (inputOf' (.inr call)) r hr) = [] ∨ K < fiberCard π
          (coins ⟨.rateKey, coinIndexOf (inputOf' (.inr call)) r hr⟩) _ then ∅ else _
      rw [ite_eq_right (not_or.2 ⟨hne, Nat.not_lt.2 (hfib.2 _ hne _)⟩)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact congrArg (fun q : SpongeState ↦ (π q).1) (Prod.ext hrate.symm hkey.symm)
    · -- an absorbing round: the `capacityKeyIn` coin of the round itself
      refine ⟨⟨.capacityKeyIn, coinIndexOf (inputOf' t) i hmax⟩, mem_ownCoins _ _ _ ⟨i, hmax⟩, ?_⟩
      change coins ⟨.capacityKeyIn, coinIndexOf (inputOf' t) i hmax⟩ ∈
        (roundsAt seed coins (coinIndexOf (inputOf' t) i hmax)).toFinset.biUnion _
      simp only [Finset.mem_biUnion, List.mem_toFinset]
      refine ⟨(t, i), hti, ?_⟩
      rw [ite_eq_left (hfib.1 (t, i) (List.mem_of_mem_filter hti) _)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact congrArg (fun v ↦ (π (rateEntering coins (t, i), v)).1) (hc.absorbed _ hsqz).symm
  · -- the `rateKey` cell: the round's `capacityKeyOut` coin
    change ∃ name ∈ _, coins name ∈ sourceValues π seed coins keys K
      (.rateKey ((permutedState π c (coinIndexOf (inputOf' t) i hmax)
          (stateBefore c (inputOf' t) 0 0 i) (blocksOf t)[i]).2 +
        (c ⟨.capacityKeyOut, coinIndexOf (inputOf' t) i hmax⟩ +
          -(permutedState π c (coinIndexOf (inputOf' t) i hmax)
            (stateBefore c (inputOf' t) 0 0 i) (blocksOf t)[i]).2))) name
    have hne : roundsAt seed coins (coinIndexOf (inputOf' t) i hmax) ≠ [] :=
      List.ne_nil_of_mem hti
    refine ⟨⟨.capacityKeyOut, coinIndexOf (inputOf' t) i hmax⟩, mem_ownCoins _ _ _ ⟨i, hmax⟩, ?_⟩
    change coins ⟨.capacityKeyOut, coinIndexOf (inputOf' t) i hmax⟩ ∈
      if roundsAt seed coins (coinIndexOf (inputOf' t) i hmax) = [] then (∅ : Finset CapacityBits)
      else {_}
    rw [ite_eq_right hne, Finset.mem_singleton, add_comm, neg_add_cancel_right, hc.capacityKeyOut]

/-- `exists_source` at the cell the record's cell is, as a sponge cell. -/
theorem exists_source' {record : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    (hrec : record ∈ idealHistory π seed c)
    (hsq : ∀ s ∈ squeezeSlots seed coins, record.1.cell ≠ ⟨.capacityKeyIn, squeezeCell coins s⟩)
    (hhead : ∀ b ∈ headCells seed coins, record.1.cell ≠ ⟨.capacityKeyIn, b⟩)
    {cell : SpongeCell RateBits CapacityBits} (hcell : spongeCellOf record.1.cell = cell) :
    ∃ t ∈ queries (coinHashes coins) (honestCallsOf seed), record ∈ idealRecords π c t ∧
      ∃ name ∈ ownCoins (slotFields (inputOf' t)) (occurrenceOf (inputOf' t)),
        coins name ∈ sourceValues π seed coins keys K cell name := by
  subst hcell
  exact exists_source π hnodup hc hfib hrec hsq hhead

end source

end leanSphincs.Quantum
