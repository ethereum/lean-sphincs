module

public import Quantum.SqueezeSeparation
public import Quantum.FreshReads

@[expose] public section

/-!
# The bad fraction of the separation condition

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 7 (a)): the third part of the
separation condition `Separated` (no squeeze cell is a `capacityKeyIn` cell of the pool), and
the fraction of the coins with distinct indices that are not separated. A `capacityKeyIn` cell
of a pool input is its head block or the rate coin of the round before shifted by the round's
block (`Quantum/HeadBadFraction.lean`). A squeeze cell is the rate coin of the round before a
squeeze round of a seed derivation, a coin read fresh by that derivation's query under distinct
indices (`prevSlot_freshAt_of_mem_squeezeSlots`, with `Quantum/FreshReads.lean`) and no base
coin (the key derivation reads one block, so it has no squeeze round): equal to a head block,
it carries the parameter, a `honestRoundBound / 2^(8 · hashBytes)` event
(`card_filter_freshCarries_mul_le`); equal to a shifted rate coin of a pool round, that coin,
which no answer reads, is determined by the squeeze cell and the block, a `honestRoundBound /
2^rateBits` event per pool slot (`NonHeadHit`, `card_filter_nonHeadHit_mul_le`). With the
collisions of `Quantum/SqueezeSeparation.lean`, **the coins with distinct indices that are not
separated are at most a `2^-55` fraction** at Keccak's sizes under the parameter admits
(`fraction_not_separated_le`), the `honestRoundBound · 2^-144` of the head cells dominating.

Status: no security theorem is proved here.
-/

open Finset OracleComp OracleSpec
open scoped ENNReal
open leanSphincs.Keccak (padFirst shakePadFirst)
open leanSphincs.Concrete (rootTree)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The honest queries at any seed -/

/-- A pool input is a Keccak-256 honest query, at any seed. -/
theorem inl_mem_queries_of_mem_honestPool' (seed : MasterSeed) (coins : Coins)
    {input : HashInput} (hin : input ∈ honestPool (coinSeeded seed coins)) :
    (.inl input : SchemeHashSpec.Domain) ∈ queries (coinHashes coins) (honestCallsOf seed) := by
  have hin' : input ∈ (queries (coinHashes coins) (honestCallsOf seed)).filterMap keccakInputOf :=
    hin
  obtain ⟨t, ht, hkeccak⟩ := List.mem_filterMap.1 hin'
  rcases t with input' | call
  · cases hkeccak
    exact ht
  · cases hkeccak

/-- The pool does not change with the rate coin of a slot no answer reads, at any seed. -/
theorem honestPool_coinSeeded_setRateKey' {seed : MasterSeed} {coins : Coins} {s : CoinSlot}
    (hs : Unread seed coins s) (v : RateBits) :
    honestPool (coinSeeded seed (setRateKey coins s v)) = honestPool (coinSeeded seed coins) := by
  show (queries (coinHashes (setRateKey coins s v)) (honestCallsOf seed)).filterMap keccakInputOf
    = (queries (coinHashes coins) (honestCallsOf seed)).filterMap keccakInputOf
  rw [queries_coinHashes_setRateKey hs v]

/-- The squeeze slots do not change with the rate coin of a slot no answer reads. -/
theorem squeezeSlots_setRateKey {seed : MasterSeed} {coins : Coins} {s : CoinSlot}
    (hs : Unread seed coins s) (v : RateBits) :
    squeezeSlots seed (setRateKey coins s v) = squeezeSlots seed coins := by
  unfold squeezeSlots shakeCalls
  rw [queries_coinHashes_setRateKey hs v]

/-- **An honest SHAKE256 call is a seed derivation, the key derivation when its domain is the
key's.** -/
theorem exists_keygenHashInput_read_of_mem_queries (coins : Coins) (seed : MasterSeed)
    {input : HashInput} {read : ShakeRead}
    (h : (.inr (input, read) : SchemeHashSpec.Domain) ∈
      queries (coinHashes coins) (honestCallsOf seed)) :
    ∃ (parameter : PublicParameter) (domain : KeygenDomain),
      input = keygenHashInput parameter domain seed ∧ (domain = .keys → read = .keys) := by
  by_cases hkeys : (.inr (input, read) : SchemeHashSpec.Domain) =
      .inr (keygenHashInput keyTag .keys seed, .keys)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj hkeys)
    exact ⟨keyTag, .keys, h1, fun _ ↦ h2⟩
  · have hshape := (coinSeeded seed coins).shaped_honestCallsOf_of_ne (m := ∅) h hkeys
    cases hshape with
    | derivation read' domain hdomain _ => exact ⟨_, domain, rfl, fun h ↦ absurd h hdomain⟩

/-- The key derivation reads one block. -/
theorem keys_blocks : (ShakeRead.keys).blocks = 1 := by
  rw [ShakeRead.blocks, ShakeRead.bytes, hashBytes_eq]

/-- The honest queries are distinct under distinct indices. -/
theorem queries_nodup_of_indicesNodup {seed : MasterSeed} {coins : Coins}
    (h : IndicesNodup seed coins) :
    (queries (coinHashes coins) (honestCallsOf seed)).Nodup := by
  unfold IndicesNodup honestIndices at h
  have hpair := (List.nodup_flatMap.1 h).2
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hmem : ∀ t : SchemeHashSpec.Domain,
      (⟨.rateKey, coinIndexOf (inputOf' t) 0 zero_lt_maxRounds⟩ : CoinName) ∈ queryIndices t :=
    fun t ↦ (mem_queryIndices_iff t _).2 ⟨0, zero_lt_idealRoundCount t, zero_lt_maxRounds, rfl⟩
  simp only at hij
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hdis := (List.pairwise_iff_getElem.1 hpair) i j i.isLt j.isLt hlt
    simp only [Function.onFun] at hdis
    rw [hij] at hdis
    exact hdis (hmem _) (hmem _)
  · have hdis := (List.pairwise_iff_getElem.1 hpair) j i j.isLt i.isLt hlt
    simp only [Function.onFun] at hdis
    rw [hij] at hdis
    exact hdis (hmem _) (hmem _)

/-! ## The squeeze cells are coins read fresh -/

theorem prevSlot_coinIndexOf' (input : HashInput) (round : ℕ) (h : round < maxRounds) :
    prevSlot (coinIndexOf input round h) =
      coinIndexOf input (round - 1) (lt_of_le_of_lt (Nat.sub_le _ _) h) :=
  rfl

/-- **The previous slot of a squeeze slot is fresh at its query and no base coin**, under
distinct indices. -/
theorem prevSlot_freshAt_of_mem_squeezeSlots {seed : MasterSeed} {coins : Coins}
    (hnodup : IndicesNodup seed coins) {s : CoinSlot} (hs : s ∈ squeezeSlots seed coins) :
    FreshAt seed coins (prevSlot s) ∧ (⟨.rateKey, prevSlot s⟩ : CoinName) ∉ base := by
  obtain ⟨call, hcall, k, hk, hmax, rfl⟩ := (mem_squeezeSlots_iff seed coins s).1 hs
  obtain ⟨input, read⟩ := call
  obtain ⟨t, ht, hshake⟩ := List.mem_filterMap.1 hcall
  rcases t with input' | call'
  · cases hshake
  cases hshake
  obtain ⟨parameter, domain, rfl, hkeys⟩ :=
    exists_keygenHashInput_read_of_mem_queries coins seed ht
  dsimp only at hs hk hmax ⊢
  have habs : absorbedCount (keygenHashInput parameter domain seed, read) = 1 := by
    unfold absorbedCount
    exact length_blocks_keygenHashInput parameter domain seed
  rw [prevSlot_coinIndexOf']
  have hround : absorbedCount (keygenHashInput parameter domain seed, read) + k - 1 = k := by
    omega
  have hidx : coinIndexOf (keygenHashInput parameter domain seed)
      (absorbedCount (keygenHashInput parameter domain seed, read) + k - 1)
      (lt_of_le_of_lt (Nat.sub_le _ _) hmax) =
      coinIndexOf (keygenHashInput parameter domain seed) k (by omega) := by
    simp only [coinIndexOf, Prod.mk.injEq, Fin.mk.injEq, true_and, and_true]
    omega
  rw [hidx]
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 ht
  constructor
  · refine ⟨i, hi, ?_, ?_⟩
    · rw [hget]
      refine (mem_querySlots_iff _ _).2 ⟨k, ?_, by omega, rfl⟩
      show k < (blocks shakePadFirst (keygenHashInput parameter domain seed)).length +
        (read.blocks - 1)
      rw [length_blocks_keygenHashInput]
      omega
    · intro t ht'
      by_contra hcontra
      push Not at hcontra
      obtain ⟨hfields, hocc⟩ := hcontra
      have ht'' := List.mem_of_mem_take ht'
      have heq := query_eq_of_fields_eq hnodup ht'' ht hfields hocc
      obtain ⟨j, hj, hgetj⟩ := List.mem_take_iff_getElem.1 ht'
      have hnodup' := queries_nodup_of_indicesNodup hnodup
      have hij : j = i := hnodup'.getElem_inj_iff.1 (hgetj.trans (heq.trans hget.symm))
      omega
  · intro hbase
    unfold base at hbase
    rcases Finset.mem_union.1 hbase with hbase | hbase
    · simp only [derivationCoins, Finset.mem_image, Finset.mem_filter] at hbase
      obtain ⟨round, _, hname⟩ := hbase
      have hfields : keygenDomainFields .keys = keygenDomainFields domain := by
        have := congrArg (fun name : CoinName ↦ name.2.1) hname
        simpa [coinIndexOf, slotFields_keygenHashInput] using this
      have hdomain : domain = .keys := by
        have := keygenDomainOfFields_keygenDomainFields domain
        rw [← hfields, keygenDomainOfFields_keygenDomainFields, Option.some.injEq] at this
        exact this.symm
      rw [hkeys hdomain, keys_blocks] at hk
      omega
    · obtain ⟨domain', hrange', htree⟩ := treeCoins_eq topLayer rootTree (layerHeight topLayer) 0
        ((layerHeight_le _).trans maxLayerHeight_le_32) (Nat.two_pow_pos _)
      rw [htree, Finset.mem_singleton] at hbase
      have hfields : keygenDomainFields domain = hashDomainFields domain' := by
        have := congrArg (fun name : CoinName ↦ name.2.1) hbase
        simpa [coinIndexOf, slotFields_keygenHashInput, outputCoin] using this
      have := domainOfFields_hashDomainFields domain' hrange'
      rw [← hfields, domainOfFields_keygenDomainFields] at this
      cases this

/-- The address fields of a squeeze slot differ from those of a slot of a pool round. -/
theorem fst_ne_of_mem_squeezeSlots (seed : MasterSeed) (coins : Coins) {s : CoinSlot}
    (hs : s ∈ squeezeSlots seed coins) {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded seed coins)) (round : ℕ) (hmax : round < maxRounds) :
    prevSlot s ≠ coinIndexOf input round hmax := by
  intro heq
  obtain ⟨domain, hfields, _, _⟩ := exists_keygenDomain_of_mem_squeezeSlots seed coins hs
  obtain ⟨domain', payload, hrange, _, rfl⟩ :=
    exists_tweakable_of_mem_honestPool (coinSeeded seed coins) hin
  have h1 : (prevSlot s).1 = slotFields (tweakableHashInput _ domain' payload) :=
    congrArg Prod.fst heq
  have h2 : (prevSlot s).1 = s.1 := rfl
  rw [h2, hfields, slotFields_tweakableHashInput] at h1
  have := domainOfFields_hashDomainFields domain' hrange
  rw [← h1, domainOfFields_keygenDomainFields] at this
  cases this

/-- The squeeze slots are honest slots. -/
theorem squeezeSlots_subset_honestSlots (seed : MasterSeed) (coins : Coins) :
    squeezeSlots seed coins ⊆ honestSlots seed coins := by
  intro s hs
  obtain ⟨call, hcall, k, hk, hmax, rfl⟩ := (mem_squeezeSlots_iff seed coins s).1 hs
  obtain ⟨input, read⟩ := call
  obtain ⟨t, ht, hshake⟩ := List.mem_filterMap.1 hcall
  rcases t with input' | call'
  · cases hshake
  cases hshake
  refine (mem_honestSlots_iff seed coins _).2 ⟨_, ht, _, ?_, hmax, rfl⟩
  dsimp only at hk
  show absorbedCount (input, read) + k <
    (blocks shakePadFirst input).length + (read.blocks - 1)
  have : absorbedCount (input, read) = (blocks shakePadFirst input).length := rfl
  omega

/-! ## A squeeze cell at a shifted rate coin of a pool round -/

/-- **A squeeze cell is the shifted rate coin of a pool round at the slot.** -/
def NonHeadHit (seed : MasterSeed) (coins : Coins) (a : CoinSlot) : Prop :=
  ∃ s ∈ squeezeSlots seed coins, ∃ input ∈ honestPool (coinSeeded seed coins), ∃ r,
    ∃ hr : r + 1 < (blocks padFirst input).length, ∃ hmax : r < maxRounds,
      coinIndexOf input r hmax = a ∧
        squeezeCell coins s = coins ⟨.rateKey, a⟩ + (blocks padFirst input)[r + 1]

/-- **The pool slots no answer reads**, under distinct indices. -/
def PoolUnread (seed : MasterSeed) (coins : Coins) (a : CoinSlot) : Prop :=
  IndicesNodup seed coins ∧ a ∈ honestSlots seed coins ∧ Unread seed coins a

theorem poolUnread_setRateKey_iff (seed : MasterSeed) (coins : Coins) (a : CoinSlot)
    (v : RateBits) : PoolUnread seed (setRateKey coins a v) a ↔ PoolUnread seed coins a := by
  constructor
  · rintro ⟨hnodup, hmem, hunread⟩
    have hs := (unread_setRateKey_iff seed coins a v).1 hunread
    rw [indicesNodup_setRateKey_iff seed coins a hs] at hnodup
    rw [honestSlots_setRateKey hs] at hmem
    exact ⟨hnodup, hmem, hs⟩
  · rintro ⟨hnodup, hmem, hunread⟩
    refine ⟨(indicesNodup_setRateKey_iff seed coins a hunread v).2 hnodup, ?_,
      (unread_setRateKey_iff seed coins a v).2 hunread⟩
    rw [honestSlots_setRateKey hunread]
    exact hmem

open scoped Classical in
/-- **At a pool slot no answer reads, a squeeze cell is the shifted rate coin for at most
`honestRoundBound` values of the coin.** -/
theorem card_filter_nonHeadHit_le {seed : MasterSeed} {coins : Coins} {a : CoinSlot}
    (h : PoolUnread seed coins a) :
    #(univ.filter fun v : RateBits ↦ NonHeadHit seed (setRateKey coins a v) a) ≤
      honestRoundBound := by
  obtain ⟨hnodup, _, hunread⟩ := h
  by_cases hex : ∃ input ∈ honestPool (coinSeeded seed coins), ∃ r,
      ∃ hr : r + 1 < (blocks padFirst input).length, ∃ hmax : r < maxRounds,
        coinIndexOf input r hmax = a
  · obtain ⟨input₀, hin₀, r₀, hr₀, hmax₀, hs₀⟩ := hex
    refine (Finset.card_le_card (filter_subset_filter_of_imp univ _ (fun v : RateBits ↦
      v ∈ (squeezeSlots seed coins).image fun s ↦
        squeezeCell coins s - (blocks padFirst input₀)[r₀ + 1]) fun v hv ↦ ?_)).trans ?_
    · obtain ⟨s, hs, input, hin, r, hr, hmax, hslot, heq⟩ := hv
      rw [squeezeSlots_setRateKey hunread] at hs
      rw [honestPool_coinSeeded_setRateKey' hunread] at hin
      have ht := inl_mem_queries_of_mem_honestPool' seed coins hin
      have ht₀ := inl_mem_queries_of_mem_honestPool' seed coins hin₀
      obtain ⟨heq', rfl⟩ := round_eq_of_coinIndexOf_eq hnodup ht ht₀
        (show r < (blocks padFirst input).length by omega)
        (show r₀ < (blocks padFirst input₀).length by omega) (hslot.trans hs₀.symm)
      cases heq'
      have hcell : squeezeCell (setRateKey coins a v) s = squeezeCell coins s :=
        setRateKey_rateKey_of_ne coins a v
          (fun h ↦ fst_ne_of_mem_squeezeSlots seed coins hs hin r hmax (h.trans hslot.symm))
      rw [hcell, setRateKey_self] at heq
      exact Finset.mem_image.2 ⟨s, hs, (eq_sub_of_add_eq heq.symm).symm⟩
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.card_image_le.trans ((Finset.card_le_card
        (squeezeSlots_subset_honestSlots seed coins)).trans (card_honestSlots_le seed coins))
  · refine le_of_eq_of_le ?_ (Nat.zero_le _)
    refine card_filter_eq_zero_of_forall _ fun v hv ↦ ?_
    obtain ⟨s, hs, input, hin, r, hr, hmax, hslot, _⟩ := hv
    rw [honestPool_coinSeeded_setRateKey' hunread] at hin
    exact hex ⟨input, hin, r, hr, hmax, hslot⟩

open scoped Classical in
/-- **The coins at which a squeeze cell is the shifted rate coin of a pool round no answer
reads**: at most a `honestRoundBound² / 2^rateBits` fraction. -/
theorem card_filter_nonHeadHit_mul_le (seed : MasterSeed) :
    #(univ.filter fun coins : Coins ↦ ∃ a, PoolUnread seed coins a ∧ NonHeadHit seed coins a) *
      2 ^ rateBits ≤ Fintype.card Coins * honestRoundBound ^ 2 := by
  have hslot : ∀ a : CoinSlot,
      #(univ.filter fun coins : Coins ↦ PoolUnread seed coins a ∧ NonHeadHit seed coins a) *
        2 ^ rateBits ≤ #(univ.filter fun coins : Coins ↦ PoolUnread seed coins a) *
          honestRoundBound := by
    intro a
    have h := card_filter_and_mul_le_update (Slot := CoinName)
      (Value := fun name ↦ SpongeKind.Val name.1) ⟨.rateKey, a⟩
      (fun coins ↦ PoolUnread seed coins a)
      (fun coins ↦ NonHeadHit seed coins a) (fun coins v ↦ poolUnread_setRateKey_iff seed coins a v)
      honestRoundBound (fun coins hU ↦ card_filter_nonHeadHit_le hU)
    rwa [card_val_rateKey] at h
  calc #(univ.filter fun coins : Coins ↦ ∃ a, PoolUnread seed coins a ∧ NonHeadHit seed coins a) *
        2 ^ rateBits
      ≤ (∑ a : CoinSlot, #(univ.filter fun coins : Coins ↦
          PoolUnread seed coins a ∧ NonHeadHit seed coins a)) * 2 ^ rateBits :=
        Nat.mul_le_mul_right _ (@card_filter_exists_le Coins _ (Classical.decEq _) CoinSlot univ
          (fun a coins ↦ PoolUnread seed coins a ∧ NonHeadHit seed coins a) inferInstance
          (fun coins ↦ ∃ a, PoolUnread seed coins a ∧ NonHeadHit seed coins a) inferInstance
          fun coins hcoins ↦ by
            obtain ⟨a, ha⟩ := hcoins
            exact ⟨a, by simp, ha⟩)
    _ = ∑ a : CoinSlot, #(univ.filter fun coins : Coins ↦
          PoolUnread seed coins a ∧ NonHeadHit seed coins a) * 2 ^ rateBits :=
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

/-! ## The third part of the separation condition -/

/-- **A squeeze cell among the `capacityKeyIn` cells of the pool is a head block carrying the
parameter at a fresh coin, or the shifted rate coin of a pool round at an unread slot.** -/
theorem not_cells_imp (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
    (hnodup : IndicesNodup seed coins)
    (h : ¬ ∀ slot ∈ squeezeSlots seed coins,
      squeezeCell coins slot ∉ keccakKeyInCells π seed coins) :
    (∃ a, FreshAt seed coins a ∧ (⟨.rateKey, a⟩ : CoinName) ∉ base ∧
        CarriesParameter (coinSeeded seed coins).parameter (coins ⟨.rateKey, a⟩)) ∨
      ∃ a, PoolUnread seed coins a ∧ NonHeadHit seed coins a := by
  push Not at h
  obtain ⟨slot, hslot, hcell⟩ := h
  obtain ⟨hfresh, hbase⟩ := prevSlot_freshAt_of_mem_squeezeSlots hnodup hslot
  unfold keccakKeyInCells at hcell
  rw [List.mem_toFinset, List.mem_flatMap] at hcell
  obtain ⟨input, hin, hrec⟩ := hcell
  obtain ⟨record, hrecord, hkey⟩ := List.mem_filterMap.1 hrec
  have ht := inl_mem_queries_of_mem_honestPool' seed coins hin
  obtain ⟨i, hi, hr, hmem⟩ := (mem_idealRecords_iff π coins (.inl input)
    (idealRoundCount_le_maxRounds π seed coins ht) record).1 hrecord
  rw [idealRound_eq] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · simp only [keyInRecord, keyInCellOf, Option.some.injEq] at hkey
    cases i with
    | zero =>
      obtain ⟨rest, hblocks⟩ := blocks_eq_headBlock_cons input
      simp only [inputOf', stateBefore_zero, ↓reduceIte, blocksOf, hblocks, List.getElem_cons_zero,
        Prod.fst_zero, zero_add] at hkey
      obtain ⟨domain, payload, _, _, rfl⟩ :=
        exists_tweakable_of_mem_honestPool (coinSeeded seed coins) hin
      refine Or.inl ⟨prevSlot slot, hfresh, hbase, ?_⟩
      show CarriesParameter _ (squeezeCell coins slot)
      rw [← hkey]
      exact carriesParameter_headBlock _ _ _
    | succ r =>
      have hmax : r < maxRounds := by omega
      have hr' : r + 1 < (blocks padFirst input).length := hi
      simp only [inputOf', stateBefore_zero, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        idealState_fst_of_lt coins _ hmax, blocksOf] at hkey
      refine Or.inr ⟨coinIndexOf input r hmax, ⟨hnodup, ?_, ?_⟩, slot, hslot, input, hin, r, hr',
        hmax, rfl, hkey.symm⟩
      · exact (mem_honestSlots_iff seed coins _).2 ⟨.inl input, ht, r, by
          show r < (blocks padFirst input).length; omega, hmax, rfl⟩
      · refine unread_of_lt_readStart hnodup ht ?_ hmax
        show r < (blocks padFirst input).length - 1
        omega
  · simp only [keyOutRecord, keyInCellOf] at hkey
    cases hkey
  · simp only [rateKeyRecord, keyInCellOf] at hkey
    cases hkey

/-- **Coins with distinct indices that are not separated collide, carry the parameter at a
fresh coin, or hit a pool round at an unread slot.** -/
theorem not_separated_imp (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
    (hnodup : IndicesNodup seed coins) (h : ¬ Separated π seed coins) :
    SqueezeCollides coins ∨
      (∃ a, FreshAt seed coins a ∧ (⟨.rateKey, a⟩ : CoinName) ∉ base ∧
        CarriesParameter (coinSeeded seed coins).parameter (coins ⟨.rateKey, a⟩)) ∨
      ∃ a, PoolUnread seed coins a ∧ NonHeadHit seed coins a := by
  by_cases hinj : ∀ slot ∈ squeezeSlots seed coins, ∀ slot' ∈ squeezeSlots seed coins,
      squeezeCell coins slot = squeezeCell coins slot' → slot = slot'
  · by_cases hcells : ∀ slot ∈ squeezeSlots seed coins,
        squeezeCell coins slot ∉ keccakKeyInCells π seed coins
    · exact absurd ⟨hinj, hcells, separated_slots seed coins⟩ h
    · exact Or.inr (not_cells_imp π seed coins hnodup hcells)
  · exact Or.inl (squeezeCollides_of_not_injOn seed coins hinj)

/-! ## The fraction -/

omit [Params] in
/-- A count against a power of two, as a fraction. -/
theorem le_mul_inv_of_mul_le {a b : ℝ≥0∞} {n : ℕ} (h : a * 2 ^ n ≤ b) :
    a ≤ b * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ two_ne_zero))
    (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
  exact h

open scoped Classical in
/-- **The coins with distinct indices that are not separated**: at most a `2^-772 +
honestRoundBound / 2^(8 · hashBytes) + honestRoundBound² / 2^rateBits` fraction. -/
theorem fraction_not_separated_le' (π : Equiv.Perm SpongeState) (seed : MasterSeed) :
    (#(univ.filter fun coins ↦ IndicesNodup seed coins ∧ ¬ Separated π seed coins) : ℝ≥0∞) ≤
      Fintype.card Coins * (((2 : ℝ≥0∞) ^ 772)⁻¹ +
        honestRoundBound * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ +
        honestRoundBound ^ 2 * ((2 : ℝ≥0∞) ^ rateBits)⁻¹) := by
  have h3 := @card_filter_le_add_three Coins _ (Classical.decEq _)
    (fun coins ↦ IndicesNodup seed coins ∧ ¬ Separated π seed coins) SqueezeCollides
    (fun coins ↦ ∃ a, FreshAt seed coins a ∧ (⟨.rateKey, a⟩ : CoinName) ∉ base ∧
      CarriesParameter (coinSeeded seed coins).parameter (coins ⟨.rateKey, a⟩))
    (fun coins ↦ ∃ a, PoolUnread seed coins a ∧ NonHeadHit seed coins a)
    inferInstance inferInstance inferInstance inferInstance
    fun coins hcoins ↦ not_separated_imp π seed coins hcoins.1 hcoins.2
  have hB' := (Nat.cast_le (α := ℝ≥0∞)).2 (card_filter_freshCarries_mul_le seed)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hB'
  have hB := le_mul_inv_of_mul_le hB'
  have hC' := (Nat.cast_le (α := ℝ≥0∞)).2 (card_filter_nonHeadHit_mul_le seed)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hC'
  have hC := le_mul_inv_of_mul_le hC'
  have h3' := (Nat.cast_le (α := ℝ≥0∞)).2 h3
  rw [Nat.cast_add, Nat.cast_add] at h3'
  calc (#(univ.filter fun coins ↦ IndicesNodup seed coins ∧ ¬ Separated π seed coins) : ℝ≥0∞)
      ≤ #(univ.filter SqueezeCollides) + #(univ.filter fun coins ↦ ∃ a, FreshAt seed coins a ∧
          (⟨.rateKey, a⟩ : CoinName) ∉ base ∧
          CarriesParameter (coinSeeded seed coins).parameter (coins ⟨.rateKey, a⟩)) +
          #(univ.filter fun coins ↦ ∃ a, PoolUnread seed coins a ∧ NonHeadHit seed coins a) :=
        h3'
    _ ≤ Fintype.card Coins * ((2 : ℝ≥0∞) ^ 772)⁻¹ +
          Fintype.card Coins * honestRoundBound * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ +
          Fintype.card Coins * honestRoundBound ^ 2 * ((2 : ℝ≥0∞) ^ rateBits)⁻¹ :=
        add_le_add (add_le_add fraction_squeezeCollides_le hB) hC
    _ = _ := by ring

/-- The non-separation fraction's terms at Keccak's sizes. -/
theorem separation_terms_le :
    ((2 : ℝ≥0∞) ^ 772)⁻¹ + honestRoundBound * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ +
      honestRoundBound ^ 2 * ((2 : ℝ≥0∞) ^ rateBits)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 55)⁻¹ := by
  have hround : (honestRoundBound : ℝ≥0∞) ≤ 2 ^ 88 := by exact_mod_cast honestRoundBound_le
  have hexp : (2 : ℝ≥0∞) ^ (8 * hashBytes) = 2 ^ (56 + 88) := by rw [hashBytes_eq]
  have hrate : (2 : ℝ≥0∞) ^ rateBits = 2 ^ (912 + 176) := by rw [rateBits_eq]
  have hdouble : ∀ n : ℕ, ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ + (2 ^ (n + 1))⁻¹ = (2 ^ n)⁻¹ := fun n ↦ by
    have h := two_pow_inv_mul n 1
    rw [pow_one] at h
    rw [← two_mul, mul_comm, h]
  have h1 : ((2 : ℝ≥0∞) ^ 772)⁻¹ ≤ (2 ^ (56 + 1))⁻¹ :=
    ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by norm_num))
  have h2 : (honestRoundBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ ≤ (2 ^ (55 + 1))⁻¹ := by
    rw [hexp, mul_comm]
    exact (mul_le_mul' le_rfl hround).trans_eq (two_pow_inv_mul 56 88)
  have h3 : (honestRoundBound : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ rateBits)⁻¹ ≤ (2 ^ (56 + 1))⁻¹ := by
    rw [hrate, mul_comm]
    refine (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hround 2)).trans ?_
    rw [← pow_mul, show (88 * 2 : ℕ) = 176 from rfl, two_pow_inv_mul 912 176]
    exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by norm_num))
  calc ((2 : ℝ≥0∞) ^ 772)⁻¹ + honestRoundBound * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ +
        honestRoundBound ^ 2 * ((2 : ℝ≥0∞) ^ rateBits)⁻¹
      ≤ (2 ^ (56 + 1))⁻¹ + (2 ^ (55 + 1))⁻¹ + (2 ^ (56 + 1))⁻¹ :=
        add_le_add (add_le_add h1 h2) h3
    _ = ((2 : ℝ≥0∞) ^ (56 + 1))⁻¹ + (2 ^ (56 + 1))⁻¹ + (2 ^ (55 + 1))⁻¹ := add_right_comm _ _ _
    _ = ((2 : ℝ≥0∞) ^ (55 + 1))⁻¹ + (2 ^ (55 + 1))⁻¹ := by rw [hdouble 56]
    _ = (2 ^ 55)⁻¹ := hdouble 55

open scoped Classical in
/-- **The coins with distinct indices that are not separated at Keccak's sizes**: at most a
`2^-55` fraction under the parameter admits. -/
theorem fraction_not_separated_le (π : Equiv.Perm SpongeState) (seed : MasterSeed) :
    (#(univ.filter fun coins ↦ IndicesNodup seed coins ∧ ¬ Separated π seed coins) : ℝ≥0∞) ≤
      Fintype.card Coins * ((2 : ℝ≥0∞) ^ 55)⁻¹ :=
  (fraction_not_separated_le' π seed).trans (mul_le_mul' le_rfl separation_terms_le)

end leanSphincs.Quantum

end
