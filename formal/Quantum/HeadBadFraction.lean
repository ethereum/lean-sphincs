module

public import Quantum.HeadSources
public import Quantum.KeygenPrfFraction

@[expose] public section

/-!
# The bad fraction of the non-head condition

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), the payload-keyed head cells: the count of
the coins failing the non-head condition `GoodNonHeads` of `Quantum/BitSoundness.lean`, the term
`sum_freeHeadWeight_le` of `Quantum/HeadSources.lean` leaves. A `capacityKeyIn` cell of a pool
input other than its head block is the rate coin of the round before shifted by the round's
block (`idealRound_eq`, `stateBefore_zero`); the rate coin of a round before the last is read by
no answer (`unread_of_lt_readStart`, under distinct indices), so resetting it moves neither the
honest queries (`queries_coinHashes_setRateKey`) nor the parameter (it is no base coin,
`rateKey_notMem_base`), while the cell carries the parameter for at most
`2^(rateBits - 8 · hashBytes)` of its `2^rateBits` values (`card_filter_carriesParameter_le`:
the parameter fixes the first `8 · hashBytes` bits). A generic count over one coordinate of a
family (`card_filter_and_mul_le_update`) and a union bound over the slots of the honest rounds
(at most `honestRoundBound` of them, `card_honestSlots_le`) give
**`card_filter_not_goodNonHeads_mul_le`**: the coins with distinct indices failing the non-head
condition are at most a `honestRoundBound / 2^(8 · hashBytes)` fraction
(`fraction_not_goodNonHeads_le`).

Status: no security theorem is proved here.
-/

open Finset
open scoped ENNReal
open leanSphincs.Keccak (padFirst rate)
open leanSphincs.Concrete (leafOfNat rootTree)

namespace leanSphincs.Quantum

/-! ## Counting over one coordinate of a family -/

section generic

variable {Slot : Type} [Fintype Slot] [DecidableEq Slot] {Value : Slot → Type}
  [∀ slot, Fintype (Value slot)]

/-- **An event at a coordinate**: the families satisfying an invariant `U` under the update of
the coordinate `s` and an event `E` holding for at most `bound` values of that coordinate (at
the families satisfying `U`) are at most a `bound / |Value s|` fraction of the families
satisfying `U`. -/
theorem card_filter_and_mul_le_update (s : Slot) (U E : ((slot : Slot) → Value slot) → Prop)
    [DecidablePred U] [DecidablePred E]
    (hU : ∀ values (v : Value s), U (Function.update values s v) ↔ U values) (bound : ℕ)
    (hE : ∀ values, U values →
      #(univ.filter fun v : Value s ↦ E (Function.update values s v)) ≤ bound) :
    #(univ.filter fun values ↦ U values ∧ E values) * Fintype.card (Value s) ≤
      #(univ.filter U) * bound := by
  have hinv : Function.Involutive fun p : ((slot : Slot) → Value slot) × Value s ↦
      (Function.update p.1 s p.2, p.1 s) := by
    rintro ⟨values, v⟩
    simp only [Function.update_idem, Function.update_eq_self, Function.update_self]
  calc #(univ.filter fun values ↦ U values ∧ E values) * Fintype.card (Value s)
      = ∑ p : ((slot : Slot) → Value slot) × Value s, if U p.1 ∧ E p.1 then 1 else 0 := by
        rw [Fintype.sum_prod_type, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun values _ ↦ ?_
        show _ = ∑ _v : Value s, (if U values ∧ E values then 1 else 0)
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ = ∑ p : ((slot : Slot) → Value slot) × Value s,
          if U (Function.update p.1 s p.2) ∧ E (Function.update p.1 s p.2) then 1 else 0 :=
        Fintype.sum_equiv hinv.toPerm _ _ fun p ↦ by
          simp only [Function.Involutive.coe_toPerm, Function.update_idem,
            Function.update_eq_self]
    _ = ∑ values, ∑ v : Value s,
          if U values ∧ E (Function.update values s v) then 1 else 0 := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun values _ ↦ Finset.sum_congr rfl fun v _ ↦ by
          simp only [hU]
    _ = ∑ values, if U values then
          #(univ.filter fun v : Value s ↦ E (Function.update values s v)) else 0 := by
        refine Finset.sum_congr rfl fun values _ ↦ ?_
        by_cases hvals : U values
        · simp only [hvals, true_and, ↓reduceIte, Finset.card_filter]
        · simp only [hvals, false_and, ↓reduceIte, Finset.sum_const_zero]
    _ ≤ ∑ values, if U values then bound else 0 := Finset.sum_le_sum fun values _ ↦ by
        split_ifs with hvals
        · exact hE values hvals
        · exact le_rfl
    _ = #(univ.filter U) * bound := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

/-- The filters of a set by two predicates, one implying the other, are nested. (Stated over an
abstract type: the hypothesis binds no membership in a filter over a concrete type.) -/
theorem filter_subset_filter_of_imp {α : Type} (s : Finset α) (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] (h : ∀ a, p a → q a) : s.filter p ⊆ s.filter q :=
  Finset.monotone_filter_right s fun a _ ha ↦ h a ha

end generic

variable [Params]

/-! ## The blocks carrying a parameter -/

section carries

omit [Params] in
/-- The bits of the byte of eight bits are the bits. -/
theorem natBit_byteOfBits (bits : Fin 8 → ZMod 2) (r : Fin 8) :
    natBit (byteOfBits bits).toNat r = bits r := by
  show bitOf ((ofBits bits).getLsbD r) = bits r
  rw [getLsbD_ofBits _ r r.isLt, SufCma.bitOf_decide]

/-- **A block carrying a parameter has its first `8 · hashBytes` bits fixed by it.** -/
theorem apply_of_carriesParameter {parameter : PublicParameter} {block : RateBits}
    (h : CarriesParameter parameter block) (j : Fin rateBits) (hj : j.val < 8 * hashBytes) :
    block j = inputBit (bytesLE hashBytes parameter) j := by
  unfold CarriesParameter at h
  have hrate : rate = 136 := rfl
  have hbytes : hashBytes = 18 := hashBytes_eq
  have hq : j.val / 8 < (blockBytes block).length := by rw [length_blockBytes]; omega
  rw [← h, inputBit_take _ _ _ hj, inputBit, List.getD_eq_getElem _ _ hq]
  simp only [blockBytes, List.getElem_ofFn]
  rw [natBit_byteOfBits _ ⟨j.val % 8, Nat.mod_lt _ (by omega)⟩]
  congr 1
  exact Fin.ext (Nat.div_add_mod j.val 8).symm

theorem eight_mul_hashBytes_le_rateBits : 8 * hashBytes ≤ rateBits := by
  rw [hashBytes_eq, rateBits_eq]; omega

/-- The bits of a block past the first `8 · hashBytes`. -/
def rateTail (block : RateBits) : Fin (rateBits - 8 * hashBytes) → ZMod 2 := fun k ↦
  block ⟨8 * hashBytes + k.val, by have := k.isLt; omega⟩

/-- **The tail determines a block carrying a parameter, shifted by a fixed block.** -/
theorem rateTail_injOn (parameter : PublicParameter) (block : RateBits) :
    Set.InjOn rateTail {v | CarriesParameter parameter (v + block)} := by
  intro v hv v' hv' heq
  have hv : CarriesParameter parameter (v + block) := hv
  have hv' : CarriesParameter parameter (v' + block) := hv'
  funext j
  by_cases hj : j.val < 8 * hashBytes
  · have h1 := apply_of_carriesParameter hv j hj
    have h2 := apply_of_carriesParameter hv' j hj
    rw [Pi.add_apply] at h1 h2
    exact add_right_cancel (h1.trans h2.symm)
  · have hk := congrFun heq ⟨j.val - 8 * hashBytes, by have := j.isLt; omega⟩
    simp only [rateTail] at hk
    convert hk using 2 <;> exact Fin.ext (by simp only; omega)

/-- **The values of a rate coin at which a shifted block carries a parameter number at most
`2^(rateBits - 8 · hashBytes)`.** -/
theorem card_filter_carriesParameter_le (parameter : PublicParameter) (block : RateBits) :
    #(univ.filter fun v : RateBits ↦ CarriesParameter parameter (v + block)) ≤
      2 ^ (rateBits - 8 * hashBytes) := by
  refine (Finset.card_le_card_of_injOn rateTail (t := univ)
    (by rw [Finset.coe_univ]; exact Set.mapsTo_univ _ _)
    ((rateTail_injOn parameter block).mono ?_)).trans ?_
  · rw [Finset.coe_filter]
    exact fun v hv ↦ hv.2
  · rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **A predicate on the rate coin implying that a shifted block carries a parameter holds for
at most `2^(rateBits - 8 · hashBytes)` values.** -/
theorem card_filter_le_of_le_carriesParameter (parameter : PublicParameter) (block : RateBits)
    (p : RateBits → Prop) [DecidablePred p]
    (h : ∀ v, p v → CarriesParameter parameter (v + block)) :
    #(univ.filter p) ≤ 2 ^ (rateBits - 8 * hashBytes) := by
  refine (Finset.card_le_card_of_injOn rateTail (t := univ)
    (by rw [Finset.coe_univ]; exact Set.mapsTo_univ _ _)
    ((rateTail_injOn parameter block).mono ?_)).trans ?_
  · rw [Finset.coe_filter]
    exact fun v hv ↦ h v hv.2
  · rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

end carries

/-! ## The slots of the rounds before the last are no base coins -/

/-- The coins of a node of a tree at a small level are the output coin of a domain in range. -/
theorem treeCoins_eq (lay : Layer) (tree : TreeIndex) (level node : ℕ) (hlevel : level ≤ 32)
    (hnode : node < 2 ^ 32) :
    ∃ domain : HashDomain, domain.InRange ∧
      treeCoins lay tree level node = {outputCoin domain firstOccurrence} := by
  cases level with
  | zero => exact ⟨.leaf lay tree (leafOfNat node), trivial, rfl⟩
  | succ level =>
    exact ⟨.node lay tree (level + 1) node,
      ⟨lt_of_le_of_lt (by omega : level + 1 ≤ 33) (by decide), hnode⟩, rfl⟩

/-- **The rate coin of a round before the last of a domain in range is no base coin.** -/
theorem rateKey_notMem_base {domain : HashDomain} (hrange : domain.InRange) {r : ℕ}
    (hr : r < lastRound domain) (hmax : r < maxRounds) (occurrence : Fin maxVisits) :
    (⟨.rateKey, (hashDomainFields domain, ⟨r, hmax⟩, occurrence)⟩ : CoinName) ∉ base := by
  unfold base
  intro h
  rcases Finset.mem_union.1 h with h | h
  · simp only [derivationCoins, Finset.mem_image, Finset.mem_filter] at h
    obtain ⟨round, _, hname⟩ := h
    have hfields : keygenDomainFields .keys = hashDomainFields domain :=
      congrArg (fun name : CoinName ↦ name.2.1) hname
    have := domainOfFields_hashDomainFields domain hrange
    rw [← hfields, domainOfFields_keygenDomainFields] at this
    cases this
  · obtain ⟨domain', hrange', htree⟩ := treeCoins_eq topLayer rootTree (layerHeight topLayer) 0
      ((layerHeight_le _).trans maxLayerHeight_le_32) (Nat.two_pow_pos _)
    rw [htree, Finset.mem_singleton] at h
    have hfields : hashDomainFields domain = hashDomainFields domain' :=
      congrArg (fun name : CoinName ↦ name.2.1) h
    have hround : r = lastRound domain' := congrArg (fun name : CoinName ↦ name.2.2.1.val) h
    have hdomain := domainOfFields_hashDomainFields domain hrange
    rw [hfields, domainOfFields_hashDomainFields domain' hrange', Option.some.injEq] at hdomain
    subst hdomain
    omega

/-! ## The pool inputs -/

open SufCma

/-- **Every pool input is a tweakable hash input of a domain in range with a payload of the
domain's length.** -/
theorem exists_tweakable_of_mem_honestPool (L : SeededHashes) {input : HashInput}
    (hin : input ∈ honestPool L) :
    ∃ (domain : HashDomain) (payload : HashInput), domain.InRange ∧
      payload.length = payloadLength domain ∧
        input = tweakableHashInput L.parameter domain payload := by
  rcases SeededHashes.poolInput_of_mem_honestPool L hin with
    ⟨domain, hs, rfl⟩ | ⟨lay, tree, leaf, counter, _, _, _, rfl⟩
  · have hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf := fun lay tree leaf h ↦ by
      subst h
      exact hs
    exact ⟨domain, _, SeededHashes.inRange_of_inTable hs, length_slotPayloadFrom _ hd, rfl⟩
  · refine ⟨.encoding lay tree leaf, _, trivial, ?_, rfl⟩
    have h4 : (bytesBE 4 (BitVec.ofNat counterBits counter)).length = 4 := bytesBE_length 4 _
    rw [List.length_append, SeededHashes.length_keyMessage, h4]
    rfl

/-- A pool input is a Keccak-256 honest query. -/
theorem inl_mem_queries_of_mem_honestPool (coins : Coins) {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded 0 coins)) :
    (.inl input : SchemeHashSpec.Domain) ∈ queries (coinHashes coins) (honestCallsOf 0) := by
  have hin' : input ∈ (queries (coinHashes coins) (honestCallsOf 0)).filterMap keccakInputOf := hin
  obtain ⟨t, ht, hkeccak⟩ := List.mem_filterMap.1 hin'
  rcases t with input' | call
  · cases hkeccak
    exact ht
  · cases hkeccak

/-- The pool does not change with the rate coin of a slot no answer reads. -/
theorem honestPool_coinSeeded_setRateKey {coins : Coins} {s : CoinSlot} (hs : Unread 0 coins s)
    (v : RateBits) :
    honestPool (coinSeeded 0 (setRateKey coins s v)) = honestPool (coinSeeded 0 coins) := by
  show (queries (coinHashes (setRateKey coins s v)) (honestCallsOf 0)).filterMap keccakInputOf =
    (queries (coinHashes coins) (honestCallsOf 0)).filterMap keccakInputOf
  rw [queries_coinHashes_setRateKey hs v]

/-- The rate coin of the slot after the change. -/
theorem setRateKey_self (coins : Coins) (s : CoinSlot) (v : RateBits) :
    setRateKey coins s v ⟨.rateKey, s⟩ = v := by
  unfold setRateKey
  exact Function.update_self _ _ _

/-- The parameter does not change with a rate coin outside the base. -/
theorem parameter_coinSeeded_setRateKey (coins : Coins) {s : CoinSlot}
    (hbase : (⟨.rateKey, s⟩ : CoinName) ∉ base) (v : RateBits) :
    (coinSeeded 0 (setRateKey coins s v)).parameter = (coinSeeded 0 coins).parameter := by
  refine (parameter_coinSeeded_eq_of_agreeOn 0 fun name hname ↦ ?_).symm
  exact (Function.update_of_ne (fun h ↦ hbase (by rw [← h]; exact hname)) _ _).symm

/-! ## The bad event at a slot -/

section event

variable (π : Equiv.Perm SpongeState)

/-- **The resettable slots**: under distinct indices, the honest slots no answer reads whose
rate coin is no base coin. -/
def Resettable (coins : Coins) (s : CoinSlot) : Prop :=
  IndicesNodup 0 coins ∧ s ∈ honestSlots 0 coins ∧ Unread 0 coins s ∧
    (⟨.rateKey, s⟩ : CoinName) ∉ base

/-- **A non-head cell carries the parameter at a slot**: the rate coin of the slot, shifted by
the next block of a pool input whose round the slot is, carries the parameter. -/
def NonHeadCarries (coins : Coins) (s : CoinSlot) : Prop :=
  ∃ input ∈ honestPool (coinSeeded 0 coins), ∃ r, ∃ hr : r + 1 < (blocks padFirst input).length,
    ∃ hmax : r < maxRounds, coinIndexOf input r hmax = s ∧
      CarriesParameter (coinSeeded 0 coins).parameter
        (coins ⟨.rateKey, s⟩ + (blocks padFirst input)[r + 1])

/-- Resetting the rate coin of a resettable slot keeps it resettable, and conversely. -/
theorem resettable_setRateKey_iff (coins : Coins) (s : CoinSlot) (v : RateBits) :
    Resettable (setRateKey coins s v) s ↔ Resettable coins s := by
  constructor
  · rintro ⟨hnodup, hmem, hunread, hbase⟩
    have hs := (unread_setRateKey_iff 0 coins s v).1 hunread
    rw [indicesNodup_setRateKey_iff 0 coins s hs] at hnodup
    rw [honestSlots_setRateKey hs] at hmem
    exact ⟨hnodup, hmem, hs, hbase⟩
  · rintro ⟨hnodup, hmem, hunread, hbase⟩
    refine ⟨(indicesNodup_setRateKey_iff 0 coins s hunread v).2 hnodup, ?_,
      (unread_setRateKey_iff 0 coins s v).2 hunread, hbase⟩
    rw [honestSlots_setRateKey hunread]
    exact hmem

/-- **Coins with distinct indices failing the non-head condition have a resettable slot at
which a non-head cell carries the parameter.** -/
theorem exists_resettable_of_not_goodNonHeads {coins : Coins} (hnodup : IndicesNodup 0 coins)
    (hbad : ¬ GoodNonHeads π coins) : ∃ s, Resettable coins s ∧ NonHeadCarries coins s := by
  unfold GoodNonHeads at hbad
  push Not at hbad
  obtain ⟨input, hin, port, hport, block, hcell, hcarries, hne⟩ := hbad
  have ht := inl_mem_queries_of_mem_honestPool coins hin
  obtain ⟨record, hrecord, rfl⟩ := List.mem_map.1 hport
  obtain ⟨i, hi, hr, hmem⟩ := (mem_idealRecords_iff π coins (.inl input)
    (idealRoundCount_le_maxRounds π 0 coins ht) record).1 hrecord
  rw [idealRound_eq] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · simp only [keyInRecord, recordPort, ProgramPort.cell, SpongeCell.capacityKeyIn.injEq] at hcell
    subst hcell
    cases i with
    | zero =>
      obtain ⟨rest, hblocks⟩ := blocks_eq_headBlock_cons input
      simp only [inputOf', stateBefore_zero, ↓reduceIte, blocksOf, hblocks, List.getElem_cons_zero,
        Prod.fst_zero, zero_add] at hne
      exact absurd rfl hne
    | succ r =>
      have hmax : r < maxRounds := by omega
      have hr' : r + 1 < (blocks padFirst input).length := hi
      obtain ⟨domain, payload, hrange, hlen, rfl⟩ :=
        exists_tweakable_of_mem_honestPool (coinSeeded 0 coins) hin
      refine ⟨coinIndexOf _ r hmax, ⟨hnodup, ?_, ?_, ?_⟩, _, hin, r, hr', hmax, rfl, ?_⟩
      · exact (mem_honestSlots_iff 0 coins _).2 ⟨.inl _, ht, r, by
          show r < (blocks padFirst _).length; omega, hmax, rfl⟩
      · refine unread_of_lt_readStart hnodup ht ?_ hmax
        show r < (blocks padFirst _).length - 1
        omega
      · rw [length_blocks_tweakableHashInput _ _ hlen] at hr'
        show (⟨.rateKey, (slotFields _, ⟨r, hmax⟩, occurrenceOf _)⟩ : CoinName) ∉ base
        rw [slotFields_tweakableHashInput]
        exact rateKey_notMem_base hrange (by omega) hmax _
      · simp only [inputOf', stateBefore_zero, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          idealState_fst_of_lt coins _ hmax, blocksOf] at hcarries
        exact hcarries
  · simp only [keyOutRecord, recordPort, ProgramPort.cell] at hcell
    cases hcell
  · simp only [rateKeyRecord, recordPort, ProgramPort.cell] at hcell
    cases hcell

open scoped Classical in
/-- **At a resettable slot, a non-head cell carries the parameter for at most
`2^(rateBits - 8 · hashBytes)` values of its rate coin.** -/
theorem card_filter_nonHeadCarries_le {coins : Coins} {s : CoinSlot}
    (hres : Resettable coins s) :
    #(univ.filter fun v : RateBits ↦ NonHeadCarries (setRateKey coins s v) s) ≤
      2 ^ (rateBits - 8 * hashBytes) := by
  obtain ⟨hnodup, _, hunread, hbase⟩ := hres
  by_cases hex : ∃ input ∈ honestPool (coinSeeded 0 coins), ∃ r,
      ∃ hr : r + 1 < (blocks padFirst input).length, ∃ hmax : r < maxRounds,
        coinIndexOf input r hmax = s
  · obtain ⟨input₀, hin₀, r₀, hr₀, hmax₀, hs₀⟩ := hex
    refine card_filter_le_of_le_carriesParameter (coinSeeded 0 coins).parameter
      (blocks padFirst input₀)[r₀ + 1] _ fun v hv ↦ ?_
    obtain ⟨input, hin, r, hr, hmax, hs, hcarries⟩ := hv
    rw [honestPool_coinSeeded_setRateKey hunread] at hin
    rw [parameter_coinSeeded_setRateKey coins hbase, setRateKey_self] at hcarries
    have ht := inl_mem_queries_of_mem_honestPool coins hin
    have ht₀ := inl_mem_queries_of_mem_honestPool coins hin₀
    obtain ⟨heq, rfl⟩ := round_eq_of_coinIndexOf_eq hnodup ht ht₀
      (show r < (blocks padFirst input).length by omega)
      (show r₀ < (blocks padFirst input₀).length by omega) (hs.trans hs₀.symm)
    cases heq
    exact hcarries
  · refine card_filter_le_of_le_carriesParameter (coinSeeded 0 coins).parameter 0 _
      fun v hv ↦ ?_
    obtain ⟨input, hin, r, hr, hmax, hs, _⟩ := hv
    rw [honestPool_coinSeeded_setRateKey hunread] at hin
    exact absurd ⟨input, hin, r, hr, hmax, hs⟩ hex

end event

/-! ## The count -/

omit [Params] in
/-- The cardinality of the rate values. -/
theorem card_val_rateKey : Fintype.card (SpongeKind.Val .rateKey) = 2 ^ rateBits :=
  (Fintype.card_congr (Equiv.refl _)).trans card_rateBits

open scoped Classical in
/-- **At a slot, the coins failing at it are at most a `2^-(8 · hashBytes)` fraction of the
coins at which the slot is resettable.** -/
theorem card_filter_resettable_nonHeadCarries_mul_le (s : CoinSlot) :
    #(univ.filter fun coins ↦ Resettable coins s ∧ NonHeadCarries coins s) * 2 ^ (8 * hashBytes) ≤
      #(univ.filter fun coins ↦ Resettable coins s) := by
  have h := card_filter_and_mul_le_update (Slot := CoinName)
    (Value := fun name ↦ SpongeKind.Val name.1) ⟨.rateKey, s⟩ (fun coins ↦ Resettable coins s)
    (fun coins ↦ NonHeadCarries coins s) (fun coins v ↦ resettable_setRateKey_iff coins s v)
    (2 ^ (rateBits - 8 * hashBytes)) (fun coins hres ↦ card_filter_nonHeadCarries_le hres)
  have hpow : 2 ^ rateBits = 2 ^ (rateBits - 8 * hashBytes) * 2 ^ (8 * hashBytes) := by
    rw [← pow_add, Nat.sub_add_cancel eight_mul_hashBytes_le_rateBits]
  rw [card_val_rateKey, hpow, ← mul_assoc, mul_right_comm] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos _)

open scoped Classical in
/-- **The coins with distinct indices failing the non-head condition are at most a
`honestRoundBound / 2^(8 · hashBytes)` fraction.** -/
theorem card_filter_not_goodNonHeads_mul_le (π : Equiv.Perm SpongeState) :
    #(univ.filter fun coins ↦ IndicesNodup 0 coins ∧ ¬ GoodNonHeads π coins) *
      2 ^ (8 * hashBytes) ≤ Fintype.card Coins * honestRoundBound := by
  calc #(univ.filter fun coins ↦ IndicesNodup 0 coins ∧ ¬ GoodNonHeads π coins) *
        2 ^ (8 * hashBytes)
      ≤ (∑ s : CoinSlot, #(univ.filter fun coins ↦ Resettable coins s ∧ NonHeadCarries coins s)) *
          2 ^ (8 * hashBytes) :=
        Nat.mul_le_mul_right _ (@card_filter_exists_le Coins _ (Classical.decEq _) CoinSlot univ
          (fun s coins ↦ Resettable coins s ∧ NonHeadCarries coins s) inferInstance
          (fun coins ↦ IndicesNodup 0 coins ∧ ¬ GoodNonHeads π coins) inferInstance
          fun coins hcoins ↦ by
            obtain ⟨s, hs⟩ := exists_resettable_of_not_goodNonHeads π hcoins.1 hcoins.2
            exact ⟨s, by simp, hs⟩)
    _ = ∑ s : CoinSlot, #(univ.filter fun coins ↦ Resettable coins s ∧ NonHeadCarries coins s) *
          2 ^ (8 * hashBytes) := Finset.sum_mul _ _ _
    _ ≤ ∑ s : CoinSlot, #(univ.filter fun coins ↦ Resettable coins s) :=
        Finset.sum_le_sum fun s _ ↦ card_filter_resettable_nonHeadCarries_mul_le s
    _ = ∑ coins : Coins, #(univ.filter fun s : CoinSlot ↦ Resettable coins s) := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _coins : Coins, honestRoundBound := Finset.sum_le_sum fun coins _ ↦ by
        refine (Finset.card_le_card (filter_subset_filter_of_imp univ _
          (fun s ↦ s ∈ honestSlots 0 coins) fun s hs ↦ hs.2.1)).trans ?_
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact card_honestSlots_le 0 coins
    _ = Fintype.card Coins * honestRoundBound := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

open scoped Classical in
/-- **The bad fraction of the non-head condition**, in `ℝ≥0∞`. -/
theorem fraction_not_goodNonHeads_le (π : Equiv.Perm SpongeState) :
    (#(univ.filter fun coins ↦ IndicesNodup 0 coins ∧ ¬ GoodNonHeads π coins) : ℝ≥0∞) ≤
      Fintype.card Coins * (honestRoundBound * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹) := by
  rw [← mul_assoc, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
    (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
  exact_mod_cast card_filter_not_goodNonHeads_mul_le π

end leanSphincs.Quantum

end
