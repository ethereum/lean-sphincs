module

public import Quantum.CoinTable

@[expose] public section

/-!
# The honest values under the ideal answers

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. Under the ideal answers
(`coinHashes`, `Quantum/IdealCoins.lean`) the answer to a query is read off the coins at the
indices of its rounds, and the index of a round of an input is its address fields, the round and
the occurrence number (`coinIndexOf`): **the value of an honest call is a function of the coins
at indices that depend on the call's domain alone**, not on its payload. This file states that
function and the agreement it gives: two coin assignments agreeing at the indices a value reads
give the same value.

* **The names of the coins** (`CoinName`): a kind and an index, the coordinates of the lazy
  sampling.
* **The ideal answers as coins.** `coinHashes_inl`: a Keccak-256 answer is the rate coin at the
  last round of its input (`idealState_fst_of_lt`); `keccakValue_coinSeeded`,
  `shakeValue_coinSeeded` at the two hashes of the ideal answers (`coinSeeded`). `answerCoins t`:
  the rate coins a query's answer reads, the last round of a Keccak-256 input, the squeeze rounds
  of a SHAKE256 read; `coinHashes_eq_of_agreeOn`: coins agreeing on them give the same answer;
  `run_coinSeeded_eq_of_agreeOn`: coins agreeing on the answer coins of every query of a
  computation give the same run.
* **The static indices.** `slotFields_tweakableHashInput`, `slotFields_keygenHashInput`: the
  fields of an input are its domain's; `occurrenceOf_tweakableHashInput_ne`,
  `occurrenceOf_encoding`: the occurrence is `0` but at an encoding input, where it is the
  counter. `payloadLength`, `inputLength`, `lastRound`: the lengths of the honest inputs by
  domain and the last round of their absorption (`lastRound_lt_maxRounds`). `outputCoin d
  occurrence`: the rate coin at the last round of the input of the domain `d`;
  `derivationCoins domain read`: the rate coins of the squeeze rounds of a seed derivation.
  `answerCoins_tweakableHashInput`, `answerCoins_keygenHashInput`: the answer coins of the honest
  inputs are these.
* **The values.** `hash_coinSeeded`: a tweakable hash at a payload of the honest length is the
  hash value of the output coin of its domain (`rateDigest`), whatever the payload;
  `encoding_coinSeeded`: an encoding is decoded from the output coin at the counter's
  occurrence; `secrets_coinSeeded`: a seed derivation is squeezed from its derivation coins.

**Status.** Definitions and the correspondence of the values with the coins; the labels of the
hardwired cells and the agreement of the game's runs are later parts, and no security theorem is
proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-- **The name of a coin**: its kind and index, a coordinate of the lazy sampling. -/
abbrev CoinName : Type := Σ kind : SpongeKind, CoinIndex kind

/-! ## The ideal answers as coins -/

theorem idealState_fst_of_lt (coins : Coins) (input : HashInput) {round : ℕ}
    (h : round < maxRounds) :
    (idealState coins input round).1 = coins ⟨.rateKey, coinIndexOf input round h⟩ := by
  simp only [idealState, dite_eq_left h, idealStateAfter]

theorem idealState_fst_of_le (coins : Coins) (input : HashInput) {round : ℕ}
    (h : maxRounds ≤ round) : (idealState coins input round).1 = 0 := by
  simp only [idealState, dite_eq_right (Nat.not_lt.mpr h)]
  rfl

theorem idealStates_eq_map (coins : Coins) (input : HashInput) (count : ℕ) :
    idealStates coins input count = (List.range count).map (idealState coins input) := by
  simp only [idealStates, idealStatesFrom, Nat.zero_add]

theorem getLastD_idealStates (coins : Coins) (input : HashInput) (count : ℕ) :
    (idealStates coins input (count + 1)).getLastD 0 = idealState coins input count := by
  rw [idealStates_eq_map, List.range_succ, List.map_append, List.map_singleton,
    List.getLastD_concat]

/-- **A Keccak-256 answer is the rate coin at the last round of its input.** -/
theorem coinHashes_inl (coins : Coins) (input : HashInput) :
    coinHashes coins (.inl input) =
      pure (rateOutput hashOutputBits (by decide)
        (idealState coins input ((blocks padFirst input).length - 1)).1) := by
  simp only [coinHashes]
  obtain ⟨n, hn⟩ : ∃ n, (blocks padFirst input).length = n + 1 := ⟨_, length_blocks _ _⟩
  rw [hn, getLastD_idealStates, Nat.add_sub_cancel]

theorem keccakValue_coinSeeded (seed : MasterSeed) (coins : Coins) (input : HashInput) :
    (coinSeeded seed coins).keccakValue input =
      rateOutput hashOutputBits (by decide)
        (idealState coins input ((blocks padFirst input).length - 1)).1 := by
  show (coinHashes coins (.inl input)).run = _
  rw [coinHashes_inl]
  rfl

theorem shakeValue_coinSeeded (seed : MasterSeed) (coins : Coins) (input : HashInput)
    (read : ShakeRead) :
    (coinSeeded seed coins).shakeValue input read =
      squeezeStates
        (idealStates coins input ((blocks shakePadFirst input).length + (read.blocks - 1)))
        (blocks shakePadFirst input).length read.bytes :=
  rfl

/-- The input of a query. -/
def inputOf : SchemeHashSpec.Domain → HashInput
  | .inl input => input
  | .inr (input, _) => input

/-- **The rounds a query's answer reads**: the last round of a Keccak-256 input, the squeeze
rounds of a SHAKE256 read (from the last absorbed block on). -/
def answerRounds : SchemeHashSpec.Domain → Finset ℕ
  | .inl input => {(blocks padFirst input).length - 1}
  | .inr (input, read) =>
    (Finset.range ((blocks shakePadFirst input).length + (read.blocks - 1))).filter fun round ↦
      (blocks shakePadFirst input).length - 1 ≤ round

/-- **The coins a query's answer reads**: the rate coins of its input at the rounds the answer
reads. -/
def answerCoins (t : SchemeHashSpec.Domain) : Finset CoinName :=
  ((Finset.univ : Finset (Fin maxRounds)).filter fun round ↦ round.val ∈ answerRounds t).image
    fun round ↦ ⟨.rateKey, (slotFields (inputOf t), round, occurrenceOf (inputOf t))⟩

theorem mem_answerCoins (t : SchemeHashSpec.Domain) {round : ℕ} (h : round < maxRounds)
    (hround : round ∈ answerRounds t) :
    (⟨.rateKey, coinIndexOf (inputOf t) round h⟩ : CoinName) ∈ answerCoins t := by
  simp only [answerCoins, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨⟨round, h⟩, hround, rfl⟩

/-- Coins agreeing on the rate coin at a round give the same rate of the ideal state. -/
theorem idealState_fst_eq_of_agree {coins coins' : Coins} (input : HashInput) (round : ℕ)
    (h : ∀ hround : round < maxRounds,
      coins ⟨.rateKey, coinIndexOf input round hround⟩ =
        coins' ⟨.rateKey, coinIndexOf input round hround⟩) :
    (idealState coins input round).1 = (idealState coins' input round).1 := by
  rcases Nat.lt_or_ge round maxRounds with hlt | hge
  · rw [idealState_fst_of_lt _ _ hlt, idealState_fst_of_lt _ _ hlt, h hlt]
  · rw [idealState_fst_of_le _ _ hge, idealState_fst_of_le _ _ hge]

/-- **Coins agreeing on the coins a query's answer reads give the same answer.** -/
theorem coinHashes_eq_of_agreeOn {coins coins' : Coins} (t : SchemeHashSpec.Domain)
    (h : AgreeOn (answerCoins t) coins coins') : coinHashes coins t = coinHashes coins' t := by
  cases t with
  | inl input =>
    rw [coinHashes_inl, coinHashes_inl]
    congr 2
    exact idealState_fst_eq_of_agree input _ fun hround ↦
      h _ (mem_answerCoins (.inl input) hround (Finset.mem_singleton_self _))
  | inr call =>
    obtain ⟨input, read⟩ := call
    simp only [coinHashes]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    rw [getLsbD_squeezeStates _ _ _ _ ht, getLsbD_squeezeStates _ _ _ _ ht]
    by_cases hlt : t < 8 * read.bytes
    · simp only [hlt, true_and]
      congr 2
      set i := (blocks shakePadFirst input).length - 1 + t / rateBits with hi
      rw [idealStates_eq_map, idealStates_eq_map]
      by_cases hin : i < (blocks shakePadFirst input).length + (read.blocks - 1)
      · rw [getD_map_range _ _ _ hin, getD_map_range _ _ _ hin]
        exact congrFun (idealState_fst_eq_of_agree input i fun hround ↦
          h _ (mem_answerCoins (.inr (input, read)) hround
            (by simp only [answerRounds, Finset.mem_filter, Finset.mem_range]
                exact ⟨hin, Nat.le_add_right _ _⟩))) _
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none,
          List.getElem?_eq_none] <;> simp only [List.length_map, List.length_range] <;> omega
    · simp only [hlt, false_and]

/-- **Coins agreeing on the answer coins of every query of a computation give the same run.** -/
theorem run_coinSeeded_eq_of_agreeOn {α : Type} (seed : MasterSeed) {coins coins' : Coins}
    (computation : OracleComp SchemeHashSpec α)
    (h : ∀ t ∈ queries (coinHashes coins) computation, AgreeOn (answerCoins t) coins coins') :
    (coinSeeded seed coins).run computation = (coinSeeded seed coins').run computation := by
  exact congrArg Id.run (simulateQ_eq_of_forall_mem_queries _ _ _ fun t ht ↦
    (coinHashes_eq_of_agreeOn t (h t ht)).symm).symm

/-! ## The static indices -/

theorem slotFields_tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    slotFields (tweakableHashInput parameter domain payload) = hashDomainFields domain := by
  rw [slotFields, tweakableHashInput, tweakBytes, List.append_assoc,
    List.drop_left' (length_bytesLE_parameter parameter), fieldsOfBytes_fieldBytes]

theorem slotFields_keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    slotFields (keygenHashInput parameter domain seed) = keygenDomainFields domain := by
  rw [slotFields, keygenHashInput, List.append_assoc,
    List.drop_left' (length_bytesLE_parameter parameter), fieldsOfBytes_fieldBytes]

/-- The type field of a domain other than an encoding is not `7`. -/
theorem type_hashDomainFields_ne_seven {domain : HashDomain}
    (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) :
    (hashDomainFields domain).type ≠ 7 := by
  cases domain <;> first
    | exact absurd rfl (hd _ _ _)
    | (simp only [hashDomainFields, treeFields, instanceFields]; decide)

/-- The type field of a seed derivation is not `7`. -/
theorem type_keygenDomainFields_ne_seven (domain : KeygenDomain) :
    (keygenDomainFields domain).type ≠ 7 := by
  cases domain <;> simp only [keygenDomainFields, treeFields, instanceFields, globalFields] <;>
    decide

theorem occurrenceOf_of_type_ne {input : HashInput} (h : (slotFields input).type ≠ 7) :
    occurrenceOf input = ⟨0, by unfold maxVisits; omega⟩ := by
  simp only [occurrenceOf, h, ite_false]

theorem occurrenceOf_tweakableHashInput_ne (parameter : PublicParameter) {domain : HashDomain}
    (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) (payload : HashInput) :
    occurrenceOf (tweakableHashInput parameter domain payload) = ⟨0, by unfold maxVisits; omega⟩ :=
  occurrenceOf_of_type_ne
    (by rw [slotFields_tweakableHashInput]; exact type_hashDomainFields_ne_seven hd)

theorem occurrenceOf_keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    occurrenceOf (keygenHashInput parameter domain seed) = ⟨0, by unfold maxVisits; omega⟩ :=
  occurrenceOf_of_type_ne
    (by rw [slotFields_keygenHashInput]; exact type_keygenDomainFields_ne_seven _)

/-- **The occurrence of an encoding input is its counter.** -/
theorem occurrenceOf_encoding (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) {message : HashInput} (hmessage : message.length = hashBytes)
    (counter : Counter) :
    occurrenceOf (tweakableHashInput parameter (.encoding lay tree leaf)
        (message ++ bytesBE 4 counter)) =
      ⟨counter.toNat % maxVisits, Nat.mod_lt _ (by unfold maxVisits; omega)⟩ := by
  have htype : (slotFields (tweakableHashInput parameter (.encoding lay tree leaf)
      (message ++ bytesBE 4 counter))).type = 7 := by
    rw [slotFields_tweakableHashInput]
    rfl
  have hlen : (bytesLE hashBytes parameter ++ tweakBytes (.encoding lay tree leaf) ++
      message).length = 2 * hashBytes + 22 := by
    simp only [List.length_append, length_bytesLE_parameter, tweakBytes, fieldBytes_length,
      hmessage]
    omega
  have hcounter : (bytesBE 4 counter).length = 4 := bytesBE_length 4 counter
  have hsplit : tweakableHashInput parameter (.encoding lay tree leaf)
      (message ++ bytesBE 4 counter) =
      (bytesLE hashBytes parameter ++ tweakBytes (.encoding lay tree leaf) ++ message) ++
        bytesBE 4 counter := by
    simp only [tweakableHashInput, List.append_assoc]
  simp only [occurrenceOf, htype, ite_true]
  congr 2
  rw [hsplit, List.drop_left' hlen, List.take_of_length_le (le_of_eq hcounter)]
  exact congrArg BitVec.toNat (ofBytesBE_bytesBE 4 counter)

/-- **The length of the honest payload of a domain.** -/
def payloadLength : HashDomain → ℕ
  | .chain .. => hashBytes
  | .leaf .. => numChains * hashBytes
  | .node .. => 2 * hashBytes
  | .encoding .. => hashBytes + 4
  | .forsLeaf .. => hashBytes
  | .forsNode .. => 2 * hashBytes
  | .forsRoots .. => forsTrees * hashBytes

/-- The payload of a structural slot has the honest length of its domain. -/
theorem length_slotPayloadFrom (f : ValuePosition → Digest) {domain : HashDomain}
    (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) :
    (slotPayloadFrom f (.hash domain)).length = payloadLength domain := by
  cases domain with
  | chain => simp only [slotPayloadFrom, payloadLength, length_bytesLE_digest]
  | leaf => simp only [slotPayloadFrom, payloadLength, SeededHashes.length_leafPayload]
  | node =>
    simp only [slotPayloadFrom, payloadLength]
    split_ifs <;> simp only [SeededHashes.length_nodePayload]
  | encoding lay tree leaf => exact absurd rfl (hd lay tree leaf)
  | forsLeaf => simp only [slotPayloadFrom, payloadLength, length_bytesLE_digest]
  | forsNode => simp only [slotPayloadFrom, payloadLength, SeededHashes.length_nodePayload]
  | forsRoots => simp only [slotPayloadFrom, payloadLength, SeededHashes.length_rootsPayload]

/-- **The length of the honest input of a domain**: `P ‖ ADRS ‖ payload`. -/
def inputLength (domain : HashDomain) : ℕ := hashBytes + 22 + payloadLength domain

/-- **The last round of the absorption of a domain's honest input.** -/
def lastRound (domain : HashDomain) : ℕ := inputLength domain / 136

theorem length_blocks_tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    {payload : HashInput} (hpayload : payload.length = payloadLength domain) :
    (blocks padFirst (tweakableHashInput parameter domain payload)).length =
      lastRound domain + 1 := by
  rw [length_blocks, length_tweakableHashInput, hpayload]
  rfl

/-- The round bound is at least `6`. -/
theorem six_le_maxRounds : 6 ≤ maxRounds := by
  have hblocks : 5 ≤ derivationBlocks := by
    rw [derivationBlocks, shakeBytes, hashBytes_eq, numChains_eq]
    have hmax : 36 ≤ max 36 (2 ^ forsHeight) := le_max_left _ _
    have h647 : 647 ≤ 18 * max 36 (2 ^ forsHeight) - 1 := by omega
    have := Nat.div_le_div_right (c := 136) h647
    omega
  have hkeygen : derivationBlocks ≤ keygenRoundBound := by
    rw [keygenRoundBound]
    omega
  unfold maxRounds honestRoundBound
  omega

theorem inputLength_le (domain : HashDomain) : inputLength domain ≤ 688 := by
  have h18 := hashBytes_eq
  have h36 := numChains_eq
  have hk := Params.forsTrees_le
  cases domain <;> simp only [inputLength, payloadLength] <;> nlinarith

theorem lastRound_lt_maxRounds (domain : HashDomain) : lastRound domain < maxRounds := by
  have := six_le_maxRounds
  have := inputLength_le domain
  unfold lastRound
  omega

/-- **The output coin of a domain**: the rate coin at the last round of its honest input, at an
occurrence. -/
def outputCoin (domain : HashDomain) (occurrence : Fin maxVisits) : CoinName :=
  ⟨.rateKey, (hashDomainFields domain, ⟨lastRound domain, lastRound_lt_maxRounds domain⟩,
    occurrence)⟩

/-- The occurrence `0`. -/
def firstOccurrence : Fin maxVisits := ⟨0, by unfold maxVisits; omega⟩

/-- The occurrence of a counter. -/
def counterOccurrence (counter : Counter) : Fin maxVisits :=
  ⟨counter.toNat % maxVisits, Nat.mod_lt _ (by unfold maxVisits; omega)⟩

/-- **The answer coins of a structural input are its domain's output coin.** -/
theorem answerCoins_tweakableHashInput (parameter : PublicParameter) {domain : HashDomain}
    (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) {payload : HashInput}
    (hpayload : payload.length = payloadLength domain) :
    answerCoins (.inl (tweakableHashInput parameter domain payload)) =
      {outputCoin domain firstOccurrence} := by
  ext coin
  simp only [answerCoins, answerRounds, inputOf, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_singleton, length_blocks_tweakableHashInput _ _ hpayload,
    Nat.add_sub_cancel, slotFields_tweakableHashInput, occurrenceOf_tweakableHashInput_ne _ hd,
    outputCoin, firstOccurrence]
  constructor
  · rintro ⟨round, hround, rfl⟩
    rw [show round = ⟨lastRound domain, lastRound_lt_maxRounds domain⟩ from Fin.ext hround]
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

/-- **The answer coins of an encoding input are its domain's output coin at the counter.** -/
theorem answerCoins_encoding (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) {message : HashInput} (hmessage : message.length = hashBytes)
    (counter : Counter) :
    answerCoins (.inl (tweakableHashInput parameter (.encoding lay tree leaf)
        (message ++ bytesBE 4 counter))) =
      {outputCoin (.encoding lay tree leaf) (counterOccurrence counter)} := by
  have hcounter : (bytesBE 4 counter).length = 4 := bytesBE_length 4 counter
  have hlen : (message ++ bytesBE 4 counter).length = payloadLength (.encoding lay tree leaf) := by
    simp only [List.length_append, hmessage, hcounter, payloadLength]
  ext coin
  simp only [answerCoins, answerRounds, inputOf, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_singleton, length_blocks_tweakableHashInput _ _ hlen,
    Nat.add_sub_cancel, slotFields_tweakableHashInput, occurrenceOf_encoding _ _ _ _ hmessage,
    outputCoin, counterOccurrence]
  constructor
  · rintro ⟨round, hround, rfl⟩
    rw [show round = ⟨lastRound (.encoding lay tree leaf), lastRound_lt_maxRounds _⟩ from
      Fin.ext hround]
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

/-- A seed derivation's input is one block. -/
theorem length_blocks_keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    (blocks shakePadFirst (keygenHashInput parameter domain seed)).length = 1 := by
  rw [length_blocks]
  simp only [keygenHashInput, List.length_append, length_bytesLE_parameter, fieldBytes_length,
    length_bytesLE_seed, hashBytes_eq]

/-- **The derivation coins of a seed derivation**: the rate coins of its squeeze rounds, the
`read.blocks` rounds from the absorption of its one block. -/
def derivationCoins (domain : KeygenDomain) (read : ShakeRead) : Finset CoinName :=
  ((Finset.univ : Finset (Fin maxRounds)).filter fun round ↦ round.val < read.blocks).image
    fun round ↦ ⟨.rateKey, (keygenDomainFields domain, round, firstOccurrence)⟩

/-- **The answer coins of a seed derivation are its derivation coins.** -/
theorem answerCoins_keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) (read : ShakeRead) :
    answerCoins (.inr (keygenHashInput parameter domain seed, read)) =
      derivationCoins domain read := by
  have hpos : 0 < read.blocks := Nat.succ_pos _
  ext coin
  simp only [answerCoins, answerRounds, inputOf, derivationCoins, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
    length_blocks_keygenHashInput, slotFields_keygenHashInput, occurrenceOf_keygenHashInput,
    firstOccurrence]
  constructor
  · rintro ⟨round, hround, rfl⟩
    exact ⟨round, by omega, rfl⟩
  · rintro ⟨round, hround, rfl⟩
    exact ⟨round, by omega, rfl⟩

/-! ## The values -/

namespace SeededHashes

/-- **A tweakable hash under the ideal answers is the hash value of its domain's output coin**,
at a payload of the honest length, whatever the payload. -/
theorem hash_coinSeeded (seed : MasterSeed) (coins : Coins) {domain : HashDomain}
    (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) {payload : HashInput}
    (hpayload : payload.length = payloadLength domain) :
    (coinSeeded seed coins).hash domain payload =
      rateDigest (coins (outputCoin domain firstOccurrence)) := by
  rw [hash, keccakValue_coinSeeded, truncateHash_rateOutput,
    length_blocks_tweakableHashInput _ _ hpayload, Nat.add_sub_cancel,
    idealState_fst_of_lt _ _ (lastRound_lt_maxRounds domain), coinIndexOf,
    slotFields_tweakableHashInput, occurrenceOf_tweakableHashInput_ne _ hd]
  rfl

/-- **An encoding under the ideal answers is decoded from the output coin at the counter.** -/
theorem encoding_coinSeeded (seed : MasterSeed) (coins : Coins) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) {message : HashInput}
    (hmessage : message.length = hashBytes) (counter : Counter) :
    (coinSeeded seed coins).encoding lay tree leaf message counter =
      TargetSum.decodeOutput (rateOutput hashOutputBits (by decide)
        (coins (outputCoin (.encoding lay tree leaf) (counterOccurrence counter)))) := by
  have hcounter : (bytesBE 4 counter).length = 4 := bytesBE_length 4 counter
  have hlen : (message ++ bytesBE 4 counter).length = payloadLength (.encoding lay tree leaf) := by
    simp only [List.length_append, hmessage, hcounter, payloadLength]
  rw [encoding, keccakValue_coinSeeded, length_blocks_tweakableHashInput _ _ hlen,
    Nat.add_sub_cancel, idealState_fst_of_lt _ _ (lastRound_lt_maxRounds _), coinIndexOf,
    slotFields_tweakableHashInput, occurrenceOf_encoding _ _ _ _ hmessage]
  rfl

end SeededHashes

/-- The ideal states of a seed derivation do not depend on its parameter or seed. -/
theorem idealStates_keygenHashInput (coins : Coins) (parameter parameter' : PublicParameter)
    (domain : KeygenDomain) (seed seed' : MasterSeed) (count : ℕ) :
    idealStates coins (keygenHashInput parameter domain seed) count =
      idealStates coins (keygenHashInput parameter' domain seed') count := by
  rw [idealStates_eq_map, idealStates_eq_map]
  congr 1
  funext round
  simp only [idealState, coinIndexOf, slotFields_keygenHashInput, occurrenceOf_keygenHashInput]

namespace SeededHashes

/-- **A seed derivation under the ideal answers is squeezed from its derivation coins**: coins
agreeing on them give the same derivation, whatever the parameters. -/
theorem shakeValue_keygenHashInput_eq_of_agreeOn (seed : MasterSeed) {coins coins' : Coins}
    (parameter parameter' : PublicParameter) (domain : KeygenDomain) (seed₁ seed₂ : MasterSeed)
    (read : ShakeRead) (h : AgreeOn (derivationCoins domain read) coins coins') :
    (coinSeeded seed coins).shakeValue (keygenHashInput parameter domain seed₁) read =
      (coinSeeded seed coins').shakeValue (keygenHashInput parameter' domain seed₂) read := by
  rw [shakeValue_coinSeeded, shakeValue_coinSeeded, length_blocks_keygenHashInput,
    length_blocks_keygenHashInput, idealStates_keygenHashInput coins _ 0 _ _ 0,
    idealStates_keygenHashInput coins' _ 0 _ _ 0]
  have hcoins := coinHashes_eq_of_agreeOn (coins := coins) (coins' := coins')
    (.inr (keygenHashInput 0 domain 0, read)) (by rwa [answerCoins_keygenHashInput])
  simp only [coinHashes, length_blocks_keygenHashInput] at hcoins
  exact hcoins

/-- The key derivation of coins agreeing on its derivation coins. -/
theorem keysOutput_eq_of_agreeOn (seed : MasterSeed) {coins coins' : Coins}
    (h : AgreeOn (derivationCoins .keys .keys) coins coins') :
    (coinSeeded seed coins).keysOutput = (coinSeeded seed coins').keysOutput :=
  shakeValue_keygenHashInput_eq_of_agreeOn seed _ _ .keys _ _ .keys h

/-- The secrets of coins agreeing on their derivation coins. -/
theorem secrets_eq_of_agreeOn (seed : MasterSeed) {coins coins' : Coins} (read : ShakeRead)
    (domain : KeygenDomain) (h : AgreeOn (derivationCoins domain read) coins coins') :
    (coinSeeded seed coins).secrets read domain = (coinSeeded seed coins').secrets read domain :=
  shakeValue_keygenHashInput_eq_of_agreeOn seed _ _ domain _ _ read h

end SeededHashes

end leanSphincs.Quantum

end
