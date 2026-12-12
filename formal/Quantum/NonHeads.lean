module

public import Quantum.HeadDigests
public import Quantum.PoolShape
public import Quantum.BitLabel
public import Quantum.CoinTable
public import Quantum.SeedQueries

@[expose] public section

/-!
# The non-head condition and the pool inputs' labels

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 7 (a)): the facts about the honest
pool, the base coins and the bit labels that the adaptive bound of the sector weights
(`Quantum/SectorBound.lean`) needs once the admissibility condition carries the non-head
condition in place of the whole-coin label condition. Every pool input is a tweakable hash input
of a domain in range (`exists_tweakable_of_mem_honestPool`), whose head block spells its address
fields and occurrence (`cellFields_headBlock_of_mem_honestPool`,
`cellOccurrence_headBlock_of_mem_honestPool`); the base coins are rate coins
(`kind_eq_rateKey_of_mem_base`), and the rate coin of a round before the last of a domain in
range is none of them (`rateKey_notMem_base`); a payload bit of a slot belongs to a payload
position in range (`exists_of_mem_payloadBits`); the non-head condition `GoodNonHeads`: no
`capacityKeyIn` cell of a port of a pool input other than its head block carries the parameter
(its bad fraction is counted in `Quantum/HeadBadFraction.lean`); and the parameter of the
coin-seeded hashes is the same at every seed (`parameter_coinSeeded_seed`).

Status: no security theorem is proved here.
-/

open Finset
open leanSphincs.Keccak (padFirst shakePadFirst rate padBlock)
open leanSphincs.Concrete (leafOfNat rootTree)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The pool inputs -/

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

/-- The occurrence of a pool input is read off its head block. -/
theorem cellOccurrence_headBlock_of_mem_honestPool (L : SeededHashes) {input : HashInput}
    (hin : input ∈ honestPool L) : cellOccurrence (headBlock input) = occurrenceOf input := by
  obtain ⟨domain, payload, _, hlen, rfl⟩ := exists_tweakable_of_mem_honestPool L hin
  by_cases hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf
  · exact cellOccurrence_headBlock_of_ne _ hd _
  · push Not at hd
    obtain ⟨lay, tree, leaf, rfl⟩ := hd
    exact cellOccurrence_headBlock_encoding _ lay tree leaf hlen

/-- The address fields of a pool input are read off its head block. -/
theorem cellFields_headBlock_of_mem_honestPool (L : SeededHashes) {input : HashInput}
    (hin : input ∈ honestPool L) : cellFields (headBlock input) = slotFields input := by
  obtain ⟨domain, payload, _, _, rfl⟩ := exists_tweakable_of_mem_honestPool L hin
  rw [cellFields_headBlock, slotFields_tweakableHashInput]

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

/-- **A base coin is a rate coin.** -/
theorem kind_eq_rateKey_of_mem_base {name : CoinName} (h : name ∈ base) : name.1 = .rateKey := by
  unfold base at h
  rcases Finset.mem_union.1 h with h | h
  · simp only [derivationCoins, Finset.mem_image, Finset.mem_filter] at h
    obtain ⟨round, _, rfl⟩ := h
    rfl
  · obtain ⟨domain', _, htree⟩ := treeCoins_eq topLayer rootTree (layerHeight topLayer) 0
      ((layerHeight_le _).trans maxLayerHeight_le_32) (Nat.two_pow_pos _)
    rw [htree, Finset.mem_singleton] at h
    subst h
    rfl

/-! ## The payload bits of a slot -/

/-- **A payload bit of a slot of the table belongs to a payload position in range**, satisfying
whatever the slot's payload positions satisfy. -/
theorem exists_of_mem_payloadBits {K : ValuePosition → Prop} {domain : HashDomain}
    (hs : InTable (.hash domain)) (hpayload : PayloadIn K (.hash domain)) {slot : BitSlot}
    (hslot : slot ∈ payloadBits domain) :
    ∃ p, K p ∧ PositionInRange p ∧ slot ∈ positionBits p := by
  cases domain with
  | chain lay tree leaf chain step => exact ⟨_, hpayload, trivial, hslot⟩
  | leaf lay tree leaf =>
    obtain ⟨chain, -, hslot⟩ := Finset.mem_biUnion.1 hslot
    exact ⟨_, hpayload chain, trivial, hslot⟩
  | node lay tree level nodeIdx =>
    have h1 := firstPayload_inRange hs
    have h2 := secondPayload_inRange hs
    simp only [payloadBits, PayloadIn, firstPayload, secondPayload] at hslot hpayload h1 h2
    split_ifs at hslot hpayload h1 h2 with hlevel
    · rcases Finset.mem_union.1 hslot with hslot | hslot
      · exact ⟨_, hpayload.1, h1, hslot⟩
      · exact ⟨_, hpayload.2, h2, hslot⟩
    · rcases Finset.mem_union.1 hslot with hslot | hslot
      · exact ⟨_, hpayload.1, h1, hslot⟩
      · exact ⟨_, hpayload.2, h2, hslot⟩
  | encoding => exact hs.elim
  | forsLeaf index κ leaf => exact ⟨_, hpayload, trivial, hslot⟩
  | forsNode index κ level node =>
    have h1 := firstPayload_inRange hs
    have h2 := secondPayload_inRange hs
    simp only [firstPayload, secondPayload] at h1 h2
    rcases Finset.mem_union.1 hslot with hslot | hslot
    · exact ⟨_, hpayload.1, h1, hslot⟩
    · exact ⟨_, hpayload.2, h2, hslot⟩
  | forsRoots index =>
    obtain ⟨κ, -, hslot⟩ := Finset.mem_biUnion.1 hslot
    exact ⟨_, hpayload κ, forsPosition_inRange index κ le_rfl (by simp), hslot⟩

/-- The payload positions of every slot other than an encoding slot satisfy the trivial
predicate. -/
theorem payloadIn_true {domain : HashDomain}
    (hne : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) :
    PayloadIn (fun _ ↦ True) (.hash domain) := by
  cases domain with
  | encoding lay tree leaf => exact absurd rfl (hne lay tree leaf)
  | node lay tree level nodeIdx =>
    simp only [PayloadIn]
    split_ifs <;> exact ⟨trivial, trivial⟩
  | _ => simp [PayloadIn]

/-! ## The honest SHAKE256 calls -/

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

/-! ## The non-head condition -/

section coins

variable (π : Equiv.Perm SpongeState) (coins : Coins)

/-- **The non-head condition**: no `capacityKeyIn` cell of a port of a pool input other than
the input's head block carries the parameter. The other cells are a rate coin away from the
input's blocks, so each carries the parameter with probability `2^-digestBits`. -/
def GoodNonHeads : Prop :=
  ∀ input ∈ honestPool (coinSeeded 0 coins), ∀ port ∈ idealPorts π coins input, ∀ block,
    port.cell = .capacityKeyIn block →
      CarriesParameter (coinSeeded 0 coins).parameter block → block = headBlock input

end coins

/-! ## The parameter at every seed -/

/-- **The parameter of the coin-seeded hashes is the same at every seed**: the keys derivation
is answered by the base coins, whatever the seed. -/
theorem parameter_coinSeeded_seed (coins : Coins) (seed seed' : MasterSeed) :
    (coinSeeded seed coins).parameter = (coinSeeded seed' coins).parameter := by
  unfold SeededHashes.parameter SeededHashes.keysOutput SeededHashes.shakeValue
  show keyParameter (coinHashes coins (.inr (keygenHashInput keyTag .keys seed, .keys))).run =
    keyParameter (coinHashes coins (.inr (keygenHashInput keyTag .keys seed', .keys))).run
  rw [coinHashes_keygenHashInput_seed]

end leanSphincs.Quantum

end
