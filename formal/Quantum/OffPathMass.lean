module

public import Quantum.OffPathBound
public import Quantum.HiddenTrace

@[expose] public section

/-!
# The mass of `OffPath`

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e); the route of
`quantum-security/OPEN-DECISIONS.md` §2). A log hit puts the final databases into `TargetBad` or
the read log is `OffPath` (`Quantum/OffPathTails.lean`): it leaves the ideal path of a pool input
at a round `k` before the last, and the ideal rate after round `k` plus the next block is an
entry of the hit's tail off the read log. At a final state of a win outside `H` with ideal values
and an agreeing read log, under the non-head condition and distinct cells, the pool input is not
public and the rate coin of round `k` lies outside the bit label of the final hardwired cells
(`Quantum/OffPathBound.lean`). The method of `H` (`Quantum/HiddenTrace.lean`) then bounds the
mass of these final states:

* **The tail entries of the trace** (`tailEntries`): the entries of the Msponge tails off the
  read log of the inputs of the verifier's trace, at most `verifyRoundBound` of them
  (`card_tailEntries_le`).
* **The next block of a slot** (`ValidSlot`, `nextAt`, `nextOf`): the rate coin of a round before
  the last of a table slot's input is followed by a block of that input, which is read off the
  bits of the base and the slot's payload bits, none of them a bit of the coin
  (`nextOf_updateOn`).
* **The event** (`offPathSet`, `offPathMass`): the final states of a win outside `H` with ideal
  values and an agreeing read log whose read log is `OffPath` for an input of the trace, under the
  non-head condition and distinct cells in the ideal history.
* **The bound** (`sum_offPathMass_le`): by the final view lemma with tuple sources
  (`sum_finalMass_adaptive_le_tuple`), the sources are the rate coins of all coin slots and the
  admissible values of a coin the tail entries minus the next block of its slot, so the masses
  summed over the coins are at most `|CoinSlot| · verifyRoundBound · 2^-rateBits` per coin
  assignment (`offPathRate`).

  The rate is at most `2^355 · 2^14 · 2^-1088 = 2^-719` (`sum_offPathMass_le_numeric`).

**Status.** The event and its bound. Splitting a log hit's mass into `TargetBad` and `OffPath` at
the final states, and the read error, are later parts. No security theorem is proved here.
-/

open Matrix Finset
open scoped ENNReal

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma
open leanSphincs.Keccak (padFirst)
open leanSphincs.Concrete (rootTree)

variable [Params]

/-! ## The tail entries of the trace -/

section entries

variable (π : Equiv.Perm SpongeState)

omit [Params] in
theorem length_databaseTailFrom_le (databases : SpongeDatabases RateBits CapacityBits) :
    ∀ (state : SpongeState) (blocks : List RateBits),
      (databaseTailFrom π databases state blocks).length ≤ blocks.length
  | _, [] => le_rfl
  | state, block :: rest => by
    rw [databaseTailFrom_cons, List.length_cons, List.length_cons]
    cases databaseStep π databases state block with
    | none => simp
    | some state' =>
      exact Nat.succ_le_succ (length_databaseTailFrom_le databases state' rest)

open scoped Classical in
/-- **The tail entries of the trace**: the entries of the Msponge tails off the read log of the
inputs of the verifier's trace. -/
noncomputable def tailEntries (pk : PublicKey) (o : OutcomeValue) : Finset RateBits :=
  (verifierTrace π pk o).toFinset.biUnion fun t ↦
    (databaseTail π o.2.2.1.toSpongeDatabases (blocks padFirst t)).toFinset

omit [Params] in
private theorem sum_toFinset_le_sum_map' {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ l : List α, ∑ t ∈ l.toFinset, f t ≤ (l.map f).sum
  | [] => by simp
  | a :: l => by
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      exact (sum_toFinset_le_sum_map' f l).trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert ha]
      exact Nat.add_le_add_left (sum_toFinset_le_sum_map' f l) _

/-- **The tail entries of the trace number at most `verifyRoundBound`.** -/
theorem card_tailEntries_le (pk : PublicKey) (o : OutcomeValue) :
    (tailEntries π pk o).card ≤ verifyRoundBound := by
  classical
  let _ : ShakeTable := shakeTableOfView π
  unfold tailEntries
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ t ∈ (verifierTrace π pk o).toFinset,
        (databaseTail π o.2.2.1.toSpongeDatabases (blocks padFirst t)).toFinset.card
      ≤ ∑ t ∈ (verifierTrace π pk o).toFinset, (blocks padFirst t).length :=
        Finset.sum_le_sum fun t _ ↦ (List.toFinset_card_le _).trans
          (length_databaseTailFrom_le π _ _ _)
    _ ≤ ((verifierTrace π pk o).map fun t ↦ (blocks padFirst t).length).sum :=
        sum_toFinset_le_sum_map' _ _
    _ ≤ verifyRoundBound := by
        have hrounds := hashRounds_queries_verify_le (unionKeccak π o.2.2.1.toSpongeDatabases)
          pk o.1.1.1 o.1.1.2
        unfold hashRounds at hrounds
        exact hrounds

end entries

/-! ## Rate coins as tuples of bits -/

section tuples

/-- **The tuple of a rate value on a set of slots**: the value's bit at each slot of a rate coin,
`0` elsewhere. -/
def rateTuple (S : Finset BitSlot) (r : RateBits) : (s : S) → ZMod 2 :=
  fun s ↦ if h : s.1.1.1 = .rateKey then
    SpongeKind.rateKey.bitOf r (Fin.cast (congrArg SpongeKind.bits h) s.1.2) else 0

/-- The bits of a rate coin are the tuple of its value. -/
theorem restrictOn_coinBit_nameBits (coins : Coins) (index : CoinSlot) :
    restrictOn (nameBits ⟨.rateKey, index⟩) (coinBit coins) =
      rateTuple (nameBits ⟨.rateKey, index⟩) (coins ⟨.rateKey, index⟩) := by
  funext s
  obtain ⟨⟨name, i⟩, hs⟩ := s
  rw [mem_nameBits] at hs
  change name = _ at hs
  subst hs
  rfl

/-- The bits of a rate coin determine the coin. -/
theorem nameBits_rateKey_injective {index index' : CoinSlot}
    (h : nameBits ⟨.rateKey, index⟩ = nameBits ⟨.rateKey, index'⟩) : index = index' := by
  have hpos : 0 < SpongeKind.rateKey.bits := by
    show 0 < rateBits
    rw [rateBits_eq]
    norm_num
  have hmem : (⟨⟨.rateKey, index⟩, ⟨0, hpos⟩⟩ : BitSlot) ∈ nameBits ⟨.rateKey, index'⟩ := by
    rw [← h, mem_nameBits]
  rw [mem_nameBits] at hmem
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hmem
  exact hmem

end tuples

/-! ## The next block of a slot -/

section next

/-- **A slot of a rate coin before the last round of a table slot's input.** -/
def ValidSlot (index : CoinSlot) : Prop :=
  ∃ domain, domainOfFields index.1 = some domain ∧ InTable (.hash domain) ∧
    index.2.1.val < lastRound domain

/-- **The next block of a slot under the coins**: the block after the slot's round of the input of
the table slot its fields name. -/
noncomputable def nextAt (coins : Coins) (index : CoinSlot) : RateBits :=
  match domainOfFields index.1 with
  | some domain =>
    (blocks padFirst (slotInput (coinSeeded 0 coins).parameter (coinSeeded 0 coins).valueAt
      (.hash domain))).getD (index.2.1.val + 1) 0
  | none => 0

/-- The coins of the bits at an assignment of the base bits. -/
noncomputable abbrev coinsAt (baseBits : (s : bitsOf base) → ZMod 2) (bits : BitSlot → ZMod 2) :
    Coins :=
  toCoins (updateOn (bitsOf base) bits baseBits)

open scoped Classical in
/-- **The next block of a set of slots**: the next block of the slot when the set is the bits of a
valid slot's rate coin, `0` otherwise. -/
noncomputable def nextOf (baseBits : (s : bitsOf base) → ZMod 2) (S : Finset BitSlot)
    (bits : BitSlot → ZMod 2) : RateBits :=
  if h : ∃ index, ValidSlot index ∧ S = nameBits ⟨.rateKey, index⟩ then
    nextAt (coinsAt baseBits bits) h.choose
  else 0

/-- The bits of the rate coin of a valid slot belong to no position. -/
theorem ownerOf_eq_none_of_validSlot {index : CoinSlot} (h : ValidSlot index) {slot : BitSlot}
    (hslot : slot.1 = ⟨.rateKey, index⟩) : ownerOf slot = none := by
  obtain ⟨domain, hd, -, hr⟩ := h
  obtain ⟨name, bit⟩ := slot
  change name = _ at hslot
  subst hslot
  simp only [ownerOf, coinOwner, hd]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

/-- The bits of the rate coin of a valid slot are no bits of the base. -/
theorem notMem_bitsOf_base_of_validSlot {index : CoinSlot} (h : ValidSlot index)
    {slot : BitSlot} (hslot : slot.1 = ⟨.rateKey, index⟩) : slot ∉ bitsOf base := by
  obtain ⟨domain, hd, -, hr⟩ := h
  rw [mem_bitsOf, hslot]
  unfold base
  intro h
  rcases Finset.mem_union.1 h with h | h
  · simp only [derivationCoins, Finset.mem_image, Finset.mem_filter] at h
    obtain ⟨round, _, hname⟩ := h
    have hfields : keygenDomainFields .keys = index.1 :=
      congrArg (fun name : CoinName ↦ name.2.1) hname
    rw [← hfields, domainOfFields_keygenDomainFields] at hd
    cases hd
  · obtain ⟨domain', hrange', htree⟩ := treeCoins_eq topLayer rootTree (layerHeight topLayer) 0
      ((layerHeight_le _).trans maxLayerHeight_le_32) (Nat.two_pow_pos _)
    rw [htree, Finset.mem_singleton] at h
    have hfields : index.1 = hashDomainFields domain' :=
      congrArg (fun name : CoinName ↦ name.2.1) h
    have hround : index.2.1.val = lastRound domain' :=
      congrArg (fun name : CoinName ↦ name.2.2.1.val) h
    rw [hfields, domainOfFields_hashDomainFields domain' hrange', Option.some.injEq] at hd
    subst hd
    omega

/-- **The next block of a set of slots does not depend on its bits.** -/
theorem nextOf_updateOn (baseBits : (s : bitsOf base) → ZMod 2) (S : Finset BitSlot)
    (bits : BitSlot → ZMod 2) (tuple : (s : S) → ZMod 2) :
    nextOf baseBits S (updateOn S bits tuple) = nextOf baseBits S bits := by
  unfold nextOf
  split_ifs with h
  · obtain ⟨hvalid, hS⟩ := h.choose_spec
    have hvalid' := hvalid
    obtain ⟨domain, hd, hs, -⟩ := hvalid'
    unfold nextAt
    rw [hd]
    dsimp only
    have hne : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf := fun lay tree leaf h ↦ by
      subst h
      exact hs
    have hbase : AgreeBits (bitsOf base) (coinsAt baseBits (updateOn S bits tuple))
        (coinsAt baseBits bits) := by
      unfold AgreeBits
      rw [coinBit_toCoins, coinBit_toCoins]
      intro slot hslot
      rw [updateOn_apply_of_mem _ _ _ hslot, updateOn_apply_of_mem _ _ _ hslot]
    have hpayload : AgreeBits (payloadBits domain) (coinsAt baseBits (updateOn S bits tuple))
        (coinsAt baseBits bits) := by
      unfold AgreeBits
      rw [coinBit_toCoins, coinBit_toCoins]
      intro slot hslot
      obtain ⟨p, -, hp, hsp⟩ := exists_of_mem_payloadBits hs (payloadIn_true hne) hslot
      have hnot : slot ∉ S := fun hmem ↦ by
        rw [hS, mem_nameBits] at hmem
        have hnone := ownerOf_eq_none_of_validSlot hvalid hmem
        rw [ownerOf_of_mem_positionBits hp hsp] at hnone
        cases hnone
      by_cases hb : slot ∈ bitsOf base
      · rw [updateOn_apply_of_mem _ _ _ hb, updateOn_apply_of_mem _ _ _ hb]
      · rw [updateOn_apply_of_notMem _ _ _ hb, updateOn_apply_of_notMem _ _ _ hb,
          updateOn_apply_of_notMem _ _ _ hnot]
    rw [slotInput_coinSeeded_eq_of_agreeBits 0 domain hbase hpayload]
  · rfl

end next

/-! ## The event -/

section event

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed)

/-- **The final states of `OffPath`** at a leaf: those of a win outside `H` with ideal values and
an agreeing read log whose read log is `OffPath` for an input of the verifier's trace, under the
non-head condition and distinct cells in the ideal history. -/
def offPathSet (coins : Coins) (p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u) :
    Set (p.1 × PurifiedState) :=
  {a | GoodNonHeads π coins ∧ (History.cells (idealHistory π seed coins)).Nodup ∧
    a ∈ winValuedSet π seed coins p ∧
    ∃ hit ∈ verifierTrace π (coinData π seed coins).publicKey p.2.2,
      OffPath π coins p.2.2.2.2.1.toSpongeDatabases hit}

/-- **The mass of `OffPath`** in the final outcome of the ideal game against the purified runtime
of the empty cells. -/
noncomputable def offPathMass (A : SchemeAdversary) (coins : Coins) : ℝ≥0∞ :=
  finalMass (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
    (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (offPathSet π seed coins)

end event

/-! ## The bound -/

section bound

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed)

open scoped Classical in
/-- **The sources**: the bits of the rate coins of all coin slots. -/
@[irreducible] noncomputable def offPathSources : Finset (Finset BitSlot) :=
  univ.image fun index : CoinSlot ↦ nameBits ⟨.rateKey, index⟩

theorem mem_offPathSources {S : Finset BitSlot} :
    S ∈ offPathSources ↔ ∃ index : CoinSlot, nameBits ⟨.rateKey, index⟩ = S := by
  classical
  unfold offPathSources
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem nameBits_mem_offPathSources (index : CoinSlot) :
    nameBits ⟨.rateKey, index⟩ ∈ offPathSources :=
  mem_offPathSources.2 ⟨index, rfl⟩

theorem card_offPathSources_le : offPathSources.card ≤ Fintype.card CoinSlot := by
  classical
  unfold offPathSources
  exact Finset.card_image_le.trans (by rw [Finset.card_univ])

open scoped Classical in
/-- **The admissible tuples on a set of slots**: the tail entries of the trace minus the set's
next block. -/
noncomputable def offPathTuples (baseBits : (s : bitsOf base) → ZMod 2) (o : OutcomeValue)
    (S : Finset BitSlot) (bits : BitSlot → ZMod 2) : Finset ((s : S) → ZMod 2) :=
  (tailEntries π (basePublicKey π seed baseBits) o).image fun e ↦
    rateTuple S (e - nextOf baseBits S bits)

/-- **The off-path rate**: `|CoinSlot| · verifyRoundBound · 2^-rateBits`. -/
noncomputable def offPathRate : ℝ≥0∞ :=
  (Fintype.card CoinSlot : ℝ≥0∞) * verifyRoundBound * ((2 : ℝ≥0∞) ^ rateBits)⁻¹

open scoped Classical in
/-- **The admissible fraction of the tuples at the sources** is at most the off-path rate. -/
theorem sum_card_offPathTuples_le (baseBits : (s : bitsOf base) → ZMod 2) (o : OutcomeValue)
    (bits : BitSlot → ZMod 2) :
    ∑ S ∈ offPathSources, ((offPathTuples π seed baseBits o S bits).card : ℝ≥0∞) *
      (Fintype.card ((s : S) → ZMod 2) : ℝ≥0∞)⁻¹ ≤ offPathRate := by
  have hterm : ∀ S ∈ offPathSources, ((offPathTuples π seed baseBits o S bits).card : ℝ≥0∞) *
      (Fintype.card ((s : S) → ZMod 2) : ℝ≥0∞)⁻¹ ≤
        (verifyRoundBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ rateBits)⁻¹ := by
    intro S hS
    obtain ⟨index, rfl⟩ := mem_offPathSources.1 hS
    have hcard : (Fintype.card ((s : nameBits ⟨.rateKey, index⟩) → ZMod 2) : ℝ≥0∞) =
        (2 : ℝ≥0∞) ^ rateBits := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, card_nameBits, Nat.cast_pow,
        Nat.cast_ofNat]
      rfl
    rw [hcard]
    refine mul_le_mul' ?_ le_rfl
    exact_mod_cast Finset.card_image_le.trans (card_tailEntries_le π _ _)
  calc ∑ S ∈ offPathSources, ((offPathTuples π seed baseBits o S bits).card : ℝ≥0∞) *
        (Fintype.card ((s : S) → ZMod 2) : ℝ≥0∞)⁻¹
      ≤ ∑ _S ∈ (offPathSources : Finset (Finset BitSlot)),
          (verifyRoundBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ rateBits)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (offPathSources : Finset (Finset BitSlot)).card *
          ((verifyRoundBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ rateBits)⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ offPathRate := by
        unfold offPathRate
        rw [mul_assoc]
        refine mul_le_mul' ?_ le_rfl
        exact_mod_cast card_offPathSources_le

/-- The ideal state after a round is the rate coin of its index. -/
theorem idealState_fst {coins : Coins} {input : HashInput} {round : ℕ} (h : round < maxRounds) :
    (idealState coins input round).1 = coins ⟨.rateKey, coinIndexOf input round h⟩ := by
  rw [idealState_eq_idealStateAfter coins input h]
  rfl

/-- The trial input of a key has a single block. -/
theorem length_blocks_trialInput (L : SeededHashes) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (counter : ℕ) :
    (blocks padFirst (L.trialInput lay tree leaf counter)).length = 1 := by
  have hlength : (L.keyMessage lay tree leaf ++
      bytesBE 4 (BitVec.ofNat counterBits counter)).length =
        payloadLength (.encoding lay tree leaf) := by
    have h4 : (bytesBE 4 (BitVec.ofNat counterBits counter)).length = 4 := bytesBE_length 4 _
    rw [List.length_append, SeededHashes.length_keyMessage, h4]
    rfl
  rw [SeededHashes.trialInput, length_blocks_tweakableHashInput _ _ hlength]
  simp only [lastRound, inputLength, payloadLength, hashBytes_eq]

open scoped Classical in
/-- **Every final state of `OffPath` has a source**: the bits of the rate coin of the round where
the read log leaves the ideal path, outside the bit label, on which the bits are a tail entry of
the trace minus the next block. -/
theorem exists_offPathSource (baseBits : (s : bitsOf base) → ZMod 2) (bits : BitSlot → ZMod 2)
    (p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u) (a : p.1 × PurifiedState)
    (ha : a ∈ offPathSet π seed (coinsAt baseBits bits) p) :
    ∃ S ∈ offPathSources,
      (∀ s ∈ S, s ∉ coinBitsAt (baseParameter seed baseBits) a.2.2.1) ∧
        restrictOn S bits ∈ offPathTuples π seed baseBits p.2.2 S bits := by
  set coins := coinsAt baseBits bits with hcoins
  obtain ⟨hgood, hnodup, hwin, hit, hhit, input, hin, pre, block, next, rest, hsplit, -, hoff,
    -, hentry⟩ := ha
  obtain ⟨log, hW⟩ := hwin.2.1.1
  have hnpub := not_publicInput_of_offPath hnodup hwin hW hin hsplit hoff
  have hk : pre.length + 1 < (blocks padFirst input).length := by
    rw [hsplit]
    simp
  have hmax : pre.length < maxRounds := by
    have := length_blocks_le_of_mem_honestPool 0 coins hin
    omega
  rcases SeededHashes.poolInput_of_mem_honestPool _ hin with ⟨domain, hs, hinput⟩ |
    ⟨lay, tree, leaf, counter, -, -, -, hinput⟩
  swap
  · rw [hinput, length_blocks_trialInput] at hk
    omega
  have hne : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf := fun lay tree leaf h ↦ by
    subst h
    exact hs
  have hrange := SeededHashes.inRange_of_inTable hs
  have hlen : (blocks padFirst input).length = lastRound domain + 1 := by
    rw [hinput, slotInput, length_blocks_tweakableHashInput _ _ (length_slotPayloadFrom _ hne)]
  have hfields : slotFields input = hashDomainFields domain := by
    rw [hinput, slotInput, slotFields_tweakableHashInput]
  set index := coinIndexOf input pre.length hmax with hindex
  have hvalid : ValidSlot index := by
    refine ⟨domain, ?_, hs, ?_⟩
    · rw [hindex, coinIndexOf, hfields, domainOfFields_hashDomainFields domain hrange]
    · show pre.length < lastRound domain
      omega
  refine ⟨nameBits ⟨.rateKey, index⟩, nameBits_mem_offPathSources index, ?_, ?_⟩
  · -- outside the label
    intro s hs' hlabel
    have hdisj := disjoint_nameBits_rateKey_coinBitsAt π coins hgood log hW hin hnpub hk hmax
    rw [parameter_coinSeeded_seed coins 0 seed, hcoins, parameter_updateOn] at hdisj
    exact Finset.disjoint_left.1 hdisj hs' hlabel
  · -- the bits are a tail entry minus the next block
    have hbits : restrictOn (nameBits ⟨.rateKey, index⟩) bits =
        restrictOn (nameBits ⟨.rateKey, index⟩) (coinBit coins) := by
      funext s
      obtain ⟨slot, hslot⟩ := s
      have hnotbase := notMem_bitsOf_base_of_validSlot hvalid ((mem_nameBits _ _).1 hslot)
      simp only [restrictOn, hcoins, coinBit_toCoins, updateOn_apply_of_notMem _ _ _ hnotbase]
    have hnext : nextOf baseBits (nameBits ⟨.rateKey, index⟩) bits = next := by
      unfold nextOf
      split_ifs with hex
      swap
      · exact absurd ⟨index, hvalid, rfl⟩ hex
      have hchoose : hex.choose = index :=
        (nameBits_rateKey_injective hex.choose_spec.2).symm
      rw [hchoose]
      unfold nextAt
      have hd : domainOfFields index.1 = some domain := by
        rw [hindex, coinIndexOf, hfields, domainOfFields_hashDomainFields domain hrange]
      rw [hd]
      show (blocks padFirst (slotInput (coinSeeded 0 coins).parameter (coinSeeded 0 coins).valueAt
        (.hash domain))).getD (pre.length + 1) 0 = next
      rw [← hinput, hsplit]
      simp [List.getD_eq_getElem?_getD]
    rw [hbits, restrictOn_coinBit_nameBits]
    refine Finset.mem_image.2 ⟨(idealState coins input pre.length).1 + next, ?_, ?_⟩
    · unfold tailEntries
      rw [← publicKey_updateOn π seed baseBits bits]
      exact Finset.mem_biUnion.2 ⟨hit, List.mem_toFinset.2 hhit, List.mem_toFinset.2 hentry⟩
    · rw [hnext, add_sub_cancel_right, idealState_fst hmax]

variable (A : SchemeAdversary)

open scoped Classical in
/-- **The masses of `OffPath` at a fixed assignment of the base, summed over the bits**: at most
the off-path rate per assignment of the bits. -/
theorem sum_offPathMass_updateOn_le (baseBits : (s : bitsOf base) → ZMod 2) :
    ∑ bits : BitSlot → ZMod 2, offPathMass π seed A (coinsAt baseBits bits) ≤
      offPathRate * Fintype.card (BitSlot → ZMod 2) := by
  have h := sum_finalMass_adaptive_le_tuple (Slot := BitSlot) (Value := fun _ ↦ ZMod 2)
    (purifiedHardwiredRuntime RateBits CapacityBits (emptyHardwiredCells RateBits CapacityBits) ())
    .instruments (fun s ↦ coinBitsAt (baseParameter seed baseBits) s.2.1)
    (outcomeGameAt π seed A baseBits) (fun _ ↦ purifiedInit)
    (fun _ ↦ posSemidef_init_purified)
    (finalLazilySampled_purified_outcomeBitsAt _ π seed A baseBits _)
    (fun bits p ↦ offPathSet π seed (coinsAt baseBits bits) p)
    (fun _ _ ↦ offPathSources)
    (fun p _ S bits ↦ offPathTuples π seed baseBits p.2.2 S bits)
    (fun _ _ S bits tuple ↦ by
      unfold offPathTuples
      rw [nextOf_updateOn])
    (fun bits p a ha ↦ exists_offPathSource π seed baseBits bits p a ha)
    offPathRate
    (fun p _ bits ↦ sum_card_offPathTuples_le π seed baseBits _ bits)
  unfold outcomeGameAt at h
  unfold offPathMass
  refine h.trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul' le_rfl
    ((mul_le_mul' le_rfl ofReal_trace_init_purified_le_one).trans_eq (mul_one _))

open scoped Classical in
/-- **The masses of `OffPath` summed over the coins**: at most the off-path rate per coin
assignment. -/
theorem sum_offPathMass_le :
    ∑ coins, offPathMass π seed A coins ≤ offPathRate * Fintype.card Coins := by
  rw [Fintype.card_congr coinsBitsEquiv, ← Fintype.sum_equiv coinsBitsEquiv.symm
    (fun bits ↦ offPathMass π seed A (toCoins bits)) _ fun _ ↦ rfl]
  exact sum_le_of_sum_updateOn_le (bitsOf base) _ _ fun baseBits ↦
    sum_offPathMass_updateOn_le π seed A baseBits

/-! ## The numeric bound -/

omit [Params] in
/-- There are `2^176` address fields. -/
theorem card_tweakFields : Fintype.card TweakFields = 2 ^ 176 := by
  rw [Fintype.card_congr TweakFields.equivProd]
  simp [Fintype.card_prod]

/-- **There are at most `2^355` coin slots**: `2^176` address fields, at most `2^89` rounds and
`2^90` occurrences. -/
theorem card_coinSlot_le : Fintype.card CoinSlot ≤ 2 ^ 355 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_tweakFields]
  have hround := honestRoundBound_le
  have hrounds : maxRounds ≤ 2 ^ 89 := by
    unfold maxRounds
    omega
  have hvisits : maxVisits ≤ 2 ^ 90 := by
    unfold maxVisits
    omega
  calc 2 ^ 176 * (maxRounds * maxVisits) ≤ 2 ^ 176 * (2 ^ 89 * 2 ^ 90) := by gcongr
    _ = 2 ^ 355 := by rw [← pow_add, ← pow_add]

/-- **The off-path rate is at most `2^-719`**: `2^355 · 2^14 · 2^-1088`. -/
theorem offPathRate_le : offPathRate ≤ ((2 : ℝ≥0∞) ^ 719)⁻¹ := by
  unfold offPathRate
  have hslots : (Fintype.card CoinSlot : ℝ≥0∞) ≤ 2 ^ 355 := by
    exact_mod_cast card_coinSlot_le
  have hverify : (verifyRoundBound : ℝ≥0∞) ≤ 2 ^ 14 := by
    exact_mod_cast verifyRoundBound_le
  calc (Fintype.card CoinSlot : ℝ≥0∞) * verifyRoundBound * ((2 : ℝ≥0∞) ^ rateBits)⁻¹
      ≤ 2 ^ 355 * 2 ^ 14 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ := by
        rw [rateBits_eq]
        gcongr
    _ = ((2 : ℝ≥0∞) ^ 719)⁻¹ := by
        rw [← pow_add, show (1088 : ℕ) = (355 + 14) + 719 by norm_num,
          pow_add (2 : ℝ≥0∞) (355 + 14) 719, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
          ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

open scoped Classical in
/-- **The masses of `OffPath` summed over the coins are at most `2^-719` per coin
assignment.** -/
theorem sum_offPathMass_le_numeric :
    ∑ coins, offPathMass π seed A coins ≤ ((2 : ℝ≥0∞) ^ 719)⁻¹ * Fintype.card Coins :=
  (sum_offPathMass_le π seed A).trans (mul_le_mul' offPathRate_le le_rfl)

end bound

end leanSphincs.Quantum

end
