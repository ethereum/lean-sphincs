module

public import Quantum.OffPathTails
public import Quantum.TraceAnswers
public import Quantum.NonHeads
public import Quantum.HonestStructure
public import Quantum.BitSoundness

@[expose] public section

/-!
# Bounding `OffPath`: the pool input it leaves is not public

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e); the route of
`quantum-security/OPEN-DECISIONS.md` §2). A log hit puts the final databases into `TargetBad`
or the read log is `OffPath` (`Quantum/OffPathTails.lean`): it leaves the ideal path of a pool
input at a round before the last, and names the next ideal rate. This file shows that the pool
input is not public, and its rate coin at that round is undisclosed, at the final states of a win
outside `H` with ideal values and an agreeing read log:

* `mem_idealRound_idealAbsorb`: the records of a round lie in the records of an absorption
  through it.
* `databaseStep_eq_idealState_of_publicInput`: at such a final state, the read log's step at a
  round of a public pool input, from the ideal state before it, is the ideal one: every cell of
  the input's ideal records is hardwired with its port's value (`IdealPublic`, `IdealValued`
  under distinct cells), and the agreeing read log holds those values.
* `not_publicInput_of_offPath`: so the pool input an `OffPath` log leaves is not public.
* `disjoint_nameBits_rateKey_coinBitsAt`: at an ideal public state under the non-head condition,
  the rate coin of a round before the last of a pool input that is not public lies outside the
  bit label of the hardwired cells. The base coins are no such coin; a programmed cell carrying
  the parameter is the head block of a public pool input, whose own coins are at another index
  (distinct honest indices) and whose payload bits belong to positions, which no bit of the coin
  does (`ownerOf_rateKey_coinIndexOf`).

**Status.** Deterministic. The final view lemma's count is `Quantum/OffPathMass.lean`. No security
bound is proved here.
-/

open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

/-! ## The records of a round -/

section rounds

variable (π : Equiv.Perm SpongeState) (coins : Coins) (input : HashInput)

theorem idealState_eq_idealStateAfter {round : ℕ} (h : round < maxRounds) :
    idealState coins input round = idealStateAfter coins (coinIndexOf input round h) := by
  simp only [idealState, h, ↓reduceDIte]

/-- **The records of a round lie in the records of an absorption through it**: the round after
`pre`, from the ideal state after `pre`, at its index. -/
theorem mem_idealRound_idealAbsorb (block : RateBits) (rest : List RateBits) :
    ∀ (pre : List RateBits) (state : SpongeState) (round r : ℕ) (hr : r < maxRounds),
      r = round + pre.length →
      ∀ record ∈ idealRound π coins (coinIndexOf input r hr)
          (idealEnd coins input state round pre) block,
        record ∈ idealAbsorb π coins input state round (pre ++ block :: rest)
  | [], state, round, r, hr, hround, record, hrecord => by
    rw [List.length_nil, Nat.add_zero] at hround
    subst hround
    rw [List.nil_append, idealAbsorb]
    simp only [hr, ↓reduceDIte]
    exact List.mem_append_left _ hrecord
  | b :: pre, state, round, r, hr, hround, record, hrecord => by
    have h0 : round < maxRounds := by rw [List.length_cons] at hround; omega
    rw [List.cons_append, idealAbsorb]
    simp only [h0, ↓reduceDIte]
    refine List.mem_append_right _ ?_
    rw [← idealState_eq_idealStateAfter coins input h0]
    exact mem_idealRound_idealAbsorb block rest pre _ (round + 1) r hr
      (by rw [List.length_cons] at hround; omega) record hrecord

end rounds

/-! ## A public pool input keeps the log on its ideal path -/

section final

variable {π : Equiv.Perm SpongeState} {seed : MasterSeed} {coins : Coins}

/-- **At a final state of a win outside `H` with ideal values and an agreeing read log, the read
log's step at a round of a public pool input is the ideal one**, under distinct cells in the
ideal history. -/
theorem databaseStep_eq_idealState_of_publicInput
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winValuedSet π seed coins p) {log : SigningLog Message SigningAnswer}
    (hW : IdealPublic π 0 coins (disclosedLog (coinSeeded 0 coins) log) a.2.2.1)
    {input : HashInput} (hin : input ∈ honestPool (coinSeeded 0 coins))
    (hpub : (coinSeeded 0 coins).PublicInput (disclosedLog (coinSeeded 0 coins) log) input)
    {pre rest : List RateBits} {block : RateBits}
    (hsplit : blocks padFirst input = pre ++ block :: rest) {state₁ : SpongeState}
    (hstep : databaseStep π p.2.2.2.2.1.toSpongeDatabases
      (idealEnd coins input 0 0 pre) block = some state₁) :
    state₁ = idealState coins input pre.length := by
  obtain ⟨-, ⟨-, hagree, -, -⟩, hvalued⟩ := ha
  have hin' : input ∈ honestPool (coinSeeded seed coins) := by
    rwa [honestPool_coinSeeded_seed coins seed 0]
  have hvalued' : IdealValued π seed coins a.2.2.1 := by
    intro cell hcell
    obtain ⟨input', hinput, port', hport', hcell', hvalue⟩ := hvalued cell hcell
    exact ⟨input', by rwa [honestPool_coinSeeded_seed coins seed 0], port', hport', hcell',
      hvalue⟩
  have hk : pre.length < maxRounds := by
    have hlen := length_blocks_le_of_mem_honestPool 0 coins hin
    rw [hsplit, List.length_append, List.length_cons] at hlen
    omega
  have hrecords : AgreesWithRecords p.2.2.2.2.1
      (idealRound π coins (coinIndexOf input pre.length hk) (idealEnd coins input 0 0 pre)
        block) := by
    intro record hrecord value hlog
    have hmem : recordPort record ∈ idealPorts π coins input := by
      refine List.mem_map.2 ⟨record, ?_, rfl⟩
      show record ∈ idealAbsorb π coins input 0 0 (blocks padFirst input)
      rw [hsplit]
      exact mem_idealRound_idealAbsorb π coins input block rest pre 0 0 pre.length hk
        (Nat.zero_add _).symm record hrecord
    have hprog : a.2.2.1.cell (recordPort record).cell ≠ none :=
      (hW _).2 ⟨input, hin, hpub, recordPort record, hmem, rfl⟩
    have hcell := hvalued'.cell_eq_value π seed coins hnodup hin' hmem hprog
    exact hagree.eq_of_cell_eq_some hcell hlog
  rw [databaseStep_eq_idealStateAfter π coins p.2.2.2.2.1 _ _ _ hrecords hstep,
    idealState_eq_idealStateAfter coins input hk]

/-- **The pool input an `OffPath` read log leaves is not public**, at a final state of a win
outside `H` with ideal values and an agreeing read log, under distinct cells. -/
theorem not_publicInput_of_offPath
    (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
    {p : Σ u, QuantumComp₂.Leaf (QReg.of Unit) OutcomeValue u} {a : p.1 × PurifiedState}
    (ha : a ∈ winValuedSet π seed coins p) {log : SigningLog Message SigningAnswer}
    (hW : IdealPublic π 0 coins (disclosedLog (coinSeeded 0 coins) log) a.2.2.1)
    {input : HashInput} (hin : input ∈ honestPool (coinSeeded 0 coins))
    {pre rest : List RateBits} {block next : RateBits}
    (hsplit : blocks padFirst input = pre ++ block :: next :: rest)
    (hoff : ∃ state₁, databaseStep π p.2.2.2.2.1.toSpongeDatabases
      (idealEnd coins input 0 0 pre) block = some state₁ ∧
        state₁ ≠ idealState coins input pre.length) :
    ¬ (coinSeeded 0 coins).PublicInput (disclosedLog (coinSeeded 0 coins) log) input := by
  intro hpub
  obtain ⟨state₁, hstep, hne⟩ := hoff
  exact hne (databaseStep_eq_idealState_of_publicInput hnodup ha hW hin hpub hsplit hstep)

end final

/-! ## The rate coin of a round before the last of a non-public pool input is undisclosed -/

section label

variable (π : Equiv.Perm SpongeState) (coins : Coins)

/-- The bits of a rate coin of a round before the last of a pool input belong to no position. -/
theorem ownerOf_rateKey_coinIndexOf {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded 0 coins)) {k : ℕ}
    (hk : k + 1 < (blocks padFirst input).length) (hmax : k < maxRounds) {slot : BitSlot}
    (hslot : slot.1 = ⟨.rateKey, coinIndexOf input k hmax⟩) : ownerOf slot = none := by
  obtain ⟨domain, payload, hrange, hlen, rfl⟩ := exists_tweakable_of_mem_honestPool _ hin
  rw [length_blocks_tweakableHashInput _ _ hlen] at hk
  obtain ⟨name, bit⟩ := slot
  change name = _ at hslot
  subst hslot
  simp only [ownerOf, coinOwner, coinIndexOf, slotFields_tweakableHashInput,
    domainOfFields_hashDomainFields domain hrange]
  split_ifs with h1 h2
  · exfalso
    omega
  · rfl
  · rfl

/-- **The rate coin of a round before the last of a pool input that is not public lies outside
the bit label of the hardwired cells**, at an ideal public state under the non-head condition:
the base coins are no such coin (`rateKey_notMem_base`); a programmed cell carrying the parameter
is the head block of a public pool input, whose own coins are at another slot's fields or
occurrence (distinct honest indices), and whose payload bits belong to positions, which no bit
of the coin does (`ownerOf_rateKey_coinIndexOf`). -/
theorem disjoint_nameBits_rateKey_coinBitsAt (hgood : GoodNonHeads π coins)
    (log : SigningLog Message SigningAnswer) {W : HardwiredCells RateBits CapacityBits}
    (hW : IdealPublic π 0 coins (disclosedLog (coinSeeded 0 coins) log) W) {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded 0 coins))
    (hnpub : ¬ (coinSeeded 0 coins).PublicInput (disclosedLog (coinSeeded 0 coins) log) input)
    {k : ℕ} (hk : k + 1 < (blocks padFirst input).length) (hmax : k < maxRounds) :
    Disjoint (nameBits ⟨.rateKey, coinIndexOf input k hmax⟩)
      (coinBitsAt (coinSeeded 0 coins).parameter W) := by
  refine Finset.disjoint_left.2 fun slot hslot hlabel ↦ ?_
  rw [mem_nameBits] at hslot
  have hown := ownerOf_rateKey_coinIndexOf coins hin hk hmax hslot
  rcases (mem_cellsLabel _ W slot).1 hlabel with hbase | ⟨block, hprogrammed, hblock⟩
  · -- the base coins
    rw [mem_bitsOf, hslot] at hbase
    obtain ⟨domain, payload, hrange, hlen, rfl⟩ := exists_tweakable_of_mem_honestPool _ hin
    rw [length_blocks_tweakableHashInput _ _ hlen] at hk
    simp only [coinIndexOf, slotFields_tweakableHashInput] at hbase
    exact rateKey_notMem_base hrange (by omega) hmax _ hbase
  · -- a programmed cell: the head block of a public pool input
    obtain ⟨t, ht, htpub, port, hport, hcell⟩ := (hW _).1 hprogrammed
    have hcarries : CarriesParameter (coinSeeded 0 coins).parameter block := by
      by_contra h
      rw [cellBitsAt_of_not_carries h] at hblock
      exact Finset.notMem_empty _ hblock
    have hhead := hgood t ht port hport block hcell hcarries
    subst hhead
    have hbits := cellBitsAt_subset_cellBits _ _ hblock
    -- the public pool input is a tweakable input whose payload bits belong to positions
    obtain ⟨domain, payload, hrange, hlen, hteq, hpos⟩ :
        ∃ (domain : HashDomain) (payload : HashInput), domain.InRange ∧
          payload.length = payloadLength domain ∧
            t = tweakableHashInput (coinSeeded 0 coins).parameter domain payload ∧
              ∀ s ∈ payloadBits domain, ∃ p, PositionInRange p ∧ s ∈ positionBits p := by
      rcases htpub with ⟨s, ⟨hs, hpayload⟩, hinput⟩ |
        ⟨lay, tree, leaf, htree, hkept, hmem, counter, hcounter, rfl⟩
      · cases s with
        | hash domain =>
          have hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf := fun lay tree leaf h ↦ by
            subst h
            exact hs
          simp only [SeededHashes.honestInput, ite_eq_left hs, Option.some.injEq] at hinput
          subst hinput
          refine ⟨domain, _, SeededHashes.inRange_of_inTable hs, length_slotPayloadFrom _ hd,
            rfl, fun s hs' ↦ ?_⟩
          obtain ⟨p, -, hp, hsp⟩ := exists_of_mem_payloadBits hs hpayload hs'
          exact ⟨p, hp, hsp⟩
        | keygen => exact hs.elim
        | randomizer => exact hs.elim
        | digest => exact hs.elim
      · have hlength : ((coinSeeded 0 coins).keyMessage lay tree leaf ++
            bytesBE 4 (BitVec.ofNat counterBits counter)).length =
              payloadLength (.encoding lay tree leaf) := by
          have h4 : (bytesBE 4 (BitVec.ofNat counterBits counter)).length = 4 :=
            bytesBE_length 4 _
          rw [List.length_append, SeededHashes.length_keyMessage, h4]
          rfl
        exact ⟨.encoding lay tree leaf, _, trivial, hlength, rfl,
          fun s hs' ↦ ⟨_, keyMessagePosition_inRange lay tree leaf, hs'⟩⟩
    rw [hteq, cellBits_headBlock_eq _ hrange hlen] at hbits
    unfold slotBits at hbits
    rcases Finset.mem_union.1 hbits with hbits | hbits
    · -- an own coin of the public input: the slot's index is the input's, so the input is public
      rw [mem_bitsOf, hslot] at hbits
      unfold ownCoins at hbits
      obtain ⟨⟨kind, round⟩, -, hname⟩ := Finset.mem_image.1 hbits
      have hfields : slotFields input = slotFields t := by
        rw [hteq, slotFields_tweakableHashInput]
        exact (congrArg (fun name : CoinName ↦ name.2.1) hname).symm
      have hocc : occurrenceOf input = occurrenceOf t := by
        rw [hteq]
        exact (congrArg (fun name : CoinName ↦ name.2.2.2) hname).symm
      have heq := query_eq_of_fields_eq (indicesNodup 0 coins)
        (inl_mem_queries_of_mem_honestPool coins hin) (inl_mem_queries_of_mem_honestPool coins ht)
        hfields hocc
      rw [Sum.inl.injEq] at heq
      exact hnpub (heq ▸ htpub)
    · -- a payload bit of the public input belongs to a position
      obtain ⟨p, hp, hsp⟩ := hpos slot hbits
      rw [ownerOf_of_mem_positionBits hp hsp] at hown
      cases hown

end label

end leanSphincs.Quantum
