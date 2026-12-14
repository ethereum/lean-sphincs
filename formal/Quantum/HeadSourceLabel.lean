module

public import Quantum.OffPathBound

@[expose] public section

/-!
# The capacity coins of a pool input lie outside the bit label

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the sources of the program flips
(`quantum-security/OPEN-DECISIONS.md` §2). The flips of a signing path are charged at its head
call (`Quantum/HeadWeight.lean`) and averaged over the coins of the path by the adaptive view
lemma at the parameter-aware bit label (`Quantum/PairedBitAgreement.lean`). Every cell of a path
is located or valued by a capacity coin of the input (a `capacityKeyIn` or `capacityKeyOut`
coin of its round), which serves as the source. This file shows that these coins are undisclosed
while no programmed cell belongs to the input:

* **Positions own rate bits only** (`kind_eq_rateKey_of_mem_positionBits`,
  `kind_eq_rateKey_of_mem_payloadBits`): the bits of a position, and so of a payload, are bits of
  rate coins.
* **The capacity coins of a pool input lie outside the bit label**
  (`disjoint_nameBits_capacity_coinBitsAt`): under the non-head condition, at hardwired cells
  whose programmed cells are cells of ideal records of pool inputs other than the input. The base
  coins are rate coins; a programmed cell carrying the parameter is the head block of another pool
  input, whose own coins are at another index (distinct honest indices) and whose payload bits
  are rate bits.

**Status.** Deterministic. No security bound is proved here.
-/

open Finset
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## Positions own rate bits only -/

/-- **The bits of a position are bits of rate coins.** -/
theorem kind_eq_rateKey_of_mem_positionBits {p : ValuePosition} {slot : BitSlot}
    (h : slot ∈ positionBits p) : slot.1.1 = .rateKey := by
  have hw : ∀ domain i, slot ∈ windowBits domain i → slot.1.1 = .rateKey := by
    intro domain i hs
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hs
    unfold squeezeSlotD
    split_ifs <;> rfl
  have hb : ∀ names : Finset CoinName, (∀ n ∈ names, n.1 = .rateKey) → slot ∈ bitsOf names →
      slot.1.1 = .rateKey := by
    intro names hn hs
    rw [mem_bitsOf] at hs
    exact hn _ hs
  cases p with
  | chain lay tree leaf chain step =>
    rcases step with ⟨_ | s, hs⟩
    · exact hw _ _ h
    · refine hb _ (fun n hn ↦ ?_) h
      simp only [chainCoins] at hn
      split_ifs at hn with h'
      · rw [Finset.mem_singleton] at hn
        subst hn
        rfl
      · exact absurd hn (Finset.notMem_empty _)
  | tree lay tree level node =>
    refine hb _ (fun n hn ↦ ?_) h
    rcases level with ⟨_ | l, hl⟩ <;> simp only [treeCoins, Finset.mem_singleton] at hn <;>
      (subst hn; rfl)
  | surrogate level =>
    simp only [positionBits] at h
    split_ifs at h
    · exact hw _ _ h
    · exact absurd h (Finset.notMem_empty _)
  | forsSecret index κ leaf => exact hw _ _ h
  | forsTree index κ height node =>
    refine hb _ (fun n hn ↦ ?_) h
    rcases height with ⟨_ | l, hl⟩
    · simp only [forsCoins, Finset.mem_singleton] at hn
      subst hn
      rfl
    · simp only [forsCoins] at hn
      split_ifs at hn
      · rw [Finset.mem_singleton] at hn
        subst hn
        rfl
      · exact absurd hn (Finset.notMem_empty _)
  | forsKey index =>
    refine hb _ (fun n hn ↦ ?_) h
    rw [Finset.mem_singleton] at hn
    subst hn
    rfl

/-- **The bits of a payload are bits of rate coins.** -/
theorem kind_eq_rateKey_of_mem_payloadBits {domain : HashDomain} {slot : BitSlot}
    (h : slot ∈ payloadBits domain) : slot.1.1 = .rateKey := by
  cases domain with
  | chain lay tree leaf chain step => exact kind_eq_rateKey_of_mem_positionBits h
  | leaf lay tree leaf =>
    obtain ⟨_, -, h⟩ := Finset.mem_biUnion.1 h
    exact kind_eq_rateKey_of_mem_positionBits h
  | node lay tree level nodeIdx =>
    simp only [payloadBits] at h
    split_ifs at h <;> rcases Finset.mem_union.1 h with h | h <;>
      exact kind_eq_rateKey_of_mem_positionBits h
  | encoding lay tree leaf => exact kind_eq_rateKey_of_mem_positionBits h
  | forsLeaf index κ leaf => exact kind_eq_rateKey_of_mem_positionBits h
  | forsNode index κ level node =>
    rcases Finset.mem_union.1 h with h | h <;> exact kind_eq_rateKey_of_mem_positionBits h
  | forsRoots index =>
    obtain ⟨_, -, h⟩ := Finset.mem_biUnion.1 h
    exact kind_eq_rateKey_of_mem_positionBits h

/-! ## The capacity coins outside the label -/

section label

variable (π : Equiv.Perm SpongeState) (coins : Coins)

/-- **The capacity coins of a pool input lie outside the bit label** of hardwired cells whose
programmed cells are cells of ideal records of other pool inputs, under the non-head
condition: the base coins are rate coins; a programmed cell carrying the parameter is the head
block of another pool input, whose own coins are at another index (distinct honest indices) and
whose payload bits are rate bits. -/
theorem disjoint_nameBits_capacity_coinBitsAt (hgood : GoodNonHeads π coins)
    {W : HardwiredCells RateBits CapacityBits} {input : HashInput}
    (hin : input ∈ honestPool (coinSeeded 0 coins))
    (hW : ∀ cell, W.cell cell ≠ none → ∃ t ∈ honestPool (coinSeeded 0 coins), t ≠ input ∧
      ∃ port ∈ idealPorts π coins t, port.cell = cell)
    {kind : SpongeKind} (hkind : kind ≠ .rateKey) {k : ℕ} (hmax : k < maxRounds) :
    Disjoint (nameBits ⟨kind, coinIndexOf input k hmax⟩)
      (coinBitsAt (coinSeeded 0 coins).parameter W) := by
  refine Finset.disjoint_left.2 fun slot hslot hlabel ↦ ?_
  rw [mem_nameBits] at hslot
  have hk : slot.1.1 = kind := by rw [hslot]
  rcases (mem_cellsLabel _ W slot).1 hlabel with hbase | ⟨block, hprogrammed, hblock⟩
  · rw [mem_bitsOf] at hbase
    exact hkind (hk ▸ kind_eq_rateKey_of_mem_base hbase)
  · obtain ⟨t, ht, hne, port, hport, hcell⟩ := hW _ hprogrammed
    have hcarries : CarriesParameter (coinSeeded 0 coins).parameter block := by
      by_contra h
      rw [cellBitsAt_of_not_carries h] at hblock
      exact Finset.notMem_empty _ hblock
    have hhead := hgood t ht port hport block hcell hcarries
    subst hhead
    have hbits := cellBitsAt_subset_cellBits _ _ hblock
    obtain ⟨domain, payload, hrange, hlen, hteq⟩ := exists_tweakable_of_mem_honestPool _ ht
    rw [hteq, cellBits_headBlock_eq _ hrange hlen] at hbits
    unfold slotBits at hbits
    rcases Finset.mem_union.1 hbits with hbits | hbits
    · rw [mem_bitsOf, hslot] at hbits
      unfold ownCoins at hbits
      obtain ⟨⟨kind', round⟩, -, hname⟩ := Finset.mem_image.1 hbits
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
      exact hne heq.symm
    · exact hkind (hk ▸ kind_eq_rateKey_of_mem_payloadBits hbits)

end label

end leanSphincs.Quantum

end
