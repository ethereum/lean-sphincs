module

public import Quantum.BitLabel

@[expose] public section

/-!
# The digest slots of a position

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), towards the payload-keyed head cells.
The value at a position of the honest table under the ideal answers is a digest of `digestBits`
bits, each of which is one bit of one coin (`Quantum/BitLabel.lean`, `positionBits`): bit `j` of
a hashed value is bit `j` of the output coin of its slot (`outputSlot`), bit `j` of a secret is
bit `digestBits · i + j` of its derivation's squeeze (`windowSlot`). This file names these slots
(`positionSlot`, `positionSlots`) for the positions in range (`PositionInRange`: the positions
holding a value the honest computation hashes or derives, rather than the constant `0`), and
proves

* **the value is the digest spelled by the bits at its digest slots**
  (`getLsbD_valueAt_coinSeeded`, `valueAt_coinSeeded_eq_ofBits`), through the bits of a secret
  of a seed derivation (`getLsbD_secretOf_coinSeeded`);
* the digest slots are `digestBits` distinct slots (`positionSlot_injective`, `card_positionSlots`)
  among the position's bits (`positionSlots_subset_positionBits`).

The sources of the payload-keyed head cells are the digest slots of the payload positions the
head cell carries: a tuple over `digestBits` undisclosed bits spelling the cell's digest counts
as `2^-digestBits` (`Quantum/TupleSources.lean`).

Status: no security theorem is proved here.
-/

open Finset

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The slots of an output coin and of a window -/

/-- **Bit `j` of the output coin of a domain** at its first occurrence. -/
def outputSlot (domain : HashDomain) (j : Fin digestBits) : BitSlot :=
  ⟨outputCoin domain firstOccurrence,
    ⟨j.val, by show j.val < rateBits; exact lt_of_lt_of_le j.isLt digestBits_le_rateBits⟩⟩

theorem outputSlot_fst (domain : HashDomain) (j : Fin digestBits) :
    (outputSlot domain j).1 = outputCoin domain firstOccurrence :=
  rfl

theorem outputSlot_injective (domain : HashDomain) : Function.Injective (outputSlot domain) :=
  fun _ _ h ↦ Fin.ext (congrArg (fun slot : BitSlot ↦ (slot.2 : ℕ)) h)

theorem outputSlot_mem_bitsOf {domain : HashDomain} {names : Finset CoinName}
    (h : outputCoin domain firstOccurrence ∈ names) (j : Fin digestBits) :
    outputSlot domain j ∈ bitsOf names :=
  (mem_bitsOf names _).2 h

/-- **Bit `j` of the hash value of an output coin is the bit at its output slot.** -/
theorem getLsbD_rateDigest_outputCoin (coins : Coins) (domain : HashDomain) (j : Fin digestBits) :
    (rateDigest (coins (outputCoin domain firstOccurrence))).getLsbD j.val =
      decide (coinBit coins (outputSlot domain j) = 1) :=
  getLsbD_rateDigest _ _ j.isLt

/-- **Bit `j` of secret `i` of a seed derivation**: bit `digestBits · i + j` of its squeeze. -/
def windowSlot (domain : KeygenDomain) (i : ℕ) (j : Fin digestBits) : BitSlot :=
  squeezeSlotD domain (digestBits * i + j.val)

theorem windowSlot_mem_windowBits (domain : KeygenDomain) (i : ℕ) (j : Fin digestBits) :
    windowSlot domain i j ∈ windowBits domain i :=
  Finset.mem_image.2 ⟨_, Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, by
    rw [Nat.mul_succ]
    have := j.isLt
    omega⟩, rfl⟩

/-- The blocks of a read lie within the rounds. -/
theorem blocks_le_maxRounds (read : ShakeRead) : read.blocks ≤ maxRounds := by
  have h₁ := ShakeRead.blocks_le read
  have h₂ : derivationBlocks ≤ keygenRoundBound := by
    unfold keygenRoundBound
    omega
  unfold maxRounds honestRoundBound
  omega

theorem div_rateBits_lt_maxRounds (read : ShakeRead) {t : ℕ} (ht : t < 8 * read.bytes) :
    t / rateBits < maxRounds :=
  (div_rateBits_lt_blocks ht).trans_le (blocks_le_maxRounds read)

/-- The bits of a window within a read. -/
theorem window_lt_of_le {read : ShakeRead} {i : ℕ} (hi : digestBits * (i + 1) ≤ 8 * read.bytes)
    (j : Fin digestBits) : digestBits * i + j.val < 8 * read.bytes := by
  have := j.isLt
  rw [Nat.mul_succ] at hi
  omega

/-- **The slots of a window within a read are distinct.** -/
theorem windowSlot_injective (domain : KeygenDomain) {read : ShakeRead} {i : ℕ}
    (hi : digestBits * (i + 1) ≤ 8 * read.bytes) : Function.Injective (windowSlot domain i) :=
  fun j j' h ↦ by
    unfold windowSlot at h
    rw [squeezeSlotD_of_lt domain (div_rateBits_lt_maxRounds read (window_lt_of_le hi j)),
      squeezeSlotD_of_lt domain (div_rateBits_lt_maxRounds read (window_lt_of_le hi j'))] at h
    have := squeezeSlot_injective domain h
    exact Fin.ext (by omega)

/-- **Bit `j` of a secret of a seed derivation under the ideal answers is the bit at its window
slot**, when the window lies within the read. -/
theorem getLsbD_secretOf_coinSeeded (seed : MasterSeed) (coins : Coins) (read : ShakeRead)
    (domain : KeygenDomain) {i : ℕ} (hi : digestBits * (i + 1) ≤ 8 * read.bytes)
    (j : Fin digestBits) :
    (secretOf i ((coinSeeded seed coins).secrets read domain)).getLsbD j.val =
      decide (coinBit coins (windowSlot domain i j) = 1) := by
  have ht : digestBits * i + j.val < 8 * read.bytes := window_lt_of_le hi j
  have hk' : digestBits * i + j.val < shakeOutputBits := by
    have := read.bytes_le
    unfold shakeOutputBits
    omega
  have hdiv : (digestBits * i + j.val) / rateBits < read.blocks := div_rateBits_lt_blocks ht
  have hcount : (digestBits * i + j.val) / rateBits < 1 + (read.blocks - 1) := by
    have := Nat.succ_pos ((read.bytes - 1) / 136)
    unfold ShakeRead.blocks at hdiv ⊢
    omega
  have hmax : (digestBits * i + j.val) / rateBits < maxRounds :=
    hdiv.trans_le (blocks_le_maxRounds read)
  simp only [SeededHashes.secrets, shakeValue_coinSeeded, length_blocks_keygenHashInput]
  rw [secretOf, BitVec.getLsbD_extractLsb', getLsbD_squeezeStates _ _ _ _ hk']
  simp only [Nat.sub_self, Nat.zero_add, getD_idealStates, hcount, ite_true,
    idealState_fst_of_lt _ _ hmax]
  unfold coinIndexOf
  rw [slotFields_keygenHashInput, occurrenceOf_keygenHashInput]
  change (decide (j.val < digestBits) && decide (digestBits * i + j.val < 8 * read.bytes ∧
    coinBit coins (squeezeSlot domain (digestBits * i + j.val) hmax) = 1)) = _
  rw [windowSlot, squeezeSlotD_of_lt domain hmax]
  simp only [j.isLt, decide_true, Bool.true_and, ht, true_and]

/-! ## The windows of the scheme lie within their reads -/

theorem window_le_chains (chain : ChainIndex) :
    digestBits * (chain.val + 1) ≤ 8 * ShakeRead.bytes .chains := by
  show digestBits * (chain.val + 1) ≤ 8 * (hashBytes * numChains)
  rw [digestBits, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left hashBytes chain.isLt)

theorem window_le_leaves (leaf : FLeaf) :
    digestBits * (leaf.val + 1) ≤ 8 * ShakeRead.bytes .leaves := by
  show digestBits * (leaf.val + 1) ≤ 8 * (hashBytes * 2 ^ forsHeight)
  rw [digestBits, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left hashBytes leaf.isLt)

theorem window_le_surrogates {level : Fin maxLayerHeight}
    (hle : keptHeight topLayer ≤ level.val) :
    digestBits * (level.val - keptHeight topLayer + 1) ≤ 8 * ShakeRead.bytes .surrogates := by
  show digestBits * (level.val - keptHeight topLayer + 1) ≤
    8 * (hashBytes * (totalHeight - subtreeHeight))
  have h1 := Completeness.maxLayerHeight_add
  have h2 := Completeness.heightBelow_le_subtree
  have h3 := level.isLt
  have h4 := Completeness.keptHeight_top
  rw [digestBits, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left hashBytes (by omega))

/-! ## The positions in range -/

/-- **A position in range**: one holding a hashed or derived value rather than the constant `0`:
every chain position, a tree position at or below the kept height or on the spine, a surrogate
of a pruned top layer at or above the kept height, every FORS secret, a FORS node below the
tree's capacity at its height, every FORS key. -/
def PositionInRange : ValuePosition → Prop
  | .chain .. => True
  | .tree lay _ level node => level.val ≤ keptHeight lay ∨ node.val = 0
  | .surrogate level =>
    keptHeight topLayer < layerHeight topLayer ∧ keptHeight topLayer ≤ level.val
  | .forsSecret .. => True
  | .forsTree _ _ height node => node.val < 2 ^ (forsHeight - height.val)
  | .forsKey _ => True

/-! ## The digest slots -/

/-- **Bit `j` of the value at a position**: the window slot of a secret, the output slot of a
hashed value. -/
def positionSlot : ValuePosition → Fin digestBits → BitSlot
  | .chain lay tree leaf chain step, j =>
    if hstep : step.val = 0 then windowSlot (.ots lay tree leaf) chain.val j
    else outputSlot (.chain lay tree leaf chain ⟨step.val - 1, by have := step.isLt; omega⟩) j
  | .tree lay tree level node, j =>
    if level.val = 0 then outputSlot (.leaf lay tree (Concrete.leafOfNat node.val)) j
    else outputSlot (.node lay tree level.val node.val) j
  | .surrogate level, j => windowSlot .surrogates (level.val - keptHeight topLayer) j
  | .forsSecret index κ leaf, j => windowSlot (.fors index κ) leaf.val j
  | .forsTree index κ height node, j =>
    if hheight : height.val = 0 then
      outputSlot (.forsLeaf index κ ⟨node.val % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) j
    else
      outputSlot (.forsNode index κ ⟨height.val - 1, by have := height.isLt; omega⟩
        ⟨node.val % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) j
  | .forsKey index, j => outputSlot (.forsRoots index) j

/-- **The digest slots of a position.** -/
def positionSlots (p : ValuePosition) : Finset BitSlot := univ.image (positionSlot p)

theorem mem_positionSlots (p : ValuePosition) (slot : BitSlot) :
    slot ∈ positionSlots p ↔ ∃ j, positionSlot p j = slot := by
  simp only [positionSlots, Finset.mem_image, Finset.mem_univ, true_and]

theorem positionSlot_mem_positionSlots (p : ValuePosition) (j : Fin digestBits) :
    positionSlot p j ∈ positionSlots p :=
  (mem_positionSlots p _).2 ⟨j, rfl⟩

/-- **The digest slots of a position in range are distinct.** -/
theorem positionSlot_injective {p : ValuePosition} (hp : PositionInRange p) :
    Function.Injective (positionSlot p) := by
  intro j j' h
  cases p with
  | chain lay tree leaf chain step =>
    by_cases hstep : step.val = 0
    · simp only [positionSlot, dite_eq_left hstep] at h
      exact windowSlot_injective _ (window_le_chains chain) h
    · simp only [positionSlot, dite_eq_right hstep] at h
      exact outputSlot_injective _ h
  | tree lay tree level node =>
    by_cases hlevel : level.val = 0
    · simp only [positionSlot, ite_eq_left hlevel] at h
      exact outputSlot_injective _ h
    · simp only [positionSlot, ite_eq_right hlevel] at h
      exact outputSlot_injective _ h
  | surrogate level =>
    simp only [positionSlot] at h
    exact windowSlot_injective _ (window_le_surrogates hp.2) h
  | forsSecret index κ leaf =>
    simp only [positionSlot] at h
    exact windowSlot_injective _ (window_le_leaves leaf) h
  | forsTree index κ height node =>
    by_cases hheight : height.val = 0
    · simp only [positionSlot, dite_eq_left hheight] at h
      exact outputSlot_injective _ h
    · simp only [positionSlot, dite_eq_right hheight] at h
      exact outputSlot_injective _ h
  | forsKey index =>
    simp only [positionSlot] at h
    exact outputSlot_injective _ h

theorem card_positionSlots {p : ValuePosition} (hp : PositionInRange p) :
    (positionSlots p).card = digestBits := by
  rw [positionSlots, Finset.card_image_of_injective _ (positionSlot_injective hp), Finset.card_univ,
    Fintype.card_fin]

/-- **The digest slots of a position in range are among its bits.** -/
theorem positionSlot_mem_positionBits {p : ValuePosition} (hp : PositionInRange p)
    (j : Fin digestBits) : positionSlot p j ∈ positionBits p := by
  cases p with
  | chain lay tree leaf chain step =>
    obtain ⟨s, hs⟩ := step
    cases s with
    | zero =>
      simp only [positionSlot, positionBits, chainBits, dite_true]
      exact windowSlot_mem_windowBits _ _ _
    | succ s =>
      have hlt : s < chainLength - 1 := by omega
      simp only [positionSlot, positionBits, chainBits, Nat.succ_ne_zero, dite_false,
        Nat.add_sub_cancel, chainCoins, dite_eq_left hlt]
      exact outputSlot_mem_bitsOf (Finset.mem_singleton_self _) j
  | tree lay tree level node =>
    obtain ⟨l, hl⟩ := level
    cases l with
    | zero =>
      simp only [positionSlot, positionBits, treeCoins, ite_true]
      exact outputSlot_mem_bitsOf (Finset.mem_singleton_self _) j
    | succ l =>
      simp only [positionSlot, positionBits, treeCoins, Nat.succ_ne_zero, ite_false]
      exact outputSlot_mem_bitsOf (Finset.mem_singleton_self _) j
  | surrogate level =>
    simp only [positionSlot, positionBits, ite_eq_left hp.1]
    exact windowSlot_mem_windowBits _ _ _
  | forsSecret index κ leaf =>
    simp only [positionSlot, positionBits]
    exact windowSlot_mem_windowBits _ _ _
  | forsTree index κ height node =>
    obtain ⟨h, hh⟩ := height
    cases h with
    | zero =>
      simp only [positionSlot, positionBits, forsCoins, dite_true]
      exact outputSlot_mem_bitsOf (Finset.mem_singleton_self _) j
    | succ h =>
      have hlt : h < forsHeight := by omega
      simp only [positionSlot, positionBits, forsCoins, Nat.succ_ne_zero, dite_false,
        Nat.add_sub_cancel, dite_eq_left hlt]
      exact outputSlot_mem_bitsOf (Finset.mem_singleton_self _) j
  | forsKey index =>
    simp only [positionSlot, positionBits]
    exact outputSlot_mem_bitsOf (Finset.mem_singleton_self _) j

theorem positionSlots_subset_positionBits {p : ValuePosition} (hp : PositionInRange p) :
    positionSlots p ⊆ positionBits p := fun slot hslot ↦ by
  obtain ⟨j, rfl⟩ := (mem_positionSlots p slot).1 hslot
  exact positionSlot_mem_positionBits hp j

/-! ## The value is spelled by the bits at its digest slots -/

section values

variable (seed : MasterSeed) (coins : Coins)

/-- **Bit `j` of the value at a position in range under the ideal answers is the bit of the
coins at the position's digest slot `j`.** -/
theorem getLsbD_valueAt_coinSeeded {p : ValuePosition} (hp : PositionInRange p)
    (j : Fin digestBits) :
    ((coinSeeded seed coins).valueAt p).getLsbD j.val =
      decide (coinBit coins (positionSlot p j) = 1) := by
  cases p with
  | chain lay tree leaf chain step =>
    obtain ⟨s, hs⟩ := step
    cases s with
    | zero =>
      simp only [SeededHashes.valueAt, SeededHashes.chainValue, SeededHashes.chainFrom,
        SeededHashes.chainStart, positionSlot, dite_true]
      exact getLsbD_secretOf_coinSeeded seed coins .chains _ (window_le_chains chain) j
    | succ s =>
      have hlt : s < chainLength - 1 := by omega
      simp only [SeededHashes.valueAt, positionSlot, Nat.succ_ne_zero, dite_false,
        Nat.add_sub_cancel]
      rw [(coinSeeded seed coins).valueAt_chain_succ lay tree leaf chain ⟨s, hlt⟩,
        SeededHashes.hash_coinSeeded_chain]
      exact getLsbD_rateDigest_outputCoin coins _ j
  | tree lay tree level node =>
    simp only [SeededHashes.valueAt]
    by_cases hlevel : level.val ≤ keptHeight lay
    · rw [ite_eq_left hlevel]
      obtain ⟨l, hl⟩ := level
      cases l with
      | zero =>
        simp only [SeededHashes.treeValue, SeededHashes.hash_coinSeeded_leaf, positionSlot,
          ite_true]
        exact getLsbD_rateDigest_outputCoin coins _ j
      | succ l =>
        simp only [SeededHashes.treeValue, SeededHashes.hash_coinSeeded_node, positionSlot,
          Nat.succ_ne_zero, ite_false]
        exact getLsbD_rateDigest_outputCoin coins _ j
    · have hnode : node.val = 0 := hp.resolve_left hlevel
      rw [ite_eq_right hlevel, ite_eq_left hnode]
      obtain ⟨s, hs⟩ : ∃ s, level.val - keptHeight lay = s + 1 :=
        ⟨level.val - keptHeight lay - 1, by omega⟩
      rw [hs]
      simp only [SeededHashes.spineValue, SeededHashes.hash_coinSeeded_node]
      have hdom : HashDomain.node lay tree (keptHeight lay + s + 1) 0 =
          HashDomain.node lay tree level.val node.val := by
        rw [hnode]
        congr 1
        omega
      rw [hdom]
      simp only [positionSlot, ite_eq_right (show ¬level.val = 0 by omega)]
      exact getLsbD_rateDigest_outputCoin coins _ j
  | surrogate level =>
    simp only [SeededHashes.valueAt, SeededHashes.surrogate, SeededHashes.surrogates,
      ite_eq_left hp.1, positionSlot]
    exact getLsbD_secretOf_coinSeeded seed coins .surrogates .surrogates
      (window_le_surrogates hp.2) j
  | forsSecret index κ leaf =>
    simp only [SeededHashes.valueAt, SeededHashes.forsSecret, positionSlot]
    exact getLsbD_secretOf_coinSeeded seed coins .leaves _ (window_le_leaves leaf) j
  | forsTree index κ height node =>
    simp only [SeededHashes.valueAt]
    obtain ⟨h, hh⟩ := height
    cases h with
    | zero =>
      simp only [SeededHashes.forsValue, SeededHashes.hash_coinSeeded_forsLeaf, positionSlot,
        dite_true]
      exact getLsbD_rateDigest_outputCoin coins _ j
    | succ h =>
      have hlt : h < forsHeight := by omega
      simp only [SeededHashes.forsValue, dite_eq_left hlt, SeededHashes.hash_coinSeeded_forsNode,
        positionSlot, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]
      exact getLsbD_rateDigest_outputCoin coins _ j
  | forsKey index =>
    simp only [SeededHashes.valueAt, SeededHashes.forsKey, SeededHashes.hash_coinSeeded_forsRoots,
      positionSlot]
    exact getLsbD_rateDigest_outputCoin coins _ j

/-- **The value at a position in range is the digest spelled by the bits at its digest
slots.** -/
theorem valueAt_coinSeeded_eq_ofBits {p : ValuePosition} (hp : PositionInRange p) :
    (coinSeeded seed coins).valueAt p = ofBits fun j ↦ coinBit coins (positionSlot p j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_ofBits _ k hk]
  exact getLsbD_valueAt_coinSeeded seed coins hp ⟨k, hk⟩

end values

end leanSphincs.Quantum

end
