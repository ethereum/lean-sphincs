module

public import Quantum.DigestSlots

@[expose] public section

/-!
# The owner of a bit slot

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), towards the payload-keyed head cells.
The bits of the positions of the honest table (`Quantum/BitLabel.lean`, `positionBits`) are
pairwise disjoint over the positions in range: a bit slot has at most one **owner**, the position
whose bits it is among, and this file names it (`ownerOf`): the output position of the domain
the slot's address fields name, at the output round and the first occurrence
(`outputOwner`); the position whose window of a seed derivation holds the slot's bit
(`windowOwner`); none otherwise. It proves

* **every bit of a position in range is owned by it** (`ownerOf_of_mem_positionBits`), so
  **the bits of distinct positions in range are disjoint** (`disjoint_positionBits`), and in
  particular the digest slots of a position in range (`Quantum/DigestSlots.lean`) meet no bit of
  another position in range (`disjoint_positionSlots_positionBits`);
* **the own bits of a slot** of the table are owned by nothing or by the slot's output position
  (`ownerOf_of_mem_ownBits`), **the bits of the base** by nothing or by the root
  (`ownerOf_of_mem_bitsOf_base`).

With these, a payload position of a slot that is not computable from the disclosed positions
has digest slots outside the bit label of every public slot's head cell: its own bits belong to
the slot's output, computable; its payload bits belong to the payload positions, computable.

Status: no security theorem is proved here.
-/

open Finset
open leanSphincs.Concrete (leafOfNat rootTree)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The owner map -/

/-- **The owner of a hashed domain's output**: the slot's output position; none for an
encoding, whose output is no position of the table. -/
def outputOwner : HashDomain → Option ValuePosition
  | .encoding .. => none
  | domain => some (slotOutput (.hash domain))

theorem outputOwner_of_ne {domain : HashDomain}
    (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) :
    outputOwner domain = some (slotOutput (.hash domain)) := by
  cases domain <;> first | exact absurd rfl (hd _ _ _) | rfl

theorem outputOwner_encoding (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    outputOwner (.encoding lay tree leaf) = none :=
  rfl

/-- **The owner of window `window` of a seed derivation**: the chain start of chain `window`
of a one-time key, FORS secret `window` of a FORS tree, the surrogate `keptHeight topLayer +
window` of a pruned top layer; none beyond the derived secrets, none for the key derivation. -/
def windowOwner : KeygenDomain → ℕ → Option ValuePosition
  | .ots lay tree leaf, window =>
    if h : window < numChains then
      some (.chain lay tree leaf ⟨window, h⟩ ⟨0, chainLength_pos⟩)
    else none
  | .fors index κ, window =>
    if h : window < 2 ^ forsHeight then some (.forsSecret index κ ⟨window, h⟩) else none
  | .surrogates, window =>
    if h : keptHeight topLayer < layerHeight topLayer ∧
        keptHeight topLayer + window < maxLayerHeight then
      some (.surrogate ⟨keptHeight topLayer + window, h.2⟩)
    else none
  | .keys, _ => none

/-- **The owner of bit `bit` of a rate coin**: at the first occurrence, the output owner of the
domain the fields name at its output round, else the window owner of the derivation the fields
name at the window of bit `round · rateBits + bit` of its squeeze. -/
def coinOwner (index : CoinSlot) (bit : ℕ) : Option ValuePosition :=
  if index.2.2 = firstOccurrence then
    match domainOfFields index.1 with
    | some domain => if index.2.1.val = lastRound domain then outputOwner domain else none
    | none =>
      match keygenDomainOfFields index.1 with
      | some domain => windowOwner domain ((index.2.1.val * rateBits + bit) / digestBits)
      | none => none
  else none

/-- **The owner of a bit slot**: of a rate coin's bit by `coinOwner`, none for a capacity
coin. -/
def ownerOf (slot : BitSlot) : Option ValuePosition :=
  match slot.1.1 with
  | .rateKey => coinOwner slot.1.2 slot.2.val
  | .capacityKeyIn => none
  | .capacityKeyOut => none

/-! ## The owners of output and window slots -/

/-- No derivation address names a verification domain. -/
theorem domainOfFields_keygenDomainFields (domain : KeygenDomain) :
    domainOfFields (keygenDomainFields domain) = none := by
  rcases type_keygenDomainFields_mem domain with h | h | h | h <;>
    simp [domainOfFields, h]

/-- **A bit of the output coin of a domain in range is owned by the domain's output.** -/
theorem ownerOf_of_fst_eq_outputCoin {domain : HashDomain} (hrange : domain.InRange)
    {slot : BitSlot} (hslot : slot.1 = outputCoin domain firstOccurrence) :
    ownerOf slot = outputOwner domain := by
  obtain ⟨name, bit⟩ := slot
  simp only at hslot
  subst hslot
  simp only [ownerOf, outputCoin, coinOwner, domainOfFields_hashDomainFields domain hrange,
    ite_true]

theorem ownerOf_outputSlot {domain : HashDomain} (hrange : domain.InRange)
    (j : Fin digestBits) : ownerOf (outputSlot domain j) = outputOwner domain :=
  ownerOf_of_fst_eq_outputCoin hrange (outputSlot_fst domain j)

/-- **Bit `t` of a seed derivation's squeeze is owned by the owner of its window.** -/
theorem ownerOf_squeezeSlot (domain : KeygenDomain) (t : ℕ) (ht : t / rateBits < maxRounds) :
    ownerOf (squeezeSlot domain t ht) = windowOwner domain (t / digestBits) := by
  simp only [ownerOf, squeezeSlot, coinOwner, domainOfFields_keygenDomainFields,
    keygenDomainOfFields_keygenDomainFields, ite_true, Nat.div_add_mod']

/-- **A bit of a window within a read is owned by the owner of the window.** -/
theorem ownerOf_of_mem_windowBits (domain : KeygenDomain) {read : ShakeRead} {window : ℕ}
    (hwindow : digestBits * (window + 1) ≤ 8 * read.bytes) {slot : BitSlot}
    (hslot : slot ∈ windowBits domain window) : ownerOf slot = windowOwner domain window := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hslot
  rw [Finset.mem_Ico] at ht
  have hlt : t < 8 * read.bytes := lt_of_lt_of_le ht.2 hwindow
  rw [squeezeSlotD_of_lt domain (div_rateBits_lt_maxRounds read hlt), ownerOf_squeezeSlot]
  congr 1
  rw [digestBits_eq] at ht ⊢
  omega

/-! ## Every bit of a position in range is owned by it -/

theorem windowOwner_ots (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex) :
    windowOwner (.ots lay tree leaf) chain.val =
      some (.chain lay tree leaf chain ⟨0, chainLength_pos⟩) := by
  simp only [windowOwner, dite_eq_left chain.isLt, Fin.eta]

theorem windowOwner_fors (index : Index) (κ : FTree) (leaf : FLeaf) :
    windowOwner (.fors index κ) leaf.val = some (.forsSecret index κ leaf) := by
  simp only [windowOwner, dite_eq_left leaf.isLt, Fin.eta]

theorem windowOwner_surrogates {level : Fin maxLayerHeight}
    (hkept : keptHeight topLayer < layerHeight topLayer) (hle : keptHeight topLayer ≤ level.val) :
    windowOwner .surrogates (level.val - keptHeight topLayer) = some (.surrogate level) := by
  have h : keptHeight topLayer < layerHeight topLayer ∧
      keptHeight topLayer + (level.val - keptHeight topLayer) < maxLayerHeight :=
    ⟨hkept, by have := level.isLt; omega⟩
  simp only [windowOwner, dite_eq_left h, Option.some.injEq, ValuePosition.surrogate.injEq]
  exact Fin.ext (by simp only; omega)

/-- The node domain of a tree position is in range. -/
theorem inRange_node (lay : Layer) (tree : TreeIndex) (level : ℕ) (hlevel : level ≤ maxLayerHeight)
    (node : LeafIndex) : HashDomain.InRange (.node lay tree level node.val) := by
  have h32 := maxLayerHeight_le_32
  refine ⟨by omega, ?_⟩
  exact lt_of_lt_of_le node.isLt (Nat.pow_le_pow_right (by decide) (by omega))

/-- **Every bit of a position in range is owned by the position.** -/
theorem ownerOf_of_mem_positionBits {p : ValuePosition} (hp : PositionInRange p) {slot : BitSlot}
    (hslot : slot ∈ positionBits p) : ownerOf slot = some p := by
  cases p with
  | chain lay tree leaf chain step =>
    obtain ⟨s, hs⟩ := step
    cases s with
    | zero =>
      simp only [positionBits, chainBits] at hslot
      rw [ownerOf_of_mem_windowBits _ (window_le_chains chain) hslot, windowOwner_ots]
    | succ s =>
      have hlt : s < chainLength - 1 := by omega
      simp only [positionBits, chainBits, chainCoins, dite_eq_left hlt, mem_bitsOf,
        Finset.mem_singleton] at hslot
      rw [ownerOf_of_fst_eq_outputCoin (by trivial) hslot, outputOwner_of_ne (fun _ _ _ h ↦ by
        cases h)]
      simp only [slotOutput, chainPosition, Option.some.injEq, ValuePosition.chain.injEq,
        true_and]
      exact Fin.ext (Nat.mod_eq_of_lt hs)
  | tree lay tree level node =>
    obtain ⟨l, hl⟩ := level
    cases l with
    | zero =>
      simp only [positionBits, treeCoins, mem_bitsOf, Finset.mem_singleton] at hslot
      rw [ownerOf_of_fst_eq_outputCoin (by trivial) hslot, outputOwner_of_ne (fun _ _ _ h ↦ by
        cases h)]
      simp only [slotOutput, treePosition, SeededHashes.leafOfNat_val, Option.some.injEq,
        ValuePosition.tree.injEq, true_and, and_true]
      exact Fin.ext (Nat.zero_mod _)
    | succ l =>
      simp only [positionBits, treeCoins, mem_bitsOf, Finset.mem_singleton] at hslot
      rw [ownerOf_of_fst_eq_outputCoin (inRange_node lay tree (l + 1) (by omega) node) hslot,
        outputOwner_of_ne (fun _ _ _ h ↦ by cases h)]
      simp only [slotOutput, treePosition, SeededHashes.leafOfNat_val, Option.some.injEq,
        ValuePosition.tree.injEq, true_and, and_true]
      exact Fin.ext (Nat.mod_eq_of_lt hl)
  | surrogate level =>
    simp only [positionBits, ite_eq_left hp.1] at hslot
    rw [ownerOf_of_mem_windowBits _ (window_le_surrogates hp.2) hslot,
      windowOwner_surrogates hp.1 hp.2]
  | forsSecret index κ leaf =>
    simp only [positionBits] at hslot
    rw [ownerOf_of_mem_windowBits _ (window_le_leaves leaf) hslot, windowOwner_fors]
  | forsTree index κ height node =>
    obtain ⟨h, hh⟩ := height
    cases h with
    | zero =>
      simp only [positionBits, forsCoins, mem_bitsOf, Finset.mem_singleton] at hslot
      rw [ownerOf_of_fst_eq_outputCoin (by trivial) hslot, outputOwner_of_ne (fun _ _ _ h ↦ by
        cases h)]
      simp only [slotOutput, forsPosition, Option.some.injEq, ValuePosition.forsTree.injEq,
        true_and]
      exact ⟨Fin.ext (Nat.zero_mod _), Fin.ext (by
        show node.val % 2 ^ forsHeight % 2 ^ forsHeight = node.val
        rw [Nat.mod_mod, Nat.mod_eq_of_lt node.isLt])⟩
    | succ h =>
      have hlt : h < forsHeight := by omega
      simp only [positionBits, forsCoins, dite_eq_left hlt, mem_bitsOf,
        Finset.mem_singleton] at hslot
      have hrange : HashDomain.InRange (.forsNode index κ ⟨h, hlt⟩
          ⟨node.val % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) := by
        show node.val % 2 ^ forsHeight < 2 ^ (forsHeight - (h + 1))
        rw [Nat.mod_eq_of_lt node.isLt]
        exact hp
      rw [ownerOf_of_fst_eq_outputCoin hrange hslot, outputOwner_of_ne (fun _ _ _ h ↦ by
        cases h)]
      simp only [slotOutput, forsPosition, Option.some.injEq, ValuePosition.forsTree.injEq,
        true_and]
      exact ⟨Fin.ext (Nat.mod_eq_of_lt hh), Fin.ext (by
        show node.val % 2 ^ forsHeight % 2 ^ forsHeight = node.val
        rw [Nat.mod_mod, Nat.mod_eq_of_lt node.isLt])⟩
  | forsKey index =>
    simp only [positionBits, mem_bitsOf, Finset.mem_singleton] at hslot
    rw [ownerOf_of_fst_eq_outputCoin (by trivial) hslot, outputOwner_of_ne (fun _ _ _ h ↦ by
      cases h)]
    rfl

/-- **The bits of distinct positions in range are disjoint.** -/
theorem disjoint_positionBits {p q : ValuePosition} (hp : PositionInRange p)
    (hq : PositionInRange q) (hne : p ≠ q) : Disjoint (positionBits p) (positionBits q) :=
  Finset.disjoint_left.2 fun _ hsp hsq ↦
    hne (Option.some_injective _
      ((ownerOf_of_mem_positionBits hp hsp).symm.trans (ownerOf_of_mem_positionBits hq hsq)))

/-- **The digest slots of a position in range meet no bit of another position in range.** -/
theorem disjoint_positionSlots_positionBits {p q : ValuePosition} (hp : PositionInRange p)
    (hq : PositionInRange q) (hne : p ≠ q) : Disjoint (positionSlots p) (positionBits q) :=
  (disjoint_positionBits hp hq hne).mono_left (positionSlots_subset_positionBits hp)

/-! ## The own bits of a slot and the bits of the base -/

/-- **The own bits of a slot in range are owned by nothing or by the slot's output.** -/
theorem ownerOf_of_mem_ownBits {domain : HashDomain} (hrange : domain.InRange)
    (occurrence : Fin maxVisits) {slot : BitSlot}
    (hslot : slot ∈ bitsOf (ownCoins (hashDomainFields domain) occurrence)) :
    ownerOf slot = none ∨ ownerOf slot = outputOwner domain := by
  rw [mem_bitsOf] at hslot
  unfold ownCoins at hslot
  obtain ⟨⟨kind, round⟩, -, hname⟩ := Finset.mem_image.1 hslot
  obtain ⟨name, bit⟩ := slot
  simp only at hname
  subst hname
  cases kind with
  | rateKey =>
    simp only [ownerOf, coinOwner, domainOfFields_hashDomainFields domain hrange]
    split_ifs <;> simp
  | capacityKeyIn => exact Or.inl rfl
  | capacityKeyOut => exact Or.inl rfl

/-- The root is the output of the top node of the top layer's tree. -/
theorem outputOwner_rootNode :
    outputOwner (.node topLayer rootTree maxLayerHeight 0) = some rootPosition := by
  rw [outputOwner_of_ne (fun _ _ _ h ↦ by cases h)]
  rfl

/-- **The bits of the base are owned by nothing or by the root.** -/
theorem ownerOf_of_mem_bitsOf_base {slot : BitSlot} (hslot : slot ∈ bitsOf base) :
    ownerOf slot = none ∨ ownerOf slot = some rootPosition := by
  rw [mem_bitsOf] at hslot
  unfold base at hslot
  rcases Finset.mem_union.1 hslot with h | h
  · left
    obtain ⟨round, -, hname⟩ := Finset.mem_image.1 h
    obtain ⟨name, bit⟩ := slot
    simp only at hname
    subst hname
    simp only [ownerOf, coinOwner, domainOfFields_keygenDomainFields,
      keygenDomainOfFields_keygenDomainFields, windowOwner]
    split_ifs <;> rfl
  · right
    obtain ⟨l, hl⟩ : ∃ l, maxLayerHeight = l + 1 :=
      ⟨maxLayerHeight - 1, by have := maxLayerHeight_pos; omega⟩
    rw [Completeness.layerHeight_top, hl] at h
    simp only [treeCoins, Finset.mem_singleton] at h
    have h32 := maxLayerHeight_le_32
    have hrange : HashDomain.InRange (.node topLayer rootTree (l + 1) 0) :=
      ⟨lt_of_le_of_lt (by omega : l + 1 ≤ 32) (by decide), Nat.two_pow_pos _⟩
    rw [ownerOf_of_fst_eq_outputCoin hrange h, ← hl, outputOwner_rootNode]

end leanSphincs.Quantum

end
