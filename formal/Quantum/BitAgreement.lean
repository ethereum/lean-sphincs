module

public import Quantum.CoinReads

@[expose] public section

/-!
# Agreement of coins bit by bit

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), towards the payload-keyed head cells.
The labels of `Quantum/CoinLabel.lean` disclose whole coins. A seed derivation (a SHAKE256
read) is squeezed from the rate coins of its rounds, and the honest signer discloses parts of
it: one FORS secret of a tree, the start of a chain opened at digit `0`. The other secrets of
the same derivation share those rate coins, so a label disclosing whole coins would disclose
them too, and the adaptive view lemma could not charge a query at their head cells to an
undisclosed source. This file refines the coins to their bits:

* `BitSlot`, `coinBit`: a bit of a coin, read off the coins; `coinsBitsEquiv`: the coins are
  their bits;
* `AgreeBits`: agreement on a set of bit slots, `bitsOf`: all the bits of a set of coins
  (`agreeOn_of_agreeBits`, `agreeBits_bitsOf_of_agreeOn`);
* `windowBits`: **the window of a derivation**, the bit slots of one secret
  (`digestBits` consecutive bits of the squeeze), and `secretOf_eq_of_agreeBits`: **a secret of
  a seed derivation under the ideal answers is read off its window alone**.

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

open Finset

/-! ## The bits of the coins -/

/-- The bits of a value of a kind: `capacityBits` for a capacity coin, `rateBits` for a rate
coin. -/
def SpongeKind.bits : SpongeKind → ℕ
  | .capacityKeyIn => capacityBits
  | .capacityKeyOut => capacityBits
  | .rateKey => rateBits

/-- A bit of a value of a kind. -/
def SpongeKind.bitOf : (kind : SpongeKind) → kind.Val → Fin kind.bits → ZMod 2
  | .capacityKeyIn, value, i => value i
  | .capacityKeyOut, value, i => value i
  | .rateKey, value, i => value i

/-- A value of a kind from its bits. -/
def SpongeKind.ofBits : (kind : SpongeKind) → (Fin kind.bits → ZMod 2) → kind.Val
  | .capacityKeyIn, bits => bits
  | .capacityKeyOut, bits => bits
  | .rateKey, bits => bits

theorem SpongeKind.ofBits_bitOf (kind : SpongeKind) (value : kind.Val) :
    kind.ofBits (kind.bitOf value) = value := by
  cases kind <;> rfl

theorem SpongeKind.bitOf_ofBits (kind : SpongeKind) (bits : Fin kind.bits → ZMod 2) :
    kind.bitOf (kind.ofBits bits) = bits := by
  cases kind <;> rfl

theorem SpongeKind.bitOf_injective (kind : SpongeKind) : Function.Injective kind.bitOf :=
  fun value value' h ↦ by
    rw [← kind.ofBits_bitOf value, ← kind.ofBits_bitOf value', h]

variable [Params]

/-- **A bit slot**: a coin and one of its bits. -/
abbrev BitSlot : Type := Σ name : CoinName, Fin name.1.bits

/-- The bit of the coins at a bit slot. -/
def coinBit (coins : Coins) (slot : BitSlot) : ZMod 2 :=
  slot.1.1.bitOf (coins slot.1) slot.2

/-- The coins with the given bits. -/
def toCoins (bits : BitSlot → ZMod 2) : Coins := fun name ↦ name.1.ofBits fun i ↦ bits ⟨name, i⟩

theorem coinBit_toCoins (bits : BitSlot → ZMod 2) : coinBit (toCoins bits) = bits := by
  funext slot
  obtain ⟨name, i⟩ := slot
  simp only [coinBit, toCoins, SpongeKind.bitOf_ofBits]

theorem toCoins_coinBit (coins : Coins) : toCoins (coinBit coins) = coins := by
  funext name
  simp only [toCoins, coinBit]
  exact name.1.ofBits_bitOf (coins name)

/-- **The coins are their bits.** -/
def coinsBitsEquiv : Coins ≃ (BitSlot → ZMod 2) where
  toFun := coinBit
  invFun := toCoins
  left_inv := toCoins_coinBit
  right_inv := coinBit_toCoins

theorem coinsBitsEquiv_apply (coins : Coins) : coinsBitsEquiv coins = coinBit coins := rfl

theorem coinsBitsEquiv_symm_apply (bits : BitSlot → ZMod 2) :
    coinsBitsEquiv.symm bits = toCoins bits := rfl

/-- The bits of a coin. -/
def nameBits (name : CoinName) : Finset BitSlot :=
  ({name} : Finset CoinName).sigma fun name' ↦ (univ : Finset (Fin name'.1.bits))

/-- All the bits of a set of coins. -/
def bitsOf (names : Finset CoinName) : Finset BitSlot :=
  names.sigma fun name' ↦ (univ : Finset (Fin name'.1.bits))

theorem mem_nameBits (name : CoinName) (slot : BitSlot) : slot ∈ nameBits name ↔ slot.1 = name := by
  simp only [nameBits, Finset.mem_sigma, Finset.mem_singleton, Finset.mem_univ, and_true]

theorem mem_bitsOf (names : Finset CoinName) (slot : BitSlot) :
    slot ∈ bitsOf names ↔ slot.1 ∈ names := by
  simp only [bitsOf, Finset.mem_sigma, Finset.mem_univ, and_true]

theorem nameBits_subset_bitsOf {name : CoinName} {names : Finset CoinName} (h : name ∈ names) :
    nameBits name ⊆ bitsOf names := fun slot hslot ↦ by
  rw [mem_bitsOf]
  rw [mem_nameBits] at hslot
  exact hslot ▸ h

theorem bitsOf_mono {names names' : Finset CoinName} (h : names ⊆ names') :
    bitsOf names ⊆ bitsOf names' := fun slot hslot ↦ by
  rw [mem_bitsOf] at hslot ⊢
  exact h hslot

theorem bitsOf_union (names names' : Finset CoinName) :
    bitsOf (names ∪ names') = bitsOf names ∪ bitsOf names' := by
  ext slot
  simp only [mem_bitsOf, Finset.mem_union]

theorem bitsOf_singleton (name : CoinName) : bitsOf {name} = nameBits name := rfl

theorem bitsOf_empty : bitsOf ∅ = ∅ := rfl

theorem card_nameBits (name : CoinName) : (nameBits name).card = name.1.bits := by
  simp only [nameBits, Finset.card_sigma, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin]

/-! ## Agreement on bit slots -/

/-- **Agreement on a set of bit slots**: the coins agree bit by bit on it. -/
def AgreeBits (disclosed : Finset BitSlot) (coins coins' : Coins) : Prop :=
  AgreeOn disclosed (coinBit coins) (coinBit coins')

theorem agreeBits_iff (disclosed : Finset BitSlot) (coins coins' : Coins) :
    AgreeBits disclosed coins coins' ↔
      ∀ slot ∈ disclosed, coinBit coins slot = coinBit coins' slot :=
  Iff.rfl

theorem AgreeBits.mono {disclosed disclosed' : Finset BitSlot} {coins coins' : Coins}
    (h : AgreeBits disclosed' coins coins') (hsub : disclosed ⊆ disclosed') :
    AgreeBits disclosed coins coins' :=
  fun slot hslot ↦ h slot (hsub hslot)

theorem AgreeBits.symm {disclosed : Finset BitSlot} {coins coins' : Coins}
    (h : AgreeBits disclosed coins coins') : AgreeBits disclosed coins' coins :=
  AgreeOn.symm h

theorem agreeBits_refl (disclosed : Finset BitSlot) (coins : Coins) :
    AgreeBits disclosed coins coins :=
  agreeOn_refl _ _

theorem AgreeBits.union {disclosed disclosed' : Finset BitSlot} {coins coins' : Coins}
    (h : AgreeBits disclosed coins coins') (h' : AgreeBits disclosed' coins coins') :
    AgreeBits (disclosed ∪ disclosed') coins coins' := fun slot hslot ↦ by
  rcases Finset.mem_union.1 hslot with hs | hs
  · exact h slot hs
  · exact h' slot hs

/-- **A coin all of whose bits are agreed on is agreed on.** -/
theorem coin_eq_of_agreeBits {disclosed : Finset BitSlot} {coins coins' : Coins}
    (h : AgreeBits disclosed coins coins') {name : CoinName} (hname : nameBits name ⊆ disclosed) :
    coins name = coins' name := by
  refine name.1.bitOf_injective (funext fun i ↦ ?_)
  exact h ⟨name, i⟩ (hname ((mem_nameBits name ⟨name, i⟩).2 rfl))

/-- Agreement on all the bits of a set of coins is agreement on the coins. -/
theorem agreeOn_of_agreeBits {disclosed : Finset BitSlot} {coins coins' : Coins}
    (h : AgreeBits disclosed coins coins') {names : Finset CoinName}
    (hnames : bitsOf names ⊆ disclosed) : AgreeOn names coins coins' :=
  fun _ hname ↦ coin_eq_of_agreeBits h ((nameBits_subset_bitsOf hname).trans hnames)

theorem agreeBits_bitsOf_of_agreeOn {names : Finset CoinName} {coins coins' : Coins}
    (h : AgreeOn names coins coins') : AgreeBits (bitsOf names) coins coins' :=
  fun slot hslot ↦ by
    rw [mem_bitsOf] at hslot
    simp only [coinBit, h slot.1 hslot]

theorem agreeBits_bitsOf_iff (names : Finset CoinName) (coins coins' : Coins) :
    AgreeBits (bitsOf names) coins coins' ↔ AgreeOn names coins coins' :=
  ⟨fun h ↦ agreeOn_of_agreeBits h Finset.Subset.rfl, agreeBits_bitsOf_of_agreeOn⟩

/-! ## The windows of a seed derivation -/

/-- The bit slot of bit `t` of a seed derivation's squeeze: round `t / rateBits` of its rate
coins at bit `t % rateBits`. -/
def squeezeSlot (domain : KeygenDomain) (t : ℕ) (ht : t / rateBits < maxRounds) : BitSlot :=
  ⟨⟨.rateKey, (keygenDomainFields domain, ⟨t / rateBits, ht⟩, firstOccurrence)⟩,
    ⟨t % rateBits, Nat.mod_lt _ (by decide)⟩⟩

theorem zero_div_rateBits_lt_maxRounds : 0 / rateBits < maxRounds := by
  rw [Nat.zero_div]
  exact lt_of_lt_of_le (by norm_num) six_le_maxRounds

/-- The bit slot of bit `t` of a squeeze, the slot of bit `0` beyond the rounds. -/
def squeezeSlotD (domain : KeygenDomain) (t : ℕ) : BitSlot :=
  if ht : t / rateBits < maxRounds then squeezeSlot domain t ht
  else squeezeSlot domain 0 zero_div_rateBits_lt_maxRounds

theorem squeezeSlotD_of_lt (domain : KeygenDomain) {t : ℕ} (ht : t / rateBits < maxRounds) :
    squeezeSlotD domain t = squeezeSlot domain t ht := by
  unfold squeezeSlotD
  rw [dite_eq_left ht]

theorem squeezeSlot_injective (domain : KeygenDomain) {t t' : ℕ} {ht : t / rateBits < maxRounds}
    {ht' : t' / rateBits < maxRounds} (h : squeezeSlot domain t ht = squeezeSlot domain t' ht') :
    t = t' := by
  have hdiv := congrArg (fun slot : BitSlot ↦ (slot.1.2.2.1 : ℕ)) h
  have hmod := congrArg (fun slot : BitSlot ↦ (slot.2 : ℕ)) h
  simp only [squeezeSlot] at hdiv hmod
  rw [← Nat.div_add_mod t rateBits, ← Nat.div_add_mod t' rateBits, hdiv, hmod]

/-- **The window of a secret of a seed derivation**: the bit slots of bits `digestBits · i` to
`digestBits · (i + 1) - 1` of its squeeze. -/
def windowBits (domain : KeygenDomain) (i : ℕ) : Finset BitSlot :=
  (Finset.Ico (digestBits * i) (digestBits * (i + 1))).image (squeezeSlotD domain)

theorem squeezeSlot_mem_windowBits (domain : KeygenDomain) (i : ℕ) {t : ℕ}
    (ht : t / rateBits < maxRounds) (hlow : digestBits * i ≤ t)
    (hhigh : t < digestBits * (i + 1)) : squeezeSlot domain t ht ∈ windowBits domain i :=
  Finset.mem_image.2 ⟨t, Finset.mem_Ico.2 ⟨hlow, hhigh⟩, squeezeSlotD_of_lt domain ht⟩

/-- **A window has `digestBits` bit slots** when its bits lie within the rounds. -/
theorem card_windowBits (domain : KeygenDomain) (i : ℕ)
    (hi : digestBits * (i + 1) ≤ rateBits * maxRounds) :
    (windowBits domain i).card = digestBits := by
  unfold windowBits
  rw [Finset.card_image_of_injOn, Nat.card_Ico]
  · rw [Nat.mul_succ, Nat.add_sub_cancel_left]
  · intro t ht t' ht' h
    have hlt : ∀ s ∈ Finset.Ico (digestBits * i) (digestBits * (i + 1)),
        s / rateBits < maxRounds := fun s hs ↦ by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      exact lt_of_lt_of_le (Finset.mem_Ico.1 hs).2 (hi.trans_eq (Nat.mul_comm _ _))
    rw [squeezeSlotD_of_lt domain (hlt t ht), squeezeSlotD_of_lt domain (hlt t' ht')] at h
    exact squeezeSlot_injective domain h

/-- **A secret of a seed derivation under the ideal answers is read off its window alone**:
coins agreeing on the window give the same secret (the bits beyond the read are `0` at any
coins). -/
theorem secretOf_eq_of_agreeBits (seed : MasterSeed) {coins coins' : Coins} (read : ShakeRead)
    (domain : KeygenDomain) (i : ℕ) (h : AgreeBits (windowBits domain i) coins coins') :
    secretOf i ((coinSeeded seed coins).secrets read domain) =
      secretOf i ((coinSeeded seed coins').secrets read domain) := by
  have hrounds : read.blocks ≤ maxRounds := by
    have h₁ := ShakeRead.blocks_le read
    have h₂ : derivationBlocks ≤ keygenRoundBound := by
      unfold keygenRoundBound
      omega
    unfold maxRounds honestRoundBound
    omega
  have hbytes : read.bytes ≤ 136 * read.blocks := by
    unfold ShakeRead.blocks
    omega
  simp only [SeededHashes.secrets, shakeValue_coinSeeded, length_blocks_keygenHashInput]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [secretOf, secretOf, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  by_cases hk' : digestBits * i + k < shakeOutputBits
  · rw [getLsbD_squeezeStates _ _ _ _ hk', getLsbD_squeezeStates _ _ _ _ hk']
    by_cases ht : digestBits * i + k < 8 * read.bytes
    · have hdiv : (digestBits * i + k) / rateBits < read.blocks := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        change _ < read.blocks * 1088
        omega
      have hcount : (digestBits * i + k) / rateBits < 1 + (read.blocks - 1) := by
        have := Nat.succ_pos ((read.bytes - 1) / 136)
        unfold ShakeRead.blocks at hdiv ⊢
        omega
      have hmax : (digestBits * i + k) / rateBits < maxRounds := hdiv.trans_le hrounds
      simp only [Nat.sub_self, Nat.zero_add, getD_idealStates, hcount, ite_true,
        idealState_fst_of_lt _ _ hmax]
      unfold coinIndexOf
      rw [slotFields_keygenHashInput, slotFields_keygenHashInput, occurrenceOf_keygenHashInput,
        occurrenceOf_keygenHashInput]
      have hagree := h _ (squeezeSlot_mem_windowBits domain i hmax (Nat.le_add_right _ _)
        (by rw [Nat.mul_succ]; omega))
      change (decide (k < digestBits) && decide (digestBits * i + k < 8 * read.bytes ∧
          coinBit coins (squeezeSlot domain (digestBits * i + k) hmax) = 1)) =
        (decide (k < digestBits) && decide (digestBits * i + k < 8 * read.bytes ∧
          coinBit coins' (squeezeSlot domain (digestBits * i + k) hmax) = 1))
      rw [hagree]
    · simp only [ht, false_and, decide_false, Bool.and_false]
  · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hk'),
      BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hk')]

end leanSphincs.Quantum

end
