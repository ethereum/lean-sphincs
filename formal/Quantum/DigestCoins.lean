module

public import Quantum.DigestExchange
public import Quantum.CoinTable
public import Quantum.IndexUniqueness

@[expose] public section

/-!
# The digest coins of the signer's walks

Slice S5 of `quantum-security/qrpm-design.md` (§3.5, the event `CoverageHit`), route (a) of
`quantum-security/OPEN-DECISIONS.md` §2, "The other cases of a win" (decided 2026-12-15): the
signer's walk digests become coins, so that the landings of all signatures, and with them the
covered landings, are a function of the coins fixed in advance.

The digest input `R ‖ P ‖ root ‖ M'` is `132` bytes, one block of the rate, so a walk attempt
is one round of the sponge and its hash output is the first `256` bits of the rate leaving that
round. The attempt `j` of the `i`-th signature gets the coin slot `walkSlot i j`: the address
fields of type `255` (no tweakable hash of the scheme has it) with key pair `i` and `word2` `j`,
round and occurrence `0`. Its rate coin is the attempt's rate (`walkSlotsOf`).

* `equalFibers_restrict`: restricting a uniform dependent function to an injective family of
  coordinates is uniform (equal fibers).
* `digestSlot_injective`: the slots of distinct attempts are distinct, for at most `2^32`
  signatures (`digestAttemptLimit = 2^32`).
* `mean_price_walkSlotsOf_le`: over uniform coins, the mean price of the disclosures of the
  walks on the attempts' rate coins is at most the coverage probability
  (`mean_price_streamOf_le`, `Quantum/DigestExchange.lean`).

**Status.** Counts coins; the game that programs these coins is a later part. No security
theorem is proved here.
-/

open Finset

namespace leanSphincs.Quantum

/-! ## Restricting to coordinates -/

section restrict

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- **Restricting to an injective family of coordinates has equal fibers**: every restriction is
the restriction of as many functions as there are values off the family. -/
theorem equalFibers_restrict (e : J → ι) (he : Function.Injective e) :
    EqualFibers (fun x : (∀ i, β i) ↦ fun j ↦ x (e j))
      (Fintype.card (∀ i : {i // i ∉ Set.range e}, β i)) := by
  classical
  let E := Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) β
  let F : (∀ i : {i // i ∈ Set.range e}, β i) ≃ ∀ j, β (e j) :=
    Equiv.piCongrLeft' (fun i : {i // i ∈ Set.range e} ↦ β i) (Equiv.ofInjective e he).symm
  have h : (fun x : (∀ i, β i) ↦ fun j ↦ x (e j)) =
      Prod.fst ∘ (E.trans (Equiv.prodCongr F (Equiv.refl _))) := by
    funext x j
    rfl
  rw [h]
  exact (equalFibers_prodFst _ _).equiv_comp _

end restrict

/-! ## The digest slots -/

section slots

variable [Params]

/-- **The address fields of a walk attempt**: type `255`, key pair the signature, `word2` the
attempt. -/
def walkFields (i : Fin signatureLimit) (j : Fin digestAttemptLimit) : TweakFields :=
  ⟨0, 0, BitVec.ofNat 8 255, BitVec.ofNat 32 i, BitVec.ofNat 32 j, 0⟩

theorem zero_lt_maxVisits : 0 < maxVisits := by
  unfold maxVisits
  omega

/-- **The coin slot of a walk attempt**: its address fields, round and occurrence `0`. -/
def walkSlot (i : Fin signatureLimit) (j : Fin digestAttemptLimit) : CoinSlot :=
  (walkFields i j, ⟨0, zero_lt_maxRounds⟩, ⟨0, zero_lt_maxVisits⟩)

/-- The rate coin of a walk attempt, as a coin index. -/
def walkRateIndex (label : AttemptLabel) : Σ kind, CoinIndex kind :=
  ⟨.rateKey, walkSlot label.1 label.2⟩

/-- **The slots of distinct attempts are distinct**, for at most `2^32` signatures. -/
theorem walkRateIndex_injective (hlimit : signatureLimit ≤ 2 ^ 32) :
    Function.Injective walkRateIndex := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [walkRateIndex, walkSlot, walkFields, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq,
    TweakFields.mk.injEq, true_and, and_true] at h
  obtain ⟨hi, hj⟩ := h
  have hi' : (i : ℕ) = i' := by
    have := congrArg BitVec.toNat hi
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have hj' : (j : ℕ) = j' := by
    have hlt : digestAttemptLimit = 2 ^ 32 := rfl
    have := congrArg BitVec.toNat hj
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    exact this
  rw [Fin.ext hi', Fin.ext hj']

/-- **The attempts' rates**: the rate coins at the attempts' slots. -/
def walkSlotsOf (coins : Coins) : DigestSlots := fun label ↦ coins (walkRateIndex label)

/-- **The attempts' rates of uniform coins are uniform.** -/
theorem equalFibers_walkSlotsOf (hlimit : signatureLimit ≤ 2 ^ 32) :
    EqualFibers walkSlotsOf (Fintype.card
      (∀ i : {i // i ∉ Set.range walkRateIndex}, SpongeKind.Val i.1.1)) :=
  equalFibers_restrict (β := fun index : Σ kind, CoinIndex kind ↦ SpongeKind.Val index.1)
    walkRateIndex (walkRateIndex_injective hlimit)

/-- **The mean price of the walks on the attempts' rate coins**: over uniform coins, the mean
price of the disclosures of the walks of all signatures is at most the coverage probability. -/
theorem mean_price_walkSlotsOf_le (hlimit : signatureLimit ≤ 2 ^ 32) :
    (∑ coins : Coins, price (keptDisclosures (disclosedSome fun i ↦
        walkValue attemptLanding (streamOf (walkSlotsOf coins) i)))) / Fintype.card Coins ≤
      coverageProbability :=
  mean_comp_le_of_equalFibers (equalFibers_walkSlotsOf hlimit) Fintype.card_pos
    (fun dslots ↦ price (keptDisclosures (disclosedSome fun i ↦
      walkValue attemptLanding (streamOf dslots i)))) mean_price_streamOf_le

end slots

end leanSphincs.Quantum

end
