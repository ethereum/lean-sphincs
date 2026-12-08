module

public import Quantum.ComputationFraction
public import Quantum.HonestQueries

@[expose] public section

/-!
# Key generation's rounds against the chains

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 8. The count of
`Quantum/ComputationFraction.lean` is instantiated by key generation: the tables at which key
generation has a Keccak-256 round at a hidden position of the seed stage, or which are outside
the good set of the seed stage, are at most an `n'² / 2^511` fraction, and on the other tables
every query of key generation is good, so that its public evaluation is the honest one.

* **The first block of a call** (`firstBlock`, `getD_blocks_zero`): the padded input when it
  fits one block, its first `rate` bytes otherwise. The address fields are read off it
  (`fieldsOfBytes_firstBlock_tweakable`, `fieldsOfBytes_stagedCell`), and a tweakable hash's
  type byte is none of the derivations' (`hashDomainFields_ne_keygenDomainFields`), so **no
  first block of a tweakable hash is a staged cell**, at any parameter and seed
  (`firstBlock_tweakable_ne_stagedCell`). A digest or randomizer call fits one block and is
  longer than a derivation input, so its padded block differs from a staged cell at the
  position of its padding byte (`blockBits_padBlock_ne_of_length_lt`). Every shaped Keccak-256
  call's first block is no staged cell (`firstBlock_ne_stagedCell_of_queryShape`).
* **Key generation** (`keygenOf`, one computation per seed): its first blocks are no staged
  cells (`noStagedFirstBlockAt_keygen`), its rounds are at most `keygenRounds`, the maximum over
  the tables (a number to be computed from the parameters; `boundedComputations_keygen`);
  **`fraction_badTable_keygen`**: the bad fraction is at most `n'² / 2^511`,
  `n' = chainSteps + keygenRounds`.
* **On the other tables every query of key generation is good** (`goodQuery_keygen`: the key
  derivation is the honest one, every other query is shaped and its Keccak-256 rounds avoid the
  hidden positions), so **key generation evaluates publicly to the honest keys**
  (`publicRun_keygen_of_not_badTable`).

**Status.** This file states no security bound: it counts tables and transfers key generation.
The number `keygenRounds` is not yet computed from the parameters. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset OracleComp OracleSpec
open scoped ENNReal
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock padLast)

namespace leanSphincs.Quantum

variable [Params]

/-! ## The first block of a call -/

/-- **The first block of a hash input**: the padded input when it fits one block, its first
`rate` bytes otherwise. -/
def firstBlock (first : UInt8) (input : List UInt8) : List UInt8 :=
  if input.length < rate then padBlock first input else input.take rate

theorem length_firstBlock (first : UInt8) (input : List UInt8) :
    (firstBlock first input).length = rate := by
  rw [firstBlock]
  split_ifs with h
  · exact length_padBlock first input h
  · rw [List.length_take]
    exact Nat.min_eq_left (not_lt.1 h)

theorem getD_blocks_zero (first : UInt8) (input : List UInt8) :
    (blocks first input).getD 0 0 = blockBits (firstBlock first input) := by
  rw [firstBlock]
  split_ifs with h
  · rw [blocks_of_lt first input h, List.getD_cons_zero]
  · obtain ⟨block, rest, hblocks⟩ := blocks_of_le first input (not_lt.1 h)
    rw [hblocks, List.getD_cons_zero]

/-- The address fields read off the first block of a tweakable hash. -/
theorem fieldsOfBytes_firstBlock_tweakable (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    fieldsOfBytes ((firstBlock padFirst (tweakableHashInput parameter domain payload)).drop
      hashBytes) = hashDomainFields domain := by
  have hbytes := hashBytes_eq
  have hrate : rate = 136 := rfl
  rw [firstBlock]
  split_ifs with h
  · rw [padBlock_eq_append _ _ h, tweakableHashInput, tweakBytes]
    simp only [List.append_assoc]
    rw [List.drop_left' (length_bytesLE_parameter parameter), fieldsOfBytes_fieldBytes]
  · rw [List.drop_take, tweakableHashInput, tweakBytes]
    simp only [List.append_assoc]
    rw [List.drop_left' (length_bytesLE_parameter parameter), List.take_append,
      List.take_of_length_le (by rw [fieldBytes_length]; omega), fieldsOfBytes_fieldBytes]

/-- The address fields read off a staged cell. -/
theorem fieldsOfBytes_stagedCell (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    fieldsOfBytes ((padBlock (slotPadding (.keygen domain))
      (keygenHashInput (stagedParameter parameter domain) domain seed)).drop hashBytes) =
      keygenDomainFields domain := by
  have hbytes := hashBytes_eq
  have hrate : rate = 136 := rfl
  rw [padBlock_eq_append _ _ (by rw [length_keygenHashInput]; omega), keygenHashInput]
  simp only [List.append_assoc]
  rw [List.drop_left' (length_bytesLE_parameter _), fieldsOfBytes_fieldBytes]

/-- The type byte of a derivation address is one of the derivation types. -/
theorem type_keygenDomainFields_mem (domain : KeygenDomain) :
    (keygenDomainFields domain).type.toNat = 5 ∨ (keygenDomainFields domain).type.toNat = 6 ∨
      (keygenDomainFields domain).type.toNat = 8 ∨ (keygenDomainFields domain).type.toNat = 9 := by
  cases domain <;> simp [keygenDomainFields, toNat_type_treeFields, toNat_type_instanceFields,
    toNat_type_globalFields]

/-- **A tweakable hash's address is no derivation's**: their type bytes differ. -/
theorem hashDomainFields_ne_keygenDomainFields (domain : HashDomain) (domain' : KeygenDomain) :
    hashDomainFields domain ≠ keygenDomainFields domain' := by
  intro h
  obtain ⟨h5, h6, h8, h9⟩ := type_hashDomainFields_ne domain
  rw [h] at h5 h6 h8 h9
  rcases type_keygenDomainFields_mem domain' with hm | hm | hm | hm <;> omega

/-- **No first block of a tweakable hash is a staged cell**, at any parameters and seed. -/
theorem firstBlock_tweakable_ne_stagedCell (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (parameter' : PublicParameter) (domain' : KeygenDomain)
    (seed' : MasterSeed) :
    (blocks padFirst (tweakableHashInput parameter domain payload)).getD 0 0 ≠
      stagedCell parameter' domain' seed' := by
  intro h
  have hbytes := hashBytes_eq
  have hrate : rate = 136 := rfl
  rw [getD_blocks_zero, stagedCell, derivationCell] at h
  have hlist := blockBits_injective_of_length (length_firstBlock _ _)
    (length_padBlock _ _ (by rw [length_keygenHashInput]; omega)) h
  have hfields : fieldsOfBytes
      ((firstBlock padFirst (tweakableHashInput parameter domain payload)).drop hashBytes) =
      fieldsOfBytes ((padBlock (slotPadding (.keygen domain'))
        (keygenHashInput (stagedParameter parameter' domain') domain' seed')).drop hashBytes) := by
    rw [hlist]
  rw [fieldsOfBytes_firstBlock_tweakable, fieldsOfBytes_stagedCell] at hfields
  exact hashDomainFields_ne_keygenDomainFields domain domain' hfields

/-- **The padded blocks of inputs of different lengths differ**, at the position of the longer
input's padding byte, when that is not the last byte of the block. -/
theorem blockBits_padBlock_ne_of_length_lt {first first' : UInt8} (hfirst : first' ≠ 0)
    {input input' : List UInt8} (hlt : input.length < input'.length) (hrate : input'.length < rate)
    (hlast : input'.length ≠ rate - 1) :
    blockBits (padBlock first' input') ≠ blockBits (padBlock first input) := by
  intro h
  have hlist := blockBits_injective_of_length (length_padBlock _ _ hrate)
    (length_padBlock _ _ (hlt.trans hrate)) h
  have h1 := padShaped_padBlock first' input' hrate input'.length hrate le_rfl
  have h2 := padShaped_padBlock first input (hlt.trans hrate) input'.length hrate hlt.le
  rw [hlist] at h1
  rw [h1, padByte, padByte, ite_eq_left rfl, ite_eq_right hlt.ne', ite_eq_right hlast,
    UInt8.xor_zero, UInt8.xor_zero] at h2
  exact hfirst h2

/-- No first block of a digest call is a staged cell. -/
theorem firstBlock_digest_ne_stagedCell (parameter : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) (parameter' : PublicParameter)
    (domain' : KeygenDomain) (seed' : MasterSeed) :
    (blocks padFirst (messageDigestInput parameter root message randomness)).getD 0 0 ≠
      stagedCell parameter' domain' seed' := by
  have hbytes := hashBytes_eq
  have hrate : rate = 136 := rfl
  have hlen := length_messageDigestInput parameter root message randomness
  have hlen' := length_keygenHashInput (stagedParameter parameter' domain') domain' seed'
  rw [getD_blocks_zero, firstBlock, ite_eq_left (by omega), stagedCell, derivationCell]
  exact blockBits_padBlock_ne_of_length_lt padFirst_ne_zero (by omega) (by omega) (by omega)

/-- No first block of a randomizer call is a staged cell. -/
theorem firstBlock_randomizer_ne_stagedCell (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) (parameter' : PublicParameter) (domain' : KeygenDomain)
    (seed' : MasterSeed) :
    (blocks padFirst (randomizerHashInput prf parameter message)).getD 0 0 ≠
      stagedCell parameter' domain' seed' := by
  have hbytes := hashBytes_eq
  have hrate : rate = 136 := rfl
  have hlen := length_randomizerHashInput prf parameter message
  have hlen' := length_keygenHashInput (stagedParameter parameter' domain') domain' seed'
  rw [getD_blocks_zero, firstBlock, ite_eq_left (by omega), stagedCell, derivationCell]
  exact blockBits_padBlock_ne_of_length_lt padFirst_ne_zero (by omega) (by omega) (by omega)

/-- **Every shaped Keccak-256 call's first block is no staged cell.** -/
theorem firstBlock_ne_stagedCell_of_queryShape {parameter : PublicParameter} {seed : MasterSeed}
    {prf : HashOutput} {m : Finset Message} {input : HashInput}
    (h : QueryShape parameter seed prf m (.inl input)) (parameter' : PublicParameter)
    (domain' : KeygenDomain) (seed' : MasterSeed) :
    (blocks padFirst input).getD 0 0 ≠ stagedCell parameter' domain' seed' := by
  cases h with
  | tweakable domain payload _ =>
    exact firstBlock_tweakable_ne_stagedCell parameter domain payload parameter' domain' seed'
  | digest root message randomness =>
    exact firstBlock_digest_ne_stagedCell parameter root message randomness parameter' domain'
      seed'
  | randomizer message _ =>
    exact firstBlock_randomizer_ne_stagedCell prf parameter message parameter' domain' seed'

/-! ## Key generation -/

/-- **Key generation from the seed**, as a family of computations. -/
def keygenOf (seed : MasterSeed) : OracleComp SchemeHashSpec (PublicKey × Seeded.SecretKey) :=
  Seeded.keygenFromSeed seed

/-- The hashes of a table are the sponges over its permutation. -/
theorem hashes_decomposedTable (θ : SlottedTable) :
    (decomposedTable θ.1).hashes = viewHashes (spongePerm θ.1.1 θ.1.2.1) :=
  (decomposedTable θ.1).hashes_eq

/-- **Key generation's first blocks are no staged cells.** -/
theorem noStagedFirstBlockAt_keygen (θ : SlottedTable) :
    NoStagedFirstBlockAt θ (keygenOf θ.1.2.2) := by
  intro input hquery domain
  rw [← hashes_decomposedTable] at hquery
  have hshape := SeededHashes.shaped_keygenFromSeed_of_ne (decomposedTable θ.1).toSeededHashes
    ∅ hquery Sum.inl_ne_inr
  exact firstBlock_ne_stagedCell_of_queryShape hshape _ _ _

section sup

variable {ι : Type} [Fintype ι]

theorem le_sup_univ (f : ι → ℕ) (i : ι) : f i ≤ univ.sup f :=
  Finset.le_sup (mem_univ i)

end sup

/-- **The number of rounds of key generation**: its maximum over the tables. -/
noncomputable def keygenRounds : ℕ :=
  univ.sup fun θ : SlottedTable ↦
    (roundsList (spongePerm θ.1.1 θ.1.2.1) (keygenOf θ.1.2.2)).length

theorem boundedComputations_keygen : BoundedComputations keygenOf keygenRounds :=
  ⟨noStagedFirstBlockAt_keygen, fun θ ↦ by
    rw [keygenRounds]
    exact le_sup_univ (fun θ : SlottedTable ↦
      (roundsList (spongePerm θ.1.1 θ.1.2.1) (keygenOf θ.1.2.2)).length) θ⟩

/-- **The bad fraction of key generation at Keccak's sizes**: the tables outside the good set of
the seed stage or with a Keccak-256 round of key generation at a hidden position are at most an
`n'² / 2^511` fraction, `n' = chainSteps + keygenRounds ≤ 2^1599`. -/
theorem fraction_badTable_keygen (hn : chainSteps + keygenRounds ≤ 2 ^ 1599) :
    (#(univ.filter (BadTable keygenOf)) : ℝ≥0∞) / Fintype.card SlottedTable ≤
      ((chainSteps + keygenRounds) * (chainSteps + keygenRounds) : ℕ) / 2 ^ 511 :=
  fraction_badTable_keccak keygenOf boundedComputations_keygen hn

/-- **On a table that is not bad, every query of key generation is good**: the key derivation
is the honest one, every other query is shaped and its Keccak-256 rounds avoid the hidden
positions. -/
theorem goodQuery_keygen (θ : SlottedTable) (hθ : ¬ BadTable keygenOf θ) :
    ∀ t ∈ queries (decomposedTable θ.1).hashes
      (Seeded.keygenFromSeed θ.1.2.2 : OracleComp SchemeHashSpec _), GoodQuery θ t := by
  rw [BadTable, not_or, not_not] at hθ
  obtain ⟨-, hbad⟩ := hθ
  intro t ht
  by_cases hkeys : t = .inr (keygenHashInput keyTag .keys θ.1.2.2, .keys)
  · subst hkeys
    exact goodQuery_derivation θ .keys reachable_keys .keys fun _ ↦ rfl
  · have hshape := SeededHashes.shaped_keygenFromSeed_of_ne (decomposedTable θ.1).toSeededHashes
      ∅ ht hkeys
    refine goodQuery_of_queryShape θ hshape fun input hinput capacity hcapacity ↦ ?_
    by_contra hhidden
    refine hbad ⟨input, ?_, capacity, hcapacity, hhidden⟩
    rw [← hashes_decomposedTable, ← hinput]
    exact ht

/-- **Key generation evaluates publicly to the honest keys** on a table that is not bad. -/
theorem publicRun_keygen_of_not_badTable (θ : SlottedTable) (hθ : ¬ BadTable keygenOf θ) :
    publicRun (seedReparam θ).1 (Seeded.keygenFromSeed θ.1.2.2 : OracleComp SchemeHashSpec _) =
      ((decomposedTable θ.1).publicKey, (decomposedTable θ.1).secretKey) :=
  publicRun_keygenFromSeed (not_not.1 (not_or.1 hθ).1) (goodQuery_keygen θ hθ)

end leanSphincs.Quantum
