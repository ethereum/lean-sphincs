module

public import Quantum.HonestSources
public import Quantum.DigestLazyEvents

@[expose] public section

/-!
# The rounds of the honest calls and the digest-shaped blocks

Slice S6 of `quantum-security/qrpm-design.md` (§3.4, §7.5), part 8. The count of the digest
entries (`Quantum/DigestEntryCount.lean`) is an exploration argument; this file is its
deterministic part: what a digest-shaped round of an honest Keccak-256 call says about the honest
values, and when two honest calls can share a round.

* **The rounds by index.** `roundFrom φ state blocks k`, the `k`-th state entering the
  permutation while absorbing `blocks` from `state` (`getElem?_absorbInputs`,
  `mem_absorbInputs_iff`); `absorbFrom_eq_apply_roundFrom`: the sponge's output is the image of
  the last round.
* **Shared rounds.** `Collides φ R`: a round of `R` whose image has capacity `0`, or two distinct
  rounds of `R` whose images share a capacity. `collides_or_prefix_of_roundFrom_eq`: when two
  block lists share a round at indices `k` and `j`, the rounds collide or `k = j` and the lists
  agree up to index `k`; in particular their first blocks agree.
* **The digest-shaped blocks.** A digest-shaped block (`DigestShaped`) is the padded block of a
  132-byte digest input, whose bytes `58 .. 75` and `76 .. 93` are two fixed segments of the
  message context (`contextBytes₁`, `contextBytes₂`, distinct). `not_digestShaped_padBlock_short`:
  the padded block of a short honest input is not digest-shaped (its padding sits elsewhere);
  **`digests_of_digestShaped_take`**: when the first block of a long honest input is
  digest-shaped, the second and third digests of its payload are the two context segments.
* **Shared first blocks.** `eq_of_long_first_block_eq`: two long honest inputs sharing their
  first block are equal; `not_long_short_first_block_eq`: a long and a short honest input never
  share a first block (their address types differ); `honest_shake_first_block`: the first block
  of an honest SHAKE256 call is a staged cell.
* **The honest calls.** `keccak_cases_honestCallsOf`, `shake_cases_honestCallsOf`: every
  Keccak-256 query of the honest calls is a short honest input or the honest input of a long
  domain whose payload digests the honest calls answer; every SHAKE256 query is a seed derivation
  at a staged parameter.

**Status.** This file states no security bound; it is deterministic bookkeeping of the honest
party.
-/

open Finset OracleComp OracleSpec
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

namespace leanSphincs.Quantum

/-! ## The rounds by index -/

section rounds

variable {Rate Capacity : Type} [AddCommGroup Rate] [AddCommGroup Capacity]
  (φ : Equiv.Perm (Rate × Capacity))

/-- **The `k`-th round** of absorbing `blocks` from `state`: the state entering the permutation
at block `k`, `0` beyond the blocks. -/
def roundFrom (state : Rate × Capacity) (blocks : List Rate) : ℕ → Rate × Capacity
  | 0 => (state.1 + blocks.getD 0 0, state.2)
  | k + 1 =>
    ((φ (roundFrom state blocks k)).1 + blocks.getD (k + 1) 0, (φ (roundFrom state blocks k)).2)

theorem roundFrom_cons_succ (state : Rate × Capacity) (block : Rate) (rest : List Rate) :
    ∀ k, roundFrom φ state (block :: rest) (k + 1) = roundFrom φ (absorbStep φ state block) rest k
  | 0 => by
    simp only [roundFrom, List.getD_cons_zero, List.getD_cons_succ, absorbStep]
  | k + 1 => by
    rw [roundFrom, roundFrom_cons_succ state block rest k, List.getD_cons_succ]
    rfl

theorem absorbInputs_length :
    ∀ (state : Rate × Capacity) (blocks : List Rate),
      (absorbInputs φ state blocks).length = blocks.length
  | _, [] => rfl
  | state, block :: rest => by
    rw [absorbInputs_cons, List.length_cons, List.length_cons, absorbInputs_length]

theorem getElem?_absorbInputs :
    ∀ (state : Rate × Capacity) (blocks : List Rate) (k : ℕ), k < blocks.length →
      (absorbInputs φ state blocks)[k]? = some (roundFrom φ state blocks k)
  | _, [], _, hk => absurd hk (Nat.not_lt_zero _)
  | state, block :: rest, 0, _ => by
    rw [absorbInputs_cons, List.getElem?_cons_zero]
    rfl
  | state, block :: rest, k + 1, hk => by
    rw [absorbInputs_cons, List.getElem?_cons_succ,
      getElem?_absorbInputs _ rest k (by rw [List.length_cons] at hk; omega), roundFrom_cons_succ]

theorem roundFrom_mem_absorbInputs (state : Rate × Capacity) (blocks : List Rate) {k : ℕ}
    (hk : k < blocks.length) : roundFrom φ state blocks k ∈ absorbInputs φ state blocks :=
  List.mem_of_getElem? (getElem?_absorbInputs φ state blocks k hk)

theorem mem_absorbInputs_iff (state : Rate × Capacity) (blocks : List Rate) {y : Rate × Capacity} :
    y ∈ absorbInputs φ state blocks ↔ ∃ k < blocks.length, y = roundFrom φ state blocks k := by
  constructor
  · intro h
    obtain ⟨k, hk, hy⟩ := List.mem_iff_getElem.1 h
    rw [absorbInputs_length] at hk
    refine ⟨k, hk, ?_⟩
    have h' := getElem?_absorbInputs φ state blocks k hk
    rw [List.getElem?_eq_getElem (by rw [absorbInputs_length]; exact hk), hy] at h'
    exact Option.some_inj.1 h'
  · rintro ⟨k, hk, rfl⟩
    exact roundFrom_mem_absorbInputs φ state blocks hk

/-- **The sponge's state after absorbing is the image of the last round.** -/
theorem absorbFrom_eq_apply_roundFrom :
    ∀ (state : Rate × Capacity) (blocks : List Rate), blocks ≠ [] →
      absorbFrom φ state blocks = φ (roundFrom φ state blocks (blocks.length - 1))
  | _, [], h => absurd rfl h
  | state, [block], _ => by
    rw [absorbFrom_cons, absorbFrom_nil]
    rfl
  | state, block :: block' :: rest, _ => by
    rw [absorbFrom_cons, absorbFrom_eq_apply_roundFrom _ (block' :: rest) (List.cons_ne_nil _ _)]
    congr 1
    rw [← roundFrom_cons_succ]
    congr 1

/-! ## Shared rounds -/

/-- **A collision among rounds**: a round of `R` whose image has capacity `0`, or two distinct
rounds of `R` whose images share a capacity. -/
def Collides (R : Rate × Capacity → Prop) : Prop :=
  (∃ u, R u ∧ (φ u).2 = 0) ∨ ∃ u v, R u ∧ R v ∧ u ≠ v ∧ (φ u).2 = (φ v).2

theorem Collides.mono {R R' : Rate × Capacity → Prop} (h : ∀ u, R u → R' u)
    (hcollides : Collides φ R) : Collides φ R' := by
  rcases hcollides with ⟨u, hu, hzero⟩ | ⟨u, v, hu, hv, hne, heq⟩
  · exact Or.inl ⟨u, h u hu, hzero⟩
  · exact Or.inr ⟨u, v, h u hu, h v hv, hne, heq⟩

/-- **Two block lists sharing a round collide or agree up to it**: the rounds before the shared
one coincide one by one, else two distinct rounds share an output capacity or the shared round
starts one list while being the image of a round of the other. -/
theorem collides_or_prefix_of_roundFrom_eq (blocks blocks' : List Rate) :
    ∀ k j : ℕ, k < blocks.length → j < blocks'.length →
      roundFrom φ 0 blocks k = roundFrom φ 0 blocks' j →
      Collides φ (fun u ↦ u ∈ absorbInputs φ 0 blocks ∨ u ∈ absorbInputs φ 0 blocks') ∨
        (k = j ∧ ∀ l ≤ k, blocks.getD l 0 = blocks'.getD l 0)
  | 0, 0, _, _, h => by
    refine Or.inr ⟨rfl, fun l hl ↦ ?_⟩
    rw [Nat.le_zero.1 hl]
    have h' := congrArg Prod.fst h
    simp only [roundFrom, Prod.fst_zero, zero_add] at h'
    exact h'
  | 0, j + 1, _, hj, h =>
    Or.inl (Or.inl ⟨roundFrom φ 0 blocks' j,
      Or.inr (roundFrom_mem_absorbInputs φ 0 blocks' (by omega)), by
        have h' := congrArg Prod.snd h
        simp only [roundFrom, Prod.snd_zero] at h'
        exact h'.symm⟩)
  | k + 1, 0, hk, _, h =>
    Or.inl (Or.inl ⟨roundFrom φ 0 blocks k,
      Or.inl (roundFrom_mem_absorbInputs φ 0 blocks (by omega)), by
        have h' := congrArg Prod.snd h
        simp only [roundFrom, Prod.snd_zero] at h'
        exact h'⟩)
  | k + 1, j + 1, hk, hj, h => by
    have hcap : (φ (roundFrom φ 0 blocks k)).2 = (φ (roundFrom φ 0 blocks' j)).2 := by
      have h' := congrArg Prod.snd h
      simp only [roundFrom] at h'
      exact h'
    by_cases heq : roundFrom φ 0 blocks k = roundFrom φ 0 blocks' j
    · rcases collides_or_prefix_of_roundFrom_eq blocks blocks' k j (by omega) (by omega) heq with
        hcollides | ⟨rfl, hprefix⟩
      · exact Or.inl hcollides
      · refine Or.inr ⟨rfl, fun l hl ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le hl with hl | rfl
        · exact hprefix l (Nat.le_of_lt_succ hl)
        · have hfst := congrArg Prod.fst h
          simp only [roundFrom] at hfst
          rw [heq] at hfst
          exact add_left_cancel hfst
    · exact Or.inl (Or.inr ⟨roundFrom φ 0 blocks k, roundFrom φ 0 blocks' j,
        Or.inl (roundFrom_mem_absorbInputs φ 0 blocks (by omega)),
        Or.inr (roundFrom_mem_absorbInputs φ 0 blocks' (by omega)), heq, hcap⟩)

end rounds

variable [Params]

/-! ## The digest-shaped blocks -/

/-- Bytes `2 .. 19` of the message context: bytes `58 .. 75` of every digest input. -/
def contextBytes₁ : List UInt8 := (messageContext.drop 2).take 18

/-- Bytes `20 .. 37` of the message context: bytes `76 .. 93` of every digest input. -/
def contextBytes₂ : List UInt8 := (messageContext.drop 20).take 18

theorem contextBytes_ne : contextBytes₁ ≠ contextBytes₂ := by decide

theorem length_bytesLE_digest' (digest : Digest) : (bytesLE hashBytes digest).length = 18 := by
  rw [length_bytesLE_digest, hashBytes_eq]

theorem length_bytesLE_value (value : BitVec (8 * hashBytes)) :
    (bytesLE hashBytes value).length = 18 := by
  rw [bytesLE_length, hashBytes_eq]

theorem length_bytesLE_parameter' (parameter : PublicParameter) :
    (bytesLE hashBytes parameter).length = 18 := by
  rw [length_bytesLE_parameter, hashBytes_eq]

theorem length_bytesBE_randomness' (randomness : Randomness) :
    (bytesBE hashBytes randomness).length = 18 := by
  rw [length_bytesBE_randomness, hashBytes_eq]

theorem length_messageDigestInput' (parameter : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) :
    (messageDigestInput parameter root message randomness).length = 132 := by
  rw [length_messageDigestInput, hashBytes_eq]

/-- A segment of a list past three leading lists of known lengths. -/
theorem drop_append_append_append {α : Type} (a b c d : List α) {n : ℕ}
    (h : a.length + b.length + c.length ≤ n) :
    (a ++ b ++ c ++ d).drop n = d.drop (n - (a.length + b.length + c.length)) := by
  rw [List.append_assoc, List.append_assoc, List.drop_append, List.drop_of_length_le (by omega),
    List.nil_append, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
    List.drop_append, List.drop_of_length_le (by omega), List.nil_append]
  congr 1
  omega

/-- Bytes `58 .. 75` and `76 .. 93` of the padded block of a digest input are the two context
segments. -/
theorem segments_padBlock_messageDigestInput (parameter : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) :
    ((padBlock padFirst (messageDigestInput parameter root message randomness)).drop 58).take 18 =
        contextBytes₁ ∧
      ((padBlock padFirst (messageDigestInput parameter root message randomness)).drop 76).take 18 =
        contextBytes₂ := by
  have hpad : padBlock padFirst (messageDigestInput parameter root message randomness) =
      messageDigestInput parameter root message randomness ++ padTail padFirst 132 := by
    rw [padBlock_eq_append _ _ (length_messageDigestInput_lt _ _ _ _),
      length_messageDigestInput']
  rw [hpad, messageDigestInput, framedMessage]
  have hdrop : ∀ n, 54 ≤ n →
      (bytesBE hashBytes randomness ++ bytesLE hashBytes parameter ++ bytesLE hashBytes root ++
        ([0, 40] ++ messageContext ++ bytesLE 36 message) ++ padTail padFirst 132).drop n =
      ([0, 40] ++ messageContext ++ bytesLE 36 message ++ padTail padFirst 132).drop (n - 54) := by
    intro n hn
    rw [List.append_assoc _ _ (padTail _ _),
      drop_append_append_append _ _ _ _ (by
        rw [length_bytesBE_randomness', length_bytesLE_parameter', length_bytesLE_digest']
        omega),
      length_bytesBE_randomness', length_bytesLE_parameter', length_bytesLE_digest']
  constructor
  · rw [hdrop 58 (by omega)]
    rfl
  · rw [hdrop 76 (by omega)]
    rfl

/-- Bytes `58 .. 75` and `76 .. 93` of a long honest input are its second and third payload
digests. -/
theorem segments_tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (g₀ g₁ g₂ : BitVec (8 * hashBytes)) (tail : List (BitVec (8 * hashBytes))) :
    ((tweakableHashInput parameter domain
        ((g₀ :: g₁ :: g₂ :: tail).flatMap (bytesLE hashBytes))).drop 58).take 18 =
        bytesLE hashBytes g₁ ∧
      ((tweakableHashInput parameter domain
        ((g₀ :: g₁ :: g₂ :: tail).flatMap (bytesLE hashBytes))).drop 76).take 18 =
        bytesLE hashBytes g₂ := by
  rw [tweakableHashInput, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons]
  constructor
  · rw [← List.append_assoc, drop_append_append_append _ _ _ _ (by
      rw [length_bytesLE_parameter', length_tweakBytes, length_bytesLE_value]),
      length_bytesLE_parameter', length_tweakBytes, length_bytesLE_value, Nat.sub_self,
      List.drop_zero, List.take_left' (length_bytesLE_value g₁)]
  · rw [← List.append_assoc, ← List.append_assoc, drop_append_append_append _ _ _ _ (by
      rw [List.length_append, length_bytesLE_parameter', length_tweakBytes,
        length_bytesLE_value, length_bytesLE_value]),
      List.length_append, length_bytesLE_parameter', length_tweakBytes, length_bytesLE_value,
      length_bytesLE_value, Nat.sub_self, List.drop_zero,
      List.take_left' (length_bytesLE_value g₂)]

/-- The padded block of a short input of a length other than `132` is not digest-shaped. -/
theorem not_digestShaped_padBlock_short {input : HashInput} (hlength : input.length < rate)
    (hne : input.length ≠ 132) : ¬ DigestShaped (blockBits (padBlock padFirst input)) := by
  rintro ⟨parameter, root, message, randomness, h⟩
  have hshort := length_messageDigestInput_lt parameter root message randomness
  have heq := blockBits_injective_of_length (length_padBlock _ _ hlength)
    (length_padBlock _ _ hshort) h
  refine not_padShaped_padBlock input padFirst_ne_zero padFirst_ne_zero hlength hshort
    (by rw [length_messageDigestInput']; exact hne) ?_
  rw [heq]
  exact padShaped_padBlock _ _ hshort

/-- **A digest-shaped first block of a long input names two payload digests**: the second and
third digests of the payload are the two context segments. -/
theorem digests_of_digestShaped_take (parameter : PublicParameter) (domain : HashDomain)
    {digests : List (BitVec (8 * hashBytes))} (hlength : 3 ≤ digests.length)
    (hlong : rate ≤ (tweakableHashInput parameter domain
      (digests.flatMap (bytesLE hashBytes))).length)
    (h : DigestShaped (blockBits ((tweakableHashInput parameter domain
      (digests.flatMap (bytesLE hashBytes))).take rate))) :
    ∃ g₁ ∈ digests, ∃ g₂ ∈ digests,
      bytesLE hashBytes g₁ = contextBytes₁ ∧ bytesLE hashBytes g₂ = contextBytes₂ := by
  obtain ⟨g₀, g₁, g₂, tail, rfl⟩ : ∃ g₀ g₁ g₂ tail, digests = g₀ :: g₁ :: g₂ :: tail := by
    match digests, hlength with
    | g₀ :: g₁ :: g₂ :: tail, _ => exact ⟨g₀, g₁, g₂, tail, rfl⟩
  obtain ⟨p, r, m, R, hblock⟩ := h
  have htake := blockBits_injective_of_length
    (by rw [List.length_take]; exact Nat.min_eq_left hlong)
    (length_padBlock _ _ (length_messageDigestInput_lt _ _ _ _)) hblock
  have hseg := segments_padBlock_messageDigestInput p r m R
  have hseg' := segments_tweakableHashInput parameter domain g₀ g₁ g₂ tail
  have hdrop : ∀ n, n + 18 ≤ rate → ((tweakableHashInput parameter domain
      ((g₀ :: g₁ :: g₂ :: tail).flatMap (bytesLE hashBytes))).drop n).take 18 =
      ((padBlock padFirst (messageDigestInput p r m R)).drop n).take 18 := by
    intro n hn
    rw [← htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  refine ⟨g₁, by simp, g₂, by simp, ?_, ?_⟩
  · rw [← hseg'.1, hdrop 58 (by decide), hseg.1]
  · rw [← hseg'.2, hdrop 76 (by decide), hseg.2]

/-! ## Shared first blocks -/

/-- The address of a long domain is the address of no other domain. -/
theorem LongDomain.of_tweakBytes_eq {domain domain' : HashDomain} (hdomain : LongDomain domain)
    (h : tweakBytes domain = tweakBytes domain') : LongDomain domain' := by
  have hfields := fieldBytes_injective h
  cases domain' with
  | leaf lay tree leaf => exact .leaf lay tree leaf
  | forsRoots index => exact .forsRoots index
  | chain lay tree leaf chain step =>
    exfalso
    cases hdomain <;>
      simp only [hashDomainFields, treeFields, instanceFields, TweakFields.mk.injEq] at hfields <;>
      exact absurd hfields.2.2.1 (by decide)
  | node lay tree level nodeIdx =>
    exfalso
    cases hdomain <;>
      simp only [hashDomainFields, treeFields, instanceFields, TweakFields.mk.injEq] at hfields <;>
      exact absurd hfields.2.2.1 (by decide)
  | encoding lay tree leaf =>
    exfalso
    cases hdomain <;>
      simp only [hashDomainFields, treeFields, instanceFields, TweakFields.mk.injEq] at hfields <;>
      exact absurd hfields.2.2.1 (by decide)
  | forsLeaf index κ leaf =>
    exfalso
    cases hdomain <;>
      simp only [hashDomainFields, treeFields, instanceFields, TweakFields.mk.injEq] at hfields <;>
      exact absurd hfields.2.2.1 (by decide)
  | forsNode index κ level node =>
    exfalso
    cases hdomain <;>
      simp only [hashDomainFields, treeFields, instanceFields, TweakFields.mk.injEq] at hfields <;>
      exact absurd hfields.2.2.1 (by decide)

/-- The first 40 bytes of a tweakable input: the parameter and the address. -/
theorem take_tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    (tweakableHashInput parameter domain payload).take 40 =
      bytesLE hashBytes parameter ++ tweakBytes domain := by
  rw [tweakableHashInput, List.take_left' (by
    rw [List.length_append, length_bytesLE_parameter', length_tweakBytes])]

/-- **Two long honest inputs sharing their first block are equal.** -/
theorem eq_of_long_first_block_eq (L : SeededHashes) {parameter parameter' : PublicParameter}
    {domain domain' : HashDomain} (hdomain : LongDomain domain) (hdomain' : LongDomain domain')
    (hlong : rate ≤ (tweakableHashInput parameter domain (L.longPayload domain)).length)
    (hlong' : rate ≤ (tweakableHashInput parameter' domain' (L.longPayload domain')).length)
    (h : (blocks padFirst (tweakableHashInput parameter domain (L.longPayload domain))).getD 0 0 =
      (blocks padFirst (tweakableHashInput parameter' domain' (L.longPayload domain'))).getD 0 0) :
    tweakableHashInput parameter domain (L.longPayload domain) =
      tweakableHashInput parameter' domain' (L.longPayload domain') := by
  obtain ⟨block, rest, hblocks⟩ := blocks_of_le padFirst _ hlong
  obtain ⟨block', rest', hblocks'⟩ := blocks_of_le padFirst _ hlong'
  rw [hblocks, hblocks', List.getD_cons_zero, List.getD_cons_zero] at h
  have htake := blockBits_injective_of_length
    (by rw [List.length_take]; exact Nat.min_eq_left hlong)
    (by rw [List.length_take]; exact Nat.min_eq_left hlong') h
  obtain ⟨rfl, rfl⟩ := L.long_eq_of_take_eq hdomain hdomain' htake
  rfl

/-- **A long and a short honest input never share a first block**: the short input's address is
at a domain that is not long. -/
theorem not_long_short_first_block_eq {parameter parameter' : PublicParameter}
    {domain domain' : HashDomain} (hdomain : LongDomain domain) (hdomain' : ¬ LongDomain domain')
    {payload payload' : HashInput}
    (hlong : rate ≤ (tweakableHashInput parameter domain payload).length)
    (hshort : (tweakableHashInput parameter' domain' payload').length < rate)
    (h : (blocks padFirst (tweakableHashInput parameter domain payload)).getD 0 0 =
      (blocks padFirst (tweakableHashInput parameter' domain' payload')).getD 0 0) : False := by
  obtain ⟨block, rest, hblocks⟩ := blocks_of_le padFirst _ hlong
  rw [hblocks, blocks_of_lt padFirst _ hshort, List.getD_cons_zero, List.getD_cons_zero] at h
  have htake := blockBits_injective_of_length
    (by rw [List.length_take]; exact Nat.min_eq_left hlong)
    (length_padBlock _ _ hshort) h
  have h40 := congrArg (List.take 40) htake
  rw [List.take_take, Nat.min_eq_left (by decide), take_tweakableHashInput,
    padBlock_eq_append _ _ hshort, List.take_append_of_le_length (by
      rw [length_tweakableHashInput, hashBytes_eq]; omega),
    take_tweakableHashInput] at h40
  obtain ⟨-, htweak⟩ := List.append_inj h40 (by
    rw [length_bytesLE_parameter', length_bytesLE_parameter'])
  exact hdomain' (hdomain.of_tweakBytes_eq htweak)

/-! ## The honest calls -/

namespace SeededHashes

variable (L : SeededHashes)

/-- **Every Keccak-256 query of the honest calls** is a short honest input or the honest input
of a long domain whose payload digests the honest calls answer. -/
theorem keccak_cases_honestCallsOf {input : HashInput}
    (h : .inl input ∈ queries L.hashes (honestCallsOf L.seed)) :
    ShortInput L.parameter input ∨ ∃ domain, LongDomain domain ∧
      input = tweakableHashInput L.parameter domain (L.longPayload domain) ∧
      ∀ digest ∈ L.longDigests domain, digest ∈ L.answers (honestCallsOf L.seed) := by
  rcases L.sourced_honestCallsOf input h with hshort | ⟨domain, hlong, rfl, hdigests⟩
  · exact Or.inl hshort
  · exact Or.inr ⟨domain, hlong, rfl, fun digest hdigest ↦
      (hdigests digest hdigest).resolve_left id⟩

/-- **Every SHAKE256 query of the honest calls** is a seed derivation at the staged parameter of
its domain. -/
theorem shake_cases_honestCallsOf {input : HashInput} {read : ShakeRead}
    (h : .inr (input, read) ∈ queries L.hashes (honestCallsOf L.seed)) :
    ∃ domain, input = keygenHashInput (stagedParameter L.parameter domain) domain L.seed := by
  by_cases hkeys : (.inr (input, read) : SchemeHashSpec.Domain) =
      .inr (keygenHashInput keyTag .keys L.seed, .keys)
  · rw [Sum.inr.injEq, Prod.mk.injEq] at hkeys
    exact ⟨.keys, hkeys.1⟩
  · have hshape := L.shaped_honestCallsOf_of_ne ∅ h hkeys
    cases hshape with
    | derivation read domain hdomain hreach =>
      refine ⟨domain, ?_⟩
      cases domain with
      | keys => exact absurd rfl hdomain
      | ots lay tree leaf => rfl
      | fors index κ => rfl
      | surrogates => rfl

/-- The first block of a SHAKE256 call of the honest calls is the staged cell of its domain. -/
theorem shake_first_block_honestCallsOf {input : HashInput} {read : ShakeRead}
    (h : .inr (input, read) ∈ queries L.hashes (honestCallsOf L.seed)) :
    ∃ domain, (blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0).getD 0 0 =
      stagedCell L.parameter domain L.seed := by
  obtain ⟨domain, rfl⟩ := L.shake_cases_honestCallsOf h
  refine ⟨domain, ?_⟩
  rw [blocks_of_lt _ _ (by rw [length_keygenHashInput, hashBytes_eq]; decide), List.cons_append,
    List.getD_cons_zero]
  rfl

end SeededHashes

end leanSphincs.Quantum
