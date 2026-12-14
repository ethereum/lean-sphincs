module

public import Quantum.CleanCoins
public import Quantum.PoolShape

@[expose] public section

/-!
# The structure of the honest indices

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 7 (a)). The bridge to clean coins
(`clean_of_cellsNodup`, `Quantum/CleanCoins.lean`) takes two structural conditions on the honest
calls. This file proves both, under every choice of coins:

* **Distinct indices** (`indicesNodup`). The index of a round of an honest query is its address
  fields, its round and its occurrence (`coinIndexOf`). Every honest query is the honest input of
  a structural slot of the table, a trial of the counter search of a reachable key, or the SHAKE256
  derivation of a domain at its fixed read (`PoolShape`, `Quantum/PoolShape.lean`). The address
  fields name the slot's domain (`domainOfFields_hashDomainFields`, the slots being in range:
  `inRange_of_inTable`), the trial's key, or the derivation's domain; the type byte separates the
  three kinds; and the occurrence of a trial is its counter (`occurrenceOf_trialInput`), the
  counters staying below `2^32 < maxVisits`. So two honest queries with the same fields and
  occurrence are the same query (`SeededHashes.eq_of_slotFields_eq_of_occurrenceOf_eq`), and the
  rounds of one query are distinct (`nodup_absorbIndices`).
* **Sequential occurrences** (`occurrencesSequential`). Every encoding query of the honest calls
  at a counter `c + 1` has the query at counter `c`, same key and message, before it
  (`TrialOrdered`, `trialOrdered_honestCallsOf`): the counter search tries `0, 1, 2, …`
  (`searchOrdered_otsSignFrom`), and no other part of the honest calls makes an encoding query
  (the pool shape without trials, `PoolShapeAt False`). So the first occurrence of a trial comes after the
  first occurrences of the smaller counters, which have the same fields and rounds.

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum

variable [Params]

/-! ## Encoding inputs -/

/-- **The encoding input of a key at a message and a counter.** -/
def encodingInput (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (counter : ℕ) : HashInput :=
  tweakableHashInput parameter (.encoding lay tree leaf)
    (message ++ bytesBE 4 (BitVec.ofNat counterBits counter))

theorem type_encodingInput (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (counter : ℕ) :
    (slotFields (encodingInput parameter lay tree leaf message counter)).type = 7 := by
  rw [encodingInput, slotFields_tweakableHashInput]
  rfl

/-- Two equal encoding inputs have the same prefix up to the counter and the same counter modulo
`2^32`. -/
theorem encodingInput_inj {parameter parameter' : PublicParameter} {lay lay' : Layer}
    {tree tree' : TreeIndex} {leaf leaf' : LeafIndex} {message message' : HashInput} {a b : ℕ}
    (h : encodingInput parameter lay tree leaf message a =
      encodingInput parameter' lay' tree' leaf' message' b) :
    bytesLE hashBytes parameter ++ tweakBytes (.encoding lay tree leaf) ++ message =
        bytesLE hashBytes parameter' ++ tweakBytes (.encoding lay' tree' leaf') ++ message' ∧
      a % 2 ^ 32 = b % 2 ^ 32 := by
  have h' : (bytesLE hashBytes parameter ++ tweakBytes (.encoding lay tree leaf) ++ message) ++
      bytesBE 4 (BitVec.ofNat counterBits a) =
      (bytesLE hashBytes parameter' ++ tweakBytes (.encoding lay' tree' leaf') ++ message') ++
        bytesBE 4 (BitVec.ofNat counterBits b) := by
    simpa only [encodingInput, tweakableHashInput, List.append_assoc] using h
  obtain ⟨hpre, hcounter⟩ :=
    List.append_inj' h' ((bytesBE_length 4 _).trans (bytesBE_length 4 _).symm)
  refine ⟨hpre, ?_⟩
  have hbv : BitVec.ofNat counterBits a = BitVec.ofNat counterBits b := bytesBE_injective hcounter
  have := congrArg BitVec.toNat hbv
  simpa only [BitVec.toNat_ofNat, counterBits] using this

/-- **The encoding input one counter back.** -/
theorem encodingInput_pred {parameter parameter' : PublicParameter} {lay lay' : Layer}
    {tree tree' : TreeIndex} {leaf leaf' : LeafIndex} {message message' : HashInput} {a b : ℕ}
    (h : encodingInput parameter lay tree leaf message (a + 1) =
      encodingInput parameter' lay' tree' leaf' message' (b + 1)) :
    encodingInput parameter lay tree leaf message a =
      encodingInput parameter' lay' tree' leaf' message' b := by
  obtain ⟨hpre, hmod⟩ := encodingInput_inj h
  have hbv : BitVec.ofNat counterBits a = BitVec.ofNat counterBits b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, counterBits]
    omega
  simp only [encodingInput, tweakableHashInput, ← List.append_assoc] at hpre ⊢
  rw [hpre, hbv]

/-- No encoding input below `2^32` at a positive counter is one at counter `0`. -/
theorem encodingInput_ne_zero {parameter parameter' : PublicParameter} {lay lay' : Layer}
    {tree tree' : TreeIndex} {leaf leaf' : LeafIndex} {message message' : HashInput} {c : ℕ}
    (hc : c + 1 < 2 ^ counterBits) :
    encodingInput parameter lay tree leaf message (c + 1) ≠
      encodingInput parameter' lay' tree' leaf' message' 0 := by
  intro h
  have hmod := (encodingInput_inj h).2
  simp only [counterBits] at hc
  omega

/-! ## Queries without encodings -/

/-- **A query that is no encoding input**: not a Keccak-256 input with the type byte `7`. -/
def NoEncoding (t : SchemeHashSpec.Domain) : Prop :=
  ∀ input, t = .inl input → (slotFields input).type ≠ 7

theorem noEncoding_inr (input : HashInput) (read : ShakeRead) : NoEncoding (.inr (input, read)) :=
  fun _ h ↦ by cases h

theorem noEncoding_tweakableHashInput (parameter : PublicParameter) {domain : HashDomain}
    (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) (payload : HashInput) :
    NoEncoding (.inl (tweakableHashInput parameter domain payload)) := by
  rintro input h
  cases h
  rw [slotFields_tweakableHashInput]
  exact type_hashDomainFields_ne_seven hd

section noEncoding

variable {impl : QueryImpl SchemeHashSpec Id}

/-- A chain walk makes no encoding query. -/
theorem shaped_chainWalk_noEncoding (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chain : ChainIndex) (start : ℕ) :
    ∀ (steps : ℕ) (value : Digest),
      Shaped impl NoEncoding (Concrete.chainWalk parameter lay tree leaf chain start steps value :
        OracleComp SchemeHashSpec Digest)
  | 0, _ => shaped_pure _
  | steps + 1, value => by
    simp only [Concrete.chainWalk]
    refine shaped_bind (shaped_chainWalk_noEncoding parameter lay tree leaf chain start steps
      value) fun _ ↦ shaped_dite _ (fun _ ↦ ?_) fun _ ↦ shaped_pure _
    exact shaped_tweakableHash (noEncoding_tweakableHashInput _ (fun _ _ _ h ↦ by cases h) _)

/-- The chain starts of a one-time key make no encoding query. -/
theorem shaped_otsSecrets_noEncoding (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    Shaped impl NoEncoding (Seeded.otsSecrets parameter lay tree leaf seed :
      OracleComp SchemeHashSpec _) := by
  simp only [Seeded.otsSecrets]
  exact shaped_bind (shaped_deriveSecrets (noEncoding_inr _ _)) fun _ ↦ shaped_pure _

end noEncoding

/-! ## Ordered trials -/

/-- **The trials of a list are ordered**: an encoding query at a counter `c + 1 < 2^32` has the
encoding query of the same key and message at the counter `c` before it. -/
def TrialOrdered (l : List SchemeHashSpec.Domain) : Prop :=
  ∀ (j : ℕ) (hj : j < l.length) (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (c : ℕ), c + 1 < 2 ^ counterBits →
      l[j] = .inl (encodingInput parameter lay tree leaf message (c + 1)) →
        .inl (encodingInput parameter lay tree leaf message c) ∈ l.take j

theorem trialOrdered_append {l₁ l₂ : List SchemeHashSpec.Domain} (h₁ : TrialOrdered l₁)
    (h₂ : TrialOrdered l₂) : TrialOrdered (l₁ ++ l₂) := by
  intro j hj parameter lay tree leaf message c hc hget
  by_cases hj₁ : j < l₁.length
  · rw [List.getElem_append_left hj₁] at hget
    rw [List.take_append_of_le_length hj₁.le]
    exact h₁ j hj₁ parameter lay tree leaf message c hc hget
  · have hj₂ : j - l₁.length < l₂.length := by
      rw [List.length_append] at hj
      omega
    rw [List.getElem_append_right (by omega)] at hget
    rw [List.take_append, List.take_of_length_le (by omega)]
    exact List.mem_append_right _ (h₂ _ hj₂ parameter lay tree leaf message c hc hget)

theorem trialOrdered_of_noEncoding {l : List SchemeHashSpec.Domain}
    (h : ∀ t ∈ l, NoEncoding t) : TrialOrdered l := by
  intro j hj parameter lay tree leaf message c _ hget
  exact absurd (type_encodingInput parameter lay tree leaf message (c + 1))
    (h _ (List.getElem_mem hj) _ hget)

/-- **The smaller counters come before**: in an ordered list, an encoding query at a counter
`c < 2^32` has the encoding queries of the same key and message at every smaller counter before
it. -/
theorem TrialOrdered.mem_take {l : List SchemeHashSpec.Domain} (hl : TrialOrdered l)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) :
    ∀ (c j : ℕ) (hj : j < l.length), c < 2 ^ counterBits →
      l[j] = .inl (encodingInput parameter lay tree leaf message c) →
        ∀ c' < c, .inl (encodingInput parameter lay tree leaf message c') ∈ l.take j
  | 0, _, _, _, _, _, hc' => absurd hc' (Nat.not_lt_zero _)
  | c + 1, j, hj, hc, hget, c', hc' => by
    have hmem := hl j hj parameter lay tree leaf message c hc hget
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hlt | rfl
    · obtain ⟨j₁, hj₁, hget₁⟩ := List.mem_iff_getElem.1 hmem
      rw [List.length_take] at hj₁
      rw [List.getElem_take] at hget₁
      have h := TrialOrdered.mem_take hl parameter lay tree leaf message c j₁ (by omega)
        (by omega) hget₁ c' hlt
      have htake : l.take j₁ = (l.take j).take j₁ := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [htake] at h
      exact List.take_subset _ _ h
    · exact hmem

section ordered

variable {impl : QueryImpl SchemeHashSpec Id}

/-- **A computation whose queries have ordered trials.** -/
def Ordered (impl : QueryImpl SchemeHashSpec Id) {α : Type}
    (computation : OracleComp SchemeHashSpec α) : Prop :=
  TrialOrdered (queries impl computation)

theorem ordered_pure {α : Type} (value : α) :
    Ordered impl (pure value : OracleComp SchemeHashSpec α) := by
  intro j hj
  simp [queries_pure] at hj

theorem ordered_of_shaped {α : Type} {computation : OracleComp SchemeHashSpec α}
    (h : Shaped impl NoEncoding computation) : Ordered impl computation :=
  trialOrdered_of_noEncoding h

theorem ordered_bind_of_run {α β : Type} {computation : OracleComp SchemeHashSpec α}
    {continuation : α → OracleComp SchemeHashSpec β} (h : Ordered impl computation)
    (h' : Ordered impl (continuation (simulateQ impl computation).run)) :
    Ordered impl (computation >>= continuation) := by
  unfold Ordered
  rw [queries_bind]
  exact trialOrdered_append h h'

theorem ordered_bind {α β : Type} {computation : OracleComp SchemeHashSpec α}
    {continuation : α → OracleComp SchemeHashSpec β} (h : Ordered impl computation)
    (h' : ∀ value, Ordered impl (continuation value)) :
    Ordered impl (computation >>= continuation) :=
  ordered_bind_of_run h (h' _)

theorem ordered_map {α β : Type} (function : α → β) {computation : OracleComp SchemeHashSpec α}
    (h : Ordered impl computation) : Ordered impl (function <$> computation) := by
  unfold Ordered
  rw [queries_map]
  exact h

theorem ordered_sequenceFin {α : Type} :
    ∀ {n : ℕ} {computation : Fin n → OracleComp SchemeHashSpec α},
      (∀ i, Ordered impl (computation i)) → Ordered impl (Concrete.sequenceFin computation)
  | 0, _, _ => ordered_pure _
  | n + 1, computation, h => by
    simp only [Concrete.sequenceFin]
    exact ordered_bind (h 0) fun _ ↦
      ordered_bind (ordered_sequenceFin fun i : Fin n ↦ h i.succ) fun _ ↦ ordered_pure _

/-! ### The counter search -/

/-- **The invariant of a counter search from a counter**: an encoding query at a counter `c + 1`
has the one at `c` before it, or it is the search's first query. -/
def SearchOrdered (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (counter : ℕ) (l : List SchemeHashSpec.Domain) :
    Prop :=
  ∀ (j : ℕ) (hj : j < l.length) (parameter' : PublicParameter) (lay' : Layer) (tree' : TreeIndex)
    (leaf' : LeafIndex) (message' : HashInput) (c : ℕ),
      l[j] = .inl (encodingInput parameter' lay' tree' leaf' message' (c + 1)) →
        .inl (encodingInput parameter' lay' tree' leaf' message' c) ∈ l.take j ∨
          encodingInput parameter' lay' tree' leaf' message' (c + 1) =
            encodingInput parameter lay tree leaf message counter

theorem searchOrdered_cons_succ {parameter : PublicParameter} {lay : Layer} {tree : TreeIndex}
    {leaf : LeafIndex} {message : HashInput} {counter : ℕ} {l : List SchemeHashSpec.Domain}
    (h : SearchOrdered parameter lay tree leaf message (counter + 1) l) :
    SearchOrdered parameter lay tree leaf message counter
      (.inl (encodingInput parameter lay tree leaf message counter) :: l) := by
  intro j hj parameter' lay' tree' leaf' message' c hget
  cases j with
  | zero =>
    right
    exact (Sum.inl.inj hget).symm
  | succ j =>
    rw [List.getElem_cons_succ] at hget
    rw [List.take_succ_cons]
    rcases h j (by simpa using hj) parameter' lay' tree' leaf' message' c hget with hmem | heq
    · exact Or.inl (List.mem_cons_of_mem _ hmem)
    · left
      rw [encodingInput_pred heq]
      exact List.mem_cons_self ..

theorem searchOrdered_cons_of_noEncoding {parameter : PublicParameter} {lay : Layer}
    {tree : TreeIndex} {leaf : LeafIndex} {message : HashInput} {counter : ℕ}
    {l : List SchemeHashSpec.Domain} (h : ∀ t ∈ l, NoEncoding t) :
    SearchOrdered parameter lay tree leaf message counter
      (.inl (encodingInput parameter lay tree leaf message counter) :: l) := by
  intro j hj parameter' lay' tree' leaf' message' c hget
  cases j with
  | zero =>
    right
    exact (Sum.inl.inj hget).symm
  | succ j =>
    rw [List.getElem_cons_succ] at hget
    exact absurd (type_encodingInput parameter' lay' tree' leaf' message' (c + 1))
      (h _ (List.getElem_mem _) _ hget)

theorem queries_encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (counter : Counter) :
    queries impl (Concrete.encode parameter lay tree leaf message counter :
      OracleComp SchemeHashSpec _) =
      [.inl (tweakableHashInput parameter (.encoding lay tree leaf)
        (message ++ bytesBE 4 counter))] := by
  simp only [Concrete.encode, queries_bind, queries_oracleHash, queries_pure, List.append_nil]

/-- **A counter search from a counter keeps the invariant.** -/
theorem searchOrdered_otsSignFrom (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput) :
    ∀ attempts counter : ℕ,
      SearchOrdered parameter lay tree leaf message counter
        (queries impl (Seeded.otsSignFrom parameter lay tree leaf seed message attempts counter :
          OracleComp SchemeHashSpec _))
  | 0, _ => by
    intro j hj
    simp [Seeded.otsSignFrom, queries_pure] at hj
  | attempts + 1, counter => by
    simp only [Seeded.otsSignFrom]
    rw [queries_bind, queries_encode]
    generalize (simulateQ impl (Concrete.encode parameter lay tree leaf message
      (BitVec.ofNat counterBits counter) : OracleComp SchemeHashSpec _)).run = result
    cases result with
    | none =>
      exact searchOrdered_cons_succ
        (searchOrdered_otsSignFrom parameter lay tree leaf seed message attempts (counter + 1))
    | some encoding =>
      refine searchOrdered_cons_of_noEncoding ?_
      exact shaped_bind (shaped_otsSecrets_noEncoding parameter lay tree leaf seed) fun _ ↦
        shaped_bind (shaped_sequenceFin fun chain ↦
          shaped_chainWalk_noEncoding parameter lay tree leaf chain 0 _ _) fun _ ↦ shaped_pure _

/-- **A signature's counter search has ordered trials**: it tries `0, 1, 2, …`. -/
theorem ordered_otsSign (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput) :
    Ordered impl (Seeded.otsSign parameter lay tree leaf seed message :
      OracleComp SchemeHashSpec _) := by
  intro j hj parameter' lay' tree' leaf' message' c hc hget
  rcases searchOrdered_otsSignFrom parameter lay tree leaf seed message encodingAttemptLimit 0 j hj
    parameter' lay' tree' leaf' message' c hget with hmem | heq
  · exact hmem
  · exact absurd heq (encodingInput_ne_zero hc)

end ordered

/-! ## The honest calls have ordered trials -/

namespace SeededHashes

variable (L : SeededHashes)

/-- A query of the pool shape without trials is no encoding input. -/
theorem noEncoding_of_poolShapeAt_false {t : SchemeHashSpec.Domain}
    (h : L.PoolShapeAt False t) : NoEncoding t := by
  cases h with
  | slot domain hs =>
    refine noEncoding_tweakableHashInput _ ?_ _
    rintro lay tree leaf rfl
    exact hs
  | trial hallow => exact hallow.elim
  | derivation domain => exact noEncoding_inr _ _

theorem ordered_of_poolShapedAt_false {α : Type} {computation : OracleComp SchemeHashSpec α}
    (h : L.PoolShapedAt False computation) : Ordered L.hashes computation :=
  ordered_of_shaped fun t ht ↦ L.noEncoding_of_poolShapeAt_false (h t ht)

theorem ordered_signLayer {index : Index} (hland : Landed index) (lay : Layer) :
    Ordered L.hashes (Seeded.signLayer L.secretKey index lay : OracleComp SchemeHashSpec _) := by
  simp only [Seeded.signLayer]
  refine ordered_bind (L.ordered_of_poolShapedAt_false (L.poolShaped_layerMessage hland lay))
    fun message ↦ ?_
  refine ordered_bind (ordered_otsSign _ _ _ _ _ _) fun opened ↦ ?_
  cases opened with
  | none => exact ordered_pure _
  | some opened =>
    obtain ⟨counter, values⟩ := opened
    exact ordered_bind (L.ordered_of_poolShapedAt_false (L.poolShaped_layerPath lay
      (treeIndexAt_lt_of_landed hland lay) (Completeness.kept_leafIndexAt index hland lay)))
      fun _ ↦ ordered_pure _

theorem ordered_indexCalls {index : Index} (hland : Landed index) :
    Ordered L.hashes (indexCalls L.secretKey index) :=
  ordered_bind (L.ordered_of_poolShapedAt_false
      (shaped_sequenceFin fun κ ↦ L.poolShaped_forsRoot hland κ)) fun _ ↦
    ordered_bind (ordered_sequenceFin fun lay ↦ ordered_map _ (L.ordered_signLayer hland lay))
      fun _ ↦ ordered_pure _

theorem ordered_signerCalls : Ordered L.hashes (signerCalls L.secretKey) :=
  ordered_bind (ordered_sequenceFin fun j ↦ L.ordered_indexCalls (landed_landedIndex j))
    fun _ ↦ ordered_pure _

/-- **The honest calls have ordered trials.** -/
theorem trialOrdered_honestCallsOf : TrialOrdered (queries L.hashes (honestCallsOf L.seed)) := by
  rw [queries_honestCallsOf]
  exact trialOrdered_append (L.ordered_of_poolShapedAt_false L.poolShaped_keygenFromSeed)
    L.ordered_signerCalls

/-! ## Two honest queries with the same index are the same -/

/-- The counter search tries at most its number of attempts. -/
theorem trialsFrom_le (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    ∀ attempts counter : ℕ, L.trialsFrom lay tree leaf message attempts counter ≤ attempts
  | 0, _ => le_rfl
  | attempts + 1, counter => by
    simp only [trialsFrom]
    have := trialsFrom_le lay tree leaf message attempts (counter + 1)
    split <;> omega

theorem trialCount_le (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.trialCount lay tree leaf ≤ 2 ^ counterBits :=
  L.trialsFrom_le lay tree leaf _ _ _

end SeededHashes

/-- **The occurrences reach `2^32`**: the honest rounds count a whole counter search. -/
theorem two_pow_counterBits_lt_maxVisits : 2 ^ counterBits < maxVisits := by
  have hlayers : 0 < numLayers := (topLayer : Layer).pos
  have hsub : 1 ≤ 2 ^ subtreeHeight := Nat.one_le_two_pow
  have hots : encodingAttemptLimit ≤ signLayerCost := by
    unfold signLayerCost otsSignCost
    omega
  have hindex : signLayerCost ≤ indexCallsCost := by
    unfold indexCallsCost
    calc signLayerCost ≤ numLayers * signLayerCost := Nat.le_mul_of_pos_left _ hlayers
      _ ≤ _ := Nat.le_add_left _ _
  have hround : indexCallsCost ≤ honestRoundBound := by
    unfold honestRoundBound
    calc indexCallsCost ≤ 2 ^ subtreeHeight * indexCallsCost := Nat.le_mul_of_pos_left _ hsub
      _ ≤ _ := Nat.le_add_left _ _
  unfold maxVisits
  have : encodingAttemptLimit = 2 ^ counterBits := rfl
  omega

namespace SeededHashes

variable (L : SeededHashes)

/-- **The occurrence of a trial is its counter.** -/
theorem occurrenceOf_trialInput (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) {c : ℕ}
    (hc : c < 2 ^ counterBits) : (occurrenceOf (L.trialInput lay tree leaf c)).val = c := by
  rw [trialInput,
    occurrenceOf_encoding L.parameter lay tree leaf (L.length_keyMessage lay tree leaf)]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (hc.trans two_pow_counterBits_lt_maxVisits)]

theorem slotFields_slotInput (domain : HashDomain) :
    slotFields (slotInput L.parameter L.valueAt (.hash domain)) = hashDomainFields domain :=
  slotFields_tweakableHashInput _ _ _

theorem slotFields_trialInput (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (c : ℕ) :
    slotFields (L.trialInput lay tree leaf c) = hashDomainFields (.encoding lay tree leaf) :=
  slotFields_tweakableHashInput _ _ _

theorem length_trialInput (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (c c' : ℕ) :
    (L.trialInput lay tree leaf c).length = (L.trialInput lay tree leaf c').length := by
  have h4 : ∀ x : ℕ, (bytesBE 4 (BitVec.ofNat counterBits x)).length = 4 :=
    fun x ↦ bytesBE_length 4 _
  simp only [trialInput, tweakableHashInput, List.length_append, h4]

end SeededHashes

/-- **A slot of the table is in range.** -/
theorem inRange_of_inTable {domain : HashDomain} (hs : InTable (.hash domain)) :
    domain.InRange := by
  cases domain with
  | node lay tree level nodeIdx =>
    obtain ⟨-, hl₁, hl, hk, hz⟩ := hs
    have h32 : layerHeight lay ≤ 32 := (layerHeight_le lay).trans maxLayerHeight_le_32
    have hkept := Completeness.keptHeight_le lay
    refine ⟨lt_of_le_of_lt (hl.trans h32) (by norm_num), ?_⟩
    by_cases hlk : level ≤ keptHeight lay
    · calc nodeIdx < 2 ^ (keptHeight lay - level) := hk hlk
        _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
    · rw [hz (by omega)]
      positivity
  | forsNode index κ level node => exact hs.2
  | chain => trivial
  | leaf => trivial
  | encoding => trivial
  | forsLeaf => trivial
  | forsRoots => trivial

/-- **The address of a domain in range names it.** -/
theorem eq_of_hashDomainFields_eq {domain domain' : HashDomain}
    (h : hashDomainFields domain = hashDomainFields domain') (hr : domain.InRange)
    (hr' : domain'.InRange) : domain = domain' := by
  have h₁ := domainOfFields_hashDomainFields domain hr
  rw [h, domainOfFields_hashDomainFields domain' hr'] at h₁
  exact (Option.some.inj h₁).symm

theorem type_hashDomainFields_encoding (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    (hashDomainFields (.encoding lay tree leaf)).type = 7 :=
  rfl

theorem ne_encoding_of_inTable {domain : HashDomain} (hs : InTable (.hash domain)) :
    ∀ lay tree leaf, domain ≠ .encoding lay tree leaf := by
  rintro lay tree leaf rfl
  exact hs

namespace SeededHashes

variable (L : SeededHashes)

/-- **Two queries of the pool shape with the same address fields and occurrence are the same
query.** -/
theorem eq_of_slotFields_eq_of_occurrenceOf_eq {t t' : SchemeHashSpec.Domain}
    (ht : L.PoolShape t) (ht' : L.PoolShape t')
    (hf : slotFields (inputOf' t) = slotFields (inputOf' t'))
    (ho : occurrenceOf (inputOf' t) = occurrenceOf (inputOf' t')) : t = t' := by
  cases ht with
  | slot domain hs =>
    cases ht' with
    | slot domain' hs' =>
      simp only [inputOf', slotFields_slotInput] at hf
      obtain rfl := eq_of_hashDomainFields_eq hf (inRange_of_inTable hs) (inRange_of_inTable hs')
      rfl
    | trial _ lay tree leaf c =>
      simp only [inputOf', slotFields_slotInput, slotFields_trialInput] at hf
      exact (type_hashDomainFields_ne_seven (ne_encoding_of_inTable hs)
        ((congrArg TweakFields.type hf).trans (type_hashDomainFields_encoding lay tree leaf))).elim
    | derivation domain' =>
      simp only [inputOf', slotFields_slotInput, slotFields_keygenHashInput] at hf
      exact absurd hf (hashDomainFields_ne_keygenDomainFields _ _)
  | trial _ lay tree leaf c htree hkept hc =>
    cases ht' with
    | slot domain' hs' =>
      simp only [inputOf', slotFields_slotInput, slotFields_trialInput] at hf
      exact (type_hashDomainFields_ne_seven (ne_encoding_of_inTable hs')
        ((congrArg TweakFields.type hf.symm).trans
          (type_hashDomainFields_encoding lay tree leaf))).elim
    | trial _ lay' tree' leaf' c' htree' hkept' hc' =>
      simp only [inputOf', slotFields_trialInput] at hf
      have hd := eq_of_hashDomainFields_eq hf trivial trivial
      cases hd
      have hc32 := hc.trans_le (L.trialCount_le lay tree leaf)
      have hc32' := hc'.trans_le (L.trialCount_le lay tree leaf)
      have hval := congrArg Fin.val ho
      simp only [inputOf'] at hval
      rw [L.occurrenceOf_trialInput lay tree leaf hc32,
        L.occurrenceOf_trialInput lay tree leaf hc32'] at hval
      subst hval
      rfl
    | derivation domain' =>
      simp only [inputOf', slotFields_trialInput, slotFields_keygenHashInput] at hf
      exact absurd hf (hashDomainFields_ne_keygenDomainFields _ _)
  | derivation domain =>
    cases ht' with
    | slot domain' hs' =>
      simp only [inputOf', slotFields_slotInput, slotFields_keygenHashInput] at hf
      exact absurd hf.symm (hashDomainFields_ne_keygenDomainFields _ _)
    | trial _ lay' tree' leaf' c' =>
      simp only [inputOf', slotFields_trialInput, slotFields_keygenHashInput] at hf
      exact absurd hf.symm (hashDomainFields_ne_keygenDomainFields _ _)
    | derivation domain' =>
      simp only [inputOf', slotFields_keygenHashInput] at hf
      obtain rfl := Security.deriveFields_injective hf
      rfl

end SeededHashes

/-! ## The indices of a query -/

theorem fields_of_mem_queryIndices {t : SchemeHashSpec.Domain} {name : CoinName}
    (h : name ∈ queryIndices t) :
    name.2.1 = slotFields (inputOf' t) ∧ name.2.2.2 = occurrenceOf (inputOf' t) := by
  obtain ⟨r, -, hr, heq⟩ := (mem_queryIndices_iff t name).1 h
  rw [heq]
  exact ⟨rfl, rfl⟩

/-- **The rounds of a query have distinct indices.** -/
theorem nodup_absorbIndices (input : HashInput) :
    ∀ (r : ℕ) (blocks : List RateBits), (absorbIndices input r blocks).Nodup
  | _, [] => List.nodup_nil
  | r, _ :: rest => by
    simp only [absorbIndices]
    split_ifs with h
    · refine List.nodup_append.2 ⟨?_, nodup_absorbIndices input (r + 1) rest, ?_⟩
      · simp [roundIndices]
      · intro name hname name' hname' heq
        subst heq
        rw [mem_roundIndices_iff] at hname
        obtain ⟨r', hr', -, h', heq'⟩ := (mem_absorbIndices_iff input (r + 1) rest name).1 hname'
        have := congrArg (fun s : CoinSlot ↦ s.2.1.val) (hname.symm.trans heq')
        simp only [coinIndexOf] at this
        omega
    · exact List.nodup_nil

/-! ## The structural conditions -/

section structural

variable (seed : MasterSeed) (coins : Coins)

/-- **The honest indices are distinct**, under every choice of coins. -/
theorem indicesNodup : IndicesNodup seed coins := by
  unfold IndicesNodup honestIndices
  refine List.nodup_flatMap.2 ⟨fun t _ ↦ nodup_absorbIndices _ _ _,
    (nodup_honestQueries seed coins).pairwise_of_forall_ne fun t ht t' ht' hne ↦ ?_⟩
  intro name hname hname'
  obtain ⟨hf, ho⟩ := fields_of_mem_queryIndices hname
  obtain ⟨hf', ho'⟩ := fields_of_mem_queryIndices hname'
  exact hne ((coinSeeded seed coins).eq_of_slotFields_eq_of_occurrenceOf_eq
    ((coinSeeded seed coins).poolShape_of_mem_honestCallsOf (mem_honestQueries.1 ht))
    ((coinSeeded seed coins).poolShape_of_mem_honestCallsOf (mem_honestQueries.1 ht'))
    (hf.symm.trans hf') (ho.symm.trans ho'))

/-- An honest query of positive occurrence is a trial. -/
theorem exists_trial_of_occurrenceOf_pos {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed))
    (hocc : 0 < (occurrenceOf (inputOf' t)).val) :
    ∃ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (c : ℕ),
      tree.val < 2 ^ treeBits lay ∧ Kept lay leaf ∧
        c < (coinSeeded seed coins).trialCount lay tree leaf ∧
          t = .inl ((coinSeeded seed coins).trialInput lay tree leaf c) := by
  cases (coinSeeded seed coins).poolShape_of_mem_honestCallsOf ht with
  | slot domain hs =>
    simp only [inputOf', slotInput,
      occurrenceOf_tweakableHashInput_ne _ (ne_encoding_of_inTable hs)] at hocc
    exact absurd hocc (lt_irrefl 0)
  | trial _ lay tree leaf c htree hkept hc => exact ⟨lay, tree, leaf, c, htree, hkept, hc, rfl⟩
  | derivation domain =>
    simp only [inputOf', occurrenceOf_keygenHashInput] at hocc
    exact absurd hocc (lt_irrefl 0)

/-- **The occurrences of the honest indices are sequential**, under every choice of coins. -/
theorem occurrencesSequential : OccurrencesSequential seed coins := by
  intro i hi o ho
  set L := coinSeeded seed coins with hL
  set l := queries (coinHashes coins) (honestCallsOf seed) with hl
  have hQ : honestQueries seed coins = firstOccurrences l := by rw [honestQueries]
  obtain ⟨k, hk, m, hm, htake, hget⟩ :=
    exists_take_flatMap_eq queryIndices (honestQueries seed coins) (i := i) hi
  have htake' : (honestIndices seed coins).take i =
      ((honestQueries seed coins).take k).flatMap queryIndices ++
        (queryIndices (honestQueries seed coins)[k]).take m := htake
  have hget' : (honestIndices seed coins)[i] = (queryIndices (honestQueries seed coins)[k])[m] :=
    hget
  rw [htake']
  rw [hget'] at ho ⊢
  obtain ⟨t, ht⟩ : ∃ t, (honestQueries seed coins)[k] = t := ⟨_, rfl⟩
  have hname := List.getElem_mem hm
  generalize (queryIndices (honestQueries seed coins)[k])[m] = name at hname ho ⊢
  rw [ht] at hname
  obtain ⟨r, hr, hrmax, heq⟩ := (mem_queryIndices_iff t name).1 hname
  obtain ⟨kind, slot⟩ := name
  simp only at heq
  subst heq
  refine List.mem_append_left _ (List.mem_flatMap.2 ?_)
  -- the query is a trial at a positive counter
  have htq : t ∈ l := mem_honestQueries.1 (ht ▸ List.getElem_mem hk)
  have hopos : 0 < (occurrenceOf (inputOf' t)).val := by
    have : o.val < (occurrenceOf (inputOf' t)).val := ho
    omega
  obtain ⟨lay, tree, leaf, c, htree, hkept, hc, rfl⟩ :=
    exists_trial_of_occurrenceOf_pos seed coins htq hopos
  have hc32 : c < 2 ^ counterBits := hc.trans_le (L.trialCount_le lay tree leaf)
  have hoc : o.val < c := by
    have : o.val < (occurrenceOf (L.trialInput lay tree leaf c)).val := ho
    rwa [L.occurrenceOf_trialInput lay tree leaf hc32] at this
  have ho32 : o.val < 2 ^ counterBits := hoc.trans hc32
  refine ⟨.inl (L.trialInput lay tree leaf o.val), ?_, ?_⟩
  · -- the smaller counter comes first
    obtain ⟨j, hj, hjt, hnot⟩ := exists_first_getElem htq
    have hbefore := TrialOrdered.mem_take L.trialOrdered_honestCallsOf L.parameter lay tree leaf
      (L.keyMessage lay tree leaf) c j hj hc32 hjt o.val hoc
    have hpre : firstOccurrences (l.take j) ++ [.inl (L.trialInput lay tree leaf c)] <+:
        honestQueries seed coins := by
      rw [hQ, ← firstOccurrences_append_singleton_of_not_mem hnot]
      have hsucc : l.take j ++ [.inl (L.trialInput lay tree leaf c)] = l.take (j + 1) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, hjt]
        rfl
      rw [hsucc]
      exact firstOccurrences_take_prefix l (j + 1)
    rw [take_eq_of_prefix_of_nodup hpre (nodup_honestQueries seed coins) hk ht,
      mem_firstOccurrences]
    exact hbefore
  · -- with the same fields, round and kind, at the smaller occurrence
    have hlen : idealRoundCount (.inl (L.trialInput lay tree leaf o.val)) =
        idealRoundCount (.inl (L.trialInput lay tree leaf c)) := by
      simp only [idealRoundCount, length_blocks, L.length_trialInput lay tree leaf o.val c]
    refine (mem_queryIndices_iff _ _).2 ⟨r, hlen ▸ hr, hrmax, ?_⟩
    simp only [coinIndexOf, inputOf', L.slotFields_trialInput, Prod.mk.injEq, true_and]
    exact ⟨L.slotFields_trialInput lay tree leaf c,
      Fin.ext (L.occurrenceOf_trialInput lay tree leaf ho32).symm⟩

/-- **The structural conditions of the bridge hold under every choice of coins.** -/
theorem indicesNodup_and_occurrencesSequential :
    IndicesNodup seed coins ∧ OccurrencesSequential seed coins :=
  ⟨indicesNodup seed coins, occurrencesSequential seed coins⟩

end structural

end leanSphincs.Quantum

end
