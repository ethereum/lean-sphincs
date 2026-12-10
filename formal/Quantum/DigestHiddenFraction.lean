module

public import Quantum.DigestHitFraction
public import Quantum.SeedFiberNumbers
public import Quantum.HonestLazy

@[expose] public section

/-!
# The fraction of tables with a digest position at a hidden position

Slice S6 of `quantum-security/qrpm-design.md` (§3.4, §7.5), part 4: the digest positions of the
signed messages' attempts against the hidden positions of the seed stage, counted over the
seed, as the design note's §7.5 prescribes. On a table good for the randomizer exchange and
not bad for the honest calls, the honest attempt inputs are functions of the seed-stage public
part alone (`publicAttemptInput`, `honestAttemptInput_eq_public`: the parameter and the root
are the public table's, and `R_0` is the public evaluation of the randomizer input, whose one
round reads no hidden position). A digest call is one block, so its position is a hidden
position for few seeds: under the seed-fiber condition on the explicit chains
(`GoodPublicFibers P 2`, which a uniform public part fails for at most `2^-182`), at most
`2 · chainSteps` seeds whose table is in the good set of the seed stage
(`card_filter_hidden_le_public`). So the tables with a digest position at a hidden position
are at most a `L · 2 · chainSteps / 2^256` fraction, plus `L` times the fraction of tables
outside the good set of the seed stage and the `2^-182` of the public parts failing the
condition, `L` the number of attempts.

* **The attempt inputs as functions of the public part.** `publicAttemptInput P messages label`,
  `honestAttemptInput_eq_public`.
* **The count over the seed.** `card_filter_attempt_hidden_le`: at a public part satisfying the
  condition, an attempt input reads a hidden position for at most the seeds outside the good
  set plus `2 · chainSteps`.
* **The event and its fraction.** `DigestHidden m root messages`, `hiddenCoordinates` (the
  tables with slots as the public part, the κ-slots, the slots, and the seed),
  `fraction_digestHidden_le`.

**What is not here.** The assembly of the terms into the fraction of tables that are not good
for the digest exchange.

**Status.** This file counts tables: no security bound is stated. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal
open leanSphincs.Keccak (rate padFirst padBlock)

namespace leanSphincs.Quantum

variable [Params]

/-! ## The attempt inputs as functions of the public part -/

/-- **The attempt input at a public part**: the digest input of a labelled attempt at the public
table's parameter and root, from its `R_0`. -/
noncomputable def publicAttemptInput (P : PublicTable) (messages : Fin signatureLimit → Message)
    (label : AttemptLabel) : HashInput :=
  messageDigestInput (publicTable P 0).parameter (publicTable P 0).root (messages label.1)
    (attemptRandomness ((publicTable P 0).walkStart (messages label.1)) label.2)

theorem length_publicAttemptInput_lt (P : PublicTable) (messages : Fin signatureLimit → Message)
    (label : AttemptLabel) : (publicAttemptInput P messages label).length < rate :=
  length_messageDigestInput_lt _ _ _ _

section publicPart

variable {θ : PrfTable} (hgood : GoodSeedStage θ.1)
  (hkeygen : ∀ t ∈ queries (decomposedTable θ.1.1).hashes
    (Seeded.keygenFromSeed θ.1.1.2.2 : OracleComp SchemeHashSpec _), GoodQuery θ.1 t)
include hgood hkeygen

/-- The honest `SK.prf` is the public table's. -/
theorem prf_eq_publicTable :
    (decomposedTable θ.1.1).prf = (publicTable (seedReparam θ.1).1 0).prf := by
  have h := congrArg Seeded.SecretKey.prf (secretKey_eq_publicTable hgood hkeygen)
  rw [SeededHashes.secretKey_prf, SeededHashes.secretKey_prf] at h
  exact h.trans ((publicTable_agree _ _ _).prf)

/-- The honest root is the public table's. -/
theorem root_eq_publicTable :
    (decomposedTable θ.1.1).root = (publicTable (seedReparam θ.1).1 0).root :=
  congrArg PublicKey.root (publicKey_eq_publicTable hgood hkeygen 0)

/-- **The honest `R_0` of a message is the public table's**, when its randomizer position is no
hidden position. -/
theorem walkStart_eq_publicTable (message : Message)
    (hnothidden : NotHidden θ.1 (randomizerPosition θ message)) :
    (decomposedTable θ.1.1).walkStart message =
      (publicTable (seedReparam θ.1).1 0).walkStart message := by
  have hquery : GoodQuery θ.1 (.inl (randomizerHashInput (decomposedTable θ.1.1).prf
      (decomposedTable θ.1.1).parameter message)) := by
    refine ⟨derivationOf_randomizerHashInput _ _ _ _, fun capacity hcapacity ↦ ?_⟩
    rw [roundCapacities_one_block _ _ (by rw [length_randomizerHashInput, hashBytes_eq]; decide),
      List.mem_singleton] at hcapacity
    rw [hcapacity]
    exact hnothidden
  have h := publicHashes_eq_hashes hgood _ hquery
  have hk : (decomposedTable θ.1.1).keccakValue (randomizerHashInput (decomposedTable θ.1.1).prf
      (decomposedTable θ.1.1).parameter message) =
      (publicTable (seedReparam θ.1).1 0).keccakValue (randomizerHashInput
        (decomposedTable θ.1.1).prf (decomposedTable θ.1.1).parameter message) := by
    rw [SeededHashes.keccakValue, SeededHashes.keccakValue]
    exact congrArg Id.run h.symm
  rw [SeededHashes.walkStart, SeededHashes.walkStart, SeededHashes.walkOutput,
    SeededHashes.walkOutput, publicTable_parameter, publicParameter_seedReparam hgood,
    ← prf_eq_publicTable hgood hkeygen, hk]

/-- **The honest attempt inputs are functions of the public part**, on a table in the good set
of the seed stage whose key generation's queries are good, for the messages whose randomizer
positions are no hidden positions. -/
theorem honestAttemptInput_eq_public (messages : Fin signatureLimit → Message)
    (hnothidden : ∀ j, NotHidden θ.1 (randomizerPosition θ (messages j))) (label : AttemptLabel) :
    honestAttemptInput θ messages label =
      publicAttemptInput (seedReparam θ.1).1 messages label := by
  rw [honestAttemptInput, publicAttemptInput, publicTable_parameter,
    publicParameter_seedReparam hgood, ← root_eq_publicTable hgood hkeygen,
    walkStart_eq_publicTable hgood hkeygen _ (hnothidden label.1)]

end publicPart

/-! ## The count over the seed -/

open scoped Classical in
/-- **An attempt input reads a hidden position for few seeds**, at a public part satisfying the
seed-fiber condition on the explicit chains: at most the seeds whose table is outside the good
set of the seed stage plus `chainSteps · bound`. -/
theorem card_filter_attempt_hidden_le {P : PublicTable} {bound : ℕ}
    (hgood : GoodPublicFibers P bound) {input : HashInput} (hlength : input.length < rate) :
    #(univ.filter fun seed : MasterSeed ↦
      ¬ ∀ capacity ∈ roundCapacities (tableOf P seed).1.1 (tableOf P seed).1.2.1 0
        (blocks padFirst input), NotHidden (tableOf P seed) capacity) ≤
      #(univ.filter fun seed : MasterSeed ↦ ¬ GoodSeedStage (tableOf P seed)) +
        chainSteps * bound := by
  refine (card_filter_le_card_filter_of_imp _
    (fun seed : MasterSeed ↦
      ¬ NotHidden (tableOf P seed)
        (roundCapacity P.1 P.2.1 (blockBits (padBlock padFirst input), 0)))
    fun seed h ↦ ?_).trans (card_filter_hidden_le_public hgood _)
  intro hnot
  refine h fun capacity hcapacity ↦ ?_
  rw [roundCapacities_one_block _ _ hlength, List.mem_singleton,
    roundCapacity_tableOf] at hcapacity
  exact hcapacity ▸ hnot

/-! ## The event and its fraction -/

/-- **A digest position at a hidden position**, on a table good for the randomizer exchange and
not bad for the honest calls. -/
def DigestHidden (m : Finset Message) (root : Digest) (messages : Fin signatureLimit → Message)
    (z : (PrfTable × RandomizerSlots) × DigestSlots) : Prop :=
  GoodRandomizerTable m root messages z.1.1 ∧ ¬ BadTable honestCallsOf z.1.1.1 ∧
    ∃ label, ¬ NotHidden z.1.1.1 (honestDigestPosition z.1.1 messages label)

/-- The slots are a finite type (the instances of this and the next two declarations are given
explicitly, as in `Quantum/RandomizerExchange.lean`). -/
instance instFintypeSlotsTriple : Fintype (KappaSlots × RandomizerSlots × DigestSlots) :=
  instFintypeProd _ _

instance instFintypePublicCoordinates :
    Fintype (PublicTable × KappaSlots × RandomizerSlots × DigestSlots) :=
  instFintypeProd _ _

/-- **The tables with slots as the public part, the κ-slots, the slots and the seed.** -/
noncomputable def hiddenCoordinates :
    (PrfTable × RandomizerSlots) × DigestSlots ≃
      (PublicTable × KappaSlots × RandomizerSlots × DigestSlots) × MasterSeed where
  toFun z := (((seedReparam z.1.1.1).1, z.1.1.2, z.1.2, z.2), (seedReparam z.1.1.1).2)
  invFun y := (((seedReparam.symm (y.1.1, y.2), y.1.2.1), y.1.2.2.1), y.1.2.2.2)
  left_inv z := by
    obtain ⟨⟨⟨θ, κ⟩, r⟩, δ⟩ := z
    show (((seedReparam.symm ((seedReparam θ).1, (seedReparam θ).2), κ), r), δ) = _
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv y := by
    obtain ⟨⟨P, κ, r, δ⟩, seed⟩ := y
    show (((seedReparam (seedReparam.symm (P, seed))).1, κ, r, δ),
      (seedReparam (seedReparam.symm (P, seed))).2) = _
    rw [Equiv.apply_symm_apply]

theorem hiddenCoordinates_symm_apply (P : PublicTable) (κ : KappaSlots) (r : RandomizerSlots)
    (δ : DigestSlots) (seed : MasterSeed) :
    hiddenCoordinates.symm ((P, κ, r, δ), seed) = (((tableOf P seed, κ), r), δ) :=
  rfl

/-- The coordinates are a finite type (the instance is given explicitly). -/
instance instFintypeHiddenCoordinates :
    Fintype ((PublicTable × KappaSlots × RandomizerSlots × DigestSlots) × MasterSeed) :=
  instFintypeProd _ _

/-- The honest digest position of an attempt is the one capacity its input's round reads. -/
theorem honestDigestPosition_mem_roundCapacities (θ : PrfTable)
    (messages : Fin signatureLimit → Message) (label : AttemptLabel) :
    honestDigestPosition θ messages label ∈
      roundCapacities θ.1.1.1 θ.1.1.2.1 0
        (blocks padFirst (honestAttemptInput θ messages label)) := by
  unfold honestAttemptInput
  rw [roundCapacities_one_block _ _ (length_messageDigestInput_lt _ _ _ _), List.mem_singleton]
  rfl

open scoped Classical in
/-- **At a public part satisfying the condition, the seeds with a digest position at a hidden
position are few**: at most `L` times the seeds outside the good set plus `L · 2 · chainSteps`. -/
theorem card_filter_digestHidden_at_le (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) {P : PublicTable} (hgood : GoodPublicFibers P 2)
    (κ : KappaSlots) (r : RandomizerSlots) (δ : DigestSlots) :
    #(univ.filter fun seed : MasterSeed ↦
        DigestHidden m root messages (hiddenCoordinates.symm ((P, κ, r, δ), seed))) ≤
      Fintype.card AttemptLabel *
        (#(univ.filter fun seed : MasterSeed ↦ ¬ GoodSeedStage (tableOf P seed)) +
          chainSteps * 2) := by
  have hunion := card_filter_exists_le (K := MasterSeed) (univ : Finset AttemptLabel)
    (fun label seed ↦ ¬ ∀ capacity ∈
      roundCapacities (tableOf P seed).1.1 (tableOf P seed).1.2.1 0
        (blocks padFirst (publicAttemptInput P messages label)),
          NotHidden (tableOf P seed) capacity)
    (fun seed ↦ DigestHidden m root messages (hiddenCoordinates.symm ((P, κ, r, δ), seed)))
    fun seed h ↦ by
      rw [hiddenCoordinates_symm_apply] at h
      obtain ⟨hθ, hbad, label, hhidden⟩ := h
      have hθ' : GoodRandomizerTable m root messages (tableOf P seed, κ) := hθ
      have hbad' : ¬ BadTable honestCallsOf (tableOf P seed) := hbad
      have hhidden' : ¬ NotHidden (tableOf P seed)
          (honestDigestPosition (tableOf P seed, κ) messages label) := hhidden
      refine ⟨label, mem_univ _, fun hall ↦ hhidden' ?_⟩
      have hkeygen : ∀ t ∈ queries (decomposedTable (tableOf P seed).1).hashes
          (Seeded.keygenFromSeed (tableOf P seed).1.2.2 : OracleComp SchemeHashSpec _),
          GoodQuery (tableOf P seed) t := fun t ht ↦
        goodQuery_honest _ hbad' t (by
          show t ∈ queries (decomposedTable (tableOf P seed).1).toSeededHashes.hashes
            (honestCallsOf (decomposedTable (tableOf P seed).1).toSeededHashes.seed)
          rw [SeededHashes.queries_honestCallsOf, List.mem_append]
          exact Or.inl ht)
      have hpub := honestAttemptInput_eq_public (θ := (tableOf P seed, κ)) hθ'.seedStage hkeygen
        messages (fun j ↦ hθ'.randomizer_notHidden _ (hθ'.mem j)) label
      rw [seedReparam_tableOf] at hpub
      have hmem := honestDigestPosition_mem_roundCapacities (tableOf P seed, κ) messages label
      rw [hpub] at hmem
      exact hall _ hmem
  refine hunion.trans ?_
  calc (∑ label : AttemptLabel, #(univ.filter fun seed : MasterSeed ↦
        ¬ ∀ capacity ∈ roundCapacities (tableOf P seed).1.1 (tableOf P seed).1.2.1 0
          (blocks padFirst (publicAttemptInput P messages label)),
            NotHidden (tableOf P seed) capacity))
      ≤ ∑ _label : AttemptLabel,
          (#(univ.filter fun seed : MasterSeed ↦ ¬ GoodSeedStage (tableOf P seed)) +
            chainSteps * 2) :=
        sum_le_sum fun label _ ↦
          card_filter_attempt_hidden_le hgood (length_publicAttemptInput_lt P messages label)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

/-- The arithmetic of the three terms, over plain variables: `Pc` public parts, `S` seeds, `K`
κ-slots with randomizer and digest slots, `cs` chain steps. -/
theorem digestHidden_arith (e L bS bP Pc K S cs : ℕ) (hS : S ≠ 0) (hP : Pc ≠ 0)
    (he : e ≤ L * (bS * K) + L * (2 * cs) * (Pc * K) + bP * K * S) :
    (e : ℝ≥0∞) / (Pc * K * S : ℕ) ≤
      (L : ℕ) * ((bS : ℝ≥0∞) / (Pc * S : ℕ)) + ((L * (2 * cs) : ℕ) : ℝ≥0∞) / (S : ℕ) +
        (bP : ℝ≥0∞) / (Pc : ℕ) := by
  refine (ENNReal.div_le_div_right (Nat.cast_le.2 he) _).trans ?_
  rw [Nat.cast_add, Nat.cast_add, ENNReal.add_div, ENNReal.add_div]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [show L * (bS * K) = L * bS * K from (Nat.mul_assoc _ _ _).symm]
    calc ((L * bS * K : ℕ) : ℝ≥0∞) / (Pc * K * S : ℕ) ≤ ((L * bS : ℕ) : ℝ≥0∞) / (Pc * S : ℕ) :=
          natCast_div_le_natCast_div (Nat.mul_ne_zero hP hS) (le_of_eq (by ring))
      _ = _ := by rw [Nat.cast_mul L bS, mul_div_assoc]
  · exact natCast_div_le_natCast_div hS (le_of_eq (by ring))
  · exact natCast_div_le_natCast_div hP (le_of_eq (by ring))

/-- The sum over the public parts of the seeds outside the good set is the number of slotted
tables outside it. -/
theorem sum_card_filter_not_goodSeedStage :
    (∑ P : PublicTable, #(univ.filter fun seed : MasterSeed ↦ ¬ GoodSeedStage (tableOf P seed))) =
      #(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) := by
  rw [card_filter_equiv_eq seedReparam (fun θ : SlottedTable ↦ ¬ GoodSeedStage θ)
    (fun y : PublicTable × MasterSeed ↦ ¬ GoodSeedStage (tableOf y.1 y.2)) fun θ ↦ by
      rw [tableOf, Prod.mk.eta, Equiv.symm_apply_apply],
    card_filter_pair_sum (fun y : PublicTable × MasterSeed ↦ ¬ GoodSeedStage (tableOf y.1 y.2))
      (fun P seed ↦ ¬ GoodSeedStage (tableOf P seed)) fun _ ↦ Iff.rfl]

open scoped Classical in
/-- **The tables with a digest position at a hidden position** are at most `L` times the
fraction of slotted tables outside the good set of the seed stage, plus `L · 2 · chainSteps /
2^256`, plus the fraction of public parts failing the seed-fiber condition on the explicit
chains (`2^-182`), `L` the number of attempts. -/
theorem fraction_digestHidden_le (m : Finset Message) (root : Digest)
    (messages : Fin signatureLimit → Message) :
    (#(univ.filter (DigestHidden m root messages)) : ℝ≥0∞) /
        Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) ≤
      (Fintype.card AttemptLabel : ℕ) *
          ((#(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) : ℝ≥0∞) /
            Fintype.card SlottedTable) +
        ((Fintype.card AttemptLabel * (2 * chainSteps) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        (#(univ.filter fun P : PublicTable ↦ ¬ GoodPublicFibers P 2) : ℝ≥0∞) /
          Fintype.card PublicTable := by
  -- The count in the coordinates, as a sum over the public coordinates.
  have hsum : #(univ.filter (DigestHidden m root messages)) =
      ∑ a : PublicTable × KappaSlots × RandomizerSlots × DigestSlots,
        #(univ.filter fun seed : MasterSeed ↦
          DigestHidden m root messages (hiddenCoordinates.symm (a, seed))) := by
    rw [card_filter_equiv_eq hiddenCoordinates (DigestHidden m root messages)
      (fun y ↦ DigestHidden m root messages (hiddenCoordinates.symm y)) fun z ↦ by
        rw [Equiv.symm_apply_apply]]
    exact card_filter_pair_sum _ (fun a seed ↦ DigestHidden m root messages
      (hiddenCoordinates.symm (a, seed))) fun _ ↦ Iff.rfl
  -- Every public coordinate: the good ones by the seed count, the bad ones by all seeds.
  have hbound : ∀ a : PublicTable × KappaSlots × RandomizerSlots × DigestSlots,
      #(univ.filter fun seed : MasterSeed ↦
        DigestHidden m root messages (hiddenCoordinates.symm (a, seed))) ≤
      Fintype.card AttemptLabel *
        (#(univ.filter fun seed : MasterSeed ↦ ¬ GoodSeedStage (tableOf a.1 seed)) +
          chainSteps * 2) +
      (if GoodPublicFibers a.1 2 then 0 else Fintype.card MasterSeed) := by
    intro a
    obtain ⟨P, κ, r, δ⟩ := a
    by_cases hgood : GoodPublicFibers P 2
    · rw [ite_eq_left hgood, Nat.add_zero]
      exact card_filter_digestHidden_at_le m root messages hgood κ r δ
    · rw [ite_eq_right hgood]
      exact le_add_left (card_le_univ _)
  have htotal : #(univ.filter (DigestHidden m root messages)) ≤
      Fintype.card AttemptLabel *
          (#(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) *
            Fintype.card (KappaSlots × RandomizerSlots × DigestSlots)) +
        Fintype.card AttemptLabel * (2 * chainSteps) *
          (Fintype.card PublicTable * Fintype.card (KappaSlots × RandomizerSlots × DigestSlots)) +
        #(univ.filter fun P : PublicTable ↦ ¬ GoodPublicFibers P 2) *
          Fintype.card (KappaSlots × RandomizerSlots × DigestSlots) * Fintype.card MasterSeed := by
    have hite : (∑ P : PublicTable, if GoodPublicFibers P 2 then 0 else Fintype.card MasterSeed) =
        #(univ.filter fun P : PublicTable ↦ ¬ GoodPublicFibers P 2) * Fintype.card MasterSeed := by
      rw [card_filter, sum_mul]
      refine sum_congr rfl fun P _ ↦ ?_
      by_cases hP : GoodPublicFibers P 2
      · rw [ite_eq_left hP, ite_eq_right (not_not.2 hP), Nat.zero_mul]
      · rw [ite_eq_right hP, ite_eq_left hP, Nat.one_mul]
    have h1 : (∑ a : PublicTable × KappaSlots × RandomizerSlots × DigestSlots,
        Fintype.card AttemptLabel *
          (#(univ.filter fun seed : MasterSeed ↦ ¬ GoodSeedStage (tableOf a.1 seed)) +
            chainSteps * 2)) =
        Fintype.card AttemptLabel *
            (#(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) *
              Fintype.card (KappaSlots × RandomizerSlots × DigestSlots)) +
          Fintype.card AttemptLabel * (2 * chainSteps) *
            (Fintype.card PublicTable *
              Fintype.card (KappaSlots × RandomizerSlots × DigestSlots)) := by
      rw [Fintype.sum_prod_type (f := fun a : PublicTable ×
        (KappaSlots × RandomizerSlots × DigestSlots) ↦ Fintype.card AttemptLabel *
          (#(univ.filter fun seed : MasterSeed ↦ ¬ GoodSeedStage (tableOf a.1 seed)) +
            chainSteps * 2))]
      dsimp only
      have hinner : ∀ P : PublicTable, (∑ _y : KappaSlots × RandomizerSlots × DigestSlots,
          Fintype.card AttemptLabel *
            (#(univ.filter fun seed : MasterSeed ↦ ¬ GoodSeedStage (tableOf P seed)) +
              chainSteps * 2)) =
          Fintype.card (KappaSlots × RandomizerSlots × DigestSlots) * (Fintype.card AttemptLabel *
            (#(univ.filter fun seed : MasterSeed ↦ ¬ GoodSeedStage (tableOf P seed)) +
              chainSteps * 2)) := fun P ↦ by
        rw [sum_const, card_univ, smul_eq_mul]
      rw [sum_congr rfl fun P _ ↦ hinner P, ← mul_sum, ← mul_sum, sum_add_distrib,
        sum_card_filter_not_goodSeedStage, sum_const, card_univ, smul_eq_mul]
      ring
    have h2 : (∑ a : PublicTable × KappaSlots × RandomizerSlots × DigestSlots,
        if GoodPublicFibers a.1 2 then 0 else Fintype.card MasterSeed) =
        #(univ.filter fun P : PublicTable ↦ ¬ GoodPublicFibers P 2) *
          Fintype.card (KappaSlots × RandomizerSlots × DigestSlots) * Fintype.card MasterSeed := by
      rw [Fintype.sum_prod_type (f := fun a : PublicTable ×
        (KappaSlots × RandomizerSlots × DigestSlots) ↦
          if GoodPublicFibers a.1 2 then 0 else Fintype.card MasterSeed)]
      dsimp only
      have hinner : ∀ P : PublicTable, (∑ _y : KappaSlots × RandomizerSlots × DigestSlots,
          if GoodPublicFibers P 2 then 0 else Fintype.card MasterSeed) =
          Fintype.card (KappaSlots × RandomizerSlots × DigestSlots) *
            (if GoodPublicFibers P 2 then 0 else Fintype.card MasterSeed) := fun P ↦ by
        rw [sum_const, card_univ, smul_eq_mul]
      rw [sum_congr rfl fun P _ ↦ hinner P, ← mul_sum, hite]
      ring
    rw [hsum]
    refine (sum_le_sum fun a _ ↦ hbound a).trans (le_of_eq ?_)
    rw [sum_add_distrib, h1, h2]
  rw [show Fintype.card ((PrfTable × RandomizerSlots) × DigestSlots) =
    Fintype.card PublicTable * Fintype.card (KappaSlots × RandomizerSlots × DigestSlots) *
      Fintype.card MasterSeed by
      rw [Fintype.card_congr hiddenCoordinates,
        Fintype.card_prod (PublicTable × KappaSlots × RandomizerSlots × DigestSlots) MasterSeed,
        Fintype.card_prod PublicTable (KappaSlots × RandomizerSlots × DigestSlots)],
    show Fintype.card SlottedTable = Fintype.card PublicTable * Fintype.card MasterSeed by
      rw [Fintype.card_congr seedReparam, Fintype.card_prod PublicTable MasterSeed],
    ← card_masterSeed]
  exact digestHidden_arith _ _ _ _ _ _ _ _ Fintype.card_ne_zero Fintype.card_ne_zero htotal

end leanSphincs.Quantum

end
