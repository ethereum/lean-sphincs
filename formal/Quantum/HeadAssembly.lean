module

public import Quantum.HeadBadFraction
public import Quantum.TableHeads

@[expose] public section

/-!
# The head weights in the table-level hybrid

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), the payload-keyed head cells: the
assembly. The table-level hybrid of `Quantum/TableHeads.lean`
(`rpow_inv_two_card_nsmul_sum_gameLaw_le_heads`) carries the head weights of the admissible
coins, summed over the decomposed tables and the calls. The honest indices are the same at
every seed (`honestIndices_seed`: the honest queries are the same once their seeds are
stripped, and the indices of a seed derivation do not read its seed), so admissible coins have
distinct indices at the seed `0`; summed over the seeds, the head weights of the admissible
coins are bounded through the free head weight (`sum_headWeight_admissible_le`), and summed
over the coins through the head rate and the coins with distinct indices failing the non-head
condition (`sum_freeHeadWeight_nodup_le`, `Quantum/HeadSources.lean`). This replaces the head
term of the hybrid by `|MasterSeed| · (headRate · |Coins| + bad π) + |Coins|` per inner
permutation and call (`sum_headWeight_decomposedTable_le_headRate`,
`rpow_inv_two_card_nsmul_sum_gameLaw_le_headRate`), and with the count of
`Quantum/HeadBadFraction.lean` by `|MasterSeed| · |Coins| · (headRate + honestRoundBound /
2^(8 · hashBytes)) + |Coins|` (`rpow_inv_two_card_nsmul_sum_gameLaw_le_headRate'`).

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Matrix Finset
open scoped Kronecker ENNReal NNReal ComplexOrder
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

/-! ## The honest indices at every seed -/

/-- The indices of an absorption depend on the input's fields and occurrence and on the number
of blocks alone. -/
theorem absorbIndices_congr {input input' : HashInput}
    (hfields : slotFields input = slotFields input')
    (hocc : occurrenceOf input = occurrenceOf input') :
    ∀ (round : ℕ) (l l' : List RateBits), l.length = l'.length →
      absorbIndices input round l = absorbIndices input' round l'
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => absurd h (by simp)
  | _, _ :: _, [], h => absurd h (by simp)
  | round, _ :: rest, _ :: rest', h => by
    simp only [absorbIndices]
    have hrest : rest.length = rest'.length := by simpa using h
    by_cases hround : round < maxRounds
    · rw [dite_eq_left hround, dite_eq_left hround,
        absorbIndices_congr hfields hocc (round + 1) rest rest' hrest]
      simp only [roundIndices, coinIndexOf, hfields, hocc]
    · rw [dite_eq_right hround, dite_eq_right hround]

/-- **The indices of an honest query do not read its seed.** -/
theorem queryIndices_unseedDomain (coins : Coins) (seed : MasterSeed) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed)) :
    queryIndices (unseedDomain t) = queryIndices t := by
  rcases t with input | ⟨input, read⟩
  · rfl
  · obtain ⟨parameter, domain, rfl⟩ := exists_keygenHashInput_of_mem_queries coins seed ht
    simp only [queryIndices, unseedDomain, inputOf', blocksOf, unseed_keygenHashInput]
    have hfields : slotFields (bytesLE hashBytes parameter ++
        fieldBytes (keygenDomainFields domain)) = keygenDomainFields domain := by
      rw [slotFields, List.drop_left' (length_bytesLE_parameter parameter)]
      have := fieldsOfBytes_fieldBytes (keygenDomainFields domain) []
      rwa [List.append_nil] at this
    refine absorbIndices_congr ?_ ?_ 0 _ _ ?_
    · rw [hfields, slotFields_keygenHashInput]
    · rw [occurrenceOf_of_type_ne (by rw [hfields]; exact type_keygenDomainFields_ne_seven _),
        occurrenceOf_keygenHashInput]
    · simp only [List.length_append, length_blocks, length_bytesLE_parameter, fieldBytes_length,
        length_keygenHashInput]
      have := hashBytes_eq
      omega

/-- **The honest indices are the same at every seed.** -/
theorem honestIndices_seed (coins : Coins) (seed seed' : MasterSeed) :
    honestIndices seed coins = honestIndices seed' coins := by
  have h : ∀ seed, honestIndices seed coins =
      ((queries (coinHashes coins) (honestCallsOf seed)).map unseedDomain).flatMap queryIndices :=
    fun seed ↦ by
      unfold honestIndices
      rw [List.flatMap_map]
      exact List.flatMap_congr fun t ht ↦ (queryIndices_unseedDomain coins seed ht).symm
  rw [h seed, h seed', map_unseedDomain_queries_honestCallsOf coins seed seed']

/-- **Distinct indices at one seed are distinct indices at every seed.** -/
theorem indicesNodup_seed (coins : Coins) (seed seed' : MasterSeed) :
    IndicesNodup seed coins ↔ IndicesNodup seed' coins := by
  rw [IndicesNodup, IndicesNodup, honestIndices_seed coins seed seed']

namespace SufCma

variable (π : Equiv.Perm SpongeState) (A : SchemeAdversary)

/-! ## The head weights of the admissible coins -/

open scoped Classical in
/-- **The head weights of the admissible coins summed over the seeds**: at most `|MasterSeed|`
times the free head weight plus one, at the coins with distinct indices. -/
theorem sum_headWeight_admissible_le (coins : Coins) (K j : ℕ) :
    ∑ seed, (if Admissible π seed coins K then headWeight π seed coins A j else 0) ≤
      if IndicesNodup 0 coins then
        Fintype.card MasterSeed * freeHeadWeight π coins A j + 1 else 0 := by
  by_cases hnodup : IndicesNodup 0 coins
  · simp only [hnodup, ↓reduceIte]
    refine (Finset.sum_le_sum fun seed _ ↦ ?_).trans (sum_headWeight_le_free π coins A j)
    split_ifs
    · exact le_rfl
    · exact zero_le
  · simp only [hnodup, ↓reduceIte]
    refine le_of_eq (Finset.sum_eq_zero fun seed _ ↦ ?_)
    rw [ite_eq_right_iff]
    intro hadm
    exact absurd ((indicesNodup_seed coins seed 0).1 hadm.2.1) hnodup

open scoped Classical in
/-- **The free head weights at the coins with distinct indices, summed over the coins**: at
most `|MasterSeed|` times the head rate per coin plus the coins with distinct indices failing
the non-head condition, plus one per coin. -/
theorem sum_freeHeadWeight_nodup_le (j : ℕ) :
    ∑ coins, (if IndicesNodup 0 coins then
        Fintype.card MasterSeed * freeHeadWeight π coins A j + 1 else 0) ≤
      Fintype.card MasterSeed * (headRate * Fintype.card Coins +
        #(univ.filter fun coins ↦ IndicesNodup 0 coins ∧ ¬ GoodNonHeads π coins)) +
        Fintype.card Coins := by
  calc ∑ coins, (if IndicesNodup 0 coins then
          Fintype.card MasterSeed * freeHeadWeight π coins A j + 1 else 0)
      ≤ ∑ coins, (Fintype.card MasterSeed * (sourcedHeadWeight π A coins j +
          if IndicesNodup 0 coins ∧ ¬ GoodNonHeads π coins then 1 else 0) + 1) := by
        refine Finset.sum_le_sum fun coins _ ↦ ?_
        by_cases hnodup : IndicesNodup 0 coins
        · simp only [hnodup, ↓reduceIte, true_and]
          refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
          refine (freeHeadWeight_le_sourced π A coins j).trans (add_le_add le_rfl ?_)
          split_ifs <;> exact le_rfl
        · simp only [hnodup, ↓reduceIte]
          exact zero_le
    _ = Fintype.card MasterSeed * (∑ coins, sourcedHeadWeight π A coins j +
          ∑ coins, if IndicesNodup 0 coins ∧ ¬ GoodNonHeads π coins then (1 : ℝ≥0∞) else 0) +
          Fintype.card Coins := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
        refine add_le_add (mul_le_mul' le_rfl
          (add_le_add (sum_sourcedHeadWeight_le π A j) (le_of_eq ?_))) le_rfl
        rw [Finset.sum_boole]

end SufCma

namespace SufCma

variable (A : SchemeAdversary) (K : ℕ)

open scoped Classical in
/-- **The head weights of the admissible coins over the decomposed tables**: at most
`|SpongeKeys|` times, over the inner permutations and the calls, `|MasterSeed|` times the head
rate per coin plus the coins with distinct indices failing the non-head condition, plus one
per coin. -/
theorem sum_headWeight_decomposedTable_le_headRate (N : ℕ) :
    ∑ θ₀ : DecomposedTable, ∑ coins, ∑ j ∈ range N,
        (if Admissible θ₀.2.1 θ₀.2.2 coins K then headWeight θ₀.2.1 θ₀.2.2 coins A j else 0) ≤
      Fintype.card (SpongeKeys RateBits CapacityBits) *
        ∑ π : Equiv.Perm SpongeState, ∑ _j ∈ range N,
          (Fintype.card MasterSeed * (headRate * Fintype.card Coins +
            #(univ.filter fun coins ↦ IndicesNodup 0 coins ∧ ¬ GoodNonHeads π coins)) +
            Fintype.card Coins) := by
  have e1 : ∑ θ₀ : DecomposedTable, ∑ coins, ∑ j ∈ range N,
      (if Admissible θ₀.2.1 θ₀.2.2 coins K then headWeight θ₀.2.1 θ₀.2.2 coins A j else 0) =
      ∑ keys : SpongeKeys RateBits CapacityBits, ∑ tail : Equiv.Perm SpongeState × MasterSeed,
        ∑ coins, ∑ j ∈ range N,
          (if Admissible tail.1 tail.2 coins K then headWeight tail.1 tail.2 coins A j else 0) :=
    Fintype.sum_prod_type _
  have e2 : ∀ keys : SpongeKeys RateBits CapacityBits,
      ∑ tail : Equiv.Perm SpongeState × MasterSeed, ∑ coins, ∑ j ∈ range N,
        (if Admissible tail.1 tail.2 coins K then headWeight tail.1 tail.2 coins A j else 0) =
      ∑ π : Equiv.Perm SpongeState, ∑ seed, ∑ coins, ∑ j ∈ range N,
        (if Admissible π seed coins K then headWeight π seed coins A j else 0) :=
    fun _ ↦ Fintype.sum_prod_type _
  rw [e1]
  calc ∑ keys : SpongeKeys RateBits CapacityBits, ∑ tail : Equiv.Perm SpongeState × MasterSeed,
        ∑ coins, ∑ j ∈ range N,
          (if Admissible tail.1 tail.2 coins K then headWeight tail.1 tail.2 coins A j else 0)
      ≤ ∑ _keys : SpongeKeys RateBits CapacityBits, ∑ π : Equiv.Perm SpongeState,
          ∑ _j ∈ range N, (Fintype.card MasterSeed * (headRate * Fintype.card Coins +
            #(univ.filter fun coins ↦ IndicesNodup 0 coins ∧ ¬ GoodNonHeads π coins)) +
            Fintype.card Coins) := by
        refine Finset.sum_le_sum fun keys _ ↦ ?_
        rw [e2 keys]
        refine Finset.sum_le_sum fun π _ ↦ ?_
        calc ∑ seed, ∑ coins, ∑ j ∈ range N,
              (if Admissible π seed coins K then headWeight π seed coins A j else 0)
            = ∑ coins, ∑ seed, ∑ j ∈ range N,
              (if Admissible π seed coins K then headWeight π seed coins A j else 0) :=
              Finset.sum_comm
          _ = ∑ coins, ∑ j ∈ range N, ∑ seed,
              (if Admissible π seed coins K then headWeight π seed coins A j else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ j ∈ range N, ∑ coins, ∑ seed,
              (if Admissible π seed coins K then headWeight π seed coins A j else 0) :=
              Finset.sum_comm
          _ ≤ _ := Finset.sum_le_sum fun j _ ↦
              (Finset.sum_le_sum fun coins _ ↦ sum_headWeight_admissible_le π A coins K j).trans
                (sum_freeHeadWeight_nodup_le π A j)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open scoped Classical in
/-- **The hybrid over the decomposed tables, the head weights through the head rate and the
non-head count.** -/
theorem rpow_inv_two_card_nsmul_sum_gameLaw_le_headRate {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    (Fintype.card Coins • ∑ θ, gameLaw θ A {true}) ^ (2⁻¹ : ℝ) ≤
      (∑ θ₀ : DecomposedTable, ∑ coins,
          (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then 0 else
            tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) ^ (2⁻¹ : ℝ) +
      2 * (N * (Fintype.card DecomposedTable * (N * (sourceRate K * Fintype.card Coins)) +
        Fintype.card (SpongeKeys RateBits CapacityBits) *
          ∑ π : Equiv.Perm SpongeState, ∑ _j ∈ range N,
            (Fintype.card MasterSeed * (headRate * Fintype.card Coins +
              #(univ.filter fun coins ↦ IndicesNodup 0 coins ∧ ¬ GoodNonHeads π coins)) +
              Fintype.card Coins))) ^ (2⁻¹ : ℝ) :=
  (rpow_inv_two_card_nsmul_sum_gameLaw_le A hsign K hN).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (mul_le_mul' le_rfl (add_le_add le_rfl (sum_headWeight_decomposedTable_le_headRate A K N)))
      (by norm_num))))

open scoped Classical in
/-- **The hybrid over the decomposed tables, the head term in closed form**: per inner
permutation and call, `|MasterSeed| · |Coins| · (headRate + honestRoundBound / 2^(8 ·
hashBytes)) + |Coins|`. -/
theorem rpow_inv_two_card_nsmul_sum_gameLaw_le_headRate' {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    (Fintype.card Coins • ∑ θ, gameLaw θ A {true}) ^ (2⁻¹ : ℝ) ≤
      (∑ θ₀ : DecomposedTable, ∑ coins,
          (if Clean θ₀.2.1 θ₀.2.2 coins ∧ Admissible θ₀.2.1 θ₀.2.2 coins K then 0 else
            tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) ^ (2⁻¹ : ℝ) +
      2 * (N * (Fintype.card DecomposedTable * (N * (sourceRate K * Fintype.card Coins)) +
        Fintype.card (SpongeKeys RateBits CapacityBits) * (Fintype.card (Equiv.Perm SpongeState) *
          (N * (Fintype.card MasterSeed * (headRate * Fintype.card Coins + Fintype.card Coins *
            (honestRoundBound * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹)) +
            Fintype.card Coins))))) ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_card_nsmul_sum_gameLaw_le_headRate A K hsign hN).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl ?_))) (by norm_num))))
  refine (Finset.sum_le_sum fun π _ ↦ Finset.sum_le_sum fun _j _ ↦ add_le_add (mul_le_mul' le_rfl
    (add_le_add le_rfl (fraction_not_goodNonHeads_le π))) le_rfl).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]

end SufCma

end leanSphincs.Quantum

end
