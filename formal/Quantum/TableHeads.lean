module

public import Quantum.TableSources
public import Quantum.SeedHeads

@[expose] public section

/-!
# The hybrid over the decomposed tables, the seed-keyed cells averaged

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §3.8): the head weights of
`Quantum/TableSources.lean` summed over the decomposed tables, with the seed averaged by
`Quantum/SeedHeads.lean`. A decomposed table is a key triple, an inner permutation and a seed;
the head weights at admissible coins are at most the head weights, which summed over the seeds
are at most `|MasterSeed|` times the Keccak-256 head weight plus one. The hybrid then reads:
`|Coins|` times the sum of the laws of the game is at most the laws at the pairs that are not
clean and admissible, plus the laws of the ideal game at the admissible pairs, plus
`2 √(N (|DecomposedTable| · N · sourceRate K · |Coins| + |SpongeKeys| · ∑_π ∑_coins ∑_j
(|MasterSeed| · keccakHeadWeight + 1)))` (`rpow_inv_two_card_nsmul_sum_gameLaw_le_heads`).

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Matrix Finset
open scoped Kronecker ENNReal NNReal ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable [Params]

namespace SufCma

variable (A : SchemeAdversary) (K : ℕ)

open scoped Classical in
/-- **The head weights over the decomposed tables**: at most `|SpongeKeys|` times, over the
inner permutations, the coins and the calls, `|MasterSeed|` times the Keccak-256 head weight
plus one. -/
theorem sum_headWeight_decomposedTable_le (N : ℕ) :
    ∑ θ₀ : DecomposedTable, ∑ coins, ∑ j ∈ range N,
        (if Admissible θ₀.2.1 θ₀.2.2 coins K then headWeight θ₀.2.1 θ₀.2.2 coins A j else 0) ≤
      Fintype.card (SpongeKeys RateBits CapacityBits) *
        ∑ π : Equiv.Perm SpongeState, ∑ coins, ∑ j ∈ range N,
          (Fintype.card MasterSeed * keccakHeadWeight π coins A j + 1) := by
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
      ≤ ∑ _keys : SpongeKeys RateBits CapacityBits, ∑ π : Equiv.Perm SpongeState, ∑ coins,
          ∑ j ∈ range N, (Fintype.card MasterSeed * keccakHeadWeight π coins A j + 1) := by
        refine Finset.sum_le_sum fun keys _ ↦ ?_
        rw [e2 keys]
        refine Finset.sum_le_sum fun π _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun coins _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine (Finset.sum_le_sum fun seed _ ↦ ?_).trans (sum_headWeight_le π coins A j)
        split_ifs
        · exact le_rfl
        · exact zero_le
    _ = Fintype.card (SpongeKeys RateBits CapacityBits) *
          ∑ π : Equiv.Perm SpongeState, ∑ coins, ∑ j ∈ range N,
            (Fintype.card MasterSeed * keccakHeadWeight π coins A j + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open scoped Classical in
/-- **The hybrid over the decomposed tables, the sources counted and the seeds averaged.** -/
theorem rpow_inv_two_card_nsmul_sum_gameLaw_le_heads {num_signatures : ℕ}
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
          ∑ π : Equiv.Perm SpongeState, ∑ coins, ∑ j ∈ range N,
            (Fintype.card MasterSeed * keccakHeadWeight π coins A j + 1))) ^ (2⁻¹ : ℝ) :=
  (rpow_inv_two_card_nsmul_sum_gameLaw_le A hsign K hN).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (mul_le_mul' le_rfl (add_le_add le_rfl (sum_headWeight_decomposedTable_le A K N)))
      (by norm_num))))

end SufCma

end leanSphincs.Quantum
