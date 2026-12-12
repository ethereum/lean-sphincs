module

public import Quantum.SeedData
public import Quantum.SectorBound

@[expose] public section

/-!
# The head weights summed over the seeds

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, the seed-keyed cells): the head cells of
the honest queries (`headCells`, the first blocks of the honest queries) are the head cells of
the Keccak-256 inputs of the pool, the same at every seed, and the first blocks of the seed
derivations, which carry the seed: a cell is the head of a derivation at one seed at most
(`shakeHead_injective`). The ideal game is the same program at every seed
(`hardwiredGame_coinData_seed`), so the head weights summed over the seeds are at most
`|MasterSeed|` times the weight at the Keccak-256 head cells (`keccakHeadWeight`, the same at
every seed, left to the payload argument) plus one (`sum_headWeight_le`): averaged over the
seeds, the seed-keyed cells weigh `2^-256` per call.

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Matrix Finset
open leanSphincs.Keccak (padFirst shakePadFirst)
open scoped Kronecker ENNReal ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable [Params]

namespace SufCma

/-! ## The head cells at a seed -/

section cells

variable (coins : Coins)

/-- **The Keccak-256 head cells**: the first blocks of the pool inputs, the same at every seed
(read at the seed `0`). -/
def keccakHeads : Set RateBits :=
  {b | ∃ input ∈ honestPool (coinSeeded 0 coins), b = (blocksOf (.inl input)).getD 0 0}

/-- **The head cell of a seed derivation**: the first block of its input. -/
def shakeHead (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    RateBits :=
  (blocks shakePadFirst (keygenHashInput parameter domain seed)).getD 0 0

/-- **A cell is the head of a derivation at one seed at most.** -/
theorem shakeHead_injective {parameter parameter' : PublicParameter}
    {domain domain' : KeygenDomain} {seed seed' : MasterSeed}
    (h : shakeHead parameter domain seed = shakeHead parameter' domain' seed') : seed = seed' := by
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 (length_blocks_keygenHashInput parameter domain seed)
  obtain ⟨b', hb'⟩ :=
    List.length_eq_one_iff.1 (length_blocks_keygenHashInput parameter' domain' seed')
  unfold shakeHead at h
  rw [hb, hb'] at h
  simp only [List.getD_cons_zero] at h
  have hblocks : blocks shakePadFirst (keygenHashInput parameter domain seed) =
      blocks shakePadFirst (keygenHashInput parameter' domain' seed') := by
    rw [hb, hb', h]
  have hinput := (blocks_injective shakePadFirst_ne_zero shakePadFirst_ne_zero hblocks).2
  unfold keygenHashInput at hinput
  have hseed : bytesLE 32 seed = bytesLE 32 seed' :=
    List.append_inj_right' hinput (by rw [length_bytesLE_seed, length_bytesLE_seed])
  exact bytesLE_injective hseed

/-- **The head cells at a seed**: Keccak-256 head cells, or heads of derivations at the seed. -/
theorem headCells_subset (seed : MasterSeed) :
    headCells seed coins ⊆
      keccakHeads coins ∪ {b | ∃ (parameter : PublicParameter) (domain : KeygenDomain),
        b = shakeHead parameter domain seed} := by
  rintro b ⟨t, ht, rfl⟩
  rcases t with input | ⟨input, read⟩
  · refine Or.inl ⟨input, ?_, rfl⟩
    rw [← honestPool_coinSeeded_seed coins seed 0]
    exact List.mem_filterMap.2 ⟨.inl input, ht, rfl⟩
  · obtain ⟨parameter, domain, rfl⟩ := exists_keygenHashInput_of_mem_queries coins seed ht
    refine Or.inr ⟨parameter, domain, ?_⟩
    show (blocks shakePadFirst _ ++ List.replicate _ 0).getD 0 0 = _
    rw [List.getD_append _ _ _ _ (by rw [length_blocks_keygenHashInput]; exact Nat.one_pos)]
    rfl

end cells

/-! ## The head sets at a seed -/

section sets

variable (π : Equiv.Perm SpongeState) (coins : Coins)

/-- The inputs of a call at a Keccak-256 head cell. -/
def keccakHeadSet (port : HardwiredSpec.Port) : Set (HardwiredSpec.In port × PurifiedState) :=
  {p | ∃ b ∈ keccakHeads coins, inputCell port p = some (.capacityKeyIn b)}

/-- The inputs of a call at the head of a derivation at the seed. -/
def shakeHeadSet (seed : MasterSeed) (port : HardwiredSpec.Port) :
    Set (HardwiredSpec.In port × PurifiedState) :=
  {p | ∃ (parameter : PublicParameter) (domain : KeygenDomain),
    inputCell port p = some (.capacityKeyIn (shakeHead parameter domain seed))}

theorem headSet_subset (seed : MasterSeed) (port : HardwiredSpec.Port) :
    headSet π seed coins port ⊆ keccakHeadSet coins port ∪ shakeHeadSet seed port := by
  rintro p ⟨_, b, hb, hcell⟩
  rcases headCells_subset coins seed hb with hk | ⟨parameter, domain, rfl⟩
  · exact Or.inl ⟨b, hk, hcell⟩
  · exact Or.inr ⟨parameter, domain, hcell⟩

/-- **A basis state is at the head of a derivation at one seed at most.** -/
theorem sum_indicator_shakeHeadSet_le (port : HardwiredSpec.Port)
    (p : HardwiredSpec.In port × PurifiedState) :
    ∑ seed, (shakeHeadSet seed port).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ≤ 1 := by
  classical
  rw [Finset.sum_indicator_eq_sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun seed hs seed' hs' ↦ ?_)
  obtain ⟨parameter, domain, hcell⟩ := (Finset.mem_filter.1 hs).2
  obtain ⟨parameter', domain', hcell'⟩ := (Finset.mem_filter.1 hs').2
  rw [hcell] at hcell'
  exact shakeHead_injective (SpongeCell.capacityKeyIn.inj (Option.some.inj hcell'))

variable (A : SchemeAdversary)

/-- **The Keccak-256 head weight** of a call: the weight of the inputs at the Keccak-256 head
cells, at the game of the seed `0`. -/
noncomputable def keccakHeadWeight (j : ℕ) : ℝ≥0∞ :=
  (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()).queryWeight .instruments
    (fun port ↦ diagonalMass (keccakHeadSet coins port))
    (hardwiredGame (coinData π 0 coins) A)
    ((SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) j

/-- **The head weights summed over the seeds**: at most `|MasterSeed|` times the Keccak-256
head weight plus one. -/
theorem sum_headWeight_le (j : ℕ) :
    ∑ seed, headWeight π seed coins A j ≤
      Fintype.card MasterSeed * keccakHeadWeight π coins A j + 1 := by
  have hgame : ∀ seed, headWeight π seed coins A j =
      (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()).queryWeight .instruments
        (fun port ↦ diagonalMass (headSet π seed coins port))
        (hardwiredGame (coinData π 0 coins) A)
        ((SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) j := fun seed ↦ by
    unfold headWeight
    rw [hardwiredGame_coinData_seed coins seed 0 π A]
  rw [Finset.sum_congr rfl fun seed _ ↦ hgame seed]
  refine ((queryWeight_fintype_sum (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
    (fun seed port ↦ diagonalMass (headSet π seed coins port))
    (hardwiredGame (coinData π 0 coins) A) _ j).symm.le).trans ?_
  refine (queryWeight_mono _ _ (w' := fun port σ ↦
      (Fintype.card MasterSeed : ℝ≥0∞) * diagonalMass (keccakHeadSet coins port) σ +
        ENNReal.ofReal σ.trace.re)
      (fun port σ hσ ↦ ?_) _ posSemidef_init_purified j).trans ?_
  · calc ∑ seed, diagonalMass (headSet π seed coins port) σ
        ≤ ∑ seed, (diagonalMass (keccakHeadSet coins port) σ +
            diagonalMass (shakeHeadSet seed port) σ) :=
          Finset.sum_le_sum fun seed _ ↦
            (diagonalMass_mono (headSet_subset π coins seed port) σ).trans
              (diagonalMass_union_le _ _ σ)
      _ = (Fintype.card MasterSeed : ℝ≥0∞) * diagonalMass (keccakHeadSet coins port) σ +
            ∑ seed, diagonalMass (shakeHeadSet seed port) σ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card MasterSeed : ℝ≥0∞) * diagonalMass (keccakHeadSet coins port) σ +
            ENNReal.ofReal σ.trace.re := by
          refine add_le_add le_rfl ((sum_diagonalMass_le _ 1
            (fun p ↦ sum_indicator_shakeHeadSet_le port p) hσ).trans_eq (one_mul _))
  · refine (queryWeight_add _ _ _ _ _ _ j).le.trans (add_le_add ?_ ?_)
    · exact (queryWeight_const_mul (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (w := fun port ↦ diagonalMass (keccakHeadSet coins port)) _ _ _ j).le
    · exact (queryWeight_le_ofReal_trace _ _ (fun _ _ _ ↦ le_rfl) _
        posSemidef_init_purified j).trans ofReal_trace_init_purified_le_one

end sets

end SufCma

end leanSphincs.Quantum
