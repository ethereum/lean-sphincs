module

public import Quantum.BitSoundness
public import Quantum.BitGame
public import Quantum.TupleSources

@[expose] public section

/-!
# The sources of the head cells

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), the payload-keyed head cells: the adaptive
bound of the head weights. The head sets of the free-key route (`headSet`,
`Quantum/SectorBound.lean`) lie, at the Keccak-256 heads, in the **free head sets**
(`freeHeadSet`): the calls at a head cell of the pool that is not programmed; the head weights
summed over the seeds are bounded by the **free head weight** (`sum_headWeight_le_free`),
sharpening `sum_headWeight_le` of `Quantum/SeedHeads.lean` by the unprogrammed condition. Along
the ideal game the free head weight is its weight at the ideal public states
(`Quantum/IdealPublic.lean`), where, under the non-head condition `GoodNonHeads`, every charged
call is keyed by `digestBits` coin slots outside the bit label that spell a digest the head
block carries (`exists_hidden_source`, `Quantum/BitSoundness.lean`): the **sourced head sets**
(`sourcedHeadSet`). The tuple lemma (`sum_queryWeight_adaptive_le_tuple`,
`Quantum/TupleSources.lean`) under the lazy sampling of the bits at a fixed assignment of the
base (`lazilySampledOn_purified_coinBitsAt`, `Quantum/BitGame.lean`) bounds the sourced head
weights summed over the coins by the **head rate** `headRate = 10 · 2^-digestBits` per coin
assignment (`sum_sourcedHeadWeight_le`); the sources of a call are the digest slots of the at
most two candidate positions of the cell it looks at (`headSources`), the admissible tuples
spell one of the five digests the block carries (`headTuples`). Summed over the coins, the free
head weights are at most the head rate times the number of coins plus the number of coins
failing the non-head condition (`sum_freeHeadWeight_le`), and the head weights summed over the
seeds and the coins follow (`sum_sum_headWeight_le`).

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Matrix Finset
open scoped Kronecker ENNReal ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable [Params]

/-- The decidable equality of the bit slots, as one instance: built from its components inside
the instances of the pi types over the bit slots, it exceeds the size the instance synthesizer
accepts. -/
instance instDecidableEqBitSlot : DecidableEq BitSlot := inferInstance

namespace SufCma

/-! ## The free head sets -/

section free

variable (π : Equiv.Perm SpongeState) (coins : Coins)

/-- **The free head set** of a port: the calls at a Keccak-256 head cell of the pool that is not
programmed. -/
def freeHeadSet (port : HardwiredSpec.Port) : Set (HardwiredSpec.In port × PurifiedState) :=
  {p | ∃ b ∈ keccakHeads coins, inputCell port p = some (.capacityKeyIn b) ∧
    p.2.2.1.cell (.capacityKeyIn b) = none}

/-- The free head set of a program port is empty. -/
theorem freeHeadSet_inr (program : ProgramPort RateBits CapacityBits) :
    freeHeadSet coins (.inr program) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h, _⟩ ↦ by cases h

/-- **The head set at a seed lies in the free head set and the heads of the derivations at the
seed.** -/
theorem headSet_subset_free (seed : MasterSeed) (port : HardwiredSpec.Port) :
    headSet π seed coins port ⊆ freeHeadSet coins port ∪ shakeHeadSet seed port := by
  rintro p ⟨hsector, b, hb, hcell⟩
  simp only [sectorSetOf, sectorOn, Set.mem_ofPred_eq] at hsector
  obtain ⟨cell, hcell', _, hfree⟩ := (mem_hiddenPurified_iff _ port p).1 hsector
  rw [hcell, Option.some.injEq] at hcell'
  subst hcell'
  rcases headCells_subset coins seed hb with hk | ⟨parameter, domain, rfl⟩
  · exact Or.inl ⟨b, hk, hcell, hfree⟩
  · exact Or.inr ⟨parameter, domain, hcell⟩

variable (A : SchemeAdversary)

/-- **The free head weight** of a call: the weight of the free head set, at the game of the
seed `0`. -/
noncomputable def freeHeadWeight (j : ℕ) : ℝ≥0∞ :=
  (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()).queryWeight .instruments
    (fun port ↦ diagonalMass (freeHeadSet coins port))
    (hardwiredGame (coinData π 0 coins) A)
    ((SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) j

/-- **The head weights summed over the seeds**: at most `|MasterSeed|` times the free head
weight plus one. -/
theorem sum_headWeight_le_free (j : ℕ) :
    ∑ seed, headWeight π seed coins A j ≤
      Fintype.card MasterSeed * freeHeadWeight π coins A j + 1 := by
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
      (Fintype.card MasterSeed : ℝ≥0∞) * diagonalMass (freeHeadSet coins port) σ +
        ENNReal.ofReal σ.trace.re)
      (fun port σ hσ ↦ ?_) _ posSemidef_init_purified j).trans ?_
  · calc ∑ seed, diagonalMass (headSet π seed coins port) σ
        ≤ ∑ seed, (diagonalMass (freeHeadSet coins port) σ +
            diagonalMass (shakeHeadSet seed port) σ) :=
          Finset.sum_le_sum fun seed _ ↦
            (diagonalMass_mono (headSet_subset_free π coins seed port) σ).trans
              (diagonalMass_union_le _ _ σ)
      _ = (Fintype.card MasterSeed : ℝ≥0∞) * diagonalMass (freeHeadSet coins port) σ +
            ∑ seed, diagonalMass (shakeHeadSet seed port) σ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card MasterSeed : ℝ≥0∞) * diagonalMass (freeHeadSet coins port) σ +
            ENNReal.ofReal σ.trace.re := by
          refine add_le_add le_rfl ((sum_diagonalMass_le _ 1
            (fun p ↦ sum_indicator_shakeHeadSet_le port p) hσ).trans_eq (one_mul _))
  · refine (queryWeight_add _ _ _ _ _ _ j).le.trans (add_le_add ?_ ?_)
    · exact (queryWeight_const_mul (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (w := fun port ↦ diagonalMass (freeHeadSet coins port)) _ _ _ j).le
    · exact (queryWeight_le_ofReal_trace _ _ (fun _ _ _ ↦ le_rfl) _
        posSemidef_init_purified j).trans ofReal_trace_init_purified_le_one

end free

/-! ## The sourced head sets -/

section sourced

variable (π : Equiv.Perm SpongeState)

open scoped Classical in
/-- **The sourced head set** of a port: the free head set at the ideal public states, under the
non-head condition; empty at the coins failing it. -/
noncomputable def sourcedHeadSet (coins : Coins) (port : HardwiredSpec.Port) :
    Set (HardwiredSpec.In port × PurifiedState) :=
  if GoodNonHeads π coins then
    freeHeadSet coins port ∩ {p | p.2 ∈ idealPublicStates π 0 coins} else ∅

theorem sourcedHeadSet_inr (coins : Coins) (program : ProgramPort RateBits CapacityBits) :
    sourcedHeadSet π coins (.inr program) = ∅ := by
  unfold sourcedHeadSet
  split_ifs
  · rw [freeHeadSet_inr, Set.empty_inter]
  · rfl

theorem sourcedHeadSet_of_not_isLeft (coins : Coins) (port : HardwiredSpec.Port)
    (hport : ¬ port.isLeft = true) : sourcedHeadSet π coins port = ∅ := by
  rcases port with port | program
  · exact absurd rfl hport
  · exact sourcedHeadSet_inr π coins program

variable (A : SchemeAdversary)

/-- **The sourced head weight** of a call: the weight of the sourced head set, at the game of
the seed `0`. -/
noncomputable def sourcedHeadWeight (coins : Coins) (j : ℕ) : ℝ≥0∞ :=
  (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()).queryWeight .instruments
    (fun port ↦ diagonalMass (sourcedHeadSet π coins port))
    (hardwiredGame (coinData π 0 coins) A)
    ((SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) j

open scoped Classical in
/-- **The free head weight is the sourced head weight**, up to one at the coins failing the
non-head condition. -/
theorem freeHeadWeight_le_sourced (coins : Coins) (j : ℕ) :
    freeHeadWeight π coins A j ≤
      sourcedHeadWeight π A coins j + if GoodNonHeads π coins then 0 else 1 := by
  by_cases hgood : GoodNonHeads π coins
  · simp only [hgood, ↓reduceIte, add_zero]
    have hset : sourcedHeadSet π coins = fun port ↦
        freeHeadSet coins port ∩ {p | p.2 ∈ idealPublicStates π 0 coins} := by
      funext port
      simp only [sourcedHeadSet, hgood, ↓reduceIte]
    unfold freeHeadWeight sourcedHeadWeight
    rw [hset, queryWeight_purified_coinData_eq_public π 0 coins _ A (freeHeadSet coins)
      (fun port hport ↦ ?_) j]
    rcases port with port | program
    · exact absurd (spongeOrRead_inl port) hport
    · exact freeHeadSet_inr coins program
  · simp only [hgood, ↓reduceIte]
    refine le_add_left ?_
    exact (queryWeight_le_ofReal_trace _ _ (fun _ σ hσ ↦ diagonalMass_le _ hσ) _
      posSemidef_init_purified j).trans ofReal_trace_init_purified_le_one

end sourced

/-! ## The sources of a call -/

section sources

omit [Params] in
/-- A bit of `ZMod 2` is the bit of its test against one. -/
theorem bitOf_decide (x : ZMod 2) : bitOf (decide (x = 1)) = x := by
  fin_cases x <;> rfl

open scoped Classical in
/-- **The tuple a position spells from a digest**: at the digest slots of the position, the
bits of the digest. -/
noncomputable def tupleOf (q : ValuePosition) (S : Finset BitSlot) (digest : Digest) :
    (s : S) → ZMod 2 :=
  fun s ↦ if h : ∃ j, positionSlot q j = s.1 then
    bitOf (digest.getLsbD (Classical.choose h).val) else 0

open scoped Classical in
/-- **The admissible tuples of a head cell on a set of slots**: the tuples spelling, from the
digest slots of a candidate position whose slots are the set, a digest the block carries. -/
noncomputable def headTuples (block : RateBits) (S : Finset BitSlot) :
    Finset ((s : S) → ZMod 2) :=
  ((headPositions block).filter fun q ↦ positionSlots q = S).biUnion fun q ↦
    (univ : Finset (Fin 5)).image fun i ↦ tupleOf q S (headDigest block i.1 i.2)

open scoped Classical in
/-- **The sources of a head cell**: the digest slots of its candidate positions in range. -/
noncomputable def headSources (block : RateBits) : Finset (Finset BitSlot) :=
  ((headPositions block).filter PositionInRange).image positionSlots

/-- **The sources of a call**: those of the `capacityKeyIn` cell it looks at. -/
noncomputable def sourcesOf (port : HardwiredSpec.Port)
    (p : HardwiredSpec.In port × PurifiedState) : Finset (Finset BitSlot) :=
  match inputCell port p with
  | some (.capacityKeyIn block) => headSources block
  | _ => ∅

/-- **The admissible tuples of a call**: those of the `capacityKeyIn` cell it looks at. -/
noncomputable def tuplesOf (port : HardwiredSpec.Port)
    (p : HardwiredSpec.In port × PurifiedState) (S : Finset BitSlot) :
    Finset ((s : S) → ZMod 2) :=
  match inputCell port p with
  | some (.capacityKeyIn block) => headTuples block S
  | _ => ∅

/-- **The head rate**: `10 · 2^-digestBits`, the admissible fraction of the tuples at a head
cell (two candidate positions, five digests). -/
noncomputable def headRate : ℝ≥0∞ := 10 * ((2 : ℝ≥0∞) ^ digestBits)⁻¹

open scoped Classical in
theorem card_headTuples_le (block : RateBits) (S : Finset BitSlot) :
    (headTuples block S).card ≤
      5 * ((headPositions block).filter fun q ↦ positionSlots q = S).card := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ q ∈ (headPositions block).filter (fun q ↦ positionSlots q = S),
        ((univ : Finset (Fin 5)).image fun i ↦ tupleOf q S (headDigest block i.1 i.2)).card
      ≤ ∑ _q ∈ (headPositions block).filter (fun q ↦ positionSlots q = S), 5 :=
        Finset.sum_le_sum fun q _ ↦ Finset.card_image_le.trans
          (by rw [Finset.card_univ, Fintype.card_fin])
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

open scoped Classical in
/-- **The admissible tuples over the sources of a head cell number at most ten.** -/
theorem sum_card_headTuples_le (block : RateBits) :
    ∑ S ∈ headSources block, (headTuples block S).card ≤ 10 := by
  calc ∑ S ∈ headSources block, (headTuples block S).card
      ≤ ∑ S ∈ headSources block,
          5 * ((headPositions block).filter fun q ↦ positionSlots q = S).card :=
        Finset.sum_le_sum fun S _ ↦ card_headTuples_le block S
    _ = 5 * ∑ S ∈ headSources block,
          ((headPositions block).filter fun q ↦ positionSlots q = S).card := by
        rw [Finset.mul_sum]
    _ ≤ 5 * 2 := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        exact Nat.mul_le_mul_left 5
          ((Finset.card_filter_le _ _).trans (card_headPositions_le block))

open scoped Classical in
/-- **The admissible fraction of the tuples at the sources of a call is at most the head
rate.** -/
theorem sum_card_tuplesOf_le (port : HardwiredSpec.Port)
    (p : HardwiredSpec.In port × PurifiedState) :
    ∑ S ∈ sourcesOf port p, ((tuplesOf port p S).card : ℝ≥0∞) *
      (Fintype.card ((s : S) → ZMod 2) : ℝ≥0∞)⁻¹ ≤ headRate := by
  rcases h : inputCell port p with _ | cell
  · simp [sourcesOf, tuplesOf, h]
  rcases cell with block | rateMid | capacity
  · simp only [sourcesOf, tuplesOf, h]
    have hcard : ∀ S ∈ headSources block,
        (Fintype.card ((s : S) → ZMod 2) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞) ^ digestBits)⁻¹ := by
      intro S hS
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hS
      rw [Fintype.card_fun, ZMod.card, Fintype.card_coe,
        card_positionSlots (Finset.mem_filter.1 hq).2, Nat.cast_pow, Nat.cast_ofNat]
    calc ∑ S ∈ headSources block, ((headTuples block S).card : ℝ≥0∞) *
          (Fintype.card ((s : S) → ZMod 2) : ℝ≥0∞)⁻¹
        = ∑ S ∈ headSources block,
            ((headTuples block S).card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ digestBits)⁻¹ :=
          Finset.sum_congr rfl fun S hS ↦ by rw [hcard S hS]
      _ = ((∑ S ∈ headSources block, (headTuples block S).card : ℕ) : ℝ≥0∞) *
            ((2 : ℝ≥0∞) ^ digestBits)⁻¹ := by
          rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ 10 * ((2 : ℝ≥0∞) ^ digestBits)⁻¹ :=
          mul_le_mul' (by exact_mod_cast sum_card_headTuples_le block) le_rfl
  · simp [sourcesOf, tuplesOf, h]
  · simp [sourcesOf, tuplesOf, h]

variable (π : Equiv.Perm SpongeState)

open scoped Classical in
/-- **Every call of a sourced head set has a source**: a set of the sources of the cell it
looks at, outside the bit label of the state's cells at the base assignment's parameter, on
which the bits spell an admissible tuple. -/
theorem exists_source (baseBits : (s : bitsOf base) → ZMod 2) (bits : BitSlot → ZMod 2)
    (port : HardwiredSpec.Port) (p : HardwiredSpec.In port × PurifiedState)
    (hp : p ∈ sourcedHeadSet π (toCoins (updateOn (bitsOf base) bits baseBits)) port) :
    ∃ S ∈ sourcesOf port p, (∀ s ∈ S, s ∉ coinBitsAt (baseParameter 0 baseBits) p.2.2.1) ∧
      restrictOn S bits ∈ tuplesOf port p S := by
  unfold sourcedHeadSet at hp
  split_ifs at hp with hgood
  · obtain ⟨⟨b, hb, hcell, hfree⟩, log, hW⟩ := hp
    obtain ⟨i, hi, q, hmem, hq, hdisj, hdigest⟩ :=
      exists_hidden_source π (toCoins (updateOn (bitsOf base) bits baseBits)) hgood log hW hb hfree
    rw [parameter_updateOn] at hdisj
    refine ⟨positionSlots q, ?_, fun s hs hlabel ↦ Finset.disjoint_left.1 hdisj hs hlabel, ?_⟩
    · simp only [sourcesOf, hcell, headSources]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem, hq⟩)
    · simp only [tuplesOf, hcell, headTuples]
      refine Finset.mem_biUnion.2 ⟨q, Finset.mem_filter.2 ⟨hmem, rfl⟩,
        Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩⟩
      funext s
      obtain ⟨j, hj⟩ := (mem_positionSlots q s.1).1 s.2
      have hex : ∃ j, positionSlot q j = s.1 := ⟨j, hj⟩
      have hchoose : Classical.choose hex = j :=
        positionSlot_injective hq ((Classical.choose_spec hex).trans hj.symm)
      have hbit : coinBit (toCoins (updateOn (bitsOf base) bits baseBits)) (positionSlot q j) =
          bits s.1 := by
        rw [coinBit_toCoins, hj]
        refine updateOn_apply_of_notMem _ _ _ fun hbase ↦ ?_
        exact Finset.disjoint_left.1 hdisj s.2 (bitsOf_base_subset_cellsLabel _ _ hbase)
      simp only [tupleOf, hex, ↓reduceDIte, hchoose, hdigest, getLsbD_ofBits _ j.1 j.2, Fin.eta,
        hbit, bitOf_decide, restrictOn]
  · exact absurd hp (Set.notMem_empty p)

variable (A : SchemeAdversary)

open scoped Classical in
/-- **The sourced head weights at a fixed assignment of the base, summed over the bits**: at
most the head rate per assignment of the bits. -/
theorem sum_sourcedHeadWeight_updateOn_le (baseBits : (s : bitsOf base) → ZMod 2) (j : ℕ) :
    ∑ bits : BitSlot → ZMod 2,
        sourcedHeadWeight π A (toCoins (updateOn (bitsOf base) bits baseBits)) j ≤
      headRate * Fintype.card (BitSlot → ZMod 2) := by
  have h := sum_queryWeight_adaptive_le_tuple (Slot := BitSlot) (Value := fun _ ↦ ZMod 2)
    (purifiedHardwiredRuntime RateBits CapacityBits (emptyHardwiredCells RateBits CapacityBits) ())
    .instruments (fun s ↦ coinBitsAt (baseParameter 0 baseBits) s.2.1)
    (bitsGameAt π 0 A baseBits)
    (fun _ ↦ (SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix)
    (fun _ ↦ posSemidef_init_purified) j (fun port ↦ port.isLeft = true)
    (lazilySampledOn_purified_coinBitsAt _ π 0 A baseBits _ j)
    (fun bits port ↦ sourcedHeadSet π (toCoins (updateOn (bitsOf base) bits baseBits)) port)
    (fun bits port hport ↦ sourcedHeadSet_of_not_isLeft π _ port hport)
    sourcesOf (fun port p S _ ↦ tuplesOf port p S) (fun _ _ _ _ _ ↦ rfl)
    (fun bits port p hp ↦ exists_source π baseBits bits port p hp)
    headRate (fun port p _ ↦ sum_card_tuplesOf_le port p)
  unfold bitsGameAt bitsGame at h
  unfold sourcedHeadWeight
  refine h.trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul' le_rfl
    ((mul_le_mul' le_rfl ofReal_trace_init_purified_le_one).trans_eq (mul_one _))

open scoped Classical in
/-- **The sourced head weights summed over the coins**: at most the head rate per coin
assignment. -/
theorem sum_sourcedHeadWeight_le (j : ℕ) :
    ∑ coins, sourcedHeadWeight π A coins j ≤ headRate * Fintype.card Coins := by
  rw [Fintype.card_congr coinsBitsEquiv, ← Fintype.sum_equiv coinsBitsEquiv.symm
    (fun bits ↦ sourcedHeadWeight π A (toCoins bits) j) _ fun _ ↦ rfl]
  exact sum_le_of_sum_updateOn_le (bitsOf base) _ _ fun baseBits ↦
    sum_sourcedHeadWeight_updateOn_le π A baseBits j

open scoped Classical in
/-- **The free head weights summed over the coins**: at most the head rate per coin plus the
number of coins failing the non-head condition. -/
theorem sum_freeHeadWeight_le (j : ℕ) :
    ∑ coins, freeHeadWeight π coins A j ≤
      headRate * Fintype.card Coins +
        ((univ : Finset Coins).filter fun coins ↦ ¬ GoodNonHeads π coins).card := by
  calc ∑ coins, freeHeadWeight π coins A j
      ≤ ∑ coins, (sourcedHeadWeight π A coins j + if GoodNonHeads π coins then 0 else 1) :=
        Finset.sum_le_sum fun coins _ ↦ freeHeadWeight_le_sourced π A coins j
    _ = ∑ coins, sourcedHeadWeight π A coins j +
          ∑ coins, (if GoodNonHeads π coins then (0 : ℝ≥0∞) else 1) := Finset.sum_add_distrib
    _ ≤ headRate * Fintype.card Coins +
          ((univ : Finset Coins).filter fun coins ↦ ¬ GoodNonHeads π coins).card := by
        refine add_le_add (sum_sourcedHeadWeight_le π A j) (le_of_eq ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
          mul_one]

open scoped Classical in
/-- **The head weights summed over the seeds and the coins**: at most `|MasterSeed|` times the
head rate per coin plus the number of coins failing the non-head condition, plus one per
coin. -/
theorem sum_sum_headWeight_le (j : ℕ) :
    ∑ coins, ∑ seed, headWeight π seed coins A j ≤
      Fintype.card MasterSeed * (headRate * Fintype.card Coins +
        ((univ : Finset Coins).filter fun coins ↦ ¬ GoodNonHeads π coins).card) +
        Fintype.card Coins := by
  calc ∑ coins, ∑ seed, headWeight π seed coins A j
      ≤ ∑ coins, (Fintype.card MasterSeed * freeHeadWeight π coins A j + 1) :=
        Finset.sum_le_sum fun coins _ ↦ sum_headWeight_le_free π coins A j
    _ = Fintype.card MasterSeed * ∑ coins, freeHeadWeight π coins A j + Fintype.card Coins := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one]
    _ ≤ _ := add_le_add (mul_le_mul' le_rfl (sum_freeHeadWeight_le π A j)) le_rfl

end sources

end SufCma

end leanSphincs.Quantum

end
