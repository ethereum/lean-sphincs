module

public import Quantum.FlipKappa
public import Quantum.CoverageJensen
public import Quantum.ParallelEventBound

@[expose] public section

/-!
# The program flips of the ideal game, averaged over the coins

Slice S5 of `quantum-security/qrpm-design.md` (§3.3, G3), the program calls of the event bound
(`quantum-security/OPEN-DECISIONS.md` §2). The mass of a bad read log is bounded by the program
flips of the event of `TargetBad` (`logBadMass_le_programFlipSet`). At good coins
(`FlipGood`), the flips are at small databases (`totalWeight_hardwiredCost_le_grade`), charged at
the head calls of the signing paths (`totalWeight_le_sum_headFamily`) at undisclosed states
(`totalWeight_headFamily_eq_disjSet`): the flip head weight (`flipHeadWeight`). Summed over the
coins, the flip head weights are at most `3 · maxRounds · n · κ` per coin assignment, by the
averaged head weights (`sum_queryWeight_headFamily_le`) with the designated sources and the count
`κ` of `Quantum/FlipKappa.lean`.

* `totalWeight_programFlipSet_le_flipHeadWeight`: at good coins.
* `sum_flipHeadWeight_le`: summed over the coins, at most `3 · maxRounds · n` times the flip rate
  (`flipRate`, the count `flipCount` over `|CapacityBits|`) per coin assignment.
* **The mass of a bad read log** (`sum_logBadMass_le`): summed over the coins, the masses at the
  coins outside `FlipGood` plus, per coin assignment, the read and sponge terms of
  `logBadMass_le_programFlipSet` with `√(3 · maxRounds · n · flipRate)` for the program flips
  (Jensen's inequality, `avg_sq_add_rpow_inv_two_le`), where `n` is the number of sponge, read
  and program calls; over any set of good coins, the read and sponge terms alone
  (`sum_logBadMass_le_of_flipGood`).

The masses at the coins outside `FlipGood` (non-heads, distinct cells of the ideal history, no
intermediate ideal hit) are left to be bounded by the probabilities of these conditions.

**Status.** No security theorem is proved here.
-/

open IPFunctor Matrix Finset
open scoped ENNReal ComplexOrder Kronecker

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

variable [Params]

section weight

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
  (classicalCalls M : ℕ)

/-- **The flip head weight** of the coins: the sum over the positions of a path of the total
weights of the head families of the flip heads, restricted to the undisclosed states. -/
noncomputable def flipHeadWeight (coins : Coins) : ℝ≥0∞ :=
  ∑ i : Fin (3 * maxRounds), (programmedRuntime RateBits CapacityBits ()).totalWeight .instruments
    (fun port ↦ diagonalMass (headFamily (fun b ↦
      flipHead π seed classicalCalls M i coins (cellBitsAt (coinSeeded seed coins).parameter b) ∩
        disjSet (coinSeeded seed coins).parameter (cellBitsAt (coinSeeded seed coins).parameter b))
      port))
    (hardwiredGameOutcome (coinData π seed coins) A)
    ((SubState.basis ()).matrix ⊗ₖ (programmedRuntime RateBits CapacityBits ()).init.matrix)

open scoped Classical in
/-- **The program flips of the ideal game at good coins** are at most the flip head weight at
databases of grade at most the number of calls. -/
theorem totalWeight_programFlipSet_le_flipHeadWeight {coins : Coins}
    (hgood : FlipGood π seed coins) {n : ℕ}
    (hx : (hardwiredGameOutcome (coinData π seed coins) A).IsTotalQueryBound n) :
    (spongeHardwiredRuntime RateBits CapacityBits (emptyHardwiredCells RateBits CapacityBits)
        ()).totalWeight .instruments (hardwiredCost (fun _ _ ↦ 0)
          (fun port σ ↦ potential (hardwiredProjector (programFlipSet
            (unionTargetEvent Unit π rateDigest (coinTailTarget π seed coins) classicalCalls)
            port)) σ))
        (hardwiredGameOutcome (coinData π seed coins) A)
        ((SubState.basis ()).matrix ⊗ₖ (spongeHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) ≤
      flipHeadWeight π seed A classicalCalls n coins := by
  have hρ : ((SubState.basis ()).matrix ⊗ₖ (spongeHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix).PosSemidef :=
    ((SubState.basis ()).prod _).posSemidef
  have hρ₀ : QuerySupportedOn (fun m : Unit × HardwiredRegister RateBits CapacityBits Unit ↦
      databaseGrade m.2.1) (Set.Iic 0) ((SubState.basis ()).matrix ⊗ₖ
        (spongeHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) :=
    Parallel.querySupportedOn_hardwiredStart (Rate := RateBits) (Capacity := CapacityBits)
      (A := QReg.of Unit) (emptyHardwiredCells RateBits CapacityBits) () (SubState.basis ())
  have h1 := totalWeight_hardwiredCost_le_grade (emptyHardwiredCells RateBits CapacityBits)
    (fun port ↦ programFlipSet
      (unionTargetEvent Unit π rateDigest (coinTailTarget π seed coins) classicalCalls) port)
    _ hx hρ hρ₀
  refine h1.trans ?_
  refine (totalWeight_le_sum_headFamily (cellBitsAt (coinSeeded seed coins).parameter) π seed
    coins (emptyHardwiredCells RateBits CapacityBits) (flipX π seed classicalCalls n coins) _
    (fun port σ _ ↦ le_of_eq ?_) (fun port σ ↦ ?_) A hρ).trans (le_of_eq ?_)
  · exact congrArg (potential · σ) (hardwiredProjector_congr rfl _ _)
  · rcases port with port | port <;> rfl
  · unfold flipHeadWeight
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (totalWeight_headFamily_eq_disjSet π seed coins (flipX π seed classicalCalls n coins)
      hgood.1 hgood.2.1 (fun port s hs ↦ cell_ne_of_mem_programFlipSet hs.1) A i).trans ?_
    congr 2
    funext port
    congr 2
    funext b
    congr 1
    ext s
    simp only [flipHead, Set.mem_ofPred_eq, hgood, true_and]

end weight

/-! ## Summed over the coins -/

section sum

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
  (classicalCalls M : ℕ)

/-- **The flip rate**: the count of the values of a source coin over its values. -/
noncomputable def flipRate (bound : ℕ) : ℝ≥0∞ :=
  (flipCount classicalCalls M bound : ℝ≥0∞) * (Fintype.card CapacityBits : ℝ≥0∞)⁻¹

/-- The total weight of a program of at most `n` calls is the sum of its first `n` weights. -/
theorem totalWeight_eq_sum_range.{u, v, w, u₁, v₁} {L : LocalSig.{u, v}}
    {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) (I : L.Interp)
    (wt : ∀ port, Matrix (spec.In port × R.D) (spec.In port × R.D) ℂ → ℝ≥0∞) {W : QReg → Type w}
    {B : QReg} {x : QuantumComp L spec W B} {n : ℕ} (hx : x.IsTotalQueryBound n)
    (ρ : Matrix (B × R.D) (B × R.D) ℂ) :
    R.totalWeight I wt x ρ = ∑ j ∈ Finset.range n, R.queryWeight I wt x ρ j := by
  rw [QuantumRuntime.totalWeight, tsum_eq_sum (s := Finset.range n) (fun j hj ↦
    R.queryWeight_eq_zero_of_isTotalQueryBound I hx (by simpa using hj) ρ)]

open scoped Classical in
/-- **The flip head weights at a fixed assignment of the base, summed over the bits**: at most
`3 · maxRounds · n` times the flip rate per assignment of the bits. -/
theorem sum_flipHeadWeight_updateOn_le {bound : ℕ} (hπ : GoodPermutation π bound) {n : ℕ}
    (hx : ∀ coins, (hardwiredGameOutcome (coinData π seed coins) A).IsTotalQueryBound n)
    (baseBits : (s : bitsOf base) → ZMod 2) :
    ∑ bits : BitSlot → ZMod 2,
        flipHeadWeight π seed A classicalCalls M (toCoins (updateOn (bitsOf base) bits baseBits)) ≤
      ((3 * maxRounds * n : ℕ) : ℝ≥0∞) * flipRate classicalCalls M bound *
        Fintype.card (BitSlot → ZMod 2) := by
  set ρ₀ := (SubState.basis ()).matrix ⊗ₖ (programmedRuntime RateBits CapacityBits ()).init.matrix
    with hρ₀def
  have hρ₀ : ρ₀.PosSemidef := ((SubState.basis ()).prod _).posSemidef
  have htr : ENNReal.ofReal ρ₀.trace.re ≤ 1 := by
    rw [hρ₀def, ← SubState.matrix_prod]
    exact ENNReal.ofReal_le_one.mpr ((SubState.basis ()).prod _).trace_re_le_one
  have hj : ∀ (i : Fin (3 * maxRounds)) (j : ℕ), ∑ bits : BitSlot → ZMod 2,
      (programmedRuntime RateBits CapacityBits ()).queryWeight .instruments
        (fun port ↦ diagonalMass (disjHeadFamily seed baseBits
          (flipBitsHead π seed classicalCalls M baseBits i) bits port))
        (bitsOutcomeAt π seed A baseBits bits) ρ₀ j ≤
      flipRate classicalCalls M bound * Fintype.card (BitSlot → ZMod 2) := by
    intro i j
    refine (sum_queryWeight_headFamily_le π seed A baseBits
      (flipBitsHead π seed classicalCalls M baseBits i) (flipSources i) ρ₀ hρ₀ j
      (fun ℒ S hS ↦ subset_capPart_of_mem_flipSources hS)
      (fun bits ℒ s hs ↦ flipSources_nonempty π seed classicalCalls M baseBits hs) _
      (fun ℒ s bits ↦ sum_flipSources_le π seed classicalCalls M baseBits hπ i ℒ s bits)).trans ?_
    refine mul_le_mul' le_rfl ?_
    refine (Finset.sum_le_sum fun _ _ ↦ htr).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hterm : ∀ (i : Fin (3 * maxRounds)) (bits : BitSlot → ZMod 2),
      (programmedRuntime RateBits CapacityBits ()).totalWeight .instruments
        (fun port ↦ diagonalMass (headFamily (fun b ↦
          flipHead π seed classicalCalls M i (toCoins (updateOn (bitsOf base) bits baseBits))
            (cellBitsAt (coinSeeded seed (toCoins (updateOn (bitsOf base) bits baseBits))).parameter
              b) ∩
          disjSet (coinSeeded seed (toCoins (updateOn (bitsOf base) bits baseBits))).parameter
            (cellBitsAt (coinSeeded seed (toCoins (updateOn (bitsOf base) bits baseBits))).parameter
              b)) port))
        (hardwiredGameOutcome (coinData π seed (toCoins (updateOn (bitsOf base) bits baseBits))) A)
        ρ₀ =
      ∑ j ∈ Finset.range n, (programmedRuntime RateBits CapacityBits ()).queryWeight .instruments
        (fun port ↦ diagonalMass (disjHeadFamily seed baseBits
          (flipBitsHead π seed classicalCalls M baseBits i) bits port))
        (bitsOutcomeAt π seed A baseBits bits) ρ₀ j := by
    intro i bits
    rw [totalWeight_eq_sum_range _ _ _ (hx _), parameter_updateOn]
    rfl
  unfold flipHeadWeight
  rw [Finset.sum_comm]
  calc ∑ i : Fin (3 * maxRounds), ∑ bits : BitSlot → ZMod 2, _
      = ∑ i : Fin (3 * maxRounds), ∑ j ∈ Finset.range n, ∑ bits : BitSlot → ZMod 2,
          (programmedRuntime RateBits CapacityBits ()).queryWeight .instruments
            (fun port ↦ diagonalMass (disjHeadFamily seed baseBits
              (flipBitsHead π seed classicalCalls M baseBits i) bits port))
            (bitsOutcomeAt π seed A baseBits bits) ρ₀ j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun bits _ ↦ hterm i bits
    _ ≤ ∑ _i : Fin (3 * maxRounds), ∑ _j ∈ Finset.range n,
          flipRate classicalCalls M bound * Fintype.card (BitSlot → ZMod 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hj i j
    _ = ((3 * maxRounds * n : ℕ) : ℝ≥0∞) * flipRate classicalCalls M bound *
          Fintype.card (BitSlot → ZMod 2) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_assoc, mul_assoc]
        push_cast
        ring

open scoped Classical in
/-- **The flip head weights summed over the coins**: at most `3 · maxRounds · n` times the flip
rate per coin assignment. -/
theorem sum_flipHeadWeight_le {bound : ℕ} (hπ : GoodPermutation π bound) {n : ℕ}
    (hx : ∀ coins, (hardwiredGameOutcome (coinData π seed coins) A).IsTotalQueryBound n) :
    ∑ coins, flipHeadWeight π seed A classicalCalls M coins ≤
      ((3 * maxRounds * n : ℕ) : ℝ≥0∞) * flipRate classicalCalls M bound *
        Fintype.card Coins := by
  rw [Fintype.card_congr coinsBitsEquiv, ← Fintype.sum_equiv coinsBitsEquiv.symm
    (fun bits ↦ flipHeadWeight π seed A classicalCalls M (toCoins bits)) _ fun _ ↦ rfl]
  exact sum_le_of_sum_updateOn_le (bitsOf base) _ _ fun baseBits ↦
    sum_flipHeadWeight_updateOn_le π seed A classicalCalls M hπ hx baseBits

end sum

/-! ## The mass of a bad read log -/

section mass

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)

/-- A program within the query and program charges makes at most their sum of calls. -/
theorem isTotalQueryBound_of_query_program {queryCalls programCalls : ℕ} {W : QReg → Type}
    {B : QReg} {x : QuantumComp LocalSig.instruments HardwiredSpec W B}
    (hxq : IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxP : IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls) :
    x.IsTotalQueryBound (queryCalls + programCalls) :=
  isTotalQueryBound_of_isChargeBound
    (fun port ↦ (if hardwiredIsProgram port then 0 else 1) +
      (if hardwiredIsProgram port then 1 else 0)) (fun port ↦ by split_ifs <;> simp) x
    (Parallel.isChargeBound_portCharge_add _ _ x hxq hxP)

open scoped Classical in
/-- **The mass of a bad read log summed over the coins.** Outside the good coins of the flip
count, the mass itself; at the good coins, at most the read and sponge terms of
`logBadMass_le_programFlipSet` with the program flips averaged over the coins by Jensen's
inequality: at most `3 · maxRounds · (queryCalls + programCalls)` times the flip rate. -/
theorem sum_logBadMass_le [MeasurableSpace OutcomeValue]
    (hmeas : ∀ coins, MeasurableSet {o | LogBad π seed coins o}) {bound : ℕ}
    (hπ : GoodPermutation π bound) {queryCalls programCalls classicalCalls : ℕ}
    (hxq : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxP : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls)
    (hxK : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge classicalCharge) classicalCalls) :
    ∑ coins, finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (logBadSet π seed coins) ≤
      ∑ coins, (if FlipGood π seed coins then 0 else
        finalMass (purifiedHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
          (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
          (logBadSet π seed coins)) +
      Fintype.card Coins * ((∑ n ∈ Finset.range queryCalls,
          (8 * preimageRateBound RateBits CapacityBits (n + programCalls + 1 + classicalCalls)
            bound (2 ^ 944)) ^ (2⁻¹ : ℝ) +
        (((3 * maxRounds * (queryCalls + programCalls) : ℕ) : ℝ≥0∞) *
          flipRate classicalCalls (queryCalls + programCalls) bound) ^ (2⁻¹ : ℝ)) ^ 2 +
        (3 * verifyRoundBound : ℕ) * ENNReal.ofReal (2 / 2 ^ 512)) := by
  set a : ℝ≥0∞ := ∑ n ∈ Finset.range queryCalls,
    (8 * preimageRateBound RateBits CapacityBits (n + programCalls + 1 + classicalCalls)
      bound (2 ^ 944)) ^ (2⁻¹ : ℝ) with ha
  set C : ℝ≥0∞ := (3 * verifyRoundBound : ℕ) * ENNReal.ofReal (2 / 2 ^ 512) with hC
  set T : Coins → ℝ≥0∞ := flipHeadWeight π seed A classicalCalls (queryCalls + programCalls)
    with hT
  set K : ℝ≥0∞ := ((3 * maxRounds * (queryCalls + programCalls) : ℕ) : ℝ≥0∞) *
    flipRate classicalCalls (queryCalls + programCalls) bound with hK
  have hx : ∀ coins, (hardwiredGameOutcome (coinData π seed coins) A).IsTotalQueryBound
      (queryCalls + programCalls) := fun coins ↦
    isTotalQueryBound_of_query_program (hxq coins) (hxP coins)
  have hper : ∀ coins, finalMass (purifiedHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
      (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (logBadSet π seed coins) ≤
      (if FlipGood π seed coins then 0 else
        finalMass (purifiedHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
          (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
          (logBadSet π seed coins)) + ((a + T coins ^ (2⁻¹ : ℝ)) ^ 2 + C) := by
    intro coins
    split_ifs with hgood
    · rw [zero_add]
      refine (logBadMass_le_programFlipSet π seed A (hmeas coins) hπ (hxq coins) (hxP coins)
        (hxK coins)).trans ?_
      gcongr
      exact totalWeight_programFlipSet_le_flipHeadWeight π seed A classicalCalls hgood (hx coins)
    · exact le_self_add
  have hsum := sum_flipHeadWeight_le π seed A classicalCalls (queryCalls + programCalls) hπ hx
  have hcard : (Fintype.card Coins : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard' : (Fintype.card Coins : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have havg : (Fintype.card Coins : ℝ≥0∞)⁻¹ * ∑ coins, T coins ≤ K := by
    rw [ENNReal.inv_mul_le_iff hcard hcard', mul_comm]
    exact hsum
  have hjensen : ∑ coins, (a + T coins ^ (2⁻¹ : ℝ)) ^ 2 ≤
      Fintype.card Coins * (a + K ^ (2⁻¹ : ℝ)) ^ 2 := by
    have h := avg_sq_add_rpow_inv_two_le a T
    rw [ENNReal.inv_mul_le_iff hcard hcard'] at h
    refine h.trans (mul_le_mul' le_rfl ?_)
    gcongr
  calc ∑ coins, _
      ≤ ∑ coins, ((if FlipGood π seed coins then 0 else
          finalMass (purifiedHardwiredRuntime RateBits CapacityBits
            (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
            (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
            (logBadSet π seed coins)) + ((a + T coins ^ (2⁻¹ : ℝ)) ^ 2 + C)) :=
        Finset.sum_le_sum fun coins _ ↦ hper coins
    _ = ∑ coins, (if FlipGood π seed coins then 0 else
          finalMass (purifiedHardwiredRuntime RateBits CapacityBits
            (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
            (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit
            (logBadSet π seed coins)) +
          (∑ coins, (a + T coins ^ (2⁻¹ : ℝ)) ^ 2 + Fintype.card Coins * C) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ ≤ _ := by
        rw [mul_add]
        gcongr

open scoped Classical in
/-- **The mass of a bad read log summed over good coins**: over any set of coins of the flip
count's good set, at most the read and sponge terms with `√(3 · maxRounds · n · flipRate)` for
the program flips, per coin assignment. -/
theorem sum_logBadMass_le_of_flipGood [MeasurableSpace OutcomeValue]
    (hmeas : ∀ coins, MeasurableSet {o | LogBad π seed coins o}) {bound : ℕ}
    (hπ : GoodPermutation π bound) {queryCalls programCalls classicalCalls : ℕ}
    (hxq : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 0 else 1) queryCalls)
    (hxP : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge fun port ↦ if hardwiredIsProgram port then 1 else 0) programCalls)
    (hxK : ∀ coins, IFreeM.IsChargeBound (hardwiredGameOutcome (coinData π seed coins) A)
      (portCharge classicalCharge) classicalCalls)
    (G : Finset Coins) (hG : ∀ coins ∈ G, FlipGood π seed coins) :
    ∑ coins ∈ G, finalMass (purifiedHardwiredRuntime RateBits CapacityBits
        (emptyHardwiredCells RateBits CapacityBits) ()) .instruments
        (hardwiredGameOutcome (coinData π seed coins) A) purifiedInit (logBadSet π seed coins) ≤
      Fintype.card Coins * ((∑ n ∈ Finset.range queryCalls,
          (8 * preimageRateBound RateBits CapacityBits (n + programCalls + 1 + classicalCalls)
            bound (2 ^ 944)) ^ (2⁻¹ : ℝ) +
        (((3 * maxRounds * (queryCalls + programCalls) : ℕ) : ℝ≥0∞) *
          flipRate classicalCalls (queryCalls + programCalls) bound) ^ (2⁻¹ : ℝ)) ^ 2 +
        (3 * verifyRoundBound : ℕ) * ENNReal.ofReal (2 / 2 ^ 512)) := by
  set a : ℝ≥0∞ := ∑ n ∈ Finset.range queryCalls,
    (8 * preimageRateBound RateBits CapacityBits (n + programCalls + 1 + classicalCalls)
      bound (2 ^ 944)) ^ (2⁻¹ : ℝ) with ha
  set C : ℝ≥0∞ := (3 * verifyRoundBound : ℕ) * ENNReal.ofReal (2 / 2 ^ 512) with hC
  set T : Coins → ℝ≥0∞ := flipHeadWeight π seed A classicalCalls (queryCalls + programCalls)
    with hT
  set K : ℝ≥0∞ := ((3 * maxRounds * (queryCalls + programCalls) : ℕ) : ℝ≥0∞) *
    flipRate classicalCalls (queryCalls + programCalls) bound with hK
  have hx : ∀ coins, (hardwiredGameOutcome (coinData π seed coins) A).IsTotalQueryBound
      (queryCalls + programCalls) := fun coins ↦
    isTotalQueryBound_of_query_program (hxq coins) (hxP coins)
  have hcard : (Fintype.card Coins : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard' : (Fintype.card Coins : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have havg : (Fintype.card Coins : ℝ≥0∞)⁻¹ * ∑ coins, T coins ≤ K := by
    rw [ENNReal.inv_mul_le_iff hcard hcard', mul_comm]
    exact sum_flipHeadWeight_le π seed A classicalCalls (queryCalls + programCalls) hπ hx
  have hjensen : ∑ coins, (a + T coins ^ (2⁻¹ : ℝ)) ^ 2 ≤
      Fintype.card Coins * (a + K ^ (2⁻¹ : ℝ)) ^ 2 := by
    have h := avg_sq_add_rpow_inv_two_le a T
    rw [ENNReal.inv_mul_le_iff hcard hcard'] at h
    refine h.trans (mul_le_mul' le_rfl ?_)
    gcongr
  calc ∑ coins ∈ G, _
      ≤ ∑ coins ∈ G, ((a + T coins ^ (2⁻¹ : ℝ)) ^ 2 + C) := Finset.sum_le_sum fun coins hc ↦ by
        refine (logBadMass_le_programFlipSet π seed A (hmeas coins) hπ (hxq coins) (hxP coins)
          (hxK coins)).trans ?_
        gcongr
        exact totalWeight_programFlipSet_le_flipHeadWeight π seed A classicalCalls (hG coins hc)
          (hx coins)
    _ ≤ ∑ coins, ((a + T coins ^ (2⁻¹ : ℝ)) ^ 2 + C) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ G)
    _ ≤ Fintype.card Coins * ((a + K ^ (2⁻¹ : ℝ)) ^ 2 + C) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
        gcongr

end mass

end leanSphincs.Quantum

end
