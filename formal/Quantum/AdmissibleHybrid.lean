module

public import Quantum.SectorBound

@[expose] public section

/-!
# The hybrid summed over the coins at the admissible coins

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6): the free-key route closed
with the adaptive bound. `Quantum/SqueezeHybrid.lean` sums the hybrid over the coins with the
squeeze keys averaged over the separated coins; the adaptive bound of the sector weights
(`Quantum/SectorBound.lean`) holds at the admissible coins. The squeeze averaging is run on any
predicate of the coins that implies separation and does not look at the `capacityKeyIn` coins
of the squeeze slots (`sum_squeezeTable_eq_sum_sectorOn_of`), which the admissible coins are
(`admissible_setKeyIn_iff`). The hybrid then reads: the laws of the game against the honest
logs of the coins' tables, summed over the coins, are at most the laws at the coins that are
not clean and admissible, plus the laws of the ideal game at the admissible coins, plus the
sector weights at the admissible coins
(`rpow_inv_two_sum_tableLaw_coinTable_le_admissible`), the last at most `sourceRate K` per
coin and call plus the head weights (`rpow_inv_two_sum_tableLaw_coinTable_le_sources`).

Status: no security theorem is proved here.
-/

open IPFunctor OracleComp OracleSpec Matrix Finset
open scoped Kronecker ENNReal NNReal ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

variable [Params]

namespace SufCma

/-! ## The admissible coins do not look at the squeeze keys -/

section invariance

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

theorem unread_setKeyIn_iff (s s' : CoinSlot) (v : CapacityBits) :
    Unread seed (setKeyIn coins s v) s' ↔ Unread seed coins s' := by
  unfold Unread
  rw [queries_coinHashes_setKeyIn]

theorem goodHonestFibers_setKeyIn_iff (s : CoinSlot) (v : CapacityBits) (K : ℕ) :
    GoodHonestFibers π seed (setKeyIn coins s v) K ↔ GoodHonestFibers π seed coins K := by
  unfold GoodHonestFibers
  simp only [queryRounds_setKeyIn, roundsAt_setKeyIn, rateEntering_setKeyIn, setKeyIn_rateKey]

theorem goodLabels_setKeyIn_iff (hsep : Separated π seed coins) {s : CoinSlot}
    (hs : s ∈ squeezeSlots seed coins) (v : CapacityBits) :
    GoodLabels π seed (setKeyIn coins s v) ↔ GoodLabels π seed coins := by
  unfold GoodLabels
  simp only [queries_coinHashes_setKeyIn, coinSeeded_setKeyIn, unread_setKeyIn_iff]
  refine forall₂_congr fun t _ ↦ forall_congr' fun name ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun input hin ↦
      imp_congr_right fun _ ↦ ?_
  rw [idealPorts_setKeyIn π coins s v input (hsep.slots s hs input hin)]

/-- **Admissibility does not look at the `capacityKeyIn` coin of a squeeze slot.** -/
theorem admissible_setKeyIn_iff {s : CoinSlot} (hs : s ∈ squeezeSlots seed coins)
    (v : CapacityBits) (K : ℕ) :
    Admissible π seed (setKeyIn coins s v) K ↔ Admissible π seed coins K := by
  unfold Admissible
  rw [indicesNodup_setKeyIn_iff, goodHonestFibers_setKeyIn_iff]
  constructor
  · rintro ⟨hsep', hn, hf, hl⟩
    have hsep : Separated π seed coins := by
      have h := separated_setKeyIn π seed _ hsep' (s := s) (by rwa [squeezeSlots_setKeyIn])
        (coins ⟨.capacityKeyIn, s⟩)
      rwa [setKeyIn_setKeyIn_self] at h
    exact ⟨hsep, hn, hf, (goodLabels_setKeyIn_iff π seed coins hsep hs v).1 hl⟩
  · rintro ⟨hsep, hn, hf, hl⟩
    exact ⟨separated_setKeyIn π seed coins hsep hs v, hn, hf,
      (goodLabels_setKeyIn_iff π seed coins hsep hs v).2 hl⟩

end invariance

/-! ## The squeeze averaging on a predicate -/

section fibers

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed)
variable {M : Type*} [AddCommMonoid M]
  (Ψ : Coins → HardwiredCells RateBits CapacityBits → KeyInSets → M)

open scoped Classical in
/-- **The squeeze keys of all squeeze slots averaged, on a predicate**: as
`sum_squeezeTable_eq_sum_sectorOn`, for any predicate of the coins implying separation and
not looking at the `capacityKeyIn` coins of the squeeze slots. -/
theorem sum_squeezeTable_eq_sum_sectorOn_of
    (hcancel : ∀ x y : M, Fintype.card CapacityBits • x = Fintype.card CapacityBits • y → x = y)
    (P : Coins → Prop) (hP : ∀ coins, P coins → Separated π seed coins)
    (hPinv : ∀ coins s, s ∈ squeezeSlots seed coins → ∀ v, P (setKeyIn coins s v) ↔ P coins)
    (hΨinv : ∀ coins, P coins → ∀ s ∈ squeezeSlots seed coins, ∀ v T S,
      Ψ (setKeyIn coins s v) T S = Ψ coins T S)
    (hone : ∀ coins, P coins → ∀ s ∈ squeezeSlots seed coins,
      ∀ T : HardwiredCells RateBits CapacityBits, T.1 (squeezeCell coins s) = none →
      ∀ S : CapacityBits → KeyInSets, (∀ v, KeyBlindAt (squeezeCell coins s) (S v)) →
        ∑ v, Ψ coins (T.setCell (.capacityKeyIn (squeezeCell coins s)) (some v)) (S v) =
          Fintype.card CapacityBits • Ψ coins T (sectorSet (squeezeCell coins s) S))
    (S : Coins → KeyInSets)
    (hS : ∀ coins, P coins → ∀ s ∈ squeezeSlots seed coins,
      KeyBlindAt (squeezeCell coins s) (S coins)) :
    ∑ coins, (if P coins then Ψ coins (squeezeTable seed coins) (S coins) else 0) =
      ∑ coins, (if P coins then
        Ψ coins (emptyHardwiredCells RateBits CapacityBits)
          (sectorOn (squeezeSlots seed coins) S coins) else 0) := by
  rw [← Finset.sum_fiberwise univ (fun coins ↦ squeezeSlots seed coins),
    ← Finset.sum_fiberwise univ (fun coins ↦ squeezeSlots seed coins)]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  have hL : ∀ coins, (if squeezeSlots seed coins = Q then
      (if P coins then Ψ coins (squeezeTable seed coins) (S coins) else 0) else 0) =
      if P coins ∧ squeezeSlots seed coins = Q then
        Ψ coins (squeezeTableOn Q coins) (S coins) else 0 := by
    intro coins
    by_cases hQ : squeezeSlots seed coins = Q
    · subst hQ
      simp only [ite_true, and_true, squeezeTableOn_squeezeSlots]
    · simp [hQ]
  have hR : ∀ coins, (if squeezeSlots seed coins = Q then
      (if P coins then Ψ coins (emptyHardwiredCells RateBits CapacityBits)
        (sectorOn (squeezeSlots seed coins) S coins) else 0) else 0) =
      if P coins ∧ squeezeSlots seed coins = Q then
        Ψ coins (emptyHardwiredCells RateBits CapacityBits) (sectorOn Q S coins) else 0 := by
    intro coins
    by_cases hQ : squeezeSlots seed coins = Q
    · subst hQ
      simp only [ite_true, and_true]
    · simp [hQ]
  simp only [hL, hR]
  exact sum_squeezeTableOn_eq π seed Ψ hcancel
    (fun coins ↦ P coins ∧ squeezeSlots seed coins = Q) (fun _ h ↦ hP _ h.1)
    (fun coins h s hs T hT S' hS' ↦ hone coins h.1 s hs T hT S' hS') Q
    (fun coins h ↦ h.2 ▸ subset_rfl)
    (fun coins s hs v ↦ by
      rw [squeezeSlots_setKeyIn]
      constructor
      · rintro ⟨h, hQ⟩
        exact ⟨(hPinv coins s (hQ ▸ hs) v).1 h, hQ⟩
      · rintro ⟨h, hQ⟩
        exact ⟨(hPinv coins s (hQ ▸ hs) v).2 h, hQ⟩)
    (fun coins h s hs v T S' ↦ hΨinv coins h.1 s (h.2 ▸ hs) v T S') S
    (fun coins h s hs ↦ hS coins h.1 s (h.2 ▸ hs))

end fibers

/-! ## The hybrid at the admissible coins -/

section coins

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)
  {num_signatures : ℕ} (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) (K : ℕ)

open scoped Classical in
/-- **The sector weights over the admissible coins, summed over the calls**: at most
`sourceRate K` per coin and call, plus the head weights. -/
theorem sum_sum_sectorWeight_le (N : ℕ) :
    ∑ coins, ∑ j ∈ range N, (if Admissible π seed coins K then
        sectorWeight π seed A coins j else 0) ≤
      N * (sourceRate K * Fintype.card Coins) +
        ∑ coins, ∑ j ∈ range N, (if Admissible π seed coins K then
          headWeight π seed coins A j else 0) := by
  rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := range N)]
  calc ∑ j ∈ range N, ∑ coins, (if Admissible π seed coins K then
          sectorWeight π seed A coins j else 0)
      ≤ ∑ j ∈ range N, (sourceRate K * Fintype.card Coins +
          ∑ coins, (if Admissible π seed coins K then headWeight π seed coins A j else 0)) :=
        Finset.sum_le_sum fun j _ ↦ sum_sectorWeight_le π seed A K j
    _ = N * (sourceRate K * Fintype.card Coins) +
          ∑ j ∈ range N, ∑ coins, (if Admissible π seed coins K then
            headWeight π seed coins A j else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

include hsign

open scoped Classical in
/-- The squeeze keys averaged in law, over the admissible coins. -/
theorem sum_evalDistMap_squeezeTable_eq_admissible :
    ∑ coins, (if Admissible π seed coins K then
        (purifiedHardwiredRuntime RateBits CapacityBits (squeezeTable seed coins) ()).evalDistMap
          .instruments (hardwiredGame (coinData π seed coins) A) (SubState.basis ())
          (fun p ↦ p.2.2) else 0) =
      ∑ coins, (if Admissible π seed coins K then
        (purifiedHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()).evalDistMap
          .instruments (hardwiredGame (coinData π seed coins) A) (SubState.basis ())
          (fun p ↦ p.2.2) else 0) :=
  sum_squeezeTable_eq_sum_sectorOn_of π seed
    (fun coins T _ ↦ (purifiedHardwiredRuntime RateBits CapacityBits T ()).evalDistMap
      .instruments (hardwiredGame (coinData π seed coins) A) (SubState.basis ()) fun p ↦ p.2.2)
    measure_nsmul_card_cancel (fun coins ↦ Admissible π seed coins K) (fun _ h ↦ h.1)
    (fun coins s hs v ↦ admissible_setKeyIn_iff π seed coins hs v K)
    (fun coins h s hs v T _ ↦ by rw [coinData_setKeyIn π seed coins s v (h.1.slots s hs)])
    (fun coins h s hs T hT S' _ ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]
      exact sum_evalDistMap_purifiedHardwired_setCell T () hT _ _
        (callsOnly_keyFree_hardwiredGame_coinData π seed coins A (h.1.cells s hs) hsign) _ _)
    (fun _ _ ↦ ∅) (fun _ _ _ _ _ _ _ _ ↦ Iff.rfl)

open scoped Classical in
/-- The squeeze keys averaged in the sector weights, over the admissible coins. -/
theorem sum_queryWeight_squeezeTable_eq_admissible (S : Coins → KeyInSets)
    (hS : ∀ coins, Separated π seed coins → ∀ s ∈ squeezeSlots seed coins,
      KeyBlindAt (squeezeCell coins s) (S coins)) (j : ℕ) :
    ∑ coins, (if Admissible π seed coins K then
        (purifiedHardwiredRuntime RateBits CapacityBits (squeezeTable seed coins) ()).queryWeight
          .instruments (fun i ↦ diagonalMass (S coins i)) (hardwiredGame (coinData π seed coins) A)
          ((SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
            (squeezeTable seed coins) ()).init.matrix) j else 0) =
      ∑ coins, (if Admissible π seed coins K then
        (purifiedHardwiredRuntime RateBits CapacityBits
          (emptyHardwiredCells RateBits CapacityBits) ()).queryWeight .instruments
          (fun i ↦ diagonalMass (sectorOn (squeezeSlots seed coins) S coins i))
          (hardwiredGame (coinData π seed coins) A)
          ((SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
            (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) j else 0) :=
  sum_squeezeTable_eq_sum_sectorOn_of π seed
    (fun coins T S' ↦ (purifiedHardwiredRuntime RateBits CapacityBits T ()).queryWeight
      .instruments (fun i ↦ diagonalMass (S' i)) (hardwiredGame (coinData π seed coins) A)
      ((SubState.basis ()).matrix ⊗ₖ
        (purifiedHardwiredRuntime RateBits CapacityBits T ()).init.matrix) j)
    ennreal_nsmul_card_cancel (fun coins ↦ Admissible π seed coins K) (fun _ h ↦ h.1)
    (fun coins s hs v ↦ admissible_setKeyIn_iff π seed coins hs v K)
    (fun coins h s hs v T _ ↦ by rw [coinData_setKeyIn π seed coins s v (h.1.slots s hs)])
    (fun coins h s hs T hT S' hS' ↦ by
      rw [nsmul_eq_mul]
      exact sum_queryWeight_purifiedHardwired_setCell_sector T () hT S' hS' _ _
        (callsOnly_keyFree_hardwiredGame_coinData π seed coins A (h.1.cells s hs) hsign) _ j)
    S (fun coins h s hs ↦ hS coins h.1 s hs)

open scoped Classical in
theorem sum_idealLaw_squeezeTable_apply_admissible :
    ∑ coins, (if Admissible π seed coins K then
        idealLaw π seed A coins (squeezeTable seed coins) {true} else 0) =
      ∑ coins, (if Admissible π seed coins K then
        idealLaw π seed A coins (emptyHardwiredCells RateBits CapacityBits) {true} else 0) := by
  have h := sum_apply_eq_sum_apply_of_sum_eq _ _ {true}
    (sum_evalDistMap_squeezeTable_eq_admissible π seed A hsign K)
  simp only [idealLaw]
  convert h using 2 <;> split_ifs <;> rfl

open scoped Classical in
theorem sum_squeezeHiddenWeight_eq_admissible (N : ℕ) :
    ∑ coins, ∑ j ∈ range N, (if Admissible π seed coins K then
        squeezeHiddenWeight π seed A coins j else 0) =
      ∑ coins, ∑ j ∈ range N, (if Admissible π seed coins K then
        sectorWeight π seed A coins j else 0) := by
  rw [Finset.sum_comm, Finset.sum_comm (s := univ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact sum_queryWeight_squeezeTable_eq_admissible π seed A hsign K
    (fun coins' ↦ hiddenPurified (squeezeHidden π seed coins'))
    (fun _ _ _ _ ↦ keyBlindAt_hiddenPurified _ _) j

open scoped Classical in
/-- **The hybrid summed over the coins at the admissible coins**: at fixed keys, inner
permutation and seed, the laws of the game against the table runtimes at the honest logs of the
coins' tables, summed over the coins, are at most the laws at the coins that are not clean and
admissible, plus the laws of the ideal game against the programmed runtime over the admissible
coins, plus the sector weights over the admissible coins. -/
theorem rpow_inv_two_sum_tableLaw_coinTable_le_admissible (keys₀ : SpongeKeys RateBits CapacityBits)
    {N : ℕ} (hN : ∀ coins, (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    (∑ coins, tableLaw (coinTable keys₀ π seed coins) A {true}) ^ (2⁻¹ : ℝ) ≤
      (∑ coins, (if Clean π seed coins ∧ Admissible π seed coins K then 0 else
          tableLaw (coinTable keys₀ π seed coins) A {true}) +
        ∑ coins, (if Admissible π seed coins K then
          idealLaw π seed A coins (emptyHardwiredCells RateBits CapacityBits) {true} else 0))
        ^ (2⁻¹ : ℝ) +
      2 * (N * ∑ coins, ∑ j ∈ range N, (if Admissible π seed coins K then
        sectorWeight π seed A coins j else 0)) ^ (2⁻¹ : ℝ) := by
  have hstep := rpow_inv_two_sum_le_of_forall
    (fun coins ↦ tableLaw (coinTable keys₀ π seed coins) A {true})
    (fun coins ↦ if Clean π seed coins ∧ Admissible π seed coins K then
      idealLaw π seed A coins (squeezeTable seed coins) {true}
      else tableLaw (coinTable keys₀ π seed coins) A {true})
    (fun coins j ↦ if Clean π seed coins ∧ Admissible π seed coins K then
      squeezeHiddenWeight π seed A coins j else 0) N
    (fun coins ↦ ?_)
  · refine hstep.trans (add_le_add ?_ ?_)
    · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← sum_idealLaw_squeezeTable_apply_admissible π seed A hsign K, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun coins _ ↦ ?_
      by_cases hc : Clean π seed coins ∧ Admissible π seed coins K
      · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc.2, zero_add]
      · rw [ite_eq_right hc, ite_eq_right hc]
        exact le_add_right le_rfl
    · refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) (by norm_num))
      rw [← sum_squeezeHiddenWeight_eq_admissible π seed A hsign K N]
      refine Finset.sum_le_sum fun coins _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hc : Clean π seed coins ∧ Admissible π seed coins K
      · rw [ite_eq_left hc, ite_eq_left hc.2]
      · rw [ite_eq_right hc]
        exact zero_le
  · by_cases hc : Clean π seed coins ∧ Admissible π seed coins K
    · simp only [ite_eq_left hc]
      have h := rpow_inv_two_tableLaw_coinTable_le π seed A keys₀ coins hc.1
      rwa [tsum_eq_sum (s := range N) fun j hj ↦ by
        rw [squeezeHiddenWeight, QuantumRuntime.queryWeight_eq_zero_of_isTotalQueryBound _ _
          (hN coins) (not_lt.mp (mt Finset.mem_range.mpr hj)) _, mul_zero,
          ENNReal.zero_rpow_of_pos (by norm_num)]] at h
    · simp only [ite_eq_right hc, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
        Finset.sum_const_zero, add_zero, le_refl]

open scoped Classical in
/-- **The hybrid summed over the coins, the sources counted**: the laws of the game against the
honest logs of the coins' tables, summed over the coins, are at most the laws at the coins that
are not clean and admissible, plus the laws of the ideal game over the admissible coins, plus
`2 √(N (N · sourceRate K · |Coins| + head weights))`. -/
theorem rpow_inv_two_sum_tableLaw_coinTable_le_sources (keys₀ : SpongeKeys RateBits CapacityBits)
    {N : ℕ} (hN : ∀ coins, (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    (∑ coins, tableLaw (coinTable keys₀ π seed coins) A {true}) ^ (2⁻¹ : ℝ) ≤
      (∑ coins, (if Clean π seed coins ∧ Admissible π seed coins K then 0 else
          tableLaw (coinTable keys₀ π seed coins) A {true}) +
        ∑ coins, (if Admissible π seed coins K then
          idealLaw π seed A coins (emptyHardwiredCells RateBits CapacityBits) {true} else 0))
        ^ (2⁻¹ : ℝ) +
      2 * (N * (N * (sourceRate K * Fintype.card Coins) +
        ∑ coins, ∑ j ∈ range N, (if Admissible π seed coins K then
          headWeight π seed coins A j else 0))) ^ (2⁻¹ : ℝ) :=
  (rpow_inv_two_sum_tableLaw_coinTable_le_admissible π seed A hsign K keys₀ hN).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (mul_le_mul' le_rfl (sum_sum_sectorWeight_le π seed A K N)) (by norm_num))))

end coins

end SufCma

end leanSphincs.Quantum
