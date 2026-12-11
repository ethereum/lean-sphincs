module

public import Quantum.SqueezeAveraging
public import Quantum.GameHybrid

@[expose] public section

/-!
# The hybrid to the squeeze table, at the coins

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6), the free-key route assembled.
At clean coins the hiding hybrid runs from the honest log of the coins' table to the squeeze
table (`Quantum/HybridTables.lean`, with the honest log and the squeeze table differing within
the hidden cells of the free-key route), its cost the hidden masses of those cells measured in
the squeeze-table runtime; the laws and the masses are carried to the purified squeeze-table
runtime (`rpow_inv_two_tableLaw_coinTable_le`). Summed over the coins, the averaging of the
squeeze keys (`Quantum/SqueezeAveraging.lean`) turns the squeeze table into the empty table: the
laws become the laws of the programmed runtime, the masses the sector weights of the purified
programmed runtime (`rpow_inv_two_sum_tableLaw_coinTable_le`). The sums over the decomposed
tables are sums over the coins (`card_coins_nsmul_sum_eq_sum_coinTable`).

Status: no security theorem is proved here. The coins that are not clean are carried along; the
fraction they make is the numeric part's.
-/

open IPFunctor OracleComp OracleSpec Matrix Finset
open scoped Kronecker ENNReal NNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Query weights agreeing on positive semidefinite inputs -/

section congr

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} (I : L.Interp)
  {X : QReg → Type w}

/-- Weights agreeing on the positive semidefinite inputs give the same query weights. -/
theorem queryWeight_congr_posSemidef (R : QuantumRuntime spec)
    {w w' : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞}
    (hw : ∀ i σ, σ.PosSemidef → w i σ = w' i σ) {A : QReg} (x : QuantumComp L spec X A)
    (σ : Matrix (A × R.D) (A × R.D) ℂ) (hσ : σ.PosSemidef) (j : ℕ) :
    R.queryWeight I w x σ j = R.queryWeight I w' x σ j := by
  have key : ∀ {A : QReg} (x : QuantumComp L spec X A) (σ : Matrix (A × R.D) (A × R.D) ℂ),
      σ.PosSemidef → ∀ j : ℕ, R.queryWeight I w x σ j = R.queryWeight I w' x σ j := by
    intro A x
    induction x using QuantumComp.inductionOn with
    | pure _ _ =>
      intro σ _ j
      simp
    | primBind _ o k ih =>
      intro σ hσ j
      simp only [queryWeight_primBind]
      exact tsum_congr fun b ↦ ih b _ (((I o).frame R.D).posSemidef_branch_apply b hσ) j
    | queryBind _ i E ℓ k ih =>
      intro σ hσ j
      cases j with
      | zero =>
        simp only [queryWeight_queryBind_zero]
        exact hw i _ (posSemidef_callInput ℓ hσ)
      | succ j =>
        simp only [queryWeight_queryBind_succ]
        exact tsum_congr fun r ↦ ih r _ ((R.queryStep i E ℓ).posSemidef_branch_apply r hσ) j
  exact key x σ hσ j

end congr

/-! ## The table runtime at the empty table is the programmed runtime -/

section empty

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

theorem hardwiredView_emptyHardwiredCells (W : HardwiredCells Rate Capacity) :
    hardwiredView W (emptyHardwiredCells Rate Capacity) = W :=
  SpongeDatabaseRegister.ext_cell fun cell ↦ by
    rw [hardwiredView_cell, cell_emptyHardwiredCells, Option.or_none]

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- The Kraus operators of the table runtime at the empty table are the programmed runtime's. -/
theorem tableKraus_emptyHardwiredCells (memory₀ : Memory) :
    tableKraus Rate Capacity (emptyHardwiredCells Rate Capacity) memory₀ =
      programmedKraus Rate Capacity memory₀ := by
  funext port r
  rcases port with (port | port) | port
  · cases port <;>
      simp only [tableKraus, programmedKraus, hardwiredView_emptyHardwiredCells] <;> rfl
  · cases port <;>
      simp only [tableKraus, programmedKraus, tableReadPortKraus, readPortKraus,
        tableReadKrausCapacityKeyIn, tableReadKrausCapacityKeyOut, tableReadKrausRateKey,
        readKrausCapacityKeyIn, readKrausCapacityKeyOut, readKrausRateKey,
        hardwiredView_emptyHardwiredCells] <;> rfl
  · rfl

theorem tableRuntime_emptyHardwiredCells_branch (memory₀ : Memory)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    ((tableRuntime Rate Capacity (emptyHardwiredCells Rate Capacity) memory₀).step port).branch r =
      ((programmedRuntime Rate Capacity memory₀).step port).branch r := by
  rw [tableRuntime_branch, programmedRuntime_branch, tableKraus_emptyHardwiredCells]

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- The law against the table runtime at the empty table is the law against the programmed
runtime. -/
theorem evalDistMap_tableRuntime_emptyHardwiredCells {γ : Type*} [MeasurableSpace γ]
    (memory₀ : Memory) (I : L.Interp) (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (ρ : SubState A) (f : (Σ u, W u) → γ) :
    (tableRuntime Rate Capacity (emptyHardwiredCells Rate Capacity) memory₀).evalDistMap I x ρ f =
      (programmedRuntime Rate Capacity memory₀).evalDistMap I x ρ f := by
  have h := evalDistMap_eq_sum_of_rows (programmedRuntime Rate Capacity memory₀)
    (fun _ : Unit ↦ tableRuntime Rate Capacity (emptyHardwiredCells Rate Capacity) memory₀)
    (fun _ ↦ (1 : Matrix (QReg.of (HardwiredRegister Rate Capacity Memory))
      (QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ)) (fun _ ↦ 1) (by simp)
    (fun _ port r ↦ by
      rw [MatrixMap.conj_one, MatrixMap.amplifyLeft_id, LinearMap.comp_id, LinearMap.id_comp,
        tableRuntime_emptyHardwiredCells_branch])
    (fun _ ↦ by rw [MatrixMap.conj_one, LinearMap.id_apply]; simp) I x ρ f
  rw [h]
  simp

/-- The query weights against the table runtime at the empty table are those against the
programmed runtime. -/
theorem queryWeight_tableRuntime_emptyHardwiredCells (memory₀ : Memory) (I : L.Interp)
    (w : ∀ i, Matrix ((hardwiredSpec Rate Capacity Memory).In i ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In i ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ → ℝ≥0∞)
    (hw : ∀ i (c : ℝ≥0) σ, w i (((c : ℝ) : ℂ) • σ) = c * w i σ)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A) (ρ : SubState A) (j : ℕ) :
    (tableRuntime Rate Capacity (emptyHardwiredCells Rate Capacity) memory₀).queryWeight I w x
        (ρ.matrix ⊗ₖ (tableRuntime Rate Capacity (emptyHardwiredCells Rate Capacity)
          memory₀).init.matrix) j =
      (programmedRuntime Rate Capacity memory₀).queryWeight I w x
        (ρ.matrix ⊗ₖ (programmedRuntime Rate Capacity memory₀).init.matrix) j := by
  have h := queryWeight_eq_sum_of_rows I (programmedRuntime Rate Capacity memory₀)
    (fun _ : Unit ↦ tableRuntime Rate Capacity (emptyHardwiredCells Rate Capacity) memory₀)
    (fun _ ↦ (1 : Matrix (QReg.of (HardwiredRegister Rate Capacity Memory))
      (QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ)) (fun _ ↦ 1)
    (fun _ port r ↦ by
      rw [MatrixMap.conj_one, MatrixMap.amplifyLeft_id, LinearMap.comp_id, LinearMap.id_comp,
        tableRuntime_emptyHardwiredCells_branch])
    (fun _ ↦ by rw [MatrixMap.conj_one, LinearMap.id_apply]; simp) w (fun _ ↦ w)
    (fun i σ ↦ by simp [MatrixMap.conj_one, MatrixMap.amplifyLeft_id]) (fun _ ↦ hw) x ρ j
  rw [h]
  simp

end empty

/-! ## The sums over the decomposed tables are sums over the coins -/

section coinSums

variable [Params]

theorem sum_coinExchange_symm {M : Type*} [AddCommMonoid M] (g : DecomposedTable → M) :
    ∑ pair : DecomposedTable × Coins, g pair.1 =
      ∑ pair : DecomposedTable × Coins, g ((coinExchange maxVisits).symm pair).1 :=
  (Equiv.sum_comp (coinExchange maxVisits).symm fun pair ↦ g pair.1).symm

theorem sum_coinExchange_symm_eq_sum_coinTable {M : Type*} [AddCommMonoid M]
    (g : DecomposedTable → M) :
    ∑ pair : DecomposedTable × Coins, g ((coinExchange maxVisits).symm pair).1 =
      ∑ θ₀ : DecomposedTable, ∑ coins, g (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ₀ _ ↦ Finset.sum_congr rfl fun coins _ ↦ ?_
  obtain ⟨keys₀, π, seed⟩ := θ₀
  rfl

/-- `|Coins|` times a sum over the decomposed tables is the sum over the keys, inner
permutation and seed and the coins of the coins' table. -/
theorem card_coins_nsmul_sum_eq_sum_coinTable {M : Type*} [AddCommMonoid M]
    (g : DecomposedTable → M) :
    Fintype.card Coins • ∑ θ, g θ =
      ∑ θ₀ : DecomposedTable, ∑ coins, g (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) := by
  rw [← sum_coinExchange_symm_eq_sum_coinTable, ← sum_coinExchange_symm,
    Fintype.sum_prod_type' (f := fun a (_ : Coins) ↦ g a)]
  simp only [Finset.sum_const, Finset.card_univ, Finset.smul_sum]

end coinSums

namespace SufCma

open leanSphincs.Model

variable [Params]

/-! ## The hybrid at clean coins -/

section coins

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (A : SchemeAdversary)

/-- **The ideal law at a table**: the law of the hardwired game of the ideal data against the
purified hardwired runtime of the table, the verdict observed. -/
noncomputable def idealLaw (coins : Coins) (table : HardwiredCells RateBits CapacityBits) :
    MeasureTheory.Measure Bool :=
  (purifiedHardwiredRuntime RateBits CapacityBits table ()).evalDistMap .instruments
    (hardwiredGame (coinData π seed coins) A) (SubState.basis ()) (fun p ↦ p.2.2)

/-- **The hidden weight of the free-key route**: the mass of the hidden cells of the ideal
history other than the squeeze cells, at the `j`-th call of the hardwired game of the ideal
data against the purified hardwired runtime of the squeeze table. -/
noncomputable def squeezeHiddenWeight (coins : Coins) (j : ℕ) : ℝ≥0∞ :=
  (purifiedHardwiredRuntime RateBits CapacityBits (squeezeTable seed coins) ()).queryWeight
    .instruments (fun port ↦ diagonalMass (hiddenPurified (squeezeHidden π seed coins) port))
    (hardwiredGame (coinData π seed coins) A)
    ((SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
      (squeezeTable seed coins) ()).init.matrix) j

/-- **The sector weight**: the mass of the sector sets of the squeeze cells of the hidden cells
of the free-key route, at the `j`-th call of the hardwired game of the ideal data against the
purified programmed runtime. -/
noncomputable def sectorWeight (coins : Coins) (j : ℕ) : ℝ≥0∞ :=
  (purifiedHardwiredRuntime RateBits CapacityBits
    (emptyHardwiredCells RateBits CapacityBits) ()).queryWeight .instruments
    (fun port ↦ diagonalMass (sectorOn (squeezeSlots seed coins)
      (fun coins' ↦ hiddenPurified (squeezeHidden π seed coins')) coins port))
    (hardwiredGame (coinData π seed coins) A)
    ((SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
      (emptyHardwiredCells RateBits CapacityBits) ()).init.matrix) j

/-- The ideal law at the empty table is the law against the programmed runtime. -/
theorem idealLaw_emptyHardwiredCells (coins : Coins) :
    idealLaw π seed A coins (emptyHardwiredCells RateBits CapacityBits) =
      (programmedRuntime RateBits CapacityBits ()).evalDistMap .instruments
        (hardwiredGame (coinData π seed coins) A) (SubState.basis ()) (fun p ↦ p.2.2) :=
  (evalDistMap_tableRuntime_eq_purifiedHardwired (emptyHardwiredCells RateBits CapacityBits) ()
    .instruments (hardwiredGame (coinData π seed coins) A) (SubState.basis ())
    (fun p ↦ p.2.2)).symm.trans
    (evalDistMap_tableRuntime_emptyHardwiredCells () .instruments _ _ _)

/-- **The hybrid at clean coins**: the law of the game against the table runtime at the honest
log of the coins' table is at most the ideal law at the squeeze table plus the hidden weights
of the free-key route. -/
theorem rpow_inv_two_tableLaw_coinTable_le (keys₀ : SpongeKeys RateBits CapacityBits)
    (coins : Coins) (hclean : Clean π seed coins) :
    tableLaw (coinTable keys₀ π seed coins) A {true} ^ (2⁻¹ : ℝ) ≤
      idealLaw π seed A coins (squeezeTable seed coins) {true} ^ (2⁻¹ : ℝ) +
        ∑' j, (4 * squeezeHiddenWeight π seed A coins j) ^ (2⁻¹ : ℝ) := by
  have hd := tableData_coinTable keys₀ π seed coins hclean
  have h := rpow_inv_two_evalDistMap_tableRuntime_le_tableRuntime .instruments
    (honestLog (coinTable keys₀ π seed coins)) (squeezeTable seed coins) ()
    (differWithin_honestLog_coinTable_squeezeTable keys₀ π seed coins hclean)
    (hardwiredGame (tableData (coinTable keys₀ π seed coins)) A) (SubState.basis ())
    (fun p ↦ p.2.2) (MeasurableSet.singleton true)
    (μ := fun j ↦ (tableRuntime RateBits CapacityBits (squeezeTable seed coins) ()).queryWeight
      .instruments (hiddenMass (squeezeHidden π seed coins))
      (hardwiredGame (tableData (coinTable keys₀ π seed coins)) A)
      ((SubState.basis ()).matrix ⊗ₖ (tableRuntime RateBits CapacityBits
        (squeezeTable seed coins) ()).init.matrix) j) (fun j ↦ le_rfl)
  have hlaw := evalDistMap_tableRuntime_eq_purifiedHardwired (squeezeTable seed coins) ()
    .instruments (hardwiredGame (tableData (coinTable keys₀ π seed coins)) A) (SubState.basis ())
    (fun p ↦ p.2.2)
  have hweight : ∀ j, (tableRuntime RateBits CapacityBits (squeezeTable seed coins) ()).queryWeight
      .instruments (hiddenMass (squeezeHidden π seed coins))
      (hardwiredGame (tableData (coinTable keys₀ π seed coins)) A)
      ((SubState.basis ()).matrix ⊗ₖ (tableRuntime RateBits CapacityBits
        (squeezeTable seed coins) ()).init.matrix) j =
      (purifiedHardwiredRuntime RateBits CapacityBits (squeezeTable seed coins) ()).queryWeight
        .instruments (fun port ↦ diagonalMass (hiddenPurified (squeezeHidden π seed coins) port))
        (hardwiredGame (tableData (coinTable keys₀ π seed coins)) A)
        ((SubState.basis ()).matrix ⊗ₖ (purifiedHardwiredRuntime RateBits CapacityBits
          (squeezeTable seed coins) ()).init.matrix) j := fun j ↦
    (queryWeight_tableRuntime_eq_purifiedHardwired (squeezeTable seed coins) () .instruments
      (hiddenMass (squeezeHidden π seed coins))
      (fun i c σ ↦ by
        simp only [hiddenMass_eq_diagonalMass]
        exact diagonalMass_nnreal_smul _ c σ)
      (hardwiredGame (tableData (coinTable keys₀ π seed coins)) A) (SubState.basis ()) j).trans
      (queryWeight_congr_posSemidef .instruments _
        (fun i σ hσ ↦ hiddenMass_conj_tabulateBeside _ i σ hσ) _ _
        ((SubState.basis ()).prod (purifiedHardwiredRuntime RateBits CapacityBits
          (squeezeTable seed coins) ()).init).posSemidef j)
  rw [hlaw] at h
  simp only [hweight] at h
  unfold idealLaw squeezeHiddenWeight
  rw [← hd]
  exact h

/-! ## The sum over the coins -/

open scoped Classical in
/-- The laws at the squeeze table summed over the separated coins are the laws at the empty
table. -/
theorem sum_idealLaw_squeezeTable_apply {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) :
    ∑ coins, (if Separated π seed coins then
        idealLaw π seed A coins (squeezeTable seed coins) {true} else 0) =
      ∑ coins, (if Separated π seed coins then
        idealLaw π seed A coins (emptyHardwiredCells RateBits CapacityBits) {true} else 0) := by
  classical
  have h := sum_apply_eq_sum_apply_of_sum_eq _ _ {true}
    (sum_evalDistMap_squeezeTable_eq π seed A hsign)
  simp only [idealLaw]
  convert h using 2 <;> split_ifs <;> rfl

open scoped Classical in
/-- The hidden weights of the free-key route summed over the separated coins and the calls
are the sector weights. -/
theorem sum_squeezeHiddenWeight_eq {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) (N : ℕ) :
    ∑ coins, ∑ j ∈ range N, (if Separated π seed coins then
        squeezeHiddenWeight π seed A coins j else 0) =
      ∑ coins, ∑ j ∈ range N, (if Separated π seed coins then
        sectorWeight π seed A coins j else 0) := by
  classical
  rw [Finset.sum_comm, Finset.sum_comm (s := univ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact sum_queryWeight_squeezeTable_eq π seed A hsign
    (fun coins' ↦ hiddenPurified (squeezeHidden π seed coins'))
    (fun _ _ _ _ ↦ keyBlindAt_hiddenPurified _ _) j

open scoped Classical in
/-- **The hybrid summed over the coins, the squeeze keys averaged**: at fixed keys, inner
permutation and seed, the laws of the game against the table runtimes at the honest logs of the
coins' tables, summed over the coins, are at most the laws at the coins that are not clean, plus
the laws of the game of the ideal data against the programmed runtime over the separated coins,
plus the sector weights of the purified programmed runtime over the separated coins. -/
theorem rpow_inv_two_sum_tableLaw_coinTable_le (keys₀ : SpongeKeys RateBits CapacityBits)
    {N : ℕ} (hN : ∀ coins, (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N)
    {num_signatures : ℕ} (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) :
    (∑ coins, tableLaw (coinTable keys₀ π seed coins) A {true}) ^ (2⁻¹ : ℝ) ≤
      (∑ coins, (if Clean π seed coins then 0 else
          tableLaw (coinTable keys₀ π seed coins) A {true}) +
        ∑ coins, (if Separated π seed coins then
          idealLaw π seed A coins (emptyHardwiredCells RateBits CapacityBits) {true} else 0))
        ^ (2⁻¹ : ℝ) +
      2 * (N * ∑ coins, ∑ j ∈ range N, (if Separated π seed coins then
        sectorWeight π seed A coins j else 0)) ^ (2⁻¹ : ℝ) := by
  classical
  have hstep := rpow_inv_two_sum_le_of_forall
    (fun coins ↦ tableLaw (coinTable keys₀ π seed coins) A {true})
    (fun coins ↦ if Clean π seed coins then idealLaw π seed A coins (squeezeTable seed coins) {true}
      else tableLaw (coinTable keys₀ π seed coins) A {true})
    (fun coins j ↦ if Clean π seed coins then squeezeHiddenWeight π seed A coins j else 0) N
    (fun coins ↦ ?_)
  · refine hstep.trans (add_le_add ?_ ?_)
    · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← sum_idealLaw_squeezeTable_apply π seed A hsign, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun coins _ ↦ ?_
      by_cases hc : Clean π seed coins
      · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left (separated_of_clean π seed coins hc),
          zero_add]
      · rw [ite_eq_right hc, ite_eq_right hc]
        exact le_add_right le_rfl
    · refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) (by norm_num))
      rw [← sum_squeezeHiddenWeight_eq π seed A hsign N]
      refine Finset.sum_le_sum fun coins _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hc : Clean π seed coins
      · rw [ite_eq_left hc, ite_eq_left (separated_of_clean π seed coins hc)]
      · rw [ite_eq_right hc]
        exact zero_le
  · by_cases hc : Clean π seed coins
    · simp only [ite_eq_left hc]
      have h := rpow_inv_two_tableLaw_coinTable_le π seed A keys₀ coins hc
      rwa [tsum_eq_sum (s := range N) fun j hj ↦ by
        rw [squeezeHiddenWeight, QuantumRuntime.queryWeight_eq_zero_of_isTotalQueryBound _ _
          (hN coins) (not_lt.mp (mt Finset.mem_range.mpr hj)) _, mul_zero,
          ENNReal.zero_rpow_of_pos (by norm_num)]] at h
    · simp only [ite_eq_right hc, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
        Finset.sum_const_zero, add_zero, le_refl]

end coins

end SufCma

end leanSphincs.Quantum
