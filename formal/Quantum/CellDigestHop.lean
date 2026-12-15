module

public import Quantum.CellFree
public import Quantum.DigestHop

@[expose] public section

/-!
# The digest hop at the `capacityKeyOut` and `rateKey` cells

Steps 1–4 of the custom argument for the digest hop (h1) (`quantum-security/OPEN-DECISIONS.md`
§2) for the `capacityKeyOut` and `rateKey` cells, in the purified hardwired runtime with a trivial
memory, as `Quantum/ReadProgram.lean`, `Quantum/ReadOnce.lean` and `Quantum/DigestHop.lean` do for
the `capacityKeyIn` cells, on the cell-generic core of `Quantum/CellFree.lean`:

* on a state fixed by the reset of the cell's key and with the cell unset, a read of the cell
  followed by the program of the value read gives every set of leaves the weight of the uniform
  average of programs of fresh values (`leafWeight_run_read_program_capacityKeyOut`, `_rateKey`);
* with the cell unset and continuations that never program it, the read followed by the program
  of the value read has the leaf weights of the read alone
  (`leafWeight_run_read_program_eq_capacityKeyOut`, `_rateKey`);
* the hop from a read of the cell, with or without the program of the value read, to the
  program of a fresh uniform value, at the cost of the hidden mass of a prefix that never
  programs the cell (`rpow_inv_two_evalDistMap_read_le_program_capacityKeyOut`,
  `rpow_inv_two_evalDistMap_read_le_program_of_cellFree_capacityKeyOut`, and the same for
  `rateKey`).

Status: no security theorem is proved here.
-/

open Matrix MeasureTheory
open scoped Kronecker ENNReal NNReal ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

section common

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity]

theorem sum_ite_snd_eq_none' {V M : Type*} [Fintype V] [AddCommMonoid M] (F : Option V → M) :
    ∑ r : Option V × Option V, (if r.2 = none then F r.1 else 0) = ∑ o, F o := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Fintype.sum_option]
  simp

theorem sum_inv_card_eq_one {V : Type*} [Fintype V] [Nonempty V] :
    ∑ _v : V, ((Fintype.card V : NNReal)⁻¹ : NNReal) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

/-- The program of a cell beside the projector on a known value and the unset states, with the
trivial port register. -/
theorem one_kronecker_classicalKraus_program_mul (cell : SpongeCell Rate Capacity)
    (v : cell.Value) (o W : Option cell.Value) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus
        (fun b : FixedRegister Rate Capacity Unit ↦ b.1.cell cell = W)
        (setMove Unit cell (some v)) (fun _ ↦ keyDiscard cell o)) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ knownProgramAt Unit cell (valueProj cell.Value v) none) =
      if W = none then (1 : Matrix Unit Unit ℂ) ⊗ₖ
        knownProgramAt Unit cell (discardKey cell.Value o * valueProj cell.Value v) (some v)
      else 0 := by
  rw [← mul_kronecker_mul, Matrix.one_mul, classicalKraus_program_mul_knownProgramAt_valueProj]
  split_ifs
  · rfl
  · rw [kronecker_zero]

/-- The table with a `capacityKeyOut` cell set differs from the table within hidden sets that
contain the cell. -/
theorem differWithin_setCell_capacityKeyOut (table : HardwiredCells Rate Capacity) (rateMid : Rate)
    (value : Option Capacity) {hidden : HiddenCells Rate Capacity}
    (hcell : rateMid ∈ hidden.capacityKeyOut) :
    HardwiredCells.DifferWithin (table.setCell (.capacityKeyOut rateMid) value) table hidden := by
  refine ⟨fun _ h ↦ absurd rfl h, fun r hr ↦ ?_, fun _ h ↦ absurd rfl h⟩
  by_cases h : r = rateMid
  · exact h ▸ hcell
  · exact absurd (Function.update_of_ne h _ _) hr

/-- The table with a `rateKey` cell set differs from the table within hidden sets that contain
the cell. -/
theorem differWithin_setCell_rateKey (table : HardwiredCells Rate Capacity) (capacity : Capacity)
    (value : Option Rate) {hidden : HiddenCells Rate Capacity}
    (hcell : capacity ∈ hidden.rateKey) :
    HardwiredCells.DifferWithin (table.setCell (.rateKey capacity) value) table hidden := by
  refine ⟨fun _ h ↦ absurd rfl h, fun _ h ↦ absurd rfl h, fun c hc ↦ ?_⟩
  by_cases h : c = capacity
  · exact h ▸ hcell
  · exact absurd (Function.update_of_ne h _ _) hc

end common

/-! ## The `capacityKeyOut` cells -/

section capacityKeyOut

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity]

/-- **The one-cell identity for a `capacityKeyOut` cell, as maps.** After the reset and the
projection on the unset states, a read of the cell `rateMid` (with a table not setting it) with
outcome `v`, followed by the program of `rateMid` with `v` summed over its results, is
`1 / |Capacity|` times the program alone. -/
theorem programs_comp_read_comp_resetUnset_capacityKeyOut (table : HardwiredCells Rate Capacity)
    (rateMid : Rate)
    (htable : table.cell (.capacityKeyOut rateMid) = none) (update : Unit → Option Capacity → Unit)
    (v : Capacity) :
    (∑ r : Option Capacity × Option Capacity, MatrixMap.conj
        (purifiedProgramKraus (Memory := Unit) (.programCapacityKeyOut rateMid v) r)) ∘ₗ
        MatrixMap.conj (purifiedHardwiredReadKraus (Memory := Unit) table
          (.readCapacityKeyOut rateMid update) (some v, ())) ∘ₗ
        resetUnset (.capacityKeyOut rateMid) =
      (Fintype.card Capacity : ℂ)⁻¹ • (∑ r : Option Capacity × Option Capacity, MatrixMap.conj
        (purifiedProgramKraus (Memory := Unit) (.programCapacityKeyOut rateMid v) r)) ∘ₗ
        resetUnset (.capacityKeyOut rateMid) := by
  refine LinearMap.ext fun X ↦ ?_
  obtain ⟨h1, h2⟩ := resetUnset_apply_fixed (.capacityKeyOut rateMid) X
  have h := sum_conj_program_conj_read table (.capacityKeyOut rateMid) htable v
    (fun b : FixedRegister Rate Capacity Unit ↦ b.2 = ()) (fun b ↦ (b.1, update () (some v)))
    (J := Option Capacity) (fun j b ↦ b.1.2.1 rateMid = j)
    (fun _ b ↦ ((b.1.1, Function.update b.1.2.1 rateMid (some v), b.1.2.2), b.2)) _ h1 h2
  rw [classicalMove_unitMemory, fixedLift_one, MatrixMap.conj_one, LinearMap.id_apply] at h
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Fintype.sum_prod_type]
  exact h

/-- A read of a cell with outcome `none` vanishes: the read always sees a value. -/
theorem purifiedHardwiredReadKraus_capacityKeyOut_none (table : HardwiredCells Rate Capacity)
    (rateMid : Rate) (update : Unit → Option Capacity → Unit) :
    purifiedHardwiredReadKraus (Memory := Unit) table (.readCapacityKeyOut rateMid update)
      (none, ()) = 0 := by
  have h : ∀ b : FixedRegister Rate Capacity Unit,
      keyProjector (hardwiredView b.1 table) (.capacityKeyOut rateMid) none = 0 := fun b ↦ by
    ext t t'
    simp [keyProjector, diagonal_apply]
  ext p q
  simp only [purifiedHardwiredReadKraus, kroneckerMap_apply, classicalKraus_apply, h,
    Matrix.zero_apply, ite_self, mul_zero]

/-- The port reading the `capacityKeyOut` cell `rateMid`, with a trivial memory. -/
abbrev readOutPort (rateMid : Rate) (update : Unit → Option Capacity → Unit) :
    (hardwiredSpec Rate Capacity Unit).Port :=
  Sum.inl (Sum.inr (.readCapacityKeyOut rateMid update))

/-- The port programming the `capacityKeyOut` cell `rateMid` with `v`. -/
abbrev programOutPort (rateMid : Rate) (v : Capacity) : (hardwiredSpec Rate Capacity Unit).Port :=
  Sum.inr (.programCapacityKeyOut rateMid v)

variable {L : LocalSig.{u, v}} (I : L.Interp) {X Y : QReg → Type w}

/-- **The one-cell identity for a `capacityKeyOut` cell, beside a remainder register.** -/
theorem sum_amplify_program_amplify_read_capacityKeyOut (table : HardwiredCells Rate Capacity)
    (rateMid : Rate)
    (htable : table.cell (.capacityKeyOut rateMid) = none) (update : Unit → Option Capacity → Unit)
    (v : Capacity) {E : Type} [Fintype E] [DecidableEq E]
    {Y : Matrix ((Unit × PurifiedRegister Rate Capacity Unit) × E)
      ((Unit × PurifiedRegister Rate Capacity Unit) × E) ℂ}
    (hY : (resetUnset (Memory := Unit) (.capacityKeyOut rateMid)).amplify E Y = Y) :
    ∑ r : Option Capacity × Option Capacity, (MatrixMap.conj
        (purifiedProgramKraus (Memory := Unit) (.programCapacityKeyOut rateMid v) r)).amplify E
        ((MatrixMap.conj (purifiedHardwiredReadKraus (Memory := Unit) table
          (.readCapacityKeyOut rateMid update) (some v, ()))).amplify E Y) =
      (Fintype.card Capacity : ℂ)⁻¹ • ∑ r : Option Capacity × Option Capacity, (MatrixMap.conj
        (purifiedProgramKraus (Memory := Unit) (.programCapacityKeyOut rateMid v) r)).amplify E Y
            := by
  have hcore := LinearMap.congr_fun (congrArg (fun Φ ↦ MatrixMap.amplify Φ E)
    (programs_comp_read_comp_resetUnset_capacityKeyOut table rateMid htable update v)) Y
  simp only [MatrixMap.amplify_comp, MatrixMap.amplify_smul', LinearMap.comp_apply,
    LinearMap.smul_apply, hY, MatrixMap.amplify_sum, LinearMap.sum_apply] at hcore
  rw [hcore, Finset.smul_sum]

/-- **A read of a `capacityKeyOut` cell followed by the program of the value read, on a decoupled
state.** In the purified runtime with a trivial memory and a table not setting the cell
`rateMid`, a call reading `rateMid` and continuing on each value `v` read with the program of
`rateMid` with `v` and then `k v` gives the leaves in any set the weight of the average over `v`,
with weight `1 / |Capacity|`, of the program of `rateMid` with `v` followed by `k v`. This holds on
a state fixed by the reset of the key of `rateMid` and supported on the classical states in which
the hardwired cells do not set `rateMid`. -/
theorem leafWeight_run_read_program_capacityKeyOut (table : HardwiredCells Rate Capacity) (rateMid
    : Rate)
    (htable : table.cell (.capacityKeyOut rateMid) = none) (update : Unit → Option Capacity → Unit)
    {A E : QReg}
    (ℓ : A ≃ (hardwiredSpec Rate Capacity Unit).In (readOutPort rateMid update)
      × E)
    (g : (hardwiredSpec Rate Capacity Unit).Result (readOutPort rateMid update) →
      QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) × E)))
    (k : Capacity → QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) × E)))
    (hg : ∀ v, g (some v, ()) = QuantumComp.queryBind (programOutPort rateMid v) E
      (Equiv.refl _) fun _ ↦ k v)
    (S : Set (Σ u, Y u))
    {Z : Matrix (A × QReg.of (PurifiedRegister Rate Capacity Unit))
      (A × QReg.of (PurifiedRegister Rate Capacity Unit)) ℂ} (hZ : Z.PosSemidef)
    (hreset : (∑ o, MatrixMap.conj (resetKraus Unit (.capacityKeyOut rateMid) o)).amplifyLeft A Z =
      Z)
    (hunset : (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ)
      ⊗ₖ unsetProj (Memory := Unit) (.capacityKeyOut rateMid))).amplifyLeft A Z = Z) :
    leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I
        (QuantumComp.queryBind (readOutPort rateMid update) E ℓ g)) S Z =
      ∑ v, (((Fintype.card Capacity : NNReal)⁻¹ : NNReal) : ENNReal) *
        leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I
          (QuantumComp.queryBind (programOutPort rateMid v) E ℓ fun _ ↦ k v)) S Z := by
  classical
  have hsum : ∀ F : Option Capacity × Unit → ENNReal,
      (∑' r : (hardwiredSpec Rate Capacity Unit).Result (readOutPort rateMid update), F r) =
        ∑ v, F (some v, ()) + F (none, ()) := fun F ↦ by
    change ∑' r : Option Capacity × Unit, F r = _
    rw [tsum_fintype (f := F), Fintype.sum_prod_type, Fintype.sum_option]
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, add_comm]
  rw [QuantumRuntime.run_queryBind, leafWeight_bind _ _ _ hZ,
    hsum (fun r ↦ leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I (g r)) S
      (((purifiedHardwiredRuntime Rate Capacity table ()).queryStep (readOutPort rateMid update) E
        ℓ).branch r Z))]
  have hconj0 : ∀ {M N : Type} [Fintype M] [Fintype N],
      MatrixMap.conj (0 : Matrix N M ℂ) = 0 := fun {M N} _ _ ↦
    LinearMap.ext fun ρ ↦ by simp
  have hnone : ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep
      (readOutPort rateMid update) E ℓ).branch (none, ()) Z = 0 := by
    refine (queryStep_purifiedHardwired_branch_apply table _ E ℓ (none, ()) Z).trans ?_
    change (SubInstrument.relabel _).branch () ((MatrixMap.conj (purifiedHardwiredReadKraus
      (Memory := Unit) table (.readCapacityKeyOut rateMid update) (none, ()))).amplify _ _) = 0
    rw [purifiedHardwiredReadKraus_capacityKeyOut_none, hconj0, MatrixMap.amplify_zero]
    exact map_zero _
  rw [hnone, leafWeight_zero, add_zero]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let _ : Fintype ((hardwiredSpec Rate Capacity Unit).Result (programOutPort rateMid v)) :=
    inferInstanceAs (Fintype (Option Capacity × Option Capacity))
  have hQ := ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep (readOutPort rateMid
      update)
    E ℓ).posSemidef_branch_apply (some v, ()) hZ
  rw [hg v]
  erw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
  rw [leafWeight_bind _ _ _ hQ, leafWeight_bind _ _ _ hZ, tsum_fintype, tsum_fintype,
    ← leafWeight_sum _ _ _ _ fun r ↦ DSubInstrument.posSemidef_branch_apply _ r hQ,
    ← leafWeight_sum _ _ _ _ fun r ↦ DSubInstrument.posSemidef_branch_apply _ r hZ,
    ← leafWeight_smul _ _ _ (Matrix.posSemidef_sum _ fun r _ ↦
      DSubInstrument.posSemidef_branch_apply _ r hZ)]
  congr 1
  rw [show (((((Fintype.card Capacity : NNReal)⁻¹ : NNReal) : ℝ) : ℂ)) =
    (Fintype.card Capacity : ℂ)⁻¹ by push_cast; rfl]
  have hY := resetUnset_amplify_relabel_queryEquivIn (.capacityKeyOut rateMid) ℓ hreset hunset
  have hmain := sum_amplify_program_amplify_read_capacityKeyOut table rateMid htable update v hY
  have hRO := congrArg ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
    ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update))
    (PurifiedRegister Rate Capacity Unit) E)).branch ()) hmain
  refine Eq.trans ((Finset.sum_congr rfl fun r _ ↦ ?_).trans (map_sum _ _ _).symm) (hRO.trans ?_)
  · refine (congrArg _ (queryStep_purifiedHardwired_branch_apply table (readOutPort rateMid update)
      E ℓ (some v, ()) Z)).trans ?_
    refine (queryStep_purifiedHardwired_branch_apply table (programOutPort rateMid v)
      (A := QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) × E)) E
      (Equiv.refl _) r _).trans ?_
    exact congrArg _ (congrArg _ (relabel_queryEquivIn_refl_queryEquivOut _))
  · refine (map_smul _ _ _).trans (congrArg _ ((map_sum _ _ _).trans ?_))
    exact Finset.sum_congr rfl fun r _ ↦ (queryStep_purifiedHardwired_branch_apply table
      (programOutPort rateMid v) E ℓ r Z).symm

/-- **A program of the value just read changes nothing.** In the purified runtime with a trivial
memory and a table not setting the `capacityKeyOut` cell `rateMid`, a call reading `rateMid` and
continuing on each value `v` read with the program of `rateMid` with `v` and then `k v` gives the
leaves in any set the weight of the call continuing with `k v` alone, when no `k v` programs
`rateMid`. This holds on a state supported on the classical states in which the hardwired cells do
not set `rateMid`. -/
theorem leafWeight_run_read_program_eq_capacityKeyOut (table : HardwiredCells Rate Capacity)
    (rateMid : Rate)
    (htable : table.cell (.capacityKeyOut rateMid) = none) (update : Unit → Option Capacity → Unit)
    {A E : QReg}
    (ℓ : A ≃ (hardwiredSpec Rate Capacity Unit).In (readOutPort rateMid update) × E)
    (g₁ g₂ : (hardwiredSpec Rate Capacity Unit).Result (readOutPort rateMid update) →
      QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) × E)))
    (k : Capacity → QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) × E)))
    (hk : ∀ v, CallsOnly (CellFree Rate Capacity Unit (.capacityKeyOut rateMid)) (k v))
    (hg₁ : ∀ v, g₁ (some v, ()) = QuantumComp.queryBind (programOutPort rateMid v) E
      (Equiv.refl _) fun _ ↦ k v)
    (hg₂ : ∀ v, g₂ (some v, ()) = k v)
    (S : Set (Σ u, Y u))
    {Z : Matrix (A × QReg.of (PurifiedRegister Rate Capacity Unit))
      (A × QReg.of (PurifiedRegister Rate Capacity Unit)) ℂ} (hZ : Z.PosSemidef)
    (hunset : (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ)
      ⊗ₖ unsetProj (Memory := Unit) (.capacityKeyOut rateMid))).amplifyLeft A Z = Z) :
    leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I
        (QuantumComp.queryBind (readOutPort rateMid update) E ℓ g₁)) S Z =
      leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I
        (QuantumComp.queryBind (readOutPort rateMid update) E ℓ g₂)) S Z := by
  classical
  have hconj0 : ∀ {M N : Type} [Fintype M] [Fintype N],
      MatrixMap.conj (0 : Matrix N M ℂ) = 0 := fun {M N} _ _ ↦
    LinearMap.ext fun ρ ↦ by simp
  have hnone : ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep
      (readOutPort rateMid update) E ℓ).branch (none, ()) Z = 0 := by
    refine (queryStep_purifiedHardwired_branch_apply table _ E ℓ (none, ()) Z).trans ?_
    change (SubInstrument.relabel _).branch () ((MatrixMap.conj (purifiedHardwiredReadKraus
      (Memory := Unit) table (.readCapacityKeyOut rateMid update) (none, ()))).amplify _ _) = 0
    rw [purifiedHardwiredReadKraus_capacityKeyOut_none, hconj0, MatrixMap.amplify_zero]
    exact map_zero _
  rw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind, leafWeight_bind _ _ _ hZ,
    leafWeight_bind _ _ _ hZ]
  refine tsum_congr fun r ↦ ?_
  obtain ⟨o, u⟩ := r
  cases u
  cases o with
  | none => rw [hnone, leafWeight_zero, leafWeight_zero]
  | some v =>
  rw [hg₁ v, hg₂ v]
  let _ : Fintype ((hardwiredSpec Rate Capacity Unit).Result (programOutPort rateMid v)) :=
    inferInstanceAs (Fintype (Option Capacity × Option Capacity))
  have hQ := ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep (readOutPort rateMid
      update)
    E ℓ).posSemidef_branch_apply (some v, ()) hZ
  have hY := queryStep_purifiedHardwired_branch_apply table (readOutPort rateMid update) E ℓ
    (some v, ()) Z
  -- the state of the call after the read is fixed by the projector
  have h2 := LinearMap.congr_fun (QuantumRuntime.intertwines_relabel_queryEquivIn
    (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
      unsetProj (Memory := Unit) (.capacityKeyOut rateMid))) ℓ ()) Z
  simp only [LinearMap.comp_apply] at h2
  rw [hunset] at h2
  have hRK : purifiedHardwiredKraus Rate Capacity table () (readOutPort rateMid update) (some v,
      ()) *
      ((1 : Matrix ((hardwiredSpec Rate Capacity Unit).In (readOutPort rateMid update)) _ ℂ) ⊗ₖ
        ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
          unsetProj (Memory := Unit) (.capacityKeyOut rateMid))) =
      (1 : Matrix ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update)) _ ℂ) ⊗ₖ
        knownProgramAt Unit (.capacityKeyOut rateMid) (valueProj Capacity v) none :=
    classicalKraus_read_mul_unsetProj table (.capacityKeyOut rateMid) htable update v
  have hY₀ : (MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table ()
      (readOutPort rateMid update) (some v, ()))).amplify E
        ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
          (PurifiedRegister Rate Capacity Unit))).branch () Z) =
      ((MatrixMap.conj (knownProgramAt Unit (.capacityKeyOut rateMid) (valueProj Capacity v)
          none)).amplifyLeft
        ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update))).amplify E
        ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
          (PurifiedRegister Rate Capacity Unit))).branch () Z) := by
    conv_lhs => rw [h2]
    rw [← LinearMap.comp_apply, ← MatrixMap.amplify_comp]
    refine congrArg (fun Φ ↦ MatrixMap.amplify Φ E _) ?_
    rw [MatrixMap.amplifyLeft_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, hRK]
  have hfixY : ∀ W, ((MatrixMap.conj (knownProgramAt Unit (.capacityKeyOut rateMid) (valueProj
      Capacity v) none)).amplifyLeft
        ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update))).amplify E
        (((MatrixMap.conj (knownProgramAt Unit (.capacityKeyOut rateMid) (valueProj Capacity v)
            none)).amplifyLeft
          ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update))).amplify E W) =
      ((MatrixMap.conj (knownProgramAt Unit (.capacityKeyOut rateMid) (valueProj Capacity v)
          none)).amplifyLeft
        ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update))).amplify E W := by
    intro W
    rw [← LinearMap.comp_apply, ← MatrixMap.amplify_comp, MatrixMap.amplifyLeft_conj,
      ← MatrixMap.conj_mul, ← mul_kronecker_mul, Matrix.one_mul, knownProgramAt_valueProj_mul_self]
  have hfix₀ := hfixY ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
    (PurifiedRegister Rate Capacity Unit))).branch () Z)
  rw [hY₀] at hY
  generalize ((MatrixMap.conj (knownProgramAt Unit (.capacityKeyOut rateMid) (valueProj Capacity v)
      none)).amplifyLeft
      ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update))).amplify E
      ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
        (PurifiedRegister Rate Capacity Unit))).branch () Z) = Y₀ at hY hfix₀
  rw [hY] at hQ ⊢
  erw [QuantumRuntime.run_queryBind]
  rw [leafWeight_bind _ _ _ hQ, tsum_fintype,
    ← leafWeight_sum _ _ _ _ fun r ↦ DSubInstrument.posSemidef_branch_apply _ r hQ]
  have hfix : (MatrixMap.conj (knownProgramAt Unit (.capacityKeyOut rateMid) (valueProj Capacity v)
      none)).amplifyLeft
      (QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) × E))
      ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
        ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update))
        (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀) =
      (SubInstrument.relabel (QuantumRuntime.queryEquivOut
        ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update))
        (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀ := by
    have h := LinearMap.congr_fun (QuantumRuntime.intertwines_relabel_queryEquivOut
      (MatrixMap.conj (knownProgramAt Unit (.capacityKeyOut rateMid) (valueProj Capacity v) none))
      ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update)) E ()) Y₀
    simp only [LinearMap.comp_apply] at h
    rw [hfix₀] at h
    exact h.symm
  have hr : ∀ r : Option Capacity × Option Capacity,
      ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep (programOutPort rateMid v) E
        (Equiv.refl (QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) ×
          E)).carrier)).branch r
        ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
          ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update))
          (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀) =
      if r.2 = none then (MatrixMap.conj (knownProgramAt Unit (.capacityKeyOut rateMid)
          (discardKey Capacity r.1 * valueProj Capacity v) (some v))).amplifyLeft
          (QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) × E))
          ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
            ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update))
            (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀)
      else 0 := by
    intro r
    have hP : purifiedHardwiredKraus Rate Capacity table () (programOutPort rateMid v) r *
        ((1 : Matrix ((hardwiredSpec Rate Capacity Unit).In (programOutPort rateMid v))
          ((hardwiredSpec Rate Capacity Unit).In (programOutPort rateMid v)) ℂ) ⊗ₖ
          knownProgramAt Unit (.capacityKeyOut rateMid) (valueProj Capacity v) none) =
        if r.2 = none then
          (1 : Matrix ((hardwiredSpec Rate Capacity Unit).Out (programOutPort rateMid v))
            ((hardwiredSpec Rate Capacity Unit).Out (programOutPort rateMid v)) ℂ) ⊗ₖ
            knownProgramAt Unit (.capacityKeyOut rateMid) (discardKey Capacity r.1 * valueProj
                Capacity v) (some v)
        else 0 :=
      one_kronecker_classicalKraus_program_mul (.capacityKeyOut rateMid) v r.1 r.2
    have hcomp : MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table ()
        (programOutPort rateMid v) r) ∘ₗ (MatrixMap.conj (knownProgramAt Unit (.capacityKeyOut
            rateMid) (valueProj Capacity v) none)).amplifyLeft
          ((hardwiredSpec Rate Capacity Unit).In (programOutPort rateMid v)) =
        if r.2 = none then (MatrixMap.conj (knownProgramAt Unit (.capacityKeyOut rateMid)
          (discardKey Capacity r.1 * valueProj Capacity v) (some v))).amplifyLeft
          ((hardwiredSpec Rate Capacity Unit).Out (programOutPort rateMid v)) else 0 := by
      rw [MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, hP]
      split_ifs
      · rw [MatrixMap.amplifyLeft_conj]
      · exact hconj0
    have hstep : ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep
        (programOutPort rateMid v) E (Equiv.refl (QReg.of
          ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) ×
              E)).carrier)).branch r
        ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
          ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update))
          (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀) =
        (SubInstrument.relabel (QuantumRuntime.queryEquivOut
          ((hardwiredSpec Rate Capacity Unit).Out (programOutPort rateMid v))
          (PurifiedRegister Rate Capacity Unit) E)).branch ()
          ((MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table () (programOutPort rateMid v)
            r)).amplify E Y₀) :=
      (queryStep_purifiedHardwired_branch_apply table (programOutPort rateMid v)
        (A := QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) × E)) E
        (Equiv.refl _) r _).trans
        (congrArg _ (congrArg _ (relabel_queryEquivIn_refl_queryEquivOut _)))
    have h3 : (MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table () (programOutPort
        rateMid v)
        r)).amplify E Y₀ =
        MatrixMap.amplify (if r.2 = none then (MatrixMap.conj (knownProgramAt Unit (.capacityKeyOut
            rateMid)
          (discardKey Capacity r.1 * valueProj Capacity v) (some v))).amplifyLeft
          ((hardwiredSpec Rate Capacity Unit).Out (programOutPort rateMid v)) else 0) E Y₀ := by
      calc _ = (MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table ()
              (programOutPort rateMid v) r)).amplify E
              (((MatrixMap.conj (knownProgramAt Unit (.capacityKeyOut rateMid) (valueProj Capacity
                  v) none)).amplifyLeft
                ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update))).amplify E
                    Y₀) :=
            by rw [hfix₀]
        _ = MatrixMap.amplify (MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table ()
              (programOutPort rateMid v) r) ∘ₗ (MatrixMap.conj (knownProgramAt Unit
                  (.capacityKeyOut rateMid) (valueProj Capacity v) none)).amplifyLeft
                ((hardwiredSpec Rate Capacity Unit).In (programOutPort rateMid v))) E Y₀ := by
            rw [MatrixMap.amplify_comp]
            rfl
        _ = _ := by rw [hcomp]
    rw [hstep, h3]
    split_ifs
    · have h := LinearMap.congr_fun (QuantumRuntime.intertwines_relabel_queryEquivOut
        (MatrixMap.conj (knownProgramAt Unit (.capacityKeyOut rateMid) (discardKey Capacity r.1 *
            valueProj Capacity v)
          (some v))) ((hardwiredSpec Rate Capacity Unit).Out (programOutPort rateMid v)) E ()) Y₀
      exact h
    · rw [MatrixMap.amplify_zero]
      exact map_zero _
  refine (congrArg (fun Y ↦ leafWeight _ S Y) ?_).trans
    (leafWeight_sum_knownProgramAt I table () htable v (k v) (hk v) S _ hfix)
  change ∑ r : Option Capacity × Option Capacity, _ = _
  simp only [hr]
  exact sum_ite_snd_eq_none' fun o ↦ (MatrixMap.conj (knownProgramAt Unit (.capacityKeyOut rateMid)
    (discardKey Capacity o * valueProj Capacity v) (some v))).amplifyLeft
    (QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) × E))
    ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
      ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update))
      (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀)

/-- **The hop from a read of a `capacityKeyOut` cell to the program of a fresh value.** -/
theorem rpow_inv_two_evalDistMap_read_le_program_capacityKeyOut (table : HardwiredCells Rate
    Capacity)
    (rateMid : Rate) (htable : table.cell (.capacityKeyOut rateMid) = none) (t : Capacity)
    {hidden : HiddenCells Rate Capacity} (hcell : rateMid ∈ hidden.capacityKeyOut)
    (update : Unit → Option Capacity → Unit) {X Y : QReg → Type w} {A : QReg} {γ : Type*}
    [MeasurableSpace γ] (x : QuantumComp L (hardwiredSpec Rate Capacity Unit) X A)
    (hx : CallsOnly (CellFree Rate Capacity Unit (.capacityKeyOut rateMid)) x) (E : (Σ u, X u) →
        QReg)
    (ℓ : ∀ p : Σ u, X u,
      p.1 ≃ (hardwiredSpec Rate Capacity Unit).In (readOutPort rateMid update) × E p)
    (g : ∀ p : Σ u, X u,
      (hardwiredSpec Rate Capacity Unit).Result (readOutPort rateMid update) →
        QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
          ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) × E p)))
    (k : ∀ p : Σ u, X u, Capacity →
      QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) × E p)))
    (hg : ∀ p v, g p (some v, ()) = QuantumComp.queryBind (programOutPort rateMid v) (E p)
      (Equiv.refl _) fun _ ↦ k p v)
    (ρ : SubState A) (f : (Σ u, Y u) → γ) {s : Set γ} (hs : MeasurableSet s) :
    (purifiedHardwiredRuntime Rate Capacity table ()).evalDistMap I
        (x.bind fun u y ↦ QuantumComp.queryBind (readOutPort rateMid update) (E ⟨u, y⟩) (ℓ ⟨u, y⟩)
          (g ⟨u, y⟩)) ρ f s ^ (2⁻¹ : ℝ) ≤
      (∑ v, (((Fintype.card Capacity : NNReal)⁻¹ : NNReal) : ℝ≥0∞) *
          (purifiedHardwiredRuntime Rate Capacity table ()).evalDistMap I
            (x.bind fun u y ↦ QuantumComp.queryBind (programOutPort rateMid v) (E ⟨u, y⟩)
              (ℓ ⟨u, y⟩) fun _ ↦ k ⟨u, y⟩ v) ρ f s) ^ (2⁻¹ : ℝ) +
        2 * ∑' j, (4 * (purifiedHardwiredRuntime Rate Capacity table ()).queryWeight I
          (fun port ↦ diagonalMass (hiddenPurified hidden port)) x
          (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table ()).init.matrix) j) ^
            (2⁻¹ : ℝ) := by
  set table' := table.setCell (.capacityKeyOut rateMid) (some t)
  have htable' : (table'.cell (.capacityKeyOut rateMid)).isSome := by
    rw [SpongeDatabaseRegister.cell_setCell_self]
    rfl
  refine rpow_inv_two_evalDistMap_bind_purifiedHardwired_le_sum I table table' ()
    (differWithin_setCell_capacityKeyOut table rateMid (some t) hcell) Finset.univ
    (fun _ ↦ (Fintype.card Capacity : NNReal)⁻¹) sum_inv_card_eq_one.le x _ _ ρ f hs
    fun p ↦ ?_
  have hZ := ((purifiedHardwiredRuntime Rate Capacity table' ()).run I x).posSemidef_branch_apply
    p ((ρ.prod (purifiedHardwiredRuntime Rate Capacity table' ()).init).posSemidef)
  exact leafWeight_run_read_program_capacityKeyOut I table rateMid htable update (ℓ p) (g p) (k p)
      (hg p)
    (f ⁻¹' s) hZ (resetMap_matrix_jointPost_purifiedHardwired I table' () htable' x ρ p)
    (unsetAt_run_branch I table' () x hx ρ p)

/-- **The hop from a read of a `capacityKeyOut` cell to the program of a fresh value**, with the
read alone: a prefix `x` that never programs the cell `rateMid`, then at each of its leaves a read
of `rateMid` continuing on each value `v` read with `k v`, where no `k v` programs `rateMid`.
Against
the runtime at a table not setting `rateMid`, the square root of the law of an event is at most the
square root of the uniform average over values `v` of the laws of the prefix followed by the
program of `rateMid` with `v` and then `k v`, plus twice the sum over the prefix's calls of
`√(4 μⱼ)`. The read followed by the program of the value read has the law of the read alone
(`leafWeight_run_read_program_eq_capacityKeyOut`). -/
theorem rpow_inv_two_evalDistMap_read_le_program_of_cellFree_capacityKeyOut (table : HardwiredCells
    Rate Capacity)
    (rateMid : Rate) (htable : table.cell (.capacityKeyOut rateMid) = none) (t : Capacity)
    {hidden : HiddenCells Rate Capacity} (hcell : rateMid ∈ hidden.capacityKeyOut)
    (update : Unit → Option Capacity → Unit) {X Y : QReg → Type w} {A : QReg} {γ : Type*}
    [MeasurableSpace γ] (x : QuantumComp L (hardwiredSpec Rate Capacity Unit) X A)
    (hx : CallsOnly (CellFree Rate Capacity Unit (.capacityKeyOut rateMid)) x) (E : (Σ u, X u) →
        QReg)
    (ℓ : ∀ p : Σ u, X u,
      p.1 ≃ (hardwiredSpec Rate Capacity Unit).In (readOutPort rateMid update) × E p)
    (g : ∀ p : Σ u, X u,
      (hardwiredSpec Rate Capacity Unit).Result (readOutPort rateMid update) →
        QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
          ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) × E p)))
    (k : ∀ p : Σ u, X u, Capacity →
      QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) × E p)))
    (hk : ∀ p v, CallsOnly (CellFree Rate Capacity Unit (.capacityKeyOut rateMid)) (k p v))
    (hg : ∀ p v, g p (some v, ()) = k p v)
    (ρ : SubState A) (f : (Σ u, Y u) → γ) {s : Set γ} (hs : MeasurableSet s) :
    (purifiedHardwiredRuntime Rate Capacity table ()).evalDistMap I
        (x.bind fun u y ↦ QuantumComp.queryBind (readOutPort rateMid update) (E ⟨u, y⟩) (ℓ ⟨u, y⟩)
          (g ⟨u, y⟩)) ρ f s ^ (2⁻¹ : ℝ) ≤
      (∑ v, (((Fintype.card Capacity : NNReal)⁻¹ : NNReal) : ℝ≥0∞) *
          (purifiedHardwiredRuntime Rate Capacity table ()).evalDistMap I
            (x.bind fun u y ↦ QuantumComp.queryBind (programOutPort rateMid v) (E ⟨u, y⟩)
              (ℓ ⟨u, y⟩) fun _ ↦ k ⟨u, y⟩ v) ρ f s) ^ (2⁻¹ : ℝ) +
        2 * ∑' j, (4 * (purifiedHardwiredRuntime Rate Capacity table ()).queryWeight I
          (fun port ↦ diagonalMass (hiddenPurified hidden port)) x
          (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table ()).init.matrix) j) ^
            (2⁻¹ : ℝ) := by
  let g₁ : ∀ p : Σ u, X u,
      (hardwiredSpec Rate Capacity Unit).Result (readOutPort rateMid update) →
        QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
          ((hardwiredSpec Rate Capacity Unit).Out (readOutPort rateMid update) × E p)) :=
    fun p r ↦ Option.elim r.1 (g p r) fun v ↦
      QuantumComp.queryBind (programOutPort rateMid v) (E p) (Equiv.refl _) fun _ ↦ k p v
  have hZ :
      (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table ()).init.matrix).PosSemidef :=
    (ρ.prod (purifiedHardwiredRuntime Rate Capacity table ()).init).posSemidef
  have heq : (purifiedHardwiredRuntime Rate Capacity table ()).evalDistMap I
      (x.bind fun u y ↦ QuantumComp.queryBind (readOutPort rateMid update) (E ⟨u, y⟩) (ℓ ⟨u, y⟩)
        (g ⟨u, y⟩)) ρ f s =
      (purifiedHardwiredRuntime Rate Capacity table ()).evalDistMap I
        (x.bind fun u y ↦ QuantumComp.queryBind (readOutPort rateMid update) (E ⟨u, y⟩) (ℓ ⟨u, y⟩)
          (g₁ ⟨u, y⟩)) ρ f s := by
    rw [evalDistMap_eq_leafWeight I _ _ ρ f hs, evalDistMap_eq_leafWeight I _ _ ρ f hs,
      QuantumRuntime.run_bind, QuantumRuntime.run_bind, leafWeight_bind _ _ _ hZ,
      leafWeight_bind _ _ _ hZ]
    refine tsum_congr fun p ↦ ?_
    exact (leafWeight_run_read_program_eq_capacityKeyOut I table rateMid htable update (ℓ p) (g₁ p)
        (g p) (k p)
      (hk p) (fun v ↦ rfl) (hg p) (f ⁻¹' s)
      (((purifiedHardwiredRuntime Rate Capacity table ()).run I x).posSemidef_branch_apply p hZ)
      (unsetAt_run_branch I table () x hx ρ p)).symm
  rw [heq]
  exact rpow_inv_two_evalDistMap_read_le_program_capacityKeyOut I table rateMid htable t hcell
      update x hx E ℓ g₁
    k (fun p v ↦ rfl) ρ f hs


end capacityKeyOut

/-! ## The `rateKey` cells -/

section rateKey

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity]

/-- **The one-cell identity for a `rateKey` cell, as maps.** After the reset and the
projection on the unset states, a read of the cell `capacity` (with a table not setting it) with
outcome `v`, followed by the program of `capacity` with `v` summed over its results, is
`1 / |Rate|` times the program alone. -/
theorem programs_comp_read_comp_resetUnset_rateKey (table : HardwiredCells Rate Capacity) (capacity
    : Capacity)
    (htable : table.cell (.rateKey capacity) = none) (update : Unit → Option Rate → Unit)
    (v : Rate) :
    (∑ r : Option Rate × Option Rate, MatrixMap.conj
        (purifiedProgramKraus (Memory := Unit) (.programRateKey capacity v) r)) ∘ₗ
        MatrixMap.conj (purifiedHardwiredReadKraus (Memory := Unit) table
          (.readRateKey capacity update) (some v, ())) ∘ₗ
        resetUnset (.rateKey capacity) =
      (Fintype.card Rate : ℂ)⁻¹ • (∑ r : Option Rate × Option Rate, MatrixMap.conj
        (purifiedProgramKraus (Memory := Unit) (.programRateKey capacity v) r)) ∘ₗ
        resetUnset (.rateKey capacity) := by
  refine LinearMap.ext fun X ↦ ?_
  obtain ⟨h1, h2⟩ := resetUnset_apply_fixed (.rateKey capacity) X
  have h := sum_conj_program_conj_read table (.rateKey capacity) htable v
    (fun b : FixedRegister Rate Capacity Unit ↦ b.2 = ()) (fun b ↦ (b.1, update () (some v)))
    (J := Option Rate) (fun j b ↦ b.1.2.2 capacity = j)
    (fun _ b ↦ ((b.1.1, b.1.2.1, Function.update b.1.2.2 capacity (some v)), b.2)) _ h1 h2
  rw [classicalMove_unitMemory, fixedLift_one, MatrixMap.conj_one, LinearMap.id_apply] at h
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Fintype.sum_prod_type]
  exact h

/-- A read of a cell with outcome `none` vanishes: the read always sees a value. -/
theorem purifiedHardwiredReadKraus_rateKey_none (table : HardwiredCells Rate Capacity)
    (capacity : Capacity) (update : Unit → Option Rate → Unit) :
    purifiedHardwiredReadKraus (Memory := Unit) table (.readRateKey capacity update)
      (none, ()) = 0 := by
  have h : ∀ b : FixedRegister Rate Capacity Unit,
      keyProjector (hardwiredView b.1 table) (.rateKey capacity) none = 0 := fun b ↦ by
    ext t t'
    simp [keyProjector, diagonal_apply]
  ext p q
  simp only [purifiedHardwiredReadKraus, kroneckerMap_apply, classicalKraus_apply, h,
    Matrix.zero_apply, ite_self, mul_zero]

/-- The port reading the `rateKey` cell `capacity`, with a trivial memory. -/
abbrev readRatePort (capacity : Capacity) (update : Unit → Option Rate → Unit) :
    (hardwiredSpec Rate Capacity Unit).Port :=
  Sum.inl (Sum.inr (.readRateKey capacity update))

/-- The port programming the `rateKey` cell `capacity` with `v`. -/
abbrev programRatePort (capacity : Capacity) (v : Rate) : (hardwiredSpec Rate Capacity Unit).Port :=
  Sum.inr (.programRateKey capacity v)

variable {L : LocalSig.{u, v}} (I : L.Interp) {X Y : QReg → Type w}

/-- **The one-cell identity for a `rateKey` cell, beside a remainder register.** -/
theorem sum_amplify_program_amplify_read_rateKey (table : HardwiredCells Rate Capacity) (capacity :
    Capacity)
    (htable : table.cell (.rateKey capacity) = none) (update : Unit → Option Rate → Unit)
    (v : Rate) {E : Type} [Fintype E] [DecidableEq E]
    {Y : Matrix ((Unit × PurifiedRegister Rate Capacity Unit) × E)
      ((Unit × PurifiedRegister Rate Capacity Unit) × E) ℂ}
    (hY : (resetUnset (Memory := Unit) (.rateKey capacity)).amplify E Y = Y) :
    ∑ r : Option Rate × Option Rate, (MatrixMap.conj
        (purifiedProgramKraus (Memory := Unit) (.programRateKey capacity v) r)).amplify E
        ((MatrixMap.conj (purifiedHardwiredReadKraus (Memory := Unit) table
          (.readRateKey capacity update) (some v, ()))).amplify E Y) =
      (Fintype.card Rate : ℂ)⁻¹ • ∑ r : Option Rate × Option Rate, (MatrixMap.conj
        (purifiedProgramKraus (Memory := Unit) (.programRateKey capacity v) r)).amplify E Y := by
  have hcore := LinearMap.congr_fun (congrArg (fun Φ ↦ MatrixMap.amplify Φ E)
    (programs_comp_read_comp_resetUnset_rateKey table capacity htable update v)) Y
  simp only [MatrixMap.amplify_comp, MatrixMap.amplify_smul', LinearMap.comp_apply,
    LinearMap.smul_apply, hY, MatrixMap.amplify_sum, LinearMap.sum_apply] at hcore
  rw [hcore, Finset.smul_sum]

/-- **A read of a `rateKey` cell followed by the program of the value read, on a decoupled
state.** In the purified runtime with a trivial memory and a table not setting the cell
`capacity`, a call reading `capacity` and continuing on each value `v` read with the program of
`capacity` with `v` and then `k v` gives the leaves in any set the weight of the average over `v`,
with weight `1 / |Rate|`, of the program of `capacity` with `v` followed by `k v`. This holds on
a state fixed by the reset of the key of `capacity` and supported on the classical states in which
the hardwired cells do not set `capacity`. -/
theorem leafWeight_run_read_program_rateKey (table : HardwiredCells Rate Capacity) (capacity :
    Capacity)
    (htable : table.cell (.rateKey capacity) = none) (update : Unit → Option Rate → Unit)
    {A E : QReg}
    (ℓ : A ≃ (hardwiredSpec Rate Capacity Unit).In (readRatePort capacity update)
      × E)
    (g : (hardwiredSpec Rate Capacity Unit).Result (readRatePort capacity update) →
      QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) × E)))
    (k : Rate → QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) × E)))
    (hg : ∀ v, g (some v, ()) = QuantumComp.queryBind (programRatePort capacity v) E
      (Equiv.refl _) fun _ ↦ k v)
    (S : Set (Σ u, Y u))
    {Z : Matrix (A × QReg.of (PurifiedRegister Rate Capacity Unit))
      (A × QReg.of (PurifiedRegister Rate Capacity Unit)) ℂ} (hZ : Z.PosSemidef)
    (hreset : (∑ o, MatrixMap.conj (resetKraus Unit (.rateKey capacity) o)).amplifyLeft A Z =
      Z)
    (hunset : (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ)
      ⊗ₖ unsetProj (Memory := Unit) (.rateKey capacity))).amplifyLeft A Z = Z) :
    leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I
        (QuantumComp.queryBind (readRatePort capacity update) E ℓ g)) S Z =
      ∑ v, (((Fintype.card Rate : NNReal)⁻¹ : NNReal) : ENNReal) *
        leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I
          (QuantumComp.queryBind (programRatePort capacity v) E ℓ fun _ ↦ k v)) S Z := by
  classical
  have hsum : ∀ F : Option Rate × Unit → ENNReal,
      (∑' r : (hardwiredSpec Rate Capacity Unit).Result (readRatePort capacity update), F r) =
        ∑ v, F (some v, ()) + F (none, ()) := fun F ↦ by
    change ∑' r : Option Rate × Unit, F r = _
    rw [tsum_fintype (f := F), Fintype.sum_prod_type, Fintype.sum_option]
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, add_comm]
  rw [QuantumRuntime.run_queryBind, leafWeight_bind _ _ _ hZ,
    hsum (fun r ↦ leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I (g r)) S
      (((purifiedHardwiredRuntime Rate Capacity table ()).queryStep (readRatePort capacity update) E
        ℓ).branch r Z))]
  have hconj0 : ∀ {M N : Type} [Fintype M] [Fintype N],
      MatrixMap.conj (0 : Matrix N M ℂ) = 0 := fun {M N} _ _ ↦
    LinearMap.ext fun ρ ↦ by simp
  have hnone : ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep
      (readRatePort capacity update) E ℓ).branch (none, ()) Z = 0 := by
    refine (queryStep_purifiedHardwired_branch_apply table _ E ℓ (none, ()) Z).trans ?_
    change (SubInstrument.relabel _).branch () ((MatrixMap.conj (purifiedHardwiredReadKraus
      (Memory := Unit) table (.readRateKey capacity update) (none, ()))).amplify _ _) = 0
    rw [purifiedHardwiredReadKraus_rateKey_none, hconj0, MatrixMap.amplify_zero]
    exact map_zero _
  rw [hnone, leafWeight_zero, add_zero]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let _ : Fintype ((hardwiredSpec Rate Capacity Unit).Result (programRatePort capacity v)) :=
    inferInstanceAs (Fintype (Option Rate × Option Rate))
  have hQ := ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep (readRatePort capacity
      update)
    E ℓ).posSemidef_branch_apply (some v, ()) hZ
  rw [hg v]
  erw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
  rw [leafWeight_bind _ _ _ hQ, leafWeight_bind _ _ _ hZ, tsum_fintype, tsum_fintype,
    ← leafWeight_sum _ _ _ _ fun r ↦ DSubInstrument.posSemidef_branch_apply _ r hQ,
    ← leafWeight_sum _ _ _ _ fun r ↦ DSubInstrument.posSemidef_branch_apply _ r hZ,
    ← leafWeight_smul _ _ _ (Matrix.posSemidef_sum _ fun r _ ↦
      DSubInstrument.posSemidef_branch_apply _ r hZ)]
  congr 1
  rw [show (((((Fintype.card Rate : NNReal)⁻¹ : NNReal) : ℝ) : ℂ)) =
    (Fintype.card Rate : ℂ)⁻¹ by push_cast; rfl]
  have hY := resetUnset_amplify_relabel_queryEquivIn (.rateKey capacity) ℓ hreset hunset
  have hmain := sum_amplify_program_amplify_read_rateKey table capacity htable update v hY
  have hRO := congrArg ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
    ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update))
    (PurifiedRegister Rate Capacity Unit) E)).branch ()) hmain
  refine Eq.trans ((Finset.sum_congr rfl fun r _ ↦ ?_).trans (map_sum _ _ _).symm) (hRO.trans ?_)
  · refine (congrArg _ (queryStep_purifiedHardwired_branch_apply table (readRatePort capacity
      update)
      E ℓ (some v, ()) Z)).trans ?_
    refine (queryStep_purifiedHardwired_branch_apply table (programRatePort capacity v)
      (A := QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) × E)) E
      (Equiv.refl _) r _).trans ?_
    exact congrArg _ (congrArg _ (relabel_queryEquivIn_refl_queryEquivOut _))
  · refine (map_smul _ _ _).trans (congrArg _ ((map_sum _ _ _).trans ?_))
    exact Finset.sum_congr rfl fun r _ ↦ (queryStep_purifiedHardwired_branch_apply table
      (programRatePort capacity v) E ℓ r Z).symm

/-- **A program of the value just read changes nothing.** In the purified runtime with a trivial
memory and a table not setting the `rateKey` cell `capacity`, a call reading `capacity` and
continuing on each value `v` read with the program of `capacity` with `v` and then `k v` gives the
leaves in any set the weight of the call continuing with `k v` alone, when no `k v` programs
`capacity`. This holds on a state supported on the classical states in which the hardwired cells do
not set `capacity`. -/
theorem leafWeight_run_read_program_eq_rateKey (table : HardwiredCells Rate Capacity) (capacity :
    Capacity)
    (htable : table.cell (.rateKey capacity) = none) (update : Unit → Option Rate → Unit)
    {A E : QReg}
    (ℓ : A ≃ (hardwiredSpec Rate Capacity Unit).In (readRatePort capacity update) × E)
    (g₁ g₂ : (hardwiredSpec Rate Capacity Unit).Result (readRatePort capacity update) →
      QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) × E)))
    (k : Rate → QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) × E)))
    (hk : ∀ v, CallsOnly (CellFree Rate Capacity Unit (.rateKey capacity)) (k v))
    (hg₁ : ∀ v, g₁ (some v, ()) = QuantumComp.queryBind (programRatePort capacity v) E
      (Equiv.refl _) fun _ ↦ k v)
    (hg₂ : ∀ v, g₂ (some v, ()) = k v)
    (S : Set (Σ u, Y u))
    {Z : Matrix (A × QReg.of (PurifiedRegister Rate Capacity Unit))
      (A × QReg.of (PurifiedRegister Rate Capacity Unit)) ℂ} (hZ : Z.PosSemidef)
    (hunset : (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ)
      ⊗ₖ unsetProj (Memory := Unit) (.rateKey capacity))).amplifyLeft A Z = Z) :
    leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I
        (QuantumComp.queryBind (readRatePort capacity update) E ℓ g₁)) S Z =
      leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I
        (QuantumComp.queryBind (readRatePort capacity update) E ℓ g₂)) S Z := by
  classical
  have hconj0 : ∀ {M N : Type} [Fintype M] [Fintype N],
      MatrixMap.conj (0 : Matrix N M ℂ) = 0 := fun {M N} _ _ ↦
    LinearMap.ext fun ρ ↦ by simp
  have hnone : ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep
      (readRatePort capacity update) E ℓ).branch (none, ()) Z = 0 := by
    refine (queryStep_purifiedHardwired_branch_apply table _ E ℓ (none, ()) Z).trans ?_
    change (SubInstrument.relabel _).branch () ((MatrixMap.conj (purifiedHardwiredReadKraus
      (Memory := Unit) table (.readRateKey capacity update) (none, ()))).amplify _ _) = 0
    rw [purifiedHardwiredReadKraus_rateKey_none, hconj0, MatrixMap.amplify_zero]
    exact map_zero _
  rw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind, leafWeight_bind _ _ _ hZ,
    leafWeight_bind _ _ _ hZ]
  refine tsum_congr fun r ↦ ?_
  obtain ⟨o, u⟩ := r
  cases u
  cases o with
  | none => rw [hnone, leafWeight_zero, leafWeight_zero]
  | some v =>
  rw [hg₁ v, hg₂ v]
  let _ : Fintype ((hardwiredSpec Rate Capacity Unit).Result (programRatePort capacity v)) :=
    inferInstanceAs (Fintype (Option Rate × Option Rate))
  have hQ := ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep (readRatePort capacity
      update)
    E ℓ).posSemidef_branch_apply (some v, ()) hZ
  have hY := queryStep_purifiedHardwired_branch_apply table (readRatePort capacity update) E ℓ
    (some v, ()) Z
  -- the state of the call after the read is fixed by the projector
  have h2 := LinearMap.congr_fun (QuantumRuntime.intertwines_relabel_queryEquivIn
    (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
      unsetProj (Memory := Unit) (.rateKey capacity))) ℓ ()) Z
  simp only [LinearMap.comp_apply] at h2
  rw [hunset] at h2
  have hRK : purifiedHardwiredKraus Rate Capacity table () (readRatePort capacity update) (some v,
      ()) *
      ((1 : Matrix ((hardwiredSpec Rate Capacity Unit).In (readRatePort capacity update)) _ ℂ) ⊗ₖ
        ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
          unsetProj (Memory := Unit) (.rateKey capacity))) =
      (1 : Matrix ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update)) _ ℂ) ⊗ₖ
        knownProgramAt Unit (.rateKey capacity) (valueProj Rate v) none :=
    classicalKraus_read_mul_unsetProj table (.rateKey capacity) htable update v
  have hY₀ : (MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table ()
      (readRatePort capacity update) (some v, ()))).amplify E
        ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
          (PurifiedRegister Rate Capacity Unit))).branch () Z) =
      ((MatrixMap.conj (knownProgramAt Unit (.rateKey capacity) (valueProj Rate v)
          none)).amplifyLeft
        ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update))).amplify E
        ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
          (PurifiedRegister Rate Capacity Unit))).branch () Z) := by
    conv_lhs => rw [h2]
    rw [← LinearMap.comp_apply, ← MatrixMap.amplify_comp]
    refine congrArg (fun Φ ↦ MatrixMap.amplify Φ E _) ?_
    rw [MatrixMap.amplifyLeft_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, hRK]
  have hfixY : ∀ W, ((MatrixMap.conj (knownProgramAt Unit (.rateKey capacity) (valueProj Rate v)
      none)).amplifyLeft
        ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update))).amplify E
        (((MatrixMap.conj (knownProgramAt Unit (.rateKey capacity) (valueProj Rate v)
            none)).amplifyLeft
          ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update))).amplify E W) =
      ((MatrixMap.conj (knownProgramAt Unit (.rateKey capacity) (valueProj Rate v)
          none)).amplifyLeft
        ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update))).amplify E W := by
    intro W
    rw [← LinearMap.comp_apply, ← MatrixMap.amplify_comp, MatrixMap.amplifyLeft_conj,
      ← MatrixMap.conj_mul, ← mul_kronecker_mul, Matrix.one_mul, knownProgramAt_valueProj_mul_self]
  have hfix₀ := hfixY ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
    (PurifiedRegister Rate Capacity Unit))).branch () Z)
  rw [hY₀] at hY
  generalize ((MatrixMap.conj (knownProgramAt Unit (.rateKey capacity) (valueProj Rate v)
      none)).amplifyLeft
      ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update))).amplify E
      ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
        (PurifiedRegister Rate Capacity Unit))).branch () Z) = Y₀ at hY hfix₀
  rw [hY] at hQ ⊢
  erw [QuantumRuntime.run_queryBind]
  rw [leafWeight_bind _ _ _ hQ, tsum_fintype,
    ← leafWeight_sum _ _ _ _ fun r ↦ DSubInstrument.posSemidef_branch_apply _ r hQ]
  have hfix : (MatrixMap.conj (knownProgramAt Unit (.rateKey capacity) (valueProj Rate v)
      none)).amplifyLeft
      (QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) × E))
      ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
        ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update))
        (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀) =
      (SubInstrument.relabel (QuantumRuntime.queryEquivOut
        ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update))
        (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀ := by
    have h := LinearMap.congr_fun (QuantumRuntime.intertwines_relabel_queryEquivOut
      (MatrixMap.conj (knownProgramAt Unit (.rateKey capacity) (valueProj Rate v) none))
      ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update)) E ()) Y₀
    simp only [LinearMap.comp_apply] at h
    rw [hfix₀] at h
    exact h.symm
  have hr : ∀ r : Option Rate × Option Rate,
      ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep (programRatePort capacity v) E
        (Equiv.refl (QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update)
            ×
          E)).carrier)).branch r
        ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
          ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update))
          (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀) =
      if r.2 = none then (MatrixMap.conj (knownProgramAt Unit (.rateKey capacity)
          (discardKey Rate r.1 * valueProj Rate v) (some v))).amplifyLeft
          (QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) × E))
          ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
            ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update))
            (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀)
      else 0 := by
    intro r
    have hP : purifiedHardwiredKraus Rate Capacity table () (programRatePort capacity v) r *
        ((1 : Matrix ((hardwiredSpec Rate Capacity Unit).In (programRatePort capacity v))
          ((hardwiredSpec Rate Capacity Unit).In (programRatePort capacity v)) ℂ) ⊗ₖ
          knownProgramAt Unit (.rateKey capacity) (valueProj Rate v) none) =
        if r.2 = none then
          (1 : Matrix ((hardwiredSpec Rate Capacity Unit).Out (programRatePort capacity v))
            ((hardwiredSpec Rate Capacity Unit).Out (programRatePort capacity v)) ℂ) ⊗ₖ
            knownProgramAt Unit (.rateKey capacity) (discardKey Rate r.1 * valueProj Rate v) (some
                v)
        else 0 :=
      one_kronecker_classicalKraus_program_mul (.rateKey capacity) v r.1 r.2
    have hcomp : MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table ()
        (programRatePort capacity v) r) ∘ₗ (MatrixMap.conj (knownProgramAt Unit (.rateKey capacity)
            (valueProj Rate v) none)).amplifyLeft
          ((hardwiredSpec Rate Capacity Unit).In (programRatePort capacity v)) =
        if r.2 = none then (MatrixMap.conj (knownProgramAt Unit (.rateKey capacity)
          (discardKey Rate r.1 * valueProj Rate v) (some v))).amplifyLeft
          ((hardwiredSpec Rate Capacity Unit).Out (programRatePort capacity v)) else 0 := by
      rw [MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, hP]
      split_ifs
      · rw [MatrixMap.amplifyLeft_conj]
      · exact hconj0
    have hstep : ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep
        (programRatePort capacity v) E (Equiv.refl (QReg.of
          ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) ×
              E)).carrier)).branch r
        ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
          ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update))
          (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀) =
        (SubInstrument.relabel (QuantumRuntime.queryEquivOut
          ((hardwiredSpec Rate Capacity Unit).Out (programRatePort capacity v))
          (PurifiedRegister Rate Capacity Unit) E)).branch ()
          ((MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table () (programRatePort capacity
              v)
            r)).amplify E Y₀) :=
      (queryStep_purifiedHardwired_branch_apply table (programRatePort capacity v)
        (A := QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) × E)) E
        (Equiv.refl _) r _).trans
        (congrArg _ (congrArg _ (relabel_queryEquivIn_refl_queryEquivOut _)))
    have h3 : (MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table () (programRatePort
        capacity v)
        r)).amplify E Y₀ =
        MatrixMap.amplify (if r.2 = none then (MatrixMap.conj (knownProgramAt Unit (.rateKey
            capacity)
          (discardKey Rate r.1 * valueProj Rate v) (some v))).amplifyLeft
          ((hardwiredSpec Rate Capacity Unit).Out (programRatePort capacity v)) else 0) E Y₀ := by
      calc _ = (MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table ()
              (programRatePort capacity v) r)).amplify E
              (((MatrixMap.conj (knownProgramAt Unit (.rateKey capacity) (valueProj Rate v)
                  none)).amplifyLeft
                ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update))).amplify E
                    Y₀) :=
            by rw [hfix₀]
        _ = MatrixMap.amplify (MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table ()
              (programRatePort capacity v) r) ∘ₗ (MatrixMap.conj (knownProgramAt Unit (.rateKey
                  capacity) (valueProj Rate v) none)).amplifyLeft
                ((hardwiredSpec Rate Capacity Unit).In (programRatePort capacity v))) E Y₀ := by
            rw [MatrixMap.amplify_comp]
            rfl
        _ = _ := by rw [hcomp]
    rw [hstep, h3]
    split_ifs
    · have h := LinearMap.congr_fun (QuantumRuntime.intertwines_relabel_queryEquivOut
        (MatrixMap.conj (knownProgramAt Unit (.rateKey capacity) (discardKey Rate r.1 * valueProj
            Rate v)
          (some v))) ((hardwiredSpec Rate Capacity Unit).Out (programRatePort capacity v)) E ()) Y₀
      exact h
    · rw [MatrixMap.amplify_zero]
      exact map_zero _
  refine (congrArg (fun Y ↦ leafWeight _ S Y) ?_).trans
    (leafWeight_sum_knownProgramAt I table () htable v (k v) (hk v) S _ hfix)
  change ∑ r : Option Rate × Option Rate, _ = _
  simp only [hr]
  exact sum_ite_snd_eq_none' fun o ↦ (MatrixMap.conj (knownProgramAt Unit (.rateKey capacity)
    (discardKey Rate o * valueProj Rate v) (some v))).amplifyLeft
    (QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) × E))
    ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
      ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update))
      (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀)

/-- **The hop from a read of a `rateKey` cell to the program of a fresh value.** -/
theorem rpow_inv_two_evalDistMap_read_le_program_rateKey (table : HardwiredCells Rate Capacity)
    (capacity : Capacity) (htable : table.cell (.rateKey capacity) = none) (t : Rate)
    {hidden : HiddenCells Rate Capacity} (hcell : capacity ∈ hidden.rateKey)
    (update : Unit → Option Rate → Unit) {X Y : QReg → Type w} {A : QReg} {γ : Type*}
    [MeasurableSpace γ] (x : QuantumComp L (hardwiredSpec Rate Capacity Unit) X A)
    (hx : CallsOnly (CellFree Rate Capacity Unit (.rateKey capacity)) x) (E : (Σ u, X u) → QReg)
    (ℓ : ∀ p : Σ u, X u,
      p.1 ≃ (hardwiredSpec Rate Capacity Unit).In (readRatePort capacity update) × E p)
    (g : ∀ p : Σ u, X u,
      (hardwiredSpec Rate Capacity Unit).Result (readRatePort capacity update) →
        QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
          ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) × E p)))
    (k : ∀ p : Σ u, X u, Rate →
      QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) × E p)))
    (hg : ∀ p v, g p (some v, ()) = QuantumComp.queryBind (programRatePort capacity v) (E p)
      (Equiv.refl _) fun _ ↦ k p v)
    (ρ : SubState A) (f : (Σ u, Y u) → γ) {s : Set γ} (hs : MeasurableSet s) :
    (purifiedHardwiredRuntime Rate Capacity table ()).evalDistMap I
        (x.bind fun u y ↦ QuantumComp.queryBind (readRatePort capacity update) (E ⟨u, y⟩) (ℓ ⟨u, y⟩)
          (g ⟨u, y⟩)) ρ f s ^ (2⁻¹ : ℝ) ≤
      (∑ v, (((Fintype.card Rate : NNReal)⁻¹ : NNReal) : ℝ≥0∞) *
          (purifiedHardwiredRuntime Rate Capacity table ()).evalDistMap I
            (x.bind fun u y ↦ QuantumComp.queryBind (programRatePort capacity v) (E ⟨u, y⟩)
              (ℓ ⟨u, y⟩) fun _ ↦ k ⟨u, y⟩ v) ρ f s) ^ (2⁻¹ : ℝ) +
        2 * ∑' j, (4 * (purifiedHardwiredRuntime Rate Capacity table ()).queryWeight I
          (fun port ↦ diagonalMass (hiddenPurified hidden port)) x
          (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table ()).init.matrix) j) ^
            (2⁻¹ : ℝ) := by
  set table' := table.setCell (.rateKey capacity) (some t)
  have htable' : (table'.cell (.rateKey capacity)).isSome := by
    rw [SpongeDatabaseRegister.cell_setCell_self]
    rfl
  refine rpow_inv_two_evalDistMap_bind_purifiedHardwired_le_sum I table table' ()
    (differWithin_setCell_rateKey table capacity (some t) hcell) Finset.univ
    (fun _ ↦ (Fintype.card Rate : NNReal)⁻¹) sum_inv_card_eq_one.le x _ _ ρ f hs
    fun p ↦ ?_
  have hZ := ((purifiedHardwiredRuntime Rate Capacity table' ()).run I x).posSemidef_branch_apply
    p ((ρ.prod (purifiedHardwiredRuntime Rate Capacity table' ()).init).posSemidef)
  exact leafWeight_run_read_program_rateKey I table capacity htable update (ℓ p) (g p) (k p) (hg p)
    (f ⁻¹' s) hZ (resetMap_matrix_jointPost_purifiedHardwired I table' () htable' x ρ p)
    (unsetAt_run_branch I table' () x hx ρ p)

/-- **The hop from a read of a `rateKey` cell to the program of a fresh value**, with the
read alone: a prefix `x` that never programs the cell `capacity`, then at each of its leaves a read
of `capacity` continuing on each value `v` read with `k v`, where no `k v` programs `capacity`.
Against
the runtime at a table not setting `capacity`, the square root of the law of an event is at most the
square root of the uniform average over values `v` of the laws of the prefix followed by the
program of `capacity` with `v` and then `k v`, plus twice the sum over the prefix's calls of
`√(4 μⱼ)`. The read followed by the program of the value read has the law of the read alone
(`leafWeight_run_read_program_eq_rateKey`). -/
theorem rpow_inv_two_evalDistMap_read_le_program_of_cellFree_rateKey (table : HardwiredCells Rate
    Capacity)
    (capacity : Capacity) (htable : table.cell (.rateKey capacity) = none) (t : Rate)
    {hidden : HiddenCells Rate Capacity} (hcell : capacity ∈ hidden.rateKey)
    (update : Unit → Option Rate → Unit) {X Y : QReg → Type w} {A : QReg} {γ : Type*}
    [MeasurableSpace γ] (x : QuantumComp L (hardwiredSpec Rate Capacity Unit) X A)
    (hx : CallsOnly (CellFree Rate Capacity Unit (.rateKey capacity)) x) (E : (Σ u, X u) → QReg)
    (ℓ : ∀ p : Σ u, X u,
      p.1 ≃ (hardwiredSpec Rate Capacity Unit).In (readRatePort capacity update) × E p)
    (g : ∀ p : Σ u, X u,
      (hardwiredSpec Rate Capacity Unit).Result (readRatePort capacity update) →
        QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
          ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) × E p)))
    (k : ∀ p : Σ u, X u, Rate →
      QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) × E p)))
    (hk : ∀ p v, CallsOnly (CellFree Rate Capacity Unit (.rateKey capacity)) (k p v))
    (hg : ∀ p v, g p (some v, ()) = k p v)
    (ρ : SubState A) (f : (Σ u, Y u) → γ) {s : Set γ} (hs : MeasurableSet s) :
    (purifiedHardwiredRuntime Rate Capacity table ()).evalDistMap I
        (x.bind fun u y ↦ QuantumComp.queryBind (readRatePort capacity update) (E ⟨u, y⟩) (ℓ ⟨u, y⟩)
          (g ⟨u, y⟩)) ρ f s ^ (2⁻¹ : ℝ) ≤
      (∑ v, (((Fintype.card Rate : NNReal)⁻¹ : NNReal) : ℝ≥0∞) *
          (purifiedHardwiredRuntime Rate Capacity table ()).evalDistMap I
            (x.bind fun u y ↦ QuantumComp.queryBind (programRatePort capacity v) (E ⟨u, y⟩)
              (ℓ ⟨u, y⟩) fun _ ↦ k ⟨u, y⟩ v) ρ f s) ^ (2⁻¹ : ℝ) +
        2 * ∑' j, (4 * (purifiedHardwiredRuntime Rate Capacity table ()).queryWeight I
          (fun port ↦ diagonalMass (hiddenPurified hidden port)) x
          (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table ()).init.matrix) j) ^
            (2⁻¹ : ℝ) := by
  let g₁ : ∀ p : Σ u, X u,
      (hardwiredSpec Rate Capacity Unit).Result (readRatePort capacity update) →
        QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
          ((hardwiredSpec Rate Capacity Unit).Out (readRatePort capacity update) × E p)) :=
    fun p r ↦ Option.elim r.1 (g p r) fun v ↦
      QuantumComp.queryBind (programRatePort capacity v) (E p) (Equiv.refl _) fun _ ↦ k p v
  have hZ :
      (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table ()).init.matrix).PosSemidef :=
    (ρ.prod (purifiedHardwiredRuntime Rate Capacity table ()).init).posSemidef
  have heq : (purifiedHardwiredRuntime Rate Capacity table ()).evalDistMap I
      (x.bind fun u y ↦ QuantumComp.queryBind (readRatePort capacity update) (E ⟨u, y⟩) (ℓ ⟨u, y⟩)
        (g ⟨u, y⟩)) ρ f s =
      (purifiedHardwiredRuntime Rate Capacity table ()).evalDistMap I
        (x.bind fun u y ↦ QuantumComp.queryBind (readRatePort capacity update) (E ⟨u, y⟩) (ℓ ⟨u, y⟩)
          (g₁ ⟨u, y⟩)) ρ f s := by
    rw [evalDistMap_eq_leafWeight I _ _ ρ f hs, evalDistMap_eq_leafWeight I _ _ ρ f hs,
      QuantumRuntime.run_bind, QuantumRuntime.run_bind, leafWeight_bind _ _ _ hZ,
      leafWeight_bind _ _ _ hZ]
    refine tsum_congr fun p ↦ ?_
    exact (leafWeight_run_read_program_eq_rateKey I table capacity htable update (ℓ p) (g₁ p) (g p)
        (k p)
      (hk p) (fun v ↦ rfl) (hg p) (f ⁻¹' s)
      (((purifiedHardwiredRuntime Rate Capacity table ()).run I x).posSemidef_branch_apply p hZ)
      (unsetAt_run_branch I table () x hx ρ p)).symm
  rw [heq]
  exact rpow_inv_two_evalDistMap_read_le_program_rateKey I table capacity htable t hcell update x
      hx E ℓ g₁
    k (fun p v ↦ rfl) ρ f hs


end rateKey

end leanSphincs.Quantum
