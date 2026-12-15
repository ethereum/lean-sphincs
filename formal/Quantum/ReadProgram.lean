module

public import Quantum.TableReset
public import Quantum.PrefixHop
public import Quantum.KeyAveraging

@[expose] public section

/-!
# A read followed by a program of the value read, on a state decoupled at the cell

Step 2 of the custom argument for the digest hop (h1) (`quantum-security/OPEN-DECISIONS.md` §2),
in the purified hardwired runtime. On a state of the runtime register that the reset of the key
of a cell fixes, and in which neither the hardwired cells nor the table set the cell, a read of the
cell with outcome `v`, followed by a program of the cell with `v` summed over the program's
results, is `1 / |Value|` times the program of `v` alone
(`sum_conj_program_conj_read`): the read projects the key on `v`, and the reset after it forgets
the projection up to the factor `1 / |Value|` (`keyReset_proj_keyReset`).

Through the calls of the purified runtime with a trivial memory, for a `capacityKeyIn` cell
(`leafWeight_run_read_program`): on such a state of the program and runtime registers, a call
reading the cell and continuing on each value `v` read with the program of the cell with `v`
and then `k v` gives every set of leaves the weight of the uniform average over `v` of the
program of `v` followed by `k v`. This is the hypothesis of the averaged hop
(`rpow_inv_two_evalDistMap_bind_purifiedHardwired_le_sum`) at a leaf of the prefix.

A prefix that never programs the `capacityKeyIn` cell leaves it unset in the hardwired cells
(`unset_run_branch`): every other step keeps the projection on the unset states.

Status: no security theorem is proved here.
-/

open Matrix
open scoped Kronecker ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum

section core

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

variable (Memory) in
/-- A one-cell operator on the key of a cell, in the register beside the trivial port register. -/
noncomputable def cellLift (cell : SpongeCell Rate Capacity) (A : Matrix cell.Value cell.Value ℂ) :
    Matrix (Unit × PurifiedRegister Rate Capacity Memory)
      (Unit × PurifiedRegister Rate Capacity Memory) ℂ :=
  (1 : Matrix Unit Unit ℂ) ⊗ₖ (keyCellOp cell A ⊗ₖ
    (1 : Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ))

/-- An operator on the classical part, in the register beside the trivial port register. -/
noncomputable def fixedLift
    (M : Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ) :
    Matrix (Unit × PurifiedRegister Rate Capacity Memory)
      (Unit × PurifiedRegister Rate Capacity Memory) ℂ :=
  (1 : Matrix Unit Unit ℂ) ⊗ₖ
    ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ M)

theorem cellLift_mul (cell : SpongeCell Rate Capacity) (A B : Matrix cell.Value cell.Value ℂ) :
    cellLift Memory cell (A * B) = cellLift Memory cell A * cellLift Memory cell B := by
  simp only [cellLift, keyCellOp_mul, ← mul_kronecker_mul, Matrix.one_mul]

theorem cellLift_smul (cell : SpongeCell Rate Capacity) (c : ℂ)
    (A : Matrix cell.Value cell.Value ℂ) :
    cellLift Memory cell (c • A) = c • cellLift Memory cell A := by
  simp only [cellLift, keyCellOp_smul, smul_kronecker, kronecker_smul]

theorem cellLift_mul_fixedLift (cell : SpongeCell Rate Capacity)
    (A : Matrix cell.Value cell.Value ℂ)
    (M : Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ) :
    cellLift Memory cell A * fixedLift M = fixedLift M * cellLift Memory cell A := by
  simp only [cellLift, fixedLift, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem conjTranspose_fixedLift
    (M : Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ) :
    (fixedLift M)ᴴ = fixedLift Mᴴ := by
  simp only [fixedLift, conjTranspose_kronecker, conjTranspose_one]

theorem conjTranspose_cellLift (cell : SpongeCell Rate Capacity)
    (A : Matrix cell.Value cell.Value ℂ) :
    (cellLift Memory cell A)ᴴ = cellLift Memory cell Aᴴ := by
  simp only [cellLift, conjTranspose_kronecker, conjTranspose_one, keyCellOp_conjTranspose]

/-- The reset of a cell beside the trivial port register is the reset through `cellLift`. -/
theorem amplifyLeft_resetMap_apply (cell : SpongeCell Rate Capacity)
    (Y : Matrix (Unit × PurifiedRegister Rate Capacity Memory)
      (Unit × PurifiedRegister Rate Capacity Memory) ℂ) :
    (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)).amplifyLeft Unit Y =
      keyReset (cellLift Memory cell) Y := by
  rw [amplifyLeft_sum_conj]
  simp only [LinearMap.sum_apply, MatrixMap.conj_apply, keyReset]
  rfl

/-- The reset commutes with an operator on the classical part. -/
theorem keyReset_cellLift_conj_fixedLift (cell : SpongeCell Rate Capacity)
    (M : Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ)
    (Y : Matrix (Unit × PurifiedRegister Rate Capacity Memory)
      (Unit × PurifiedRegister Rate Capacity Memory) ℂ) :
    keyReset (cellLift Memory cell) (fixedLift M * Y * (fixedLift M)ᴴ) =
      fixedLift M * keyReset (cellLift Memory cell) Y * (fixedLift M)ᴴ := by
  simp only [keyReset, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  simp only [conjTranspose_fixedLift, conjTranspose_cellLift]
  rw [show cellLift Memory cell (discardKey cell.Value o) * (fixedLift M * Y * fixedLift Mᴴ) *
      cellLift Memory cell (discardKey cell.Value o)ᴴ =
      (cellLift Memory cell (discardKey cell.Value o) * fixedLift M) * Y *
        (fixedLift Mᴴ * cellLift Memory cell (discardKey cell.Value o)ᴴ) by
      simp only [Matrix.mul_assoc],
    cellLift_mul_fixedLift, ← cellLift_mul_fixedLift cell (discardKey cell.Value o)ᴴ Mᴴ]
  simp only [Matrix.mul_assoc]

/-- A program step is an operator on the classical part after the embedded discard. -/
theorem one_kronecker_classicalKraus_keyDiscard (cell : SpongeCell Rate Capacity)
    (outcome : Option cell.Value) (accepts : FixedRegister Rate Capacity Memory → Prop)
    [DecidablePred accepts]
    (move : FixedRegister Rate Capacity Memory → FixedRegister Rate Capacity Memory) :
    (1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus accepts move (fun _ ↦ keyDiscard cell outcome) =
      fixedLift (classicalMove accepts move) *
        cellLift Memory cell (discardKey cell.Value outcome) := by
  rw [← cellLift_mul_fixedLift, cellLift, fixedLift, ← mul_kronecker_mul, Matrix.one_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, classicalKraus_const,
    keyDiscard_eq_keyCellOp]

/-- A classical Kraus operator after a diagonal on the classical part depends on its quantum
parts only where the diagonal does not vanish. -/
theorem classicalKraus_mul_one_kronecker_diagonal {Q B : Type} [Fintype Q] [DecidableEq Q]
    [Fintype B] [DecidableEq B] (accepts : B → Prop) [DecidablePred accepts] (move : B → B)
    {act act' : B → Matrix Q Q ℂ} (d : B → ℂ) (h : ∀ b, d b ≠ 0 → act b = act' b) :
    classicalKraus accepts move act * ((1 : Matrix Q Q ℂ) ⊗ₖ diagonal d) =
      classicalKraus accepts move act' * ((1 : Matrix Q Q ℂ) ⊗ₖ diagonal d) := by
  have hdiag : (1 : Matrix Q Q ℂ) ⊗ₖ diagonal d = diagonal fun p : Q × B ↦ d p.2 := by
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    congr 1
    funext p
    simp
  rw [hdiag]
  ext ⟨q', b'⟩ ⟨q, b⟩
  rw [mul_diagonal, mul_diagonal, classicalKraus_apply, classicalKraus_apply]
  by_cases hb : d b = 0
  · simp [hb]
  · rw [h b hb]

/-- The projector on the classical states in which the hardwired cells do not set a cell. -/
noncomputable def unsetProj (cell : SpongeCell Rate Capacity) :
    Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ :=
  diagonal fun b ↦ if b.1.cell cell = none then 1 else 0

/-- **A read of a cell set neither by the hardwired cells nor by the table** is the projection
of the key on the value read, beside the classical move. -/
theorem read_mul_fixedLift_unsetProj (table : HardwiredCells Rate Capacity)
    (cell : SpongeCell Rate Capacity) (htable : table.cell cell = none) (v : cell.Value)
    (accepts : FixedRegister Rate Capacity Memory → Prop) [DecidablePred accepts]
    (move : FixedRegister Rate Capacity Memory → FixedRegister Rate Capacity Memory) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus accepts move
        fun b ↦ keyProjector (hardwiredView b.1 table) cell (some v)) *
        fixedLift (unsetProj cell) =
      cellLift Memory cell (valueProj cell.Value v) * fixedLift (classicalMove accepts move) *
        fixedLift (unsetProj cell) := by
  have h1 : cellLift Memory cell (valueProj cell.Value v) * fixedLift (classicalMove accepts move) =
      (1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus accepts move
        (fun _ ↦ keyCellOp cell (valueProj cell.Value v)) := by
    rw [cellLift, fixedLift, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, classicalKraus_const]
  rw [h1, fixedLift, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, unsetProj]
  congr 1
  refine classicalKraus_mul_one_kronecker_diagonal _ _ _ fun b hb ↦ ?_
  have hnone : b.1.cell cell = none := by
    by_contra hne
    exact hb (by simp [hne])
  rw [keyProjector_eq_keyCellOp _ _ (by rw [hardwiredView_cell, hnone, htable]; rfl)]

/-- **The one-cell identity in the register.** On a state fixed by the reset of the key of a cell
and supported on the classical states in which the hardwired cells do not set the cell, a read
of the cell (with a table not setting it) with outcome `v`, followed by a program step with
discards of the cell summed over its results, is `1 / |Value|` times the program step after the
read's classical move alone. -/
theorem sum_conj_program_conj_read (table : HardwiredCells Rate Capacity)
    (cell : SpongeCell Rate Capacity) (htable : table.cell cell = none) (v : cell.Value)
    (accR : FixedRegister Rate Capacity Memory → Prop) [DecidablePred accR]
    (moveR : FixedRegister Rate Capacity Memory → FixedRegister Rate Capacity Memory)
    {J : Type} [Fintype J] (acc : J → FixedRegister Rate Capacity Memory → Prop)
    [∀ j, DecidablePred (acc j)]
    (move : J → FixedRegister Rate Capacity Memory → FixedRegister Rate Capacity Memory)
    (Y : Matrix (Unit × PurifiedRegister Rate Capacity Memory)
      (Unit × PurifiedRegister Rate Capacity Memory) ℂ)
    (hreset : (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)).amplifyLeft Unit Y = Y)
    (hunset : MatrixMap.conj (fixedLift (unsetProj cell)) Y = Y) :
    ∑ o, ∑ j, MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ
        classicalKraus (acc j) (move j) fun _ ↦ keyDiscard cell o)
        (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus accR moveR
          fun b ↦ keyProjector (hardwiredView b.1 table) cell (some v)) Y) =
      (Fintype.card cell.Value : ℂ)⁻¹ • ∑ o, ∑ j, MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ
        classicalKraus (acc j) (move j) fun _ ↦ keyDiscard cell o)
        (MatrixMap.conj (fixedLift (classicalMove accR moveR)) Y) := by
  rw [amplifyLeft_resetMap_apply] at hreset
  have hprog : ∀ Z, ∑ o, ∑ j, MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ
      classicalKraus (acc j) (move j) fun _ ↦ keyDiscard cell o) Z =
      ∑ j, MatrixMap.conj (fixedLift (classicalMove (acc j) (move j)))
        (keyReset (cellLift Memory cell) Z) := by
    intro Z
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [one_kronecker_classicalKraus_keyDiscard, MatrixMap.conj_mul, LinearMap.comp_apply,
      keyReset, map_sum]
    rfl
  set Y' := MatrixMap.conj (fixedLift (classicalMove accR moveR)) Y with hY'
  have hreset' : keyReset (cellLift Memory cell) Y' = Y' := by
    rw [hY', MatrixMap.conj_apply, keyReset_cellLift_conj_fixedLift, hreset]
  have hread : MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus accR moveR
      fun b ↦ keyProjector (hardwiredView b.1 table) cell (some v)) Y =
      MatrixMap.conj (cellLift Memory cell (valueProj cell.Value v)) Y' := by
    conv_lhs => rw [← hunset]
    rw [← LinearMap.comp_apply, ← MatrixMap.conj_mul,
      read_mul_fixedLift_unsetProj table cell htable v, MatrixMap.conj_mul, MatrixMap.conj_mul,
      LinearMap.comp_apply, LinearMap.comp_apply, hunset]
  rw [hread, hprog, hprog, hreset', Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MatrixMap.conj_apply (cellLift Memory cell _), ← hreset',
    keyReset_proj_keyReset _ (cellLift_mul cell) (cellLift_smul cell), hreset', map_smul]

theorem fixedLift_mul
    (M N : Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ) :
    fixedLift M * fixedLift N = fixedLift (M * N) := by
  simp only [fixedLift, ← mul_kronecker_mul, Matrix.one_mul]

theorem fixedLift_one :
    fixedLift (1 : Matrix (FixedRegister Rate Capacity Memory)
      (FixedRegister Rate Capacity Memory) ℂ) = 1 := by
  simp only [fixedLift, one_kronecker_one]

theorem conjTranspose_unsetProj (cell : SpongeCell Rate Capacity) :
    (unsetProj (Memory := Memory) cell)ᴴ = unsetProj cell := by
  rw [unsetProj, diagonal_conjTranspose]
  congr 1
  funext b
  split_ifs with h <;> simp [h]

theorem unsetProj_mul_self (cell : SpongeCell Rate Capacity) :
    unsetProj (Memory := Memory) cell * unsetProj cell = unsetProj cell := by
  rw [unsetProj, diagonal_mul_diagonal]
  congr 1
  funext b
  split_ifs <;> simp

/-- The reset after the projection on the unset states: a state of the register that both fix. -/
noncomputable def resetUnset (cell : SpongeCell Rate Capacity) :
    MatrixMap (Unit × PurifiedRegister Rate Capacity Memory)
      (Unit × PurifiedRegister Rate Capacity Memory) :=
  (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)).amplifyLeft Unit ∘ₗ
    MatrixMap.conj (fixedLift (unsetProj cell))

theorem resetUnset_apply_fixed (cell : SpongeCell Rate Capacity)
    (X : Matrix (Unit × PurifiedRegister Rate Capacity Memory)
      (Unit × PurifiedRegister Rate Capacity Memory) ℂ) :
    (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)).amplifyLeft Unit
        (resetUnset cell X) = resetUnset cell X ∧
      MatrixMap.conj (fixedLift (unsetProj cell)) (resetUnset cell X) = resetUnset cell X := by
  simp only [resetUnset, LinearMap.comp_apply, amplifyLeft_resetMap_apply]
  refine ⟨keyReset_keyReset _ (cellLift_mul cell) (cellLift_smul cell) _, ?_⟩
  rw [MatrixMap.conj_apply, ← keyReset_cellLift_conj_fixedLift]
  congr 1
  rw [MatrixMap.conj_apply, conjTranspose_fixedLift, conjTranspose_unsetProj]
  simp only [← Matrix.mul_assoc, fixedLift_mul, unsetProj_mul_self]
  simp only [Matrix.mul_assoc, fixedLift_mul, unsetProj_mul_self]

end core

/-! ## The weight of leaves is additive -/

section leaves

variable {A : Type*} [Fintype A] [DecidableEq A] {ι : Type*} {B : ι → Type*}
  [∀ i, Fintype (B i)]

theorem leafWeight_eq_ofReal_re_leafMass (p : DSubInstrument A ι B) (S : Set ι)
    {Z : Matrix A A ℂ} (hZ : Z.PosSemidef) :
    leafWeight p S Z = ENNReal.ofReal (by classical exact (leafMass S p Z).re) := by
  classical
  exact (ofReal_re_leafMass S p hZ).symm

theorem leafWeight_sum {κ : Type*} (t : Finset κ) (p : DSubInstrument A ι B) (S : Set ι)
    (Z : κ → Matrix A A ℂ) (hZ : ∀ v, (Z v).PosSemidef) :
    leafWeight p S (∑ v ∈ t, Z v) = ∑ v ∈ t, leafWeight p S (Z v) := by
  classical
  rw [← ofReal_re_leafMass S p (Matrix.posSemidef_sum t fun v _ ↦ hZ v), map_sum,
    Complex.re_sum, ENNReal.ofReal_sum_of_nonneg fun v _ ↦ re_leafMass_nonneg S p (hZ v)]
  exact Finset.sum_congr rfl fun v _ ↦ ofReal_re_leafMass S p (hZ v)

theorem leafWeight_smul (p : DSubInstrument A ι B) (S : Set ι) (c : NNReal)
    {Z : Matrix A A ℂ} (hZ : Z.PosSemidef) :
    leafWeight p S (((c : ℝ) : ℂ) • Z) = (c : ENNReal) * leafWeight p S Z := by
  classical
  have hcZ : (((c : ℝ) : ℂ) • Z).PosSemidef := hZ.smul (by exact_mod_cast c.2)
  rw [← ofReal_re_leafMass S p hcZ, ← ofReal_re_leafMass S p hZ, map_smul, smul_eq_mul,
    Complex.re_ofReal_mul, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_mul c.2

theorem leafWeight_zero (p : DSubInstrument A ι B) (S : Set ι) : leafWeight p S 0 = 0 := by
  simp [leafWeight]

end leaves

/-! ## A read and a program of a `capacityKeyIn` cell in the purified runtime -/

section runtime

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity]

/-- With a trivial memory, the classical move of a read is the identity. -/
theorem classicalMove_unitMemory (m : Unit) :
    classicalMove (fun b : FixedRegister Rate Capacity Unit ↦ b.2 = ()) (fun b ↦ (b.1, m)) = 1 := by
  ext b' b
  simp only [classicalMove, of_apply, Matrix.one_apply, true_and]

/-- **The one-cell identity for a `capacityKeyIn` cell, as maps.** After the reset and the
projection on the unset states, a read of the cell `block` (with a table not setting it) with
outcome `v`, followed by the program of `block` with `v` summed over its results, is
`1 / |Capacity|` times the program alone. -/
theorem programs_comp_read_comp_resetUnset (table : HardwiredCells Rate Capacity) (block : Rate)
    (htable : table.cell (.capacityKeyIn block) = none) (update : Unit → Option Capacity → Unit)
    (v : Capacity) :
    (∑ r : Option Capacity × Option Capacity, MatrixMap.conj
        (purifiedProgramKraus (Memory := Unit) (.programCapacityKeyIn block v) r)) ∘ₗ
        MatrixMap.conj (purifiedHardwiredReadKraus (Memory := Unit) table
          (.readCapacityKeyIn block update) (some v, ())) ∘ₗ
        resetUnset (.capacityKeyIn block) =
      (Fintype.card Capacity : ℂ)⁻¹ • (∑ r : Option Capacity × Option Capacity, MatrixMap.conj
        (purifiedProgramKraus (Memory := Unit) (.programCapacityKeyIn block v) r)) ∘ₗ
        resetUnset (.capacityKeyIn block) := by
  refine LinearMap.ext fun X ↦ ?_
  obtain ⟨h1, h2⟩ := resetUnset_apply_fixed (.capacityKeyIn block) X
  have h := sum_conj_program_conj_read table (.capacityKeyIn block) htable v
    (fun b : FixedRegister Rate Capacity Unit ↦ b.2 = ()) (fun b ↦ (b.1, update () (some v)))
    (J := Option Capacity) (fun j b ↦ b.1.1 block = j)
    (fun _ b ↦ ((Function.update b.1.1 block (some v), b.1.2), b.2)) _ h1 h2
  rw [classicalMove_unitMemory, fixedLift_one, MatrixMap.conj_one, LinearMap.id_apply] at h
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Fintype.sum_prod_type]
  exact h

theorem MatrixMap.amplify_smul' {A B R : Type*} [Fintype A] [Fintype R] (c : ℂ)
    (Φ : MatrixMap A B) : (c • Φ).amplify R = c • Φ.amplify R := by
  refine LinearMap.ext fun ρ ↦ ?_
  ext x y
  simp [MatrixMap.amplify_apply]

/-- The relabelling into a call after the relabelling out of a call, with the identity lens,
is the identity. -/
theorem relabel_queryEquivIn_refl_queryEquivOut {O D E : Type*} [Fintype O] [Fintype D]
    [Fintype E] [DecidableEq O] [DecidableEq D] [DecidableEq E]
    (M : Matrix ((O × D) × E) ((O × D) × E) ℂ) :
    (SubInstrument.relabel (QuantumRuntime.queryEquivIn (Equiv.refl (O × E)) D)).branch ()
        ((SubInstrument.relabel (QuantumRuntime.queryEquivOut O D E)).branch () M) = M := by
  simp only [SubInstrument.relabel_branch_apply, submatrix_submatrix]
  ext x y
  rfl

/-- A read of a cell with outcome `none` vanishes: the read always sees a value. -/
theorem purifiedHardwiredReadKraus_capacityKeyIn_none (table : HardwiredCells Rate Capacity)
    (block : Rate) (update : Unit → Option Capacity → Unit) :
    purifiedHardwiredReadKraus (Memory := Unit) table (.readCapacityKeyIn block update)
      (none, ()) = 0 := by
  have h : ∀ b : FixedRegister Rate Capacity Unit,
      keyProjector (hardwiredView b.1 table) (.capacityKeyIn block) none = 0 := fun b ↦ by
    ext t t'
    simp [keyProjector, diagonal_apply]
  ext p q
  simp only [purifiedHardwiredReadKraus, kroneckerMap_apply, classicalKraus_apply, h,
    Matrix.zero_apply, ite_self, mul_zero]

/-- The port reading the `capacityKeyIn` cell `block`, with a trivial memory. -/
abbrev readInPort (block : Rate) (update : Unit → Option Capacity → Unit) :
    (hardwiredSpec Rate Capacity Unit).Port :=
  Sum.inl (Sum.inr (.readCapacityKeyIn block update))

/-- The port programming the `capacityKeyIn` cell `block` with `v`. -/
abbrev programInPort (block : Rate) (v : Capacity) : (hardwiredSpec Rate Capacity Unit).Port :=
  Sum.inr (.programCapacityKeyIn block v)

variable {L : LocalSig.{u, v}} (I : L.Interp) {Y : QReg → Type w}

/-- A call of the purified runtime is its Kraus conjugation beside the remainder register,
between the relabellings. -/
theorem queryStep_purifiedHardwired_branch_apply (table : HardwiredCells Rate Capacity)
    (i : (hardwiredSpec Rate Capacity Unit).Port) {A : QReg} (E : QReg)
    (ℓ : A ≃ (hardwiredSpec Rate Capacity Unit).In i × E)
    (r : (hardwiredSpec Rate Capacity Unit).Result i)
    (Z : Matrix (A × QReg.of (PurifiedRegister Rate Capacity Unit))
      (A × QReg.of (PurifiedRegister Rate Capacity Unit)) ℂ) :
    ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep i E ℓ).branch r Z =
      (SubInstrument.relabel (QuantumRuntime.queryEquivOut
          ((hardwiredSpec Rate Capacity Unit).Out i) (PurifiedRegister Rate Capacity Unit)
          E)).branch ()
        ((MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table () i r)).amplify E
          ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
            (PurifiedRegister Rate Capacity Unit))).branch () Z)) := by
  rw [QuantumRuntime.queryStep_branch_apply, ← purifiedHardwiredRuntime_branch]
  rfl

/-- **The one-cell identity for a `capacityKeyIn` cell, beside a remainder register.** -/
theorem sum_amplify_program_amplify_read (table : HardwiredCells Rate Capacity) (block : Rate)
    (htable : table.cell (.capacityKeyIn block) = none) (update : Unit → Option Capacity → Unit)
    (v : Capacity) {E : Type} [Fintype E] [DecidableEq E]
    {Y : Matrix ((Unit × PurifiedRegister Rate Capacity Unit) × E)
      ((Unit × PurifiedRegister Rate Capacity Unit) × E) ℂ}
    (hY : (resetUnset (Memory := Unit) (.capacityKeyIn block)).amplify E Y = Y) :
    ∑ r : Option Capacity × Option Capacity, (MatrixMap.conj
        (purifiedProgramKraus (Memory := Unit) (.programCapacityKeyIn block v) r)).amplify E
        ((MatrixMap.conj (purifiedHardwiredReadKraus (Memory := Unit) table
          (.readCapacityKeyIn block update) (some v, ()))).amplify E Y) =
      (Fintype.card Capacity : ℂ)⁻¹ • ∑ r : Option Capacity × Option Capacity, (MatrixMap.conj
        (purifiedProgramKraus (Memory := Unit) (.programCapacityKeyIn block v) r)).amplify E Y := by
  have hcore := LinearMap.congr_fun (congrArg (fun Φ ↦ MatrixMap.amplify Φ E)
    (programs_comp_read_comp_resetUnset table block htable update v)) Y
  simp only [MatrixMap.amplify_comp, MatrixMap.amplify_smul', LinearMap.comp_apply,
    LinearMap.smul_apply, hY, MatrixMap.amplify_sum, LinearMap.sum_apply] at hcore
  rw [hcore, Finset.smul_sum]

/-- The relabelling into a call keeps a state fixed by the reset and the projection on the unset
states. -/
theorem resetUnset_amplify_relabel_queryEquivIn (cell : SpongeCell Rate Capacity)
    {A' E : Type} [Fintype A'] [DecidableEq A'] [Fintype E] [DecidableEq E] (ℓ : A' ≃ Unit × E)
    {Z : Matrix (A' × PurifiedRegister Rate Capacity Unit)
      (A' × PurifiedRegister Rate Capacity Unit) ℂ}
    (hreset : (∑ o, MatrixMap.conj (resetKraus Unit cell o)).amplifyLeft A' Z = Z)
    (hunset : (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ)
      ⊗ₖ unsetProj (Memory := Unit) cell)).amplifyLeft A' Z = Z) :
    (resetUnset (Memory := Unit) cell).amplify E
        ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
          (PurifiedRegister Rate Capacity Unit))).branch () Z) =
      (SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
          (PurifiedRegister Rate Capacity Unit))).branch () Z := by
  have h1 := LinearMap.congr_fun (QuantumRuntime.intertwines_relabel_queryEquivIn
    (∑ o, MatrixMap.conj (resetKraus Unit cell o)) ℓ ()) Z
  have h2 := LinearMap.congr_fun (QuantumRuntime.intertwines_relabel_queryEquivIn
    (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
      unsetProj (Memory := Unit) cell)) ℓ ()) Z
  simp only [LinearMap.comp_apply] at h1 h2
  rw [hreset] at h1
  rw [hunset] at h2
  have hfix : MatrixMap.conj (fixedLift (unsetProj (Memory := Unit) cell)) =
      (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
        unsetProj (Memory := Unit) cell)).amplifyLeft Unit := by
    rw [MatrixMap.amplifyLeft_conj]
    rfl
  rw [resetUnset, MatrixMap.amplify_comp, LinearMap.comp_apply, hfix, ← h2, ← h1]

/-- **A read of a `capacityKeyIn` cell followed by the program of the value read, on a decoupled
state.** In the purified runtime with a trivial memory and a table not setting the cell
`block`, a call reading `block` and continuing on each value `v` read with the program of
`block` with `v` and then `k v` gives the leaves in any set the weight of the average over `v`,
with weight `1 / |Capacity|`, of the program of `block` with `v` followed by `k v`. This holds on
a state fixed by the reset of the key of `block` and supported on the classical states in which
the hardwired cells do not set `block`. -/
theorem leafWeight_run_read_program (table : HardwiredCells Rate Capacity) (block : Rate)
    (htable : table.cell (.capacityKeyIn block) = none) (update : Unit → Option Capacity → Unit)
    {A E : QReg}
    (ℓ : A ≃ (hardwiredSpec Rate Capacity Unit).In (readInPort block update)
      × E)
    (g : (hardwiredSpec Rate Capacity Unit).Result (readInPort block update) →
      QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update) × E)))
    (k : Capacity → QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update) × E)))
    (hg : ∀ v, g (some v, ()) = QuantumComp.queryBind (programInPort block v) E
      (Equiv.refl _) fun _ ↦ k v)
    (S : Set (Σ u, Y u))
    {Z : Matrix (A × QReg.of (PurifiedRegister Rate Capacity Unit))
      (A × QReg.of (PurifiedRegister Rate Capacity Unit)) ℂ} (hZ : Z.PosSemidef)
    (hreset : (∑ o, MatrixMap.conj (resetKraus Unit (.capacityKeyIn block) o)).amplifyLeft A Z =
      Z)
    (hunset : (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ)
      ⊗ₖ unsetProj (Memory := Unit) (.capacityKeyIn block))).amplifyLeft A Z = Z) :
    leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I
        (QuantumComp.queryBind (readInPort block update) E ℓ g)) S Z =
      ∑ v, (((Fintype.card Capacity : NNReal)⁻¹ : NNReal) : ENNReal) *
        leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I
          (QuantumComp.queryBind (programInPort block v) E ℓ fun _ ↦ k v)) S Z := by
  classical
  have hsum : ∀ F : Option Capacity × Unit → ENNReal,
      (∑' r : (hardwiredSpec Rate Capacity Unit).Result (readInPort block update), F r) =
        ∑ v, F (some v, ()) + F (none, ()) := fun F ↦ by
    change ∑' r : Option Capacity × Unit, F r = _
    rw [tsum_fintype (f := F), Fintype.sum_prod_type, Fintype.sum_option]
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, add_comm]
  rw [QuantumRuntime.run_queryBind, leafWeight_bind _ _ _ hZ,
    hsum (fun r ↦ leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I (g r)) S
      (((purifiedHardwiredRuntime Rate Capacity table ()).queryStep (readInPort block update) E
        ℓ).branch r Z))]
  have hconj0 : ∀ {M N : Type} [Fintype M] [Fintype N],
      MatrixMap.conj (0 : Matrix N M ℂ) = 0 := fun {M N} _ _ ↦
    LinearMap.ext fun ρ ↦ by simp
  have hnone : ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep
      (readInPort block update) E ℓ).branch (none, ()) Z = 0 := by
    refine (queryStep_purifiedHardwired_branch_apply table _ E ℓ (none, ()) Z).trans ?_
    change (SubInstrument.relabel _).branch () ((MatrixMap.conj (purifiedHardwiredReadKraus
      (Memory := Unit) table (.readCapacityKeyIn block update) (none, ()))).amplify _ _) = 0
    rw [purifiedHardwiredReadKraus_capacityKeyIn_none, hconj0, MatrixMap.amplify_zero]
    exact map_zero _
  rw [hnone, leafWeight_zero, add_zero]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let _ : Fintype ((hardwiredSpec Rate Capacity Unit).Result (programInPort block v)) :=
    inferInstanceAs (Fintype (Option Capacity × Option Capacity))
  have hQ := ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep (readInPort block update)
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
  have hY := resetUnset_amplify_relabel_queryEquivIn (.capacityKeyIn block) ℓ hreset hunset
  have hmain := sum_amplify_program_amplify_read table block htable update v hY
  have hRO := congrArg ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
    ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update))
    (PurifiedRegister Rate Capacity Unit) E)).branch ()) hmain
  refine Eq.trans ((Finset.sum_congr rfl fun r _ ↦ ?_).trans (map_sum _ _ _).symm) (hRO.trans ?_)
  · refine (congrArg _ (queryStep_purifiedHardwired_branch_apply table (readInPort block update)
      E ℓ (some v, ()) Z)).trans ?_
    refine (queryStep_purifiedHardwired_branch_apply table (programInPort block v)
      (A := QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update) × E)) E
      (Equiv.refl _) r _).trans ?_
    exact congrArg _ (congrArg _ (relabel_queryEquivIn_refl_queryEquivOut _))
  · refine (map_smul _ _ _).trans (congrArg _ ((map_sum _ _ _).trans ?_))
    exact Finset.sum_congr rfl fun r _ ↦ (queryStep_purifiedHardwired_branch_apply table
      (programInPort block v) E ℓ r Z).symm

end runtime

/-! ## A cell never programmed stays unset -/

section unset

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- A classical Kraus operator commutes with a diagonal on the classical part that its moves
keep. -/
theorem classicalKraus_mul_one_kronecker_diagonal_comm {Q B : Type} [Fintype Q] [DecidableEq Q]
    [Fintype B] [DecidableEq B] (accepts : B → Prop) [DecidablePred accepts] (move : B → B)
    (act : B → Matrix Q Q ℂ) (d : B → ℂ) (h : ∀ b, accepts b → d (move b) = d b) :
    classicalKraus accepts move act * ((1 : Matrix Q Q ℂ) ⊗ₖ diagonal d) =
      ((1 : Matrix Q Q ℂ) ⊗ₖ diagonal d) * classicalKraus accepts move act := by
  have hdiag : (1 : Matrix Q Q ℂ) ⊗ₖ diagonal d = diagonal fun p : Q × B ↦ d p.2 := by
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    congr 1
    funext p
    simp
  rw [hdiag]
  ext ⟨q', b'⟩ ⟨q, b⟩
  rw [mul_diagonal, diagonal_mul, classicalKraus_apply]
  split_ifs with hb
  · rw [hb.2, h b hb.1, mul_comm]
  · simp

/-- **A step of the purified runtime intertwines with an operator on its register** that
commutes with its Kraus operator. -/
theorem purifiedHardwired_step_comp_conj (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (i : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result i)
    (M : Matrix (PurifiedRegister Rate Capacity Memory) (PurifiedRegister Rate Capacity Memory) ℂ)
    (h : purifiedHardwiredKraus Rate Capacity table memory₀ i r *
        ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).In i) _ ℂ) ⊗ₖ M) =
      ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).Out i) _ ℂ) ⊗ₖ M) *
        purifiedHardwiredKraus Rate Capacity table memory₀ i r) :
    ((purifiedHardwiredRuntime Rate Capacity table memory₀).step i).branch r ∘ₗ
        (MatrixMap.conj M).amplifyLeft ((hardwiredSpec Rate Capacity Memory).In i) =
      (MatrixMap.conj M).amplifyLeft ((hardwiredSpec Rate Capacity Memory).Out i) ∘ₗ
        ((purifiedHardwiredRuntime Rate Capacity table memory₀).step i).branch r := by
  rw [purifiedHardwiredRuntime_branch, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
    ← MatrixMap.conj_mul]
  exact congrArg _ h

/-- **A Kraus operator of the purified runtime at a port that does not program the cell `block`
commutes with the projection on the states in which the hardwired cells do not set `block`.** -/
theorem purifiedHardwiredKraus_mul_one_kronecker_unset (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (block : Rate) (i : (hardwiredSpec Rate Capacity Memory).Port)
    (hi : KeyFree Rate Capacity Memory block i)
    (r : (hardwiredSpec Rate Capacity Memory).Result i) :
    purifiedHardwiredKraus Rate Capacity table memory₀ i r *
        ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).In i) _ ℂ) ⊗ₖ
          ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
            unsetProj (Memory := Memory) (.capacityKeyIn block))) =
      ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).Out i) _ ℂ) ⊗ₖ
          ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
            unsetProj (Memory := Memory) (.capacityKeyIn block))) *
        purifiedHardwiredKraus Rate Capacity table memory₀ i r := by
  have hd : (1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
      unsetProj (Memory := Memory) (.capacityKeyIn block) =
      (1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
        diagonal fun b : FixedRegister Rate Capacity Memory ↦
          if b.1.cell (.capacityKeyIn block) = none then 1 else 0 := rfl
  rcases i with (port | port) | port
  · cases port <;>
      exact tableOracle_mul_one_kronecker _ _ fun p p' h ↦ by
        have hpp : p = p' := by
          rw [kroneckerMap_apply] at h
          obtain ⟨a, b⟩ := p
          obtain ⟨a', b'⟩ := p'
          have h1 := left_ne_zero_of_mul h
          have h2 := right_ne_zero_of_mul h
          rw [Matrix.one_apply] at h1
          rw [unsetProj, diagonal_apply] at h2
          split_ifs at h1 h2 <;> simp_all
        rw [hpp]
  · cases port <;>
    · simp only [purifiedHardwiredKraus, purifiedHardwiredReadKraus]
      rw [hd]
      erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
      exact congrArg _ (classicalKraus_mul_one_kronecker_diagonal_comm _ _ _ _ fun b _ ↦ rfl)
  · cases port with
    | programCapacityKeyIn block' value =>
      simp only [purifiedHardwiredKraus, purifiedProgramKraus]
      rw [hd]
      erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
      refine congrArg _ (classicalKraus_mul_one_kronecker_diagonal_comm _ _ _ _ fun b _ ↦ ?_)
      have hne : block ≠ block' := fun h ↦ hi (h ▸ rfl)
      simp only [SpongeDatabaseRegister.cell, Function.update_of_ne hne]
      congr 1
    | programCapacityKeyOut rateMid value =>
      simp only [purifiedHardwiredKraus, purifiedProgramKraus]
      rw [hd]
      erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
      exact congrArg _ (classicalKraus_mul_one_kronecker_diagonal_comm _ _ _ _ fun b _ ↦ rfl)
    | programRateKey capacity value =>
      simp only [purifiedHardwiredKraus, purifiedProgramKraus]
      rw [hd]
      erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
      exact congrArg _ (classicalKraus_mul_one_kronecker_diagonal_comm _ _ _ _ fun b _ ↦ rfl)

/-- **A step of the purified runtime at a port that does not program the cell `block` keeps the
states in which the hardwired cells do not set `block`.** -/
theorem purifiedHardwired_step_comp_unset (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (block : Rate) (i : (hardwiredSpec Rate Capacity Memory).Port)
    (hi : KeyFree Rate Capacity Memory block i)
    (r : (hardwiredSpec Rate Capacity Memory).Result i) :
    ((purifiedHardwiredRuntime Rate Capacity table memory₀).step i).branch r ∘ₗ
        (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
          unsetProj (Memory := Memory) (.capacityKeyIn block))).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).In i) =
      (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
          unsetProj (Memory := Memory) (.capacityKeyIn block))).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).Out i) ∘ₗ
        ((purifiedHardwiredRuntime Rate Capacity table memory₀).step i).branch r :=
  purifiedHardwired_step_comp_conj table memory₀ i r _
    (purifiedHardwiredKraus_mul_one_kronecker_unset table memory₀ block i hi r)

/-- The projection on the states with the cell `block` unset fixes the initial state. -/
theorem unset_init (table : HardwiredCells Rate Capacity) (memory₀ : Memory) (block : Rate) :
    MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
        unsetProj (Memory := Memory) (.capacityKeyIn block))
        (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix =
      (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix := by
  change MatrixMap.conj _ ((spongePurified Rate Capacity).init.matrix ⊗ₖ
    (SubState.basis (emptyHardwiredCells Rate Capacity, memory₀)).matrix) = _
  rw [MatrixMap.conj_apply, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, SubState.matrix_basis,
    conjTranspose_unsetProj]
  congr 1
  ext a b
  simp only [unsetProj, diagonal_mul, mul_diagonal, Matrix.single_apply]
  by_cases hab : (emptyHardwiredCells Rate Capacity, memory₀) = a ∧
    (emptyHardwiredCells Rate Capacity, memory₀) = b
  · obtain ⟨rfl, rfl⟩ := hab
    have he : (emptyHardwiredCells Rate Capacity).cell (.capacityKeyIn block) = none := rfl
    simp [he]
  · simp [hab]

variable {L : LocalSig.{u, v}} (I : L.Interp) {X : QReg → Type w} {A : QReg}

/-- **A cell never programmed stays unset**: against the purified runtime, a program that never
programs the `capacityKeyIn` cell `block` ends in states in which the hardwired cells do not set
`block`. -/
theorem unset_run_branch (table : HardwiredCells Rate Capacity) (memory₀ : Memory) (block : Rate)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) X A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block) x) (ρ : SubState A) (p : Σ u, X u) :
    (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
        unsetProj (Memory := Memory) (.capacityKeyIn block))).amplifyLeft p.1
        (((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p
          (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix)) =
      ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p
        (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix) := by
  have h := LinearMap.congr_fun (simulation_of_callsOnly I
    (R₁ := purifiedHardwiredRuntime Rate Capacity table memory₀)
    (R₂ := purifiedHardwiredRuntime Rate Capacity table memory₀)
    (KeyFree Rate Capacity Memory block)
    (fun i hi r ↦ purifiedHardwired_step_comp_unset table memory₀ block i hi r) x hx p)
    (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_kronecker, unset_init] at h
  exact h.symm

end unset

end leanSphincs.Quantum
