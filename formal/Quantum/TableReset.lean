module

public import Quantum.ResetInvariant
public import Quantum.HardwiredReadError

@[expose] public section

/-!
# The purified runtime with a table keeps a key reset

Step 3 of the custom argument for the digest hop (h1) (`quantum-security/OPEN-DECISIONS.md` §2):
the decoupling by a table. The purified hardwired runtime reads the keys through the hardwired
cells over its table (`viewKeys`). When the table hardwires a cell, no step consults the key of
that cell, so every state of a run is a fixed point of resetting it
(`resetMap_matrix_jointPost_purifiedHardwired`): the reset is the channel of the discards of the
cell's key beside the classical register (`resetKraus`), idempotent (`resetMap_comp_self`), fixing
the uniform initial keys (`resetMap_init`), and kept by every step
(`resetMap_comp_purifiedHardwired_step`). The sponge ports and the reads commute with it, since
a one-cell operator links only key triples that agree away from its cell (`AgreeOff`) and the
view through the table forgets the cell's key (`overwriteKeys_eq_of_agreeOff`); a program of
another cell commutes with it (`keyCellOp_mul_comm`); a program of the cell itself discards the
key, which the reset fixes (`resetMap_comp_conj_resetKraus_mul`).

Status: no security theorem is proved here.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## Constant matrices -/

section constant

variable (T : Type) [Fintype T]

/-- The matrix with every entry `1`. -/
def allOnes : Matrix T T ℂ := Matrix.of fun _ _ ↦ 1

variable {T}

/-- The uniform superposition over functions is a multiple of the all-ones matrix. -/
theorem matrix_uniformFunctionState_eq {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] :
    (uniformFunctionState X Y).matrix =
      (cellAmp Y ^ Fintype.card X * cellAmp Y ^ Fintype.card X) • allOnes (X → Y) := by
  ext H H'
  rw [matrix_uniformFunctionState, MatrixMap.conj_apply]
  simp [Matrix.mul_apply, allOnes]

theorem allOnes_prod {T T' : Type} [Fintype T] [Fintype T'] :
    allOnes (T × T') = allOnes T ⊗ₖ allOnes T' := by
  ext x y
  simp [allOnes]

theorem allOnes_pi {Cell Value : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Value] :
    allOnes (Cell → Value) = piKron fun _ : Cell ↦ allOnes Value := by
  ext g f
  simp [allOnes, piKron_apply]

/-- **A one-cell operator whose rows sum to `s`** sends the all-ones matrix to `s` times it. -/
theorem piKron_mulSingle_mul_allOnes {Cell Value : Type} [Fintype Cell] [DecidableEq Cell]
    [Fintype Value] [DecidableEq Value] (cell : Cell) (A : Matrix Value Value ℂ) (s : ℂ)
    (hA : A * allOnes Value = s • allOnes Value) :
    piKron (Pi.mulSingle cell A) * allOnes (Cell → Value) = s • allOnes (Cell → Value) := by
  rw [allOnes_pi, piKron_mul]
  have h : (fun i ↦ Pi.mulSingle cell A i * allOnes Value) =
      fun i ↦ (if i = cell then s else 1) • allOnes Value := by
    funext i
    by_cases hi : i = cell
    · subst hi
      simp [hA]
    · simp [hi]
  rw [h]
  ext g f
  simp only [piKron_apply, Matrix.smul_apply, allOnes, of_apply, smul_eq_mul, mul_one,
    Finset.prod_ite_eq', Finset.mem_univ, ite_true, Finset.prod_const_one]

end constant

/-! ## Agreement away from a cell -/

section agree

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

/-- Two key triples agree at every cell but `cell`. -/
def AgreeOff (cell : SpongeCell Rate Capacity) (t t' : KeyTriple Rate Capacity) : Prop :=
  ∀ cell', cell' ≠ cell → t.at cell' = t'.at cell'

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity] in
theorem KeyTriple.ext_at {t t' : KeyTriple Rate Capacity}
    (h : ∀ cell, t.at cell = t'.at cell) : t = t' := by
  obtain ⟨g, h', k⟩ := t
  obtain ⟨g', h'', k'⟩ := t'
  refine Prod.ext (funext fun b ↦ h (.capacityKeyIn b))
    (Prod.ext (funext fun b ↦ h (.capacityKeyOut b)) (funext fun c ↦ h (.rateKey c)))

omit [Fintype Rate] [Fintype Capacity] in
/-- **Overwriting by cells that hardwire `cell`** forgets the key of `cell`. -/
theorem overwriteKeys_eq_of_agreeOff {cell : SpongeCell Rate Capacity}
    {hardwired : HardwiredCells Rate Capacity} (hcell : (hardwired.cell cell).isSome)
    {t t' : KeyTriple Rate Capacity} (h : AgreeOff cell t t') :
    overwriteKeys hardwired t = overwriteKeys hardwired t' := by
  refine KeyTriple.ext_at fun cell' ↦ ?_
  rw [overwriteKeys_at, overwriteKeys_at]
  by_cases hc : cell' = cell
  · subst hc
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hcell
    rw [hv]
    rfl
  · rw [h cell' hc]

theorem isSome_hardwiredView_cell (hardwired : HardwiredCells Rate Capacity)
    {table : HardwiredCells Rate Capacity} {cell : SpongeCell Rate Capacity}
    (htable : (table.cell cell).isSome) : ((hardwiredView hardwired table).cell cell).isSome := by
  rw [hardwiredView_cell]
  cases hw : hardwired.cell cell <;> simp [htable]

/-- **A one-cell operator links only key triples agreeing away from its cell.** -/
theorem agreeOff_of_keyCellOp_ne_zero {cell : SpongeCell Rate Capacity}
    {A : Matrix cell.Value cell.Value ℂ} {t t' : KeyTriple Rate Capacity}
    (h : keyCellOp cell A t t' ≠ 0) : AgreeOff cell t t' := by
  obtain ⟨g, h', k⟩ := t
  obtain ⟨g', h'', k'⟩ := t'
  intro cell' hne
  cases cell <;>
  · simp only [keyCellOp, kroneckerMap_apply, piKron_mulSingle_apply, Matrix.one_apply] at h
    split_ifs at h <;> cases cell' <;> simp_all [KeyTriple.at]

/-- **One-cell operators at distinct cells commute.** -/
theorem keyCellOp_mul_comm {cell cell' : SpongeCell Rate Capacity} (hne : cell ≠ cell')
    (A : Matrix cell.Value cell.Value ℂ) (B : Matrix cell'.Value cell'.Value ℂ) :
    keyCellOp cell A * keyCellOp cell' B = keyCellOp cell' B * keyCellOp cell A := by
  have hpi : ∀ {Cell Value : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Value]
      [DecidableEq Value] {a b : Cell}, a ≠ b → ∀ (A B : Matrix Value Value ℂ),
      piKron (Pi.mulSingle a A) * piKron (Pi.mulSingle b B) =
        piKron (Pi.mulSingle b B) * piKron (Pi.mulSingle a A) := by
    intro Cell Value _ _ _ _ a b hab A B
    rw [piKron_mul, piKron_mul]
    congr 1
    funext i
    by_cases ha : i = a
    · subst ha
      simp [Pi.mulSingle_eq_of_ne hab]
    · by_cases hb : i = b
      · subst hb
        simp [Pi.mulSingle_eq_of_ne ha]
      · simp [Pi.mulSingle_eq_of_ne ha, Pi.mulSingle_eq_of_ne hb]
  cases cell <;> cases cell' <;>
    simp only [keyCellOp, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] <;>
    first
    | done
    | (simp only [ne_eq, SpongeCell.capacityKeyIn.injEq, SpongeCell.capacityKeyOut.injEq,
        SpongeCell.rateKey.injEq] at hne; rw [hpi hne])

end agree

/-! ## Commuting with an operator that links only states of one reading -/

section commute

/-- **A table oracle commutes with an operator on the register** that links only states at
which the oracle reads the same table. -/
theorem tableOracle_mul_one_kronecker {X Y T : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] [Fintype T] [DecidableEq T] (read : T → X → Y)
    (M : Matrix T T ℂ) (hM : ∀ p p', M p p' ≠ 0 → read p = read p') :
    tableOracle read * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ M) =
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ M) * tableOracle read := by
  ext ⟨m, p⟩ ⟨m', p'⟩
  rw [tableOracle, basisMatrix_equiv_mul_apply, mul_basisMatrix_apply]
  simp only [tableOracleEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, kroneckerMap_apply,
    Matrix.one_apply]
  by_cases hp : M p p' = 0
  · simp [hp]
  · rw [hM p p' hp]
    congr 1
    exact if_congr (by rw [Equiv.symm_apply_eq, eq_comm]) rfl rfl

/-- **A diagonal operator commutes with an operator** that links only states of one diagonal
entry. -/
theorem diagonal_mul_comm_of {T : Type} [Fintype T] [DecidableEq T] (d : T → ℂ)
    (M : Matrix T T ℂ) (hM : ∀ p p', M p p' ≠ 0 → d p = d p') :
    diagonal d * M = M * diagonal d := by
  ext p p'
  rw [diagonal_mul, mul_diagonal]
  by_cases hp : M p p' = 0
  · simp [hp]
  · rw [hM p p' hp, mul_comm]

end commute

/-! ## The reset of a key cell on the purified register -/

section reset

variable {Value : Type} [Fintype Value] [DecidableEq Value] [Nonempty Value]

/-- Every row of a discard sums to the discard's sum of coefficients. -/
theorem discardKey_mul_allOnes (outcome : Option Value) :
    discardKey Value outcome * allOnes Value = discardSum outcome • allOnes Value := by
  ext x y
  simp [Matrix.mul_apply, discardKey, allOnes, discardSum, discardCoeff]

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

/-- A one-cell operator at a key cell whose rows sum to `s` sends the all-ones matrix of the key
triple to `s` times it. -/
theorem keyCellOp_mul_allOnes (cell : SpongeCell Rate Capacity)
    (A : Matrix cell.Value cell.Value ℂ) (s : ℂ) (hA : A * allOnes cell.Value = s • allOnes _) :
    keyCellOp cell A * allOnes (KeyTriple Rate Capacity) = s • allOnes _ := by
  simp only [KeyTriple, allOnes_prod]
  cases cell <;>
  · simp only [keyCellOp, ← mul_kronecker_mul, piKron_mulSingle_mul_allOnes _ A s hA,
      Matrix.one_mul, kronecker_smul, smul_kronecker]

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]
  {Memory : Type} [Fintype Memory] [DecidableEq Memory]

variable (Memory) in
/-- **The Kraus operators of the reset of a key cell** on the purified register. -/
noncomputable def resetKraus (cell : SpongeCell Rate Capacity) (outcome : Option cell.Value) :
    Matrix (PurifiedRegister Rate Capacity Memory) (PurifiedRegister Rate Capacity Memory) ℂ :=
  keyCellOp cell (discardKey cell.Value outcome) ⊗ₖ
    (1 : Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ)

theorem sum_conjTranspose_resetKraus_mul_self (cell : SpongeCell Rate Capacity) :
    ∑ outcome, (resetKraus Memory cell outcome)ᴴ * resetKraus Memory cell outcome = 1 := by
  simp only [resetKraus, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, ← keyDiscard_eq_keyCellOp]
  have h : ∑ outcome : Option cell.Value, ((keyDiscard cell outcome)ᴴ * keyDiscard cell outcome) ⊗ₖ
      (1 : Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ) =
      (∑ outcome, (keyDiscard cell outcome)ᴴ * keyDiscard cell outcome) ⊗ₖ 1 := by
    ext x y
    simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, add_mul]
  rw [h, sum_conjTranspose_keyDiscard_mul_self, one_kronecker_one]

/-- **A state on which every discard acts by its sum of coefficients is fixed by the reset.** -/
theorem keyReset_of_eigen {M : Type} [Fintype M] [DecidableEq M]
    (E : Matrix Value Value ℂ → Matrix M M ℂ) (Y : Matrix M M ℂ)
    (hY : ∀ outcome, E (discardKey Value outcome) * Y = discardSum outcome • Y)
    (hH : Yᴴ = Y) : keyReset E Y = Y := by
  have hterm : ∀ outcome : Option Value,
      E (discardKey Value outcome) * Y * (E (discardKey Value outcome))ᴴ =
        (star (discardSum outcome) * discardSum outcome) • Y := by
    intro outcome
    have h2 : Y * (E (discardKey Value outcome))ᴴ = star (discardSum outcome) • Y := by
      have := congrArg conjTranspose (hY outcome)
      rw [conjTranspose_mul, hH, conjTranspose_smul, hH] at this
      exact this
    rw [Matrix.mul_assoc, h2, Matrix.mul_smul, hY, smul_smul, mul_comm]
  unfold keyReset
  simp only [hterm, ← Finset.sum_smul, sum_star_mul_discardSum, one_smul]

/-- The reset as the embedded key reset. -/
theorem sum_conj_resetKraus_apply (cell : SpongeCell Rate Capacity)
    (Y : Matrix (PurifiedRegister Rate Capacity Memory) (PurifiedRegister Rate Capacity Memory) ℂ) :
    (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)) Y =
      keyReset (fun A ↦ keyCellOp cell A ⊗ₖ
        (1 : Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ))
        Y := by
  simp only [LinearMap.sum_apply, MatrixMap.conj_apply, keyReset, resetKraus]

theorem keyCellOp_kronecker_one_mul (cell : SpongeCell Rate Capacity)
    (A B : Matrix cell.Value cell.Value ℂ) :
    keyCellOp cell (A * B) ⊗ₖ
        (1 : Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ) =
      (keyCellOp cell A ⊗ₖ 1) * (keyCellOp cell B ⊗ₖ 1) :=
  kronecker_one_mul_hom (keyCellOp cell) (keyCellOp_mul cell) A B

theorem keyCellOp_kronecker_one_smul (cell : SpongeCell Rate Capacity) (c : ℂ)
    (A : Matrix cell.Value cell.Value ℂ) :
    keyCellOp cell (c • A) ⊗ₖ
        (1 : Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ) =
      c • (keyCellOp cell A ⊗ₖ 1) :=
  kronecker_one_smul_hom (keyCellOp cell) (keyCellOp_smul cell) c A

/-- **The reset of a key cell is idempotent.** -/
theorem resetMap_comp_self (cell : SpongeCell Rate Capacity) :
    (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)) ∘ₗ
        (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)) =
      ∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome) := by
  refine LinearMap.ext fun Y ↦ ?_
  rw [LinearMap.comp_apply, sum_conj_resetKraus_apply, sum_conj_resetKraus_apply]
  exact keyReset_keyReset _ (keyCellOp_kronecker_one_mul cell)
    (keyCellOp_kronecker_one_smul cell) Y

/-- The uniform superposition over the key triples is a multiple of the all-ones matrix. -/
theorem matrix_uniformKeys_eq :
    ∃ κ : ℂ, (uniformFunctionState Rate Capacity).matrix ⊗ₖ
        ((uniformFunctionState Rate Capacity).matrix ⊗ₖ
          (uniformFunctionState Capacity Rate).matrix) = κ • allOnes (KeyTriple Rate Capacity) :=
  ⟨_, by
    simp only [matrix_uniformFunctionState_eq, kronecker_smul, smul_kronecker, smul_smul,
      KeyTriple, ← allOnes_prod]
    rfl⟩

/-- **The reset of a key cell fixes the initial state of the purified runtime.** -/
theorem resetMap_init (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (cell : SpongeCell Rate Capacity) :
    (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome))
        (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix =
      (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix := by
  rw [sum_conj_resetKraus_apply]
  refine keyReset_of_eigen _ _ (fun outcome ↦ ?_)
    (purifiedHardwiredRuntime Rate Capacity table memory₀).init.posSemidef.isHermitian
  obtain ⟨κ, hκ⟩ := matrix_uniformKeys_eq (Rate := Rate) (Capacity := Capacity)
  change _ * ((uniformFunctionState Rate Capacity).matrix ⊗ₖ
        ((uniformFunctionState Rate Capacity).matrix ⊗ₖ
          (uniformFunctionState Capacity Rate).matrix) ⊗ₖ _) =
    _ • ((uniformFunctionState Rate Capacity).matrix ⊗ₖ
        ((uniformFunctionState Rate Capacity).matrix ⊗ₖ
          (uniformFunctionState Capacity Rate).matrix) ⊗ₖ _)
  rw [hκ, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_smul,
    keyCellOp_mul_allOnes cell _ _ (discardKey_mul_allOnes outcome), smul_comm, smul_kronecker]

omit [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity] in
/-- The reset links only states of one view, through a table hardwiring its cell. -/
theorem viewKeys_eq_of_resetKraus_ne_zero {table : HardwiredCells Rate Capacity}
    {cell : SpongeCell Rate Capacity} (htable : (table.cell cell).isSome)
    {outcome : Option cell.Value} {p p' : PurifiedRegister Rate Capacity Memory}
    (h : resetKraus Memory cell outcome p p' ≠ 0) :
    viewKeys Rate Capacity Memory table p = viewKeys Rate Capacity Memory table p' := by
  rw [resetKraus, kroneckerMap_apply] at h
  have h1 : keyCellOp cell (discardKey cell.Value outcome) p.1 p'.1 ≠ 0 := left_ne_zero_of_mul h
  have h2 : (1 : Matrix (FixedRegister Rate Capacity Memory)
      (FixedRegister Rate Capacity Memory) ℂ) p.2 p'.2 ≠ 0 :=
    right_ne_zero_of_mul h
  have hp : p.2 = p'.2 := by
    by_contra hne
    exact h2 (Matrix.one_apply_ne hne)
  rw [viewKeys, viewKeys, ← hp]
  exact overwriteKeys_eq_of_agreeOff (isSome_hardwiredView_cell _ htable)
    (agreeOff_of_keyCellOp_ne_zero h1)

omit [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity] in
/-- A read through a table hardwiring the reset cell commutes with the reset. -/
theorem keyProjector_hardwiredView_mul_comm {table : HardwiredCells Rate Capacity}
    {cell : SpongeCell Rate Capacity} (htable : (table.cell cell).isSome)
    (hardwired : HardwiredCells Rate Capacity) (cell' : SpongeCell Rate Capacity)
    (outcome' : Option cell'.Value) (A : Matrix cell.Value cell.Value ℂ) :
    keyProjector (hardwiredView hardwired table) cell' outcome' * keyCellOp cell A =
      keyCellOp cell A * keyProjector (hardwiredView hardwired table) cell' outcome' := by
  rw [keyProjector]
  refine diagonal_mul_comm_of _ _ fun t t' h ↦ ?_
  rw [overwriteKeys_eq_of_agreeOff (isSome_hardwiredView_cell _ htable)
    (agreeOff_of_keyCellOp_ne_zero h)]

end reset


/-! ## Every step of the purified runtime with the cell in its table keeps the reset -/

section steps

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- **The reset fixes a discarded key**, beside a port register. -/
theorem resetMap_comp_conj_resetKraus_mul {Z : Type} [Fintype Z] (cell : SpongeCell Rate Capacity)
    (outcome' : Option cell.Value) (L : Matrix (Unit × PurifiedRegister Rate Capacity Memory) Z ℂ) :
    (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)).amplifyLeft Unit ∘ₗ
        MatrixMap.conj (((1 : Matrix Unit Unit ℂ) ⊗ₖ resetKraus Memory cell outcome') * L) =
      MatrixMap.conj (((1 : Matrix Unit Unit ℂ) ⊗ₖ resetKraus Memory cell outcome') * L) := by
  refine LinearMap.ext fun ρ ↦ ?_
  rw [amplifyLeft_sum_conj, LinearMap.comp_apply, MatrixMap.conj_mul, LinearMap.comp_apply]
  simp only [LinearMap.sum_apply, MatrixMap.conj_apply]
  have hmul : ∀ A B : Matrix cell.Value cell.Value ℂ,
      (1 : Matrix Unit Unit ℂ) ⊗ₖ (keyCellOp cell (A * B) ⊗ₖ
        (1 : Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ)) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ (keyCellOp cell A ⊗ₖ 1)) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ (keyCellOp cell B ⊗ₖ 1)) := fun A B ↦ by
    calc _ = (1 : Matrix Unit Unit ℂ) ⊗ₖ ((keyCellOp cell A ⊗ₖ
          (1 : Matrix (FixedRegister Rate Capacity Memory)
            (FixedRegister Rate Capacity Memory) ℂ)) * (keyCellOp cell B ⊗ₖ 1)) := by
          rw [keyCellOp_kronecker_one_mul]
      _ = _ := by
          have h := mul_kronecker_mul (1 : Matrix Unit Unit ℂ) (1 : Matrix Unit Unit ℂ)
            (keyCellOp cell A ⊗ₖ (1 : Matrix (FixedRegister Rate Capacity Memory)
              (FixedRegister Rate Capacity Memory) ℂ))
            (keyCellOp cell B ⊗ₖ (1 : Matrix (FixedRegister Rate Capacity Memory)
              (FixedRegister Rate Capacity Memory) ℂ))
          rwa [Matrix.one_mul] at h
  have hsmul : ∀ (c : ℂ) (A : Matrix cell.Value cell.Value ℂ),
      (1 : Matrix Unit Unit ℂ) ⊗ₖ (keyCellOp cell (c • A) ⊗ₖ
        (1 : Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ)) =
      c • ((1 : Matrix Unit Unit ℂ) ⊗ₖ (keyCellOp cell A ⊗ₖ 1)) := fun c A ↦ by
    rw [keyCellOp_kronecker_one_smul, kronecker_smul]
  have h := keyReset_conj_discardKey (fun A ↦ (1 : Matrix Unit Unit ℂ) ⊗ₖ (keyCellOp cell A ⊗ₖ
    (1 : Matrix (FixedRegister Rate Capacity Memory) (FixedRegister Rate Capacity Memory) ℂ)))
    hmul hsmul (L * ρ * Lᴴ) outcome'
  simp only [keyReset] at h
  simpa only [resetKraus] using h

/-- A program step keeps the states fixed by the reset of any cell: at another cell it commutes
with the reset, at the cell its output is reset already. -/
theorem resetMap_comp_program_comp (cell cell' : SpongeCell Rate Capacity)
    (outcome' : Option cell'.Value) (accepts : FixedRegister Rate Capacity Memory → Prop)
    [DecidablePred accepts] (move : FixedRegister Rate Capacity Memory →
      FixedRegister Rate Capacity Memory) :
    (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)).amplifyLeft Unit ∘ₗ
        MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ
          classicalKraus accepts move fun _ ↦ keyDiscard cell' outcome') ∘ₗ
        (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)).amplifyLeft Unit =
      MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ
          classicalKraus accepts move fun _ ↦ keyDiscard cell' outcome') ∘ₗ
        (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)).amplifyLeft Unit := by
  by_cases hc : cell' = cell
  · subst hc
    refine amplifyLeft_comp_conj_comp_of_absorb _ _ ?_
    have h : (1 : Matrix Unit Unit ℂ) ⊗ₖ
        classicalKraus accepts move (fun _ ↦ keyDiscard cell' outcome') =
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ resetKraus Memory cell' outcome') *
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ ((1 : Matrix (KeyTriple Rate Capacity) _ ℂ) ⊗ₖ
            classicalMove accepts move)) := by
      rw [classicalKraus_const, ← mul_kronecker_mul, Matrix.one_mul, resetKraus,
        ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, keyDiscard_eq_keyCellOp]
    rw [h]
    exact resetMap_comp_conj_resetKraus_mul cell' outcome' _
  · refine amplifyLeft_comp_conj_comp_of_commute _ (resetMap_comp_self cell) _ fun o ↦ ?_
    rw [resetKraus, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      classicalKraus_mul_kronecker_one _ _ _ _ _ fun _ ↦ by
        rw [keyDiscard_eq_keyCellOp, keyCellOp_mul_comm hc]]
    simp only [keyDiscard_eq_keyCellOp]

/-- **Every step of the purified runtime keeps the states fixed by the reset of a cell that its
table hardwires.** -/
theorem resetMap_comp_purifiedHardwired_step (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) {cell : SpongeCell Rate Capacity} (htable : (table.cell cell).isSome)
    (i : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result i) :
    (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).Out i) ∘ₗ
        ((purifiedHardwiredRuntime Rate Capacity table memory₀).step i).branch r ∘ₗ
        (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).In i) =
      ((purifiedHardwiredRuntime Rate Capacity table memory₀).step i).branch r ∘ₗ
        (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).In i) := by
  rw [purifiedHardwiredRuntime_branch]
  rcases i with (port | port) | port
  · refine amplifyLeft_comp_conj_comp_of_commute _ (resetMap_comp_self cell) _ fun o ↦ ?_
    cases port <;>
      exact tableOracle_mul_one_kronecker _ _ fun p p' h ↦ by
        rw [viewKeys_eq_of_resetKraus_ne_zero htable h]
  · refine amplifyLeft_comp_conj_comp_of_commute _ (resetMap_comp_self cell) _ fun o ↦ ?_
    cases port <;>
    · simp only [purifiedHardwiredKraus, purifiedHardwiredReadKraus, resetKraus]
      erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
        classicalKraus_mul_kronecker_one _ _ _ _ _ fun b ↦
          keyProjector_hardwiredView_mul_comm htable _ _ _ _]
      rfl
  · cases port <;> exact resetMap_comp_program_comp cell _ _ _ _

universe u v w

variable {L : LocalSig.{u, v}} (I : L.Interp) {X : QReg → Type w} {A : QReg}

/-- **Against the purified runtime with a table hardwiring a cell, every joint post-state is
fixed by the reset of the cell's key**: the state does not depend on that key. -/
theorem resetMap_matrix_jointPost_purifiedHardwired (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) {cell : SpongeCell Rate Capacity} (htable : (table.cell cell).isSome)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) X A) (ρ : SubState A)
    (p : Σ u, X u) :
    (∑ outcome, MatrixMap.conj (resetKraus Memory cell outcome)).amplifyLeft p.1
        ((purifiedHardwiredRuntime Rate Capacity table memory₀).jointPost I x ρ p).matrix =
      ((purifiedHardwiredRuntime Rate Capacity table memory₀).jointPost I x ρ p).matrix :=
  amplifyLeft_matrix_jointPost (purifiedHardwiredRuntime Rate Capacity table memory₀)
    (resetKraus Memory cell) (sum_conjTranspose_resetKraus_mul_self cell) I
    (resetMap_comp_self cell) (resetMap_comp_purifiedHardwired_step table memory₀ htable)
    (resetMap_init table memory₀ cell) x ρ p

end steps

end leanSphincs.Quantum

end
