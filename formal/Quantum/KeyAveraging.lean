module

public import Quantum.PurifiedHardwired
public import Quantum.RowsRestricted

@[expose] public section

/-!
# Averaging the key of one cell

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6), the second step of the free-key
route. **A cell hardwired to a value summed uniformly is a random cell**: summed over the values
`v`, the laws and the query weights of a program against the table runtime at the table with
the `capacityKeyIn` cell `block₀` set to `v` are `|Capacity|` times those against the table
runtime at the table alone, for programs that never program `block₀` and weights blind to the
keys. The proof runs in the purified hardwired runtime (`Quantum/PurifiedHardwired.lean`), where
the key of `block₀` is a coordinate of the key register:

* the projectors on the key of `block₀` (`keyProj`) resolve the identity and intertwine the
  runtime at the table with the runtimes at the tables set to `v`, started at the uniform
  superposition restricted to the key `v` (`restrictedUniform`), with weight `1 / |Capacity|`
  (`keyProj_intertwines`, `conj_keyProj_init`);
* the runtime at the table set to `v` reads nothing off the key of `block₀`, so the swap of two
  values of that key (`keySwap`) intertwines it with itself and carries the restricted
  superposition at one value to the one at the other (`keySwap_intertwines`,
  `conj_keySwap_init`), and the projectors intertwine it with itself (`keyProj_intertwines_self`).

Status: no security theorem is proved here.
-/

open Matrix MeasureTheory
open scoped Kronecker ENNReal NNReal ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Table oracles beside diagonal operators -/

section tableOracle

variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T] [DecidableEq X] [DecidableEq Y]
  [DecidableEq T] [AddCommGroup Y]

/-- Two table oracles reading alike wherever a diagonal operator on the table register does not
vanish intertwine through it. -/
theorem tableOracle_mul_one_kronecker_diagonal_of_read_eq {read read' : T → X → Y} (d : T → ℂ)
    (h : ∀ t, d t ≠ 0 → read' t = read t) :
    tableOracle read' * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ diagonal d) =
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ diagonal d) * tableOracle read := by
  have hdiag : (1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ diagonal d =
      diagonal fun p : (X × Y) × T ↦ d p.2 := by
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    congr 1
    funext p
    simp
  rw [hdiag]
  ext p q
  rcases q with ⟨m, t⟩
  rw [mul_diagonal, diagonal_mul]
  simp only [tableOracle_apply]
  by_cases hq : d t = 0
  · rw [hq, mul_zero]
    split_ifs with hp
    · subst hp
      simp [tableOracleEquiv_apply, hq]
    · simp
  · have hread : tableOracleEquiv read' (m, t) = tableOracleEquiv read (m, t) := by
      rw [tableOracleEquiv_apply, tableOracleEquiv_apply, h t hq]
    rw [hread]
    split_ifs with hp
    · subst hp
      simp [tableOracleEquiv_apply]
    · simp

end tableOracle

/-! ## The key of one cell -/

section keys

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

variable (Rate Capacity Memory) in
/-- The projector on the keys whose `capacityKeyIn` key at `block₀` is `v`, on the purified
register. -/
noncomputable def keyProj (block₀ : Rate) (v : Capacity) :
    Matrix (PurifiedRegister Rate Capacity Memory) (PurifiedRegister Rate Capacity Memory) ℂ :=
  diagonal fun p ↦ if p.1.1 block₀ = v then 1 else 0

variable (Rate Capacity) in
/-- The projector on the key triples whose `capacityKeyIn` key at `block₀` is `v`. -/
noncomputable def keyProjKeys (block₀ : Rate) (v : Capacity) :
    Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ :=
  diagonal fun triple ↦ if triple.1 block₀ = v then 1 else 0

theorem keyProj_eq_kronecker (block₀ : Rate) (v : Capacity) :
    keyProj Rate Capacity Memory block₀ v =
      keyProjKeys Rate Capacity block₀ v ⊗ₖ
        (1 : Matrix (FixedRegister Rate Capacity Memory)
          (FixedRegister Rate Capacity Memory) ℂ) := by
  rw [keyProj, keyProjKeys, ← diagonal_one, diagonal_kronecker_diagonal]
  congr 1
  funext p
  simp

theorem keyProjKeys_eq_kronecker (block₀ : Rate) (v : Capacity) :
    keyProjKeys Rate Capacity block₀ v =
      (diagonal fun f : Rate → Capacity ↦ if f block₀ = v then (1 : ℂ) else 0) ⊗ₖ
        (1 : Matrix ((Rate → Capacity) × (Capacity → Rate))
          ((Rate → Capacity) × (Capacity → Rate)) ℂ) := by
  rw [keyProjKeys, ← diagonal_one, diagonal_kronecker_diagonal]
  congr 1
  funext triple
  simp

theorem conjTranspose_keyProj (block₀ : Rate) (v : Capacity) :
    (keyProj Rate Capacity Memory block₀ v)ᴴ = keyProj Rate Capacity Memory block₀ v := by
  rw [keyProj, diagonal_conjTranspose]
  congr 1
  funext p
  split_ifs <;> simp_all

/-- The projectors on the key of a cell resolve the identity. -/
theorem sum_conjTranspose_keyProj_mul_self (block₀ : Rate) :
    ∑ v, (keyProj Rate Capacity Memory block₀ v)ᴴ * keyProj Rate Capacity Memory block₀ v = 1 := by
  ext p q
  rw [Matrix.sum_apply]
  simp only [keyProj, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [ite_true]
    rw [Finset.sum_eq_single (p.1.1 block₀)]
    · simp
    · intro v _ hv
      simp [hv.symm]
    · simp
  · simp [hpq]

/-- The diagonal of the projector on the keys of one table, at the table level. -/
theorem keyProj_eq_kronecker_kronecker (block₀ : Rate) (v : Capacity) :
    keyProj Rate Capacity Memory block₀ v =
      ((diagonal fun f : Rate → Capacity ↦ if f block₀ = v then (1 : ℂ) else 0) ⊗ₖ
        (1 : Matrix ((Rate → Capacity) × (Capacity → Rate))
          ((Rate → Capacity) × (Capacity → Rate)) ℂ)) ⊗ₖ
        (1 : Matrix (FixedRegister Rate Capacity Memory)
          (FixedRegister Rate Capacity Memory) ℂ) := by
  rw [keyProj_eq_kronecker, keyProjKeys_eq_kronecker]

theorem eq_of_keyProj_diagonal_ne_zero {block₀ : Rate} {v : Capacity} {f : Rate → Capacity}
    (h : (if f block₀ = v then (1 : ℂ) else 0) ≠ 0) : f block₀ = v := by
  by_contra hne
  exact h (ite_eq_right hne)

variable (Rate Capacity) in
/-- The swap of two values of a function at one coordinate. -/
def swapCoordinate (block₀ : Rate) (v ω : Capacity) : (Rate → Capacity) ≃ (Rate → Capacity) :=
  Equiv.piCongrRight fun j ↦ if j = block₀ then Equiv.swap v ω else Equiv.refl Capacity

theorem swapCoordinate_apply (block₀ : Rate) (v ω : Capacity) (f : Rate → Capacity) (j : Rate) :
    swapCoordinate Rate Capacity block₀ v ω f j =
      if j = block₀ then Equiv.swap v ω (f j) else f j := by
  show (if j = block₀ then Equiv.swap v ω else Equiv.refl Capacity) (f j) = _
  split_ifs with h <;> simp [h]

theorem swapCoordinate_apply_self (block₀ : Rate) (v ω : Capacity) (f : Rate → Capacity) :
    swapCoordinate Rate Capacity block₀ v ω f block₀ = Equiv.swap v ω (f block₀) := by
  rw [swapCoordinate_apply, ite_eq_left rfl]

theorem swapCoordinate_apply_of_ne (block₀ : Rate) (v ω : Capacity) (f : Rate → Capacity)
    {j : Rate} (hj : j ≠ block₀) : swapCoordinate Rate Capacity block₀ v ω f j = f j := by
  rw [swapCoordinate_apply, ite_eq_right hj]

variable (Rate Capacity) in
/-- The swap of two values of the `capacityKeyIn` key at `block₀`, on the key triples. -/
def swapTriple (block₀ : Rate) (v ω : Capacity) :
    KeyTriple Rate Capacity ≃ KeyTriple Rate Capacity :=
  (swapCoordinate Rate Capacity block₀ v ω).prodCongr (Equiv.refl _)

theorem swapTriple_apply (block₀ : Rate) (v ω : Capacity) (triple : KeyTriple Rate Capacity) :
    swapTriple Rate Capacity block₀ v ω triple =
      (swapCoordinate Rate Capacity block₀ v ω triple.1, triple.2) :=
  rfl

variable (Rate Capacity Memory) in
/-- The swap of two values of the `capacityKeyIn` key at `block₀`, on the purified register. -/
def keySwapEquiv (block₀ : Rate) (v ω : Capacity) :
    PurifiedRegister Rate Capacity Memory ≃ PurifiedRegister Rate Capacity Memory :=
  (swapTriple Rate Capacity block₀ v ω).prodCongr (Equiv.refl _)

theorem keySwapEquiv_apply (block₀ : Rate) (v ω : Capacity)
    (p : PurifiedRegister Rate Capacity Memory) :
    keySwapEquiv Rate Capacity Memory block₀ v ω p =
      ((swapCoordinate Rate Capacity block₀ v ω p.1.1, p.1.2), p.2) :=
  rfl

variable (Rate Capacity Memory) in
/-- The swap of two values of the key at `block₀` as a unitary on the purified register. -/
noncomputable def keySwap (block₀ : Rate) (v ω : Capacity) :
    Matrix (PurifiedRegister Rate Capacity Memory) (PurifiedRegister Rate Capacity Memory) ℂ :=
  basisMatrix (keySwapEquiv Rate Capacity Memory block₀ v ω)

theorem conjTranspose_keySwap_mul_self (block₀ : Rate) (v ω : Capacity) :
    (keySwap Rate Capacity Memory block₀ v ω)ᴴ * keySwap Rate Capacity Memory block₀ v ω = 1 :=
  conjTranspose_basisMatrix_mul_self (keySwapEquiv Rate Capacity Memory block₀ v ω).injective

theorem keySwap_eq_kronecker (block₀ : Rate) (v ω : Capacity) :
    keySwap Rate Capacity Memory block₀ v ω =
      basisMatrix (swapTriple Rate Capacity block₀ v ω) ⊗ₖ
        (1 : Matrix (FixedRegister Rate Capacity Memory)
          (FixedRegister Rate Capacity Memory) ℂ) := by
  rw [keySwap, basisMatrix_kronecker_one]
  rfl

theorem basisMatrix_swapTriple_eq_kronecker (block₀ : Rate) (v ω : Capacity) :
    basisMatrix (swapTriple Rate Capacity block₀ v ω) =
      basisMatrix (swapCoordinate Rate Capacity block₀ v ω) ⊗ₖ
        (1 : Matrix ((Rate → Capacity) × (Capacity → Rate))
          ((Rate → Capacity) × (Capacity → Rate)) ℂ) := by
  rw [basisMatrix_kronecker_one]
  rfl

end keys

/-! ## The uniform keys restricted at one coordinate -/

section restricted

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

variable (X Y) in
/-- The uniform superposition over the functions `X → Y` with value `y₀` at `x₀`, as a column. -/
noncomputable def uniformColumnAt (x₀ : X) (y₀ : Y) : Matrix (X → Y) Unit ℂ :=
  Matrix.of fun f _ ↦ if f x₀ = y₀ then cellAmp Y ^ Fintype.card {x // x ≠ x₀} else 0

theorem uniformColumnAt_apply (x₀ : X) (y₀ : Y) (f : X → Y) (u : Unit) :
    uniformColumnAt X Y x₀ y₀ f u =
      if f x₀ = y₀ then cellAmp Y ^ Fintype.card {x // x ≠ x₀} else 0 :=
  rfl

/-- Summing a constant over the functions with a given value at one coordinate. -/
theorem sum_ite_apply_eq (x₀ : X) (y₀ : Y) (c : ℂ) :
    ∑ f : X → Y, (if f x₀ = y₀ then c else 0) =
      (Fintype.card Y : ℂ) ^ Fintype.card {x // x ≠ x₀} * c := by
  refine (Fintype.sum_equiv (Equiv.funSplitAt x₀ Y) _
    (fun p : Y × ({x // x ≠ x₀} → Y) ↦ if p.1 = y₀ then c else 0) fun f ↦ rfl).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]

/-- The number of coordinates other than one is one less than the number of coordinates. -/
theorem card_ne_add_one (x₀ : X) : Fintype.card {x // x ≠ x₀} + 1 = Fintype.card X := by
  have h := Fintype.card_subtype_compl fun x : X ↦ x = x₀
  rw [Fintype.card_subtype_eq] at h
  have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨x₀⟩
  simp only [ne_eq]
  rw [h]
  omega

theorem conjTranspose_uniformColumnAt_mul_self [Nonempty Y] (x₀ : X) (y₀ : Y) :
    (uniformColumnAt X Y x₀ y₀)ᴴ * uniformColumnAt X Y x₀ y₀ = 1 := by
  have hN : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext ⟨⟩ ⟨⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, uniformColumnAt_apply, Matrix.one_apply_eq]
  have hterm : ∀ f : X → Y,
      star (if f x₀ = y₀ then cellAmp Y ^ Fintype.card {x // x ≠ x₀} else 0) *
          (if f x₀ = y₀ then cellAmp Y ^ Fintype.card {x // x ≠ x₀} else 0) =
        if f x₀ = y₀ then ((Fintype.card Y : ℂ)⁻¹) ^ Fintype.card {x // x ≠ x₀} else 0 := by
    intro f
    split_ifs
    · rw [star_pow, star_cellAmp, ← mul_pow, cellAmp_mul_self]
    · simp
  simp only [hterm, sum_ite_apply_eq]
  rw [← mul_pow, mul_inv_cancel₀ hN, one_pow]

variable (X Y) in
/-- The register of functions `X → Y` in the uniform superposition over the functions with value
`y₀` at `x₀`. -/
noncomputable def restrictedUniform [Nonempty Y] (x₀ : X) (y₀ : Y) : SubState (X → Y) :=
  (SubInstrument.ofIsometry (uniformColumnAt X Y x₀ y₀)
    (conjTranspose_uniformColumnAt_mul_self x₀ y₀)).post (SubState.basis ()) ()

theorem matrix_restrictedUniform [Nonempty Y] (x₀ : X) (y₀ : Y) :
    (restrictedUniform X Y x₀ y₀).matrix =
      MatrixMap.conj (uniformColumnAt X Y x₀ y₀) (Matrix.single () () 1) := by
  rw [restrictedUniform, DSubInstrument.matrix_post, SubInstrument.branch_ofIsometry_apply,
    SubState.matrix_basis]

/-- Projecting the uniform superposition onto the value `y₀` at `x₀` gives the restricted
superposition, scaled by the amplitude of one value. -/
theorem diagonal_mul_uniformColumn (x₀ : X) (y₀ : Y) :
    (diagonal fun f : X → Y ↦ if f x₀ = y₀ then (1 : ℂ) else 0) * uniformColumn X Y =
      cellAmp Y • uniformColumnAt X Y x₀ y₀ := by
  ext f ⟨⟩
  rw [diagonal_mul, uniformColumn_apply, Matrix.smul_apply, uniformColumnAt_apply, smul_eq_mul,
    ← card_ne_add_one x₀, pow_succ']
  split_ifs <;> simp

/-- A product with the basis matrix of a bijection on the left, by the entries. -/
theorem basisMatrix_equiv_mul_eq {A B C : Type} [Fintype A] [DecidableEq B] (e : A ≃ B)
    (N : Matrix A C ℂ) (N' : Matrix B C ℂ) (h : ∀ a c, N' (e a) c = N a c) :
    basisMatrix e * N = N' := by
  ext b c
  rw [basisMatrix_equiv_mul_apply, ← h, Equiv.apply_symm_apply]

/-- A matrix commutes with the basis matrix of a bijection that leaves its entries alone. -/
theorem mul_basisMatrix_equiv_comm {A : Type} [Fintype A] [DecidableEq A] (e : A ≃ A)
    (N : Matrix A A ℂ) (h : ∀ a b, N (e a) (e b) = N a b) :
    N * basisMatrix e = basisMatrix e * N := by
  ext a b
  rw [mul_basisMatrix_apply, basisMatrix_equiv_mul_apply]
  have := h (e.symm a) b
  rw [Equiv.apply_symm_apply] at this
  exact this

/-- Swapping the values `y₀` and `y₁` at `x₀` carries the superposition restricted to `y₁` to
the one restricted to `y₀`. -/
theorem basisMatrix_swapCoordinate_mul_uniformColumnAt (x₀ : X) (y₀ y₁ : Y) :
    basisMatrix (swapCoordinate X Y x₀ y₀ y₁) * uniformColumnAt X Y x₀ y₁ =
      uniformColumnAt X Y x₀ y₀ := by
  refine basisMatrix_equiv_mul_eq _ _ _ fun f u ↦ ?_
  rw [uniformColumnAt_apply, uniformColumnAt_apply, swapCoordinate_apply_self]
  simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

/-- The uniform superposition is invariant under every relabelling of the functions. -/
theorem basisMatrix_equiv_mul_uniformColumn (e : (X → Y) ≃ (X → Y)) :
    basisMatrix e * uniformColumn X Y = uniformColumn X Y :=
  basisMatrix_equiv_mul_eq _ _ _ fun _ _ ↦ rfl

theorem conj_basisMatrix_equiv_uniformFunctionState [Nonempty Y] (e : (X → Y) ≃ (X → Y)) :
    MatrixMap.conj (basisMatrix e) (uniformFunctionState X Y).matrix =
      (uniformFunctionState X Y).matrix := by
  rw [matrix_uniformFunctionState, ← LinearMap.comp_apply, ← MatrixMap.conj_mul,
    basisMatrix_equiv_mul_uniformColumn]

theorem conj_basisMatrix_swapCoordinate_restrictedUniform [Nonempty Y] (x₀ : X) (y₀ y₁ : Y) :
    MatrixMap.conj (basisMatrix (swapCoordinate X Y x₀ y₀ y₁))
        (restrictedUniform X Y x₀ y₁).matrix =
      (restrictedUniform X Y x₀ y₀).matrix := by
  rw [matrix_restrictedUniform, matrix_restrictedUniform, ← LinearMap.comp_apply,
    ← MatrixMap.conj_mul, basisMatrix_swapCoordinate_mul_uniformColumnAt]

/-- Conjugating by a scaled operator scales by the squared modulus. -/
theorem MatrixMap.conj_smul_apply {A B : Type} [Fintype A] (c : ℂ) (K : Matrix B A ℂ)
    (ρ : Matrix A A ℂ) : MatrixMap.conj (c • K) ρ = (c * star c) • MatrixMap.conj K ρ := by
  rw [MatrixMap.conj_apply, MatrixMap.conj_apply, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]

theorem conj_diagonal_uniformFunctionState [Nonempty Y] (x₀ : X) (y₀ : Y) :
    MatrixMap.conj (diagonal fun f : X → Y ↦ if f x₀ = y₀ then (1 : ℂ) else 0)
        (uniformFunctionState X Y).matrix =
      (Fintype.card Y : ℂ)⁻¹ • (restrictedUniform X Y x₀ y₀).matrix := by
  rw [matrix_uniformFunctionState, matrix_restrictedUniform, ← LinearMap.comp_apply,
    ← MatrixMap.conj_mul, diagonal_mul_uniformColumn, MatrixMap.conj_smul_apply, star_cellAmp,
    cellAmp_mul_self]

end restricted

/-! ## The restricted initial states of the purified hardwired runtime -/

section init

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

variable (Rate Capacity Memory) in
/-- The initial state of the purified hardwired runtime with the `capacityKeyIn` key at `block₀`
restricted to `v`: the uniform keys restricted at that coordinate, beside the classical register
at `(∅, memory₀)`. -/
noncomputable def restrictedInit (block₀ : Rate) (v : Capacity) (memory₀ : Memory) :
    SubState (PurifiedRegister Rate Capacity Memory) :=
  ((restrictedUniform Rate Capacity block₀ v).prod
    ((uniformFunctionState Rate Capacity).prod (uniformFunctionState Capacity Rate))).prod
    (SubState.basis (emptyHardwiredCells Rate Capacity, memory₀))

/-- Projecting the key at `block₀` of the initial state onto `v` gives the restricted initial
state, with weight `1 / |Capacity|`. -/
theorem conj_keyProj_init (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (block₀ : Rate) (v : Capacity) :
    MatrixMap.conj (keyProj Rate Capacity Memory block₀ v)
        (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix =
      ((((Fintype.card Capacity : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : ℂ) •
        (restrictedInit Rate Capacity Memory block₀ v memory₀).matrix := by
  change MatrixMap.conj (keyProj Rate Capacity Memory block₀ v)
      ((spongePurified Rate Capacity).init.prod
        (SubState.basis (emptyHardwiredCells Rate Capacity, memory₀))).matrix = _
  rw [restrictedInit, keyProj_eq_kronecker_kronecker, SubState.matrix_prod, SubState.matrix_prod,
    conj_kronecker_kronecker]
  simp only [MatrixMap.conj_one, LinearMap.id_apply]
  change MatrixMap.conj _ (((uniformFunctionState Rate Capacity).prod
    ((uniformFunctionState Rate Capacity).prod (uniformFunctionState Capacity Rate))).matrix) ⊗ₖ
    _ = _
  rw [SubState.matrix_prod, SubState.matrix_prod, conj_kronecker_kronecker]
  simp only [MatrixMap.conj_one, LinearMap.id_apply]
  rw [conj_diagonal_uniformFunctionState, smul_kronecker, smul_kronecker]
  congr 1
  push_cast
  rfl

/-- Swapping the values `v` and `ω` of the key at `block₀` carries the initial state restricted
to `ω` to the one restricted to `v`. -/
theorem conj_keySwap_restrictedInit (block₀ : Rate) (v ω : Capacity) (memory₀ : Memory) :
    MatrixMap.conj (keySwap Rate Capacity Memory block₀ v ω)
        (restrictedInit Rate Capacity Memory block₀ ω memory₀).matrix =
      (((1 : ℝ≥0) : ℝ) : ℂ) • (restrictedInit Rate Capacity Memory block₀ v memory₀).matrix := by
  rw [restrictedInit, restrictedInit, keySwap_eq_kronecker, basisMatrix_swapTriple_eq_kronecker,
    SubState.matrix_prod, SubState.matrix_prod, SubState.matrix_prod, SubState.matrix_prod,
    conj_kronecker_kronecker, conj_kronecker_kronecker]
  simp only [MatrixMap.conj_one, LinearMap.id_apply]
  rw [conj_basisMatrix_swapCoordinate_restrictedUniform]
  simp

end init

/-! ## The ports free of the key of one cell -/

section keyFree

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

variable (Rate Capacity Memory) in
/-- The ports other than the programs of the `capacityKeyIn` cell `block₀`. -/
def KeyFree (block₀ : Rate) : (hardwiredSpec Rate Capacity Memory).Port → Prop
  | .inr (.programCapacityKeyIn block _) => block ≠ block₀
  | _ => True

instance (block₀ : Rate) : DecidablePred (KeyFree Rate Capacity Memory block₀)
  | .inl _ => inferInstanceAs (Decidable True)
  | .inr (.programCapacityKeyIn block _) => inferInstanceAs (Decidable (block ≠ block₀))
  | .inr (.programCapacityKeyOut _ _) => inferInstanceAs (Decidable True)
  | .inr (.programRateKey _ _) => inferInstanceAs (Decidable True)

/-- Through the hardwired cells over the table with the cell `block₀` set to `v`, keys with the
value `v` at `block₀` read as over the table alone, when the table leaves `block₀` free. -/
theorem overwriteKeys_hardwiredView_setCell (table : HardwiredCells Rate Capacity) {block₀ : Rate}
    (hnone : table.1 block₀ = none) (v : Capacity) (W : HardwiredCells Rate Capacity)
    {triple : KeyTriple Rate Capacity} (hv : triple.1 block₀ = v) :
    overwriteKeys (hardwiredView W (table.setCell (.capacityKeyIn block₀) (some v))) triple =
      overwriteKeys (hardwiredView W table) triple := by
  refine Prod.ext (funext fun block ↦ ?_) rfl
  simp only [overwriteKeys, hardwiredView, SpongeDatabaseRegister.setCell]
  by_cases hb : block = block₀
  · subst hb
    rw [Function.update_self, hnone]
    cases W.1 block with
    | none => simp [hv]
    | some w => simp
  · rw [Function.update_of_ne hb]

/-- Through the hardwired cells over a table covering `block₀`, keys agreeing off `block₀` read
alike. -/
theorem overwriteKeys_hardwiredView_eq_of_agree (table : HardwiredCells Rate Capacity)
    {block₀ : Rate} (hsome : table.1 block₀ ≠ none) (W : HardwiredCells Rate Capacity)
    (triple' triple : KeyTriple Rate Capacity) (h1 : ∀ j ≠ block₀, triple'.1 j = triple.1 j)
    (h2 : triple'.2 = triple.2) :
    overwriteKeys (hardwiredView W table) triple' =
      overwriteKeys (hardwiredView W table) triple := by
  refine Prod.ext (funext fun block ↦ ?_) (by simp only [overwriteKeys, h2])
  simp only [overwriteKeys, hardwiredView]
  by_cases hb : block = block₀
  · subst hb
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hsome
    rw [ht]
    cases W.1 block <;> simp
  · rw [h1 block hb]

theorem overwriteKeys_hardwiredView_swapTriple (table : HardwiredCells Rate Capacity)
    {block₀ : Rate} (hsome : table.1 block₀ ≠ none) (v ω : Capacity)
    (W : HardwiredCells Rate Capacity) (triple : KeyTriple Rate Capacity) :
    overwriteKeys (hardwiredView W table) (swapTriple Rate Capacity block₀ v ω triple) =
      overwriteKeys (hardwiredView W table) triple :=
  overwriteKeys_hardwiredView_eq_of_agree table hsome W _ triple
    (fun _ hj ↦ swapCoordinate_apply_of_ne block₀ v ω triple.1 hj) rfl

/-- The cell at `block₀` of a table set there is covered. -/
theorem setCell_capacityKeyIn_ne_none (table : HardwiredCells Rate Capacity) (block₀ : Rate)
    (v : Capacity) : (table.setCell (.capacityKeyIn block₀) (some v)).1 block₀ ≠ none := by
  simp [SpongeDatabaseRegister.setCell]

end keyFree

/-! ## The key operators beside the Kraus operators -/

section kraus

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- The key projector of a read over `table'` beside the projector on the key `v` at `block₀` is
the latter beside the read over `table`, when keys with the value `v` read alike over the two. -/
theorem keyProjector_hardwiredView_mul_keyProjKeys (table table' : HardwiredCells Rate Capacity)
    (block₀ : Rate) (v : Capacity)
    (htable : ∀ W (triple : KeyTriple Rate Capacity), triple.1 block₀ = v →
      overwriteKeys (hardwiredView W table') triple = overwriteKeys (hardwiredView W table) triple)
    (W : HardwiredCells Rate Capacity) (cell : SpongeCell Rate Capacity)
    (outcome : Option cell.Value) :
    keyProjector (hardwiredView W table') cell outcome * keyProjKeys Rate Capacity block₀ v =
      keyProjKeys Rate Capacity block₀ v * keyProjector (hardwiredView W table) cell outcome := by
  simp only [keyProjector, keyProjKeys, diagonal_mul_diagonal]
  congr 1
  funext triple
  by_cases hv : triple.1 block₀ = v
  · rw [htable W triple hv, mul_comm]
  · simp [hv]

/-- The key projector of a read over a table covering `block₀` commutes with the swap of two
values of the key at `block₀`. -/
theorem keyProjector_hardwiredView_mul_basisMatrix_swapTriple (table : HardwiredCells Rate Capacity)
    {block₀ : Rate} (hsome : table.1 block₀ ≠ none) (v ω : Capacity)
    (W : HardwiredCells Rate Capacity) (cell : SpongeCell Rate Capacity)
    (outcome : Option cell.Value) :
    keyProjector (hardwiredView W table) cell outcome *
        basisMatrix (swapTriple Rate Capacity block₀ v ω) =
      basisMatrix (swapTriple Rate Capacity block₀ v ω) *
        keyProjector (hardwiredView W table) cell outcome := by
  rw [keyProjector, diagonal_mul_basisMatrix]
  refine congrArg (basisMatrix _ * ·) (congrArg diagonal (funext fun triple ↦ ?_))
  simp only [Function.comp_apply]
  rw [overwriteKeys_hardwiredView_swapTriple table hsome v ω W triple]

/-- A one-cell operator commutes with a diagonal operator blind to that cell. -/
theorem piKron_mulSingle_mul_diagonal {Cell Value : Type} [Fintype Cell] [DecidableEq Cell]
    [Fintype Value] [DecidableEq Value] (cell : Cell) (K : Matrix Value Value ℂ)
    (d : (Cell → Value) → ℂ) (hd : ∀ g f, (∀ j ≠ cell, g j = f j) → d g = d f) :
    piKron (Pi.mulSingle cell K) * diagonal d = diagonal d * piKron (Pi.mulSingle cell K) := by
  ext g f
  rw [mul_diagonal, diagonal_mul, piKron_mulSingle_apply]
  split_ifs with h
  · rw [hd g f h, mul_comm]
  · simp

/-- A one-cell operator at a coordinate other than `block₀` is blind to the swap at `block₀`. -/
theorem piKron_mulSingle_swapCoordinate (block₀ : Rate) (v ω : Capacity) {block : Rate}
    (hblock : block ≠ block₀) (K : Matrix Capacity Capacity ℂ) (g f : Rate → Capacity) :
    piKron (Pi.mulSingle block K) (swapCoordinate Rate Capacity block₀ v ω g)
        (swapCoordinate Rate Capacity block₀ v ω f) =
      piKron (Pi.mulSingle block K) g f := by
  rw [piKron_mulSingle_apply, piKron_mulSingle_apply, swapCoordinate_apply_of_ne _ _ _ _ hblock,
    swapCoordinate_apply_of_ne _ _ _ _ hblock]
  have hc : (∀ j ≠ block, swapCoordinate Rate Capacity block₀ v ω g j =
      swapCoordinate Rate Capacity block₀ v ω f j) ↔ ∀ j ≠ block, g j = f j := by
    refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
    by_cases hj : j = block₀
    · subst hj
      rw [swapCoordinate_apply_self, swapCoordinate_apply_self]
      exact (Equiv.swap v ω).injective.eq_iff
    · rw [swapCoordinate_apply_of_ne _ _ _ _ hj, swapCoordinate_apply_of_ne _ _ _ _ hj]
  simp only [hc]

theorem keyDiscard_capacityKeyIn_mul_keyProjKeys (block₀ : Rate) (v : Capacity) {block : Rate}
    (hblock : block ≠ block₀) (outcome : Option Capacity) :
    keyDiscard (.capacityKeyIn block) outcome * keyProjKeys Rate Capacity block₀ v =
      keyProjKeys Rate Capacity block₀ v * keyDiscard (.capacityKeyIn block) outcome := by
  simp only [keyDiscard, keyProjKeys_eq_kronecker, ← mul_kronecker_mul, Matrix.mul_one]
  congr 1
  refine piKron_mulSingle_mul_diagonal block _ _ fun g f h ↦ ?_
  rw [h block₀ (Ne.symm hblock)]

theorem keyDiscard_capacityKeyOut_mul_keyProjKeys (block₀ : Rate) (v : Capacity) (rateMid : Rate)
    (outcome : Option Capacity) :
    keyDiscard (.capacityKeyOut rateMid) outcome * keyProjKeys Rate Capacity block₀ v =
      keyProjKeys Rate Capacity block₀ v * keyDiscard (.capacityKeyOut rateMid) outcome := by
  simp only [keyDiscard, keyProjKeys_eq_kronecker, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

theorem keyDiscard_rateKey_mul_keyProjKeys (block₀ : Rate) (v : Capacity) (capacity : Capacity)
    (outcome : Option Rate) :
    keyDiscard (.rateKey capacity) outcome * keyProjKeys Rate Capacity block₀ v =
      keyProjKeys Rate Capacity block₀ v * keyDiscard (.rateKey capacity) outcome := by
  simp only [keyDiscard, keyProjKeys_eq_kronecker, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

theorem keyDiscard_capacityKeyIn_mul_basisMatrix_swapTriple (block₀ : Rate) (v ω : Capacity)
    {block : Rate} (hblock : block ≠ block₀) (outcome : Option Capacity) :
    keyDiscard (.capacityKeyIn block) outcome * basisMatrix (swapTriple Rate Capacity block₀ v ω) =
      basisMatrix (swapTriple Rate Capacity block₀ v ω) *
        keyDiscard (.capacityKeyIn block) outcome := by
  simp only [keyDiscard, basisMatrix_swapTriple_eq_kronecker, ← mul_kronecker_mul, Matrix.mul_one]
  congr 1
  exact mul_basisMatrix_equiv_comm _ _ fun g f ↦
    piKron_mulSingle_swapCoordinate block₀ v ω hblock _ g f

theorem keyDiscard_capacityKeyOut_mul_basisMatrix_swapTriple (block₀ : Rate) (v ω : Capacity)
    (rateMid : Rate) (outcome : Option Capacity) :
    keyDiscard (.capacityKeyOut rateMid) outcome *
        basisMatrix (swapTriple Rate Capacity block₀ v ω) =
      basisMatrix (swapTriple Rate Capacity block₀ v ω) *
        keyDiscard (.capacityKeyOut rateMid) outcome := by
  simp only [keyDiscard, basisMatrix_swapTriple_eq_kronecker, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

theorem keyDiscard_rateKey_mul_basisMatrix_swapTriple (block₀ : Rate) (v ω : Capacity)
    (capacity : Capacity) (outcome : Option Rate) :
    keyDiscard (.rateKey capacity) outcome * basisMatrix (swapTriple Rate Capacity block₀ v ω) =
      basisMatrix (swapTriple Rate Capacity block₀ v ω) *
        keyDiscard (.rateKey capacity) outcome := by
  simp only [keyDiscard, basisMatrix_swapTriple_eq_kronecker, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

/-- The read ports over `table'` beside the projector on the key `v` at `block₀` are the
projector beside the read ports over `table`, when keys with the value `v` read alike. -/
theorem purifiedHardwiredReadKraus_mul_one_kronecker_keyProj
    (table table' : HardwiredCells Rate Capacity) (block₀ : Rate) (v : Capacity)
    (htable : ∀ W (triple : KeyTriple Rate Capacity), triple.1 block₀ = v →
      overwriteKeys (hardwiredView W table') triple = overwriteKeys (hardwiredView W table) triple)
    (port : ReadPort Rate Capacity Memory) (r : port.Result) :
    purifiedHardwiredReadKraus table' port r *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ keyProj Rate Capacity Memory block₀ v) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ keyProj Rate Capacity Memory block₀ v) *
        purifiedHardwiredReadKraus table port r := by
  cases port with
  | readCapacityKeyIn block update =>
    simp only [purifiedHardwiredReadKraus, keyProj_eq_kronecker, ← mul_kronecker_mul,
      Matrix.mul_one]
    exact congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun b ↦
      keyProjector_hardwiredView_mul_keyProjKeys table table' block₀ v htable b.1 _ _)
  | readCapacityKeyOut rateMid update =>
    simp only [purifiedHardwiredReadKraus, keyProj_eq_kronecker, ← mul_kronecker_mul,
      Matrix.mul_one]
    exact congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun b ↦
      keyProjector_hardwiredView_mul_keyProjKeys table table' block₀ v htable b.1 _ _)
  | readRateKey capacity update =>
    simp only [purifiedHardwiredReadKraus, keyProj_eq_kronecker, ← mul_kronecker_mul,
      Matrix.mul_one]
    exact congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun b ↦
      keyProjector_hardwiredView_mul_keyProjKeys table table' block₀ v htable b.1 _ _)

/-- The program ports free of the key commute with the projector on the key `v` at `block₀`. -/
theorem purifiedProgramKraus_mul_one_kronecker_keyProj (block₀ : Rate) (v : Capacity)
    (port : ProgramPort Rate Capacity) (hport : KeyFree Rate Capacity Memory block₀ (.inr port))
    (r : port.Result) :
    purifiedProgramKraus (Memory := Memory) port r *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ keyProj Rate Capacity Memory block₀ v) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ keyProj Rate Capacity Memory block₀ v) *
        purifiedProgramKraus (Memory := Memory) port r := by
  cases port with
  | programCapacityKeyIn block value =>
    simp only [purifiedProgramKraus, keyProj_eq_kronecker, ← mul_kronecker_mul, Matrix.mul_one]
    exact congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun _ ↦
      keyDiscard_capacityKeyIn_mul_keyProjKeys block₀ v hport _)
  | programCapacityKeyOut rateMid value =>
    simp only [purifiedProgramKraus, keyProj_eq_kronecker, ← mul_kronecker_mul, Matrix.mul_one]
    exact congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun _ ↦
      keyDiscard_capacityKeyOut_mul_keyProjKeys block₀ v rateMid _)
  | programRateKey capacity value =>
    simp only [purifiedProgramKraus, keyProj_eq_kronecker, ← mul_kronecker_mul, Matrix.mul_one]
    exact congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun _ ↦
      keyDiscard_rateKey_mul_keyProjKeys block₀ v capacity _)

/-- **The projector on the key `v` at `block₀` intertwines the Kraus operators** of the purified
hardwired runtime at `table'` with those at `table`, on every port free of the key, when keys
with the value `v` at `block₀` read alike over the two tables. -/
theorem purifiedHardwiredKraus_mul_one_kronecker_keyProj
    (table table' : HardwiredCells Rate Capacity) (memory₀ : Memory) (block₀ : Rate) (v : Capacity)
    (htable : ∀ W (triple : KeyTriple Rate Capacity), triple.1 block₀ = v →
      overwriteKeys (hardwiredView W table') triple = overwriteKeys (hardwiredView W table) triple)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (hport : KeyFree Rate Capacity Memory block₀ port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    purifiedHardwiredKraus Rate Capacity table' memory₀ port r *
        ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).In port) _ ℂ) ⊗ₖ
          keyProj Rate Capacity Memory block₀ v) =
      ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).Out port) _ ℂ) ⊗ₖ
          keyProj Rate Capacity Memory block₀ v) *
        purifiedHardwiredKraus Rate Capacity table memory₀ port r := by
  rcases port with (port | port) | port
  · cases port with
    | capacityKeyIn =>
      exact tableOracle_mul_one_kronecker_diagonal_of_read_eq _ fun p hp ↦
        congrArg Prod.fst (htable p.2.1 p.1 (eq_of_keyProj_diagonal_ne_zero hp))
    | capacityKeyOut =>
      exact tableOracle_mul_one_kronecker_diagonal_of_read_eq _ fun p hp ↦
        congrArg (fun t : KeyTriple Rate Capacity ↦ t.2.1)
          (htable p.2.1 p.1 (eq_of_keyProj_diagonal_ne_zero hp))
    | rateKey =>
      exact tableOracle_mul_one_kronecker_diagonal_of_read_eq _ fun p hp ↦
        congrArg (fun t : KeyTriple Rate Capacity ↦ t.2.2)
          (htable p.2.1 p.1 (eq_of_keyProj_diagonal_ne_zero hp))
  · exact purifiedHardwiredReadKraus_mul_one_kronecker_keyProj table table' block₀ v htable port r
  · exact purifiedProgramKraus_mul_one_kronecker_keyProj block₀ v port hport r

/-- The read ports over a table covering `block₀` commute with the swap of two values of the key
at `block₀`. -/
theorem purifiedHardwiredReadKraus_mul_one_kronecker_keySwap (table : HardwiredCells Rate Capacity)
    {block₀ : Rate} (hsome : table.1 block₀ ≠ none) (v ω : Capacity)
    (port : ReadPort Rate Capacity Memory) (r : port.Result) :
    purifiedHardwiredReadKraus table port r *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ keySwap Rate Capacity Memory block₀ v ω) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ keySwap Rate Capacity Memory block₀ v ω) *
        purifiedHardwiredReadKraus table port r := by
  cases port with
  | readCapacityKeyIn block update =>
    simp only [purifiedHardwiredReadKraus, keySwap_eq_kronecker, ← mul_kronecker_mul,
      Matrix.mul_one]
    exact congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun b ↦
      keyProjector_hardwiredView_mul_basisMatrix_swapTriple table hsome v ω b.1 _ _)
  | readCapacityKeyOut rateMid update =>
    simp only [purifiedHardwiredReadKraus, keySwap_eq_kronecker, ← mul_kronecker_mul,
      Matrix.mul_one]
    exact congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun b ↦
      keyProjector_hardwiredView_mul_basisMatrix_swapTriple table hsome v ω b.1 _ _)
  | readRateKey capacity update =>
    simp only [purifiedHardwiredReadKraus, keySwap_eq_kronecker, ← mul_kronecker_mul,
      Matrix.mul_one]
    exact congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun b ↦
      keyProjector_hardwiredView_mul_basisMatrix_swapTriple table hsome v ω b.1 _ _)

/-- The program ports free of the key commute with the swap of two values of the key at
`block₀`. -/
theorem purifiedProgramKraus_mul_one_kronecker_keySwap (block₀ : Rate) (v ω : Capacity)
    (port : ProgramPort Rate Capacity) (hport : KeyFree Rate Capacity Memory block₀ (.inr port))
    (r : port.Result) :
    purifiedProgramKraus (Memory := Memory) port r *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ keySwap Rate Capacity Memory block₀ v ω) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ keySwap Rate Capacity Memory block₀ v ω) *
        purifiedProgramKraus (Memory := Memory) port r := by
  cases port with
  | programCapacityKeyIn block value =>
    simp only [purifiedProgramKraus, keySwap_eq_kronecker, ← mul_kronecker_mul, Matrix.mul_one]
    exact congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun _ ↦
      keyDiscard_capacityKeyIn_mul_basisMatrix_swapTriple block₀ v ω hport _)
  | programCapacityKeyOut rateMid value =>
    simp only [purifiedProgramKraus, keySwap_eq_kronecker, ← mul_kronecker_mul, Matrix.mul_one]
    exact congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun _ ↦
      keyDiscard_capacityKeyOut_mul_basisMatrix_swapTriple block₀ v ω rateMid _)
  | programRateKey capacity value =>
    simp only [purifiedProgramKraus, keySwap_eq_kronecker, ← mul_kronecker_mul, Matrix.mul_one]
    exact congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun _ ↦
      keyDiscard_rateKey_mul_basisMatrix_swapTriple block₀ v ω capacity _)

/-- **The swap of two values of the key at `block₀` commutes with the Kraus operators** of the
purified hardwired runtime at a table covering `block₀`, on every port free of the key. -/
theorem purifiedHardwiredKraus_mul_one_kronecker_keySwap (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) {block₀ : Rate} (hsome : table.1 block₀ ≠ none) (v ω : Capacity)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (hport : KeyFree Rate Capacity Memory block₀ port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    purifiedHardwiredKraus Rate Capacity table memory₀ port r *
        ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).In port) _ ℂ) ⊗ₖ
          keySwap Rate Capacity Memory block₀ v ω) =
      ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).Out port) _ ℂ) ⊗ₖ
          keySwap Rate Capacity Memory block₀ v ω) *
        purifiedHardwiredKraus Rate Capacity table memory₀ port r := by
  rcases port with (port | port) | port
  · cases port with
    | capacityKeyIn =>
      exact tableOracle_mul_one_kronecker_basisMatrix fun p ↦
        congrArg Prod.fst (overwriteKeys_hardwiredView_swapTriple table hsome v ω p.2.1 p.1)
    | capacityKeyOut =>
      exact tableOracle_mul_one_kronecker_basisMatrix fun p ↦
        congrArg (fun t : KeyTriple Rate Capacity ↦ t.2.1)
          (overwriteKeys_hardwiredView_swapTriple table hsome v ω p.2.1 p.1)
    | rateKey =>
      exact tableOracle_mul_one_kronecker_basisMatrix fun p ↦
        congrArg (fun t : KeyTriple Rate Capacity ↦ t.2.2)
          (overwriteKeys_hardwiredView_swapTriple table hsome v ω p.2.1 p.1)
  · exact purifiedHardwiredReadKraus_mul_one_kronecker_keySwap table hsome v ω port r
  · exact purifiedProgramKraus_mul_one_kronecker_keySwap block₀ v ω port hport r

end kraus

/-! ## The restricted runtimes and the averaging chain -/

section chain

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

variable (Rate Capacity Memory) in
/-- **The purified hardwired runtime started with the key at `block₀` restricted to `v`.** -/
@[reducible]
noncomputable def purifiedRestrictedRuntime (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (block₀ : Rate) (v : Capacity) :
    QuantumRuntime (hardwiredSpec Rate Capacity Memory) where
  D := QReg.of (PurifiedRegister Rate Capacity Memory)
  init := restrictedInit Rate Capacity Memory block₀ v memory₀
  step := (purifiedHardwiredRuntime Rate Capacity table memory₀).step

theorem purifiedRestrictedRuntime_branch (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (block₀ : Rate) (v : Capacity)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    ((purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ v).step port).branch r =
      MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table memory₀ port r) :=
  purifiedHardwiredRuntime_branch table memory₀ port r

/-- The projector on the key `v` at `block₀` intertwines the steps of the purified hardwired
runtime at `table` with those of the restricted runtime at `table'`. -/
theorem purifiedRestricted_step_keyProj (table table' : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (block₀ : Rate) (v : Capacity)
    (htable : ∀ W (triple : KeyTriple Rate Capacity), triple.1 block₀ = v →
      overwriteKeys (hardwiredView W table') triple = overwriteKeys (hardwiredView W table) triple)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (hport : KeyFree Rate Capacity Memory block₀ port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    ((purifiedRestrictedRuntime Rate Capacity Memory table' memory₀ block₀ v).step port).branch r
        ∘ₗ (MatrixMap.conj (keyProj Rate Capacity Memory block₀ v)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).In port) =
      (MatrixMap.conj (keyProj Rate Capacity Memory block₀ v)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).Out port) ∘ₗ
        ((purifiedHardwiredRuntime Rate Capacity table memory₀).step port).branch r := by
  rw [purifiedRestrictedRuntime_branch, purifiedHardwiredRuntime_branch]
  simp only [MatrixMap.amplifyLeft_conj]
  rw [← MatrixMap.conj_mul, ← MatrixMap.conj_mul,
    purifiedHardwiredKraus_mul_one_kronecker_keyProj table table' memory₀ block₀ v htable port
      hport r]

/-- The swap of the values `v` and `ω` of the key at `block₀` intertwines the steps of the
restricted runtimes at a table covering `block₀`. -/
theorem purifiedRestricted_step_keySwap (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    {block₀ : Rate} (hsome : table.1 block₀ ≠ none) (v ω : Capacity)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (hport : KeyFree Rate Capacity Memory block₀ port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    ((purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ v).step port).branch r
        ∘ₗ (MatrixMap.conj (keySwap Rate Capacity Memory block₀ v ω)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).In port) =
      (MatrixMap.conj (keySwap Rate Capacity Memory block₀ v ω)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).Out port) ∘ₗ
        ((purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ ω).step port).branch
          r := by
  rw [purifiedRestrictedRuntime_branch]
  simp only [MatrixMap.amplifyLeft_conj]
  rw [← MatrixMap.conj_mul, ← MatrixMap.conj_mul,
    purifiedHardwiredKraus_mul_one_kronecker_keySwap table memory₀ hsome v ω port hport r]

theorem sum_conjTranspose_keySwap_mul_self (block₀ : Rate) (v ω : Capacity) :
    ∑ _ : Unit, (keySwap Rate Capacity Memory block₀ v ω)ᴴ * keySwap Rate Capacity Memory block₀ v ω
      = 1 := by
  simp [conjTranspose_keySwap_mul_self]

theorem natCast_card_capacity_ne_zero : (Fintype.card Capacity : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem coe_inv_card_capacity :
    (((Fintype.card Capacity : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = (Fintype.card Capacity : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-! ### Laws -/

/-- **Rows K1 and K3.** The law against the purified hardwired runtime at `table` is the uniform
mixture over `v` of the laws against the restricted runtimes at `table' v`, for programs free of
the key at `block₀`, when keys with the value `v` at `block₀` read alike over `table' v` and
`table`. -/
theorem evalDistMap_purifiedHardwired_eq_sum_restricted {γ : Type*} [MeasurableSpace γ]
    (table : HardwiredCells Rate Capacity) (table' : Capacity → HardwiredCells Rate Capacity)
    (memory₀ : Memory) (block₀ : Rate)
    (htable : ∀ v W (triple : KeyTriple Rate Capacity), triple.1 block₀ = v →
      overwriteKeys (hardwiredView W (table' v)) triple =
        overwriteKeys (hardwiredView W table) triple)
    (I : L.Interp) (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block₀) x) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    (purifiedHardwiredRuntime Rate Capacity table memory₀).evalDistMap I x ρ f =
      ∑ v, (Fintype.card Capacity : ℝ≥0∞)⁻¹ •
        (purifiedRestrictedRuntime Rate Capacity Memory (table' v) memory₀ block₀ v).evalDistMap
          I x ρ f := by
  refine (evalDistMap_eq_sum_of_rows_of_callsOnly I
    (purifiedHardwiredRuntime Rate Capacity table memory₀)
    (fun v ↦ purifiedRestrictedRuntime Rate Capacity Memory (table' v) memory₀ block₀ v)
    (fun v ↦ keyProj Rate Capacity Memory block₀ v) (fun _ ↦ (Fintype.card Capacity : ℝ≥0)⁻¹)
    (sum_conjTranspose_keyProj_mul_self block₀) (KeyFree Rate Capacity Memory block₀)
    (fun v port hport r ↦
      purifiedRestricted_step_keyProj table (table' v) memory₀ block₀ v (htable v) port hport r)
    (fun v ↦ conj_keyProj_init table memory₀ block₀ v) x hx ρ f).trans ?_
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [coe_inv_card_capacity]

/-- **Row K2.** At a table covering `block₀`, the laws against the restricted runtimes do not
depend on the restriction, for programs free of the key at `block₀`. -/
theorem evalDistMap_purifiedRestricted_swap {γ : Type*} [MeasurableSpace γ]
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory) {block₀ : Rate}
    (hsome : table.1 block₀ ≠ none) (v ω : Capacity) (I : L.Interp)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block₀) x) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    (purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ ω).evalDistMap I x ρ f =
      (purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ v).evalDistMap
        I x ρ f := by
  have h := evalDistMap_eq_sum_of_rows_of_callsOnly I
    (purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ ω)
    (fun _ : Unit ↦ purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ v)
    (fun _ ↦ keySwap Rate Capacity Memory block₀ v ω) (fun _ ↦ 1)
    (sum_conjTranspose_keySwap_mul_self block₀ v ω) (KeyFree Rate Capacity Memory block₀)
    (fun _ port hport r ↦ purifiedRestricted_step_keySwap table memory₀ hsome v ω port hport r)
    (fun _ ↦ conj_keySwap_restrictedInit block₀ v ω memory₀) x hx ρ f
  simpa using h

/-- At a table covering `block₀`, the law against the purified hardwired runtime is the law
against the restricted runtime at any value. -/
theorem evalDistMap_purifiedHardwired_eq_restricted {γ : Type*} [MeasurableSpace γ]
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory) {block₀ : Rate}
    (hsome : table.1 block₀ ≠ none) (v : Capacity) (I : L.Interp)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block₀) x) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    (purifiedHardwiredRuntime Rate Capacity table memory₀).evalDistMap I x ρ f =
      (purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ v).evalDistMap
        I x ρ f := by
  rw [evalDistMap_purifiedHardwired_eq_sum_restricted table (fun _ ↦ table) memory₀ block₀
    (fun _ _ _ _ ↦ rfl) I x hx ρ f]
  rw [Finset.sum_congr rfl fun ω _ ↦ by
    rw [evalDistMap_purifiedRestricted_swap table memory₀ hsome v ω I x hx ρ f]]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
    ENNReal.mul_inv_cancel natCast_card_capacity_ne_zero (ENNReal.natCast_ne_top _), one_smul]

/-- **A cell hardwired to a value summed uniformly is a random cell**, in law: summed over `v`,
the laws against the purified hardwired runtimes at the table with the `capacityKeyIn` cell
`block₀` set to `v` are `|Capacity|` times the law at the table leaving `block₀` free, for
programs free of the key at `block₀`. -/
theorem sum_evalDistMap_purifiedHardwired_setCell {γ : Type*} [MeasurableSpace γ]
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory) {block₀ : Rate}
    (hnone : table.1 block₀ = none) (I : L.Interp)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block₀) x) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    ∑ v, (purifiedHardwiredRuntime Rate Capacity
        (table.setCell (.capacityKeyIn block₀) (some v)) memory₀).evalDistMap I x ρ f =
      (Fintype.card Capacity : ℝ≥0∞) •
        (purifiedHardwiredRuntime Rate Capacity table memory₀).evalDistMap I x ρ f := by
  rw [Finset.sum_congr rfl fun v _ ↦ evalDistMap_purifiedHardwired_eq_restricted _ memory₀
    (setCell_capacityKeyIn_ne_none table block₀ v) v I x hx ρ f]
  rw [evalDistMap_purifiedHardwired_eq_sum_restricted table
    (fun v ↦ table.setCell (.capacityKeyIn block₀) (some v)) memory₀ block₀
    (fun v W triple hv ↦ overwriteKeys_hardwiredView_setCell table hnone v W hv) I x hx ρ f,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [smul_smul, ENNReal.mul_inv_cancel natCast_card_capacity_ne_zero (ENNReal.natCast_ne_top _),
    one_smul]

/-- **A cell hardwired to a value summed uniformly is a random cell**, in law, for the table
runtimes. -/
theorem sum_evalDistMap_tableRuntime_setCell {γ : Type*} [MeasurableSpace γ]
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory) {block₀ : Rate}
    (hnone : table.1 block₀ = none) (I : L.Interp)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block₀) x) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    ∑ v, (tableRuntime Rate Capacity
        (table.setCell (.capacityKeyIn block₀) (some v)) memory₀).evalDistMap I x ρ f =
      (Fintype.card Capacity : ℝ≥0∞) •
        (tableRuntime Rate Capacity table memory₀).evalDistMap I x ρ f := by
  simp only [evalDistMap_tableRuntime_eq_purifiedHardwired]
  exact sum_evalDistMap_purifiedHardwired_setCell table memory₀ hnone I x hx ρ f

/-! ### Query weights -/

/-- A weight on the inputs of the purified hardwired runtime **blind to the key at `block₀`**: it
is resolved by the projectors on the values of that key (on positive semidefinite inputs), and
invariant under their swaps. -/
structure BlindTo (block₀ : Rate)
    (w : ∀ i, Matrix ((hardwiredSpec Rate Capacity Memory).In i ×
        QReg.of (PurifiedRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In i ×
        QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ → ℝ≥0∞) : Prop where
  proj : ∀ i σ, σ.PosSemidef → w i σ = ∑ v, w i
    ((MatrixMap.conj (keyProj Rate Capacity Memory block₀ v)).amplifyLeft
      ((hardwiredSpec Rate Capacity Memory).In i) σ)
  swap : ∀ (v ω : Capacity) i σ, w i
    ((MatrixMap.conj (keySwap Rate Capacity Memory block₀ v ω)).amplifyLeft
      ((hardwiredSpec Rate Capacity Memory).In i) σ) = w i σ

variable (w : ∀ i, Matrix ((hardwiredSpec Rate Capacity Memory).In i ×
    QReg.of (PurifiedRegister Rate Capacity Memory))
  ((hardwiredSpec Rate Capacity Memory).In i × QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ
    → ℝ≥0∞)

/-- **Rows K1 and K3**, for the query weights. -/
theorem queryWeight_purifiedHardwired_eq_sum_restricted
    (table : HardwiredCells Rate Capacity) (table' : Capacity → HardwiredCells Rate Capacity)
    (memory₀ : Memory) {block₀ : Rate}
    (htable : ∀ v W (triple : KeyTriple Rate Capacity), triple.1 block₀ = v →
      overwriteKeys (hardwiredView W (table' v)) triple =
        overwriteKeys (hardwiredView W table) triple)
    (hw : BlindTo block₀ w) (hsmul : ∀ i (c : ℝ≥0) σ, w i (((c : ℝ) : ℂ) • σ) = c * w i σ)
    (I : L.Interp)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block₀) x) (ρ : SubState A) (j : ℕ) :
    (purifiedHardwiredRuntime Rate Capacity table memory₀).queryWeight I w x
        (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix) j =
      ∑ v, (Fintype.card Capacity : ℝ≥0∞)⁻¹ *
        (purifiedRestrictedRuntime Rate Capacity Memory (table' v) memory₀ block₀ v).queryWeight
          I w x (ρ.matrix ⊗ₖ (purifiedRestrictedRuntime Rate Capacity Memory (table' v) memory₀
            block₀ v).init.matrix) j := by
  refine (queryWeight_eq_sum_of_rows_of_callsOnly I
    (purifiedHardwiredRuntime Rate Capacity table memory₀)
    (fun v ↦ purifiedRestrictedRuntime Rate Capacity Memory (table' v) memory₀ block₀ v)
    (fun v ↦ keyProj Rate Capacity Memory block₀ v) (fun _ ↦ (Fintype.card Capacity : ℝ≥0)⁻¹)
    (KeyFree Rate Capacity Memory block₀)
    (fun v port hport r ↦
      purifiedRestricted_step_keyProj table (table' v) memory₀ block₀ v (htable v) port hport r)
    (fun v ↦ conj_keyProj_init table memory₀ block₀ v) w (fun _ ↦ w) hw.proj (fun _ ↦ hsmul)
    x hx ρ j).trans ?_
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [coe_inv_card_capacity]

/-- **Row K2**, for the query weights. -/
theorem queryWeight_purifiedRestricted_swap (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) {block₀ : Rate} (hsome : table.1 block₀ ≠ none) (v ω : Capacity)
    (hw : BlindTo block₀ w) (hsmul : ∀ i (c : ℝ≥0) σ, w i (((c : ℝ) : ℂ) • σ) = c * w i σ)
    (I : L.Interp)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block₀) x) (ρ : SubState A) (j : ℕ) :
    (purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ ω).queryWeight I w x
        (ρ.matrix ⊗ₖ
          (purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ ω).init.matrix) j =
      (purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ v).queryWeight I w x
        (ρ.matrix ⊗ₖ
          (purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ v).init.matrix)
        j := by
  have h := queryWeight_eq_sum_of_rows_of_callsOnly I
    (purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ ω)
    (fun _ : Unit ↦ purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ v)
    (fun _ ↦ keySwap Rate Capacity Memory block₀ v ω) (fun _ ↦ 1)
    (KeyFree Rate Capacity Memory block₀)
    (fun _ port hport r ↦ purifiedRestricted_step_keySwap table memory₀ hsome v ω port hport r)
    (fun _ ↦ conj_keySwap_restrictedInit block₀ v ω memory₀) w (fun _ ↦ w)
    (fun i σ _ ↦ by simp [hw.swap v ω i σ]) (fun _ ↦ hsmul) x hx ρ j
  simpa using h

/-- At a table covering `block₀`, the query weights against the purified hardwired runtime are
those against the restricted runtime at any value. -/
theorem queryWeight_purifiedHardwired_eq_restricted (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) {block₀ : Rate} (hsome : table.1 block₀ ≠ none) (v : Capacity)
    (hw : BlindTo block₀ w) (hsmul : ∀ i (c : ℝ≥0) σ, w i (((c : ℝ) : ℂ) • σ) = c * w i σ)
    (I : L.Interp)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block₀) x) (ρ : SubState A) (j : ℕ) :
    (purifiedHardwiredRuntime Rate Capacity table memory₀).queryWeight I w x
        (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix) j =
      (purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ v).queryWeight I w x
        (ρ.matrix ⊗ₖ
          (purifiedRestrictedRuntime Rate Capacity Memory table memory₀ block₀ v).init.matrix)
        j := by
  rw [queryWeight_purifiedHardwired_eq_sum_restricted w table (fun _ ↦ table) memory₀
    (fun _ _ _ _ ↦ rfl) hw hsmul I x hx ρ j]
  rw [Finset.sum_congr rfl fun ω _ ↦ by
    rw [queryWeight_purifiedRestricted_swap w table memory₀ hsome v ω hw hsmul I x hx ρ j]]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel natCast_card_capacity_ne_zero (ENNReal.natCast_ne_top _), one_mul]

/-- **A cell hardwired to a value summed uniformly is a random cell**, in the query weights. -/
theorem sum_queryWeight_purifiedHardwired_setCell (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) {block₀ : Rate} (hnone : table.1 block₀ = none) (hw : BlindTo block₀ w)
    (hsmul : ∀ i (c : ℝ≥0) σ, w i (((c : ℝ) : ℂ) • σ) = c * w i σ)
    (I : L.Interp) (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block₀) x) (ρ : SubState A) (j : ℕ) :
    ∑ v, (purifiedHardwiredRuntime Rate Capacity
        (table.setCell (.capacityKeyIn block₀) (some v)) memory₀).queryWeight I w x
        (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity
          (table.setCell (.capacityKeyIn block₀) (some v)) memory₀).init.matrix) j =
      (Fintype.card Capacity : ℝ≥0∞) *
        (purifiedHardwiredRuntime Rate Capacity table memory₀).queryWeight I w x
          (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix) j := by
  rw [Finset.sum_congr rfl fun v _ ↦ queryWeight_purifiedHardwired_eq_restricted w _ memory₀
    (setCell_capacityKeyIn_ne_none table block₀ v) v hw hsmul I x hx ρ j]
  rw [queryWeight_purifiedHardwired_eq_sum_restricted w table
    (fun v ↦ table.setCell (.capacityKeyIn block₀) (some v)) memory₀
    (fun v W triple hv ↦ overwriteKeys_hardwiredView_setCell table hnone v W hv) hw hsmul I x hx
    ρ j,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← mul_assoc, ENNReal.mul_inv_cancel natCast_card_capacity_ne_zero
    (ENNReal.natCast_ne_top _), one_mul]

/-- **A cell hardwired to a value summed uniformly is a random cell**, in the query weights of
the table runtimes: for a weight on the inputs of the table runtime blind, through tabulating, to
the key at `block₀`. -/
theorem sum_queryWeight_tableRuntime_setCell (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) {block₀ : Rate} (hnone : table.1 block₀ = none)
    (w : ∀ i, Matrix ((hardwiredSpec Rate Capacity Memory).In i ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In i ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ → ℝ≥0∞)
    (hsmul : ∀ i (c : ℝ≥0) σ, w i (((c : ℝ) : ℂ) • σ) = c * w i σ)
    (hw : BlindTo block₀ fun i σ ↦ w i
      ((MatrixMap.conj (tabulateBeside Rate Capacity Memory)).amplifyLeft
        ((hardwiredSpec Rate Capacity Memory).In i) σ))
    (I : L.Interp) (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block₀) x) (ρ : SubState A) (j : ℕ) :
    ∑ v, (tableRuntime Rate Capacity
        (table.setCell (.capacityKeyIn block₀) (some v)) memory₀).queryWeight I w x
        (ρ.matrix ⊗ₖ (tableRuntime Rate Capacity
          (table.setCell (.capacityKeyIn block₀) (some v)) memory₀).init.matrix) j =
      (Fintype.card Capacity : ℝ≥0∞) *
        (tableRuntime Rate Capacity table memory₀).queryWeight I w x
          (ρ.matrix ⊗ₖ (tableRuntime Rate Capacity table memory₀).init.matrix) j := by
  rw [Finset.sum_congr rfl fun v _ ↦
    queryWeight_tableRuntime_eq_purifiedHardwired _ memory₀ I w hsmul x ρ j,
    queryWeight_tableRuntime_eq_purifiedHardwired table memory₀ I w hsmul x ρ j]
  exact sum_queryWeight_purifiedHardwired_setCell _ table memory₀ hnone hw
    (fun i c σ ↦ by simp only [map_smul, hsmul]) I x hx ρ j

end chain

end leanSphincs.Quantum
