module

public import Quantum.PurifiedHardwired

@[expose] public section

/-!
# Reading a key the state does not depend on

Slice S5 of `quantum-security/qrpm-design.md` (§3.5), route (a) of
`quantum-security/OPEN-DECISIONS.md` §2, step 2 of the custom argument for the digest hop (h1):
on a state that does not depend on the key of a cell, reading the cell and then programming it
with the value read is programming it with a fresh uniform value.

In the purified runtime a program call of a cell discards its key (`discardKey`): summed over
the discard's outcomes, the key is traced out and replaced by the uniform superposition, the
*reset* of the key. A read of the cell projects the key on the value read. The algebra is one
identity of the one-cell operators: a discard, the projector on a value, and a discard again is
the second discard times a scalar (`discardKey_mul_valueProj_mul_discardKey`), whose squares sum
to `1 / |Value|` over the first discard's outcomes (`sum_star_mul_discardCoeff`). So on a reset
state, the projection on a value followed by a reset is `1 / |Value|` times the state
(`keyReset_proj_keyReset`): the value read is uniform and the state after the reset does not
depend on it, which is what programming a fresh uniform value gives. Two discards in a row are
the second times a scalar whose squares sum to one (`discardKey_mul_discardKey`,
`sum_star_mul_discardSum`), so the reset is idempotent (`keyReset_keyReset`) and fixes a discarded
key (`keyReset_conj_discardKey`).

The identity is stated for any embedding `E` of the one-cell operators into a register that
respects products and scalars, so that it applies at a key cell of the key triple
(`piKron` of `Pi.mulSingle`, beside the other keys and the classical register).

At a key cell the embedding is `keyCellOp`: the discard of the cell is the embedded discard
(`keyDiscard_eq_keyCellOp`), and the read of a cell the table does not hardwire projects the key on
the embedded projector (`keyProjector_eq_keyCellOp`).

**Status.** The one-cell identity and its embedding at the key cells; the read and program steps
of the runtime around it, and the rest of the argument, are later parts.
-/

open Matrix Finset
open scoped Kronecker

namespace leanSphincs.Quantum

open _root_.Quantum

section oneCell

variable {Value : Type} [Fintype Value] [DecidableEq Value] [Nonempty Value]

variable (Value) in
/-- The projector on one value of a cell. -/
def valueProj (o : Value) : Matrix Value Value ℂ :=
  Matrix.of fun y y' ↦ if y = o ∧ y' = o then 1 else 0

/-- The coefficient of a discard at a value: its entries in the value's column. -/
noncomputable def discardCoeff (outcome : Option Value) (o : Value) : ℂ :=
  cellAmp Value * cellCompress Value outcome (some o)

/-- **A discard, the projector on a value, and a discard** is the second discard times the
first discard's coefficient at the value. -/
theorem discardKey_mul_valueProj_mul_discardKey (outcome outcome' : Option Value) (o : Value) :
    discardKey Value outcome * valueProj Value o * discardKey Value outcome' =
      discardCoeff outcome o • discardKey Value outcome' := by
  ext x z
  simp only [Matrix.mul_apply, valueProj, discardKey, of_apply, Matrix.smul_apply, smul_eq_mul,
    discardCoeff]
  rw [Finset.sum_eq_single o]
  · rw [Finset.sum_eq_single o]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  · intro w _ hw
    rw [Finset.sum_eq_zero]
    · simp
    · intro y _
      simp [hw]
  · simp

/-- **The discard coefficients at a value have squares summing to `1 / |Value|`.** -/
theorem sum_star_mul_discardCoeff (o : Value) :
    ∑ outcome : Option Value, star (discardCoeff outcome o) * discardCoeff outcome o =
      (Fintype.card Value : ℂ)⁻¹ := by
  have h := congrFun (congrFun (sum_conjTranspose_discardKey_mul_self (Value := Value)) o) o
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, discardKey, of_apply,
    Matrix.one_apply_eq] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← Finset.mul_sum] at h
  simp only [discardCoeff]
  exact eq_inv_of_mul_eq_one_right h

/-- The projectors on the values sum to the identity. -/
theorem sum_valueProj : ∑ o : Value, valueProj Value o = 1 := by
  ext y y'
  simp only [Matrix.sum_apply, valueProj, of_apply, Matrix.one_apply]
  by_cases h : y = y'
  · subst h
    simp
  · rw [Finset.sum_eq_zero fun o _ ↦ ite_eq_right_iff.2 fun ho ↦
      absurd (ho.1.trans ho.2.symm) h]
    simp [h]

/-- The sum of the coefficients of a discard: its entries summed over a row. -/
noncomputable def discardSum (outcome : Option Value) : ℂ :=
  ∑ o, discardCoeff outcome o

/-- **Two discards in a row** are the second times the first's sum of coefficients. -/
theorem discardKey_mul_discardKey (outcome outcome' : Option Value) :
    discardKey Value outcome * discardKey Value outcome' =
      discardSum outcome • discardKey Value outcome' := by
  have h : discardKey Value outcome * discardKey Value outcome' =
      ∑ o, discardKey Value outcome * valueProj Value o * discardKey Value outcome' := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_valueProj, Matrix.mul_one]
  rw [h]
  simp only [discardKey_mul_valueProj_mul_discardKey, discardSum, Finset.sum_smul]

/-- The discard coefficients at two values are orthogonal over the outcomes. -/
theorem sum_star_mul_discardCoeff_of_ne {o o' : Value} (hne : o ≠ o') :
    ∑ outcome : Option Value, star (discardCoeff outcome o) * discardCoeff outcome o' = 0 := by
  have h := congrFun (congrFun (sum_conjTranspose_discardKey_mul_self (Value := Value)) o) o'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, discardKey, of_apply,
    Matrix.one_apply_ne hne] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← Finset.mul_sum] at h
  simp only [discardCoeff]
  exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- **The sums of the discard coefficients have squares summing to one.** -/
theorem sum_star_mul_discardSum :
    ∑ outcome : Option Value, star (discardSum outcome) * discardSum outcome = 1 := by
  simp only [discardSum, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm]
  rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_eq_single y
    (fun i _ hi ↦ sum_star_mul_discardCoeff_of_ne hi) (by simp)]
  simp only [sum_star_mul_discardCoeff, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

end oneCell

/-! ## The identity in a register -/

section embedded

variable {Value : Type} [Fintype Value] [DecidableEq Value] [Nonempty Value]
  {M : Type} [Fintype M] [DecidableEq M]

/-- **The reset of a key** through an embedding of the one-cell operators: the sum over the
discard's outcomes of the conjugation by the embedded discard. -/
noncomputable def keyReset (E : Matrix Value Value ℂ → Matrix M M ℂ) (Y : Matrix M M ℂ) :
    Matrix M M ℂ :=
  ∑ outcome : Option Value, E (discardKey Value outcome) * Y * (E (discardKey Value outcome))ᴴ

/-- **On a reset state, projecting the key on a value and resetting is `1 / |Value|` times the
state.** For an embedding `E` of the one-cell operators respecting products and scalars. -/
theorem keyReset_proj_keyReset (E : Matrix Value Value ℂ → Matrix M M ℂ)
    (hmul : ∀ A B, E (A * B) = E A * E B)
    (hsmul : ∀ (c : ℂ) A, E (c • A) = c • E A) (Y : Matrix M M ℂ) (o : Value) :
    keyReset E (E (valueProj Value o) * keyReset E Y * (E (valueProj Value o))ᴴ) =
      (Fintype.card Value : ℂ)⁻¹ • keyReset E Y := by
  have hterm : ∀ outcome outcome' : Option Value,
      E (discardKey Value outcome) * (E (valueProj Value o) * (E (discardKey Value outcome') * Y *
        (E (discardKey Value outcome'))ᴴ) * (E (valueProj Value o))ᴴ) *
        (E (discardKey Value outcome))ᴴ =
      (star (discardCoeff outcome o) * discardCoeff outcome o) •
        (E (discardKey Value outcome') * Y * (E (discardKey Value outcome'))ᴴ) := by
    intro outcome outcome'
    have hprod : E (discardKey Value outcome) * E (valueProj Value o) *
        E (discardKey Value outcome') =
        discardCoeff outcome o • E (discardKey Value outcome') := by
      rw [← hmul, ← hmul, discardKey_mul_valueProj_mul_discardKey, hsmul]
    have hprodH : (E (discardKey Value outcome'))ᴴ * (E (valueProj Value o))ᴴ *
        (E (discardKey Value outcome))ᴴ =
        star (discardCoeff outcome o) • (E (discardKey Value outcome'))ᴴ := by
      have h := congrArg conjTranspose hprod
      simpa only [conjTranspose_mul, conjTranspose_smul, Matrix.mul_assoc] using h
    calc E (discardKey Value outcome) * (E (valueProj Value o) * (E (discardKey Value outcome') *
          Y * (E (discardKey Value outcome'))ᴴ) * (E (valueProj Value o))ᴴ) *
          (E (discardKey Value outcome))ᴴ
        = (E (discardKey Value outcome) * E (valueProj Value o) *
            E (discardKey Value outcome')) * Y *
          ((E (discardKey Value outcome'))ᴴ * (E (valueProj Value o))ᴴ *
            (E (discardKey Value outcome))ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hprod, hprodH]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  unfold keyReset
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [hterm, ← Finset.sum_smul, sum_star_mul_discardCoeff, Finset.smul_sum]

/-- **Resetting a discarded key changes nothing.** -/
theorem keyReset_conj_discardKey (E : Matrix Value Value ℂ → Matrix M M ℂ)
    (hmul : ∀ A B, E (A * B) = E A * E B)
    (hsmul : ∀ (c : ℂ) A, E (c • A) = c • E A) (Y : Matrix M M ℂ) (outcome' : Option Value) :
    keyReset E (E (discardKey Value outcome') * Y * (E (discardKey Value outcome'))ᴴ) =
      E (discardKey Value outcome') * Y * (E (discardKey Value outcome'))ᴴ := by
  have hterm : ∀ outcome : Option Value,
      E (discardKey Value outcome) * (E (discardKey Value outcome') * Y *
        (E (discardKey Value outcome'))ᴴ) * (E (discardKey Value outcome))ᴴ =
      (star (discardSum outcome) * discardSum outcome) •
        (E (discardKey Value outcome') * Y * (E (discardKey Value outcome'))ᴴ) := by
    intro outcome
    have hprod : E (discardKey Value outcome) * E (discardKey Value outcome') =
        discardSum outcome • E (discardKey Value outcome') := by
      rw [← hmul, discardKey_mul_discardKey, hsmul]
    have hprodH : (E (discardKey Value outcome'))ᴴ * (E (discardKey Value outcome))ᴴ =
        star (discardSum outcome) • (E (discardKey Value outcome'))ᴴ := by
      have h := congrArg conjTranspose hprod
      simpa only [conjTranspose_mul, conjTranspose_smul] using h
    calc E (discardKey Value outcome) * (E (discardKey Value outcome') * Y *
          (E (discardKey Value outcome'))ᴴ) * (E (discardKey Value outcome))ᴴ
        = (E (discardKey Value outcome) * E (discardKey Value outcome')) * Y *
            ((E (discardKey Value outcome'))ᴴ * (E (discardKey Value outcome))ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hprod, hprodH]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
  unfold keyReset
  simp only [hterm, ← Finset.sum_smul, sum_star_mul_discardSum, one_smul]

/-- **The reset is idempotent.** -/
theorem keyReset_keyReset (E : Matrix Value Value ℂ → Matrix M M ℂ)
    (hmul : ∀ A B, E (A * B) = E A * E B)
    (hsmul : ∀ (c : ℂ) A, E (c • A) = c • E A) (Y : Matrix M M ℂ) :
    keyReset E (keyReset E Y) = keyReset E Y := by
  calc keyReset E (keyReset E Y)
      = ∑ outcome' : Option Value, keyReset E
          (E (discardKey Value outcome') * Y * (E (discardKey Value outcome'))ᴴ) := by
        unfold keyReset
        simp only [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_comm
    _ = keyReset E Y := by
        simp only [keyReset_conj_discardKey E hmul hsmul]
        rfl

/-- An embedding beside a second register respects products and scalars. -/
theorem kronecker_one_mul_hom {N : Type} [Fintype N] [DecidableEq N]
    (E : Matrix Value Value ℂ → Matrix M M ℂ) (hmul : ∀ A B, E (A * B) = E A * E B)
    (A B : Matrix Value Value ℂ) :
    E (A * B) ⊗ₖ (1 : Matrix N N ℂ) = (E A ⊗ₖ (1 : Matrix N N ℂ)) * (E B ⊗ₖ 1) := by
  rw [hmul, ← mul_kronecker_mul, Matrix.one_mul]

/-- An embedding beside a second register respects scalars. -/
theorem kronecker_one_smul_hom {N : Type} [Fintype N] [DecidableEq N]
    (E : Matrix Value Value ℂ → Matrix M M ℂ) (hsmul : ∀ (c : ℂ) A, E (c • A) = c • E A)
    (c : ℂ) (A : Matrix Value Value ℂ) :
    E (c • A) ⊗ₖ (1 : Matrix N N ℂ) = c • (E A ⊗ₖ (1 : Matrix N N ℂ)) := by
  rw [hsmul, Matrix.smul_kronecker]

end embedded

/-! ## The key cells of the key triple -/

section keyCell

variable {Value : Type} [Fintype Value] [DecidableEq Value]
  {Cell : Type} [Fintype Cell] [DecidableEq Cell]

theorem piKron_mulSingle_mul (cell : Cell) (A B : Matrix Value Value ℂ) :
    piKron (Pi.mulSingle cell (A * B)) =
      piKron (Pi.mulSingle cell A) * piKron (Pi.mulSingle cell B) := by
  rw [piKron_mul, Pi.mulSingle_mul]
  rfl

theorem piKron_mulSingle_smul (cell : Cell) (c : ℂ) (A : Matrix Value Value ℂ) :
    piKron (Pi.mulSingle cell (c • A)) = c • piKron (Pi.mulSingle cell A) := by
  ext g f
  simp only [piKron_mulSingle_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem piKron_mulSingle_conjTranspose (cell : Cell) (A : Matrix Value Value ℂ) :
    piKron (Pi.mulSingle cell Aᴴ) = (piKron (Pi.mulSingle cell A))ᴴ := by
  rw [conjTranspose_piKron]
  congr 1
  funext j
  by_cases h : j = cell
  · subst h
    simp
  · simp [Pi.mulSingle_eq_of_ne h]

variable [Nonempty Value] in
/-- The entries of the projector on a value at a cell of a function key. -/
theorem piKron_mulSingle_valueProj_apply (cell : Cell) (o : Value) (g f : Cell → Value) :
    piKron (Pi.mulSingle cell (valueProj Value o)) g f = if g = f ∧ g cell = o then 1 else 0 := by
  rw [piKron_mulSingle_apply]
  simp only [valueProj, of_apply]
  by_cases hgf : g = f
  · subst hgf
    simp
  · have : ¬ ((∀ j ≠ cell, g j = f j) ∧ g cell = f cell) := fun hc ↦
      hgf (funext fun j ↦ by
        by_cases hj : j = cell
        · subst hj
          exact hc.2
        · exact hc.1 j hj)
    by_cases hc : ∀ j ≠ cell, g j = f j
    · have hne : g cell ≠ f cell := fun he ↦ this ⟨hc, he⟩
      simp only [↓reduceIte, hgf, false_and]
      split_ifs with ho
      · exact absurd (ho.1.trans ho.2.symm) hne
      · rfl
    · simp [hc, hgf]

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

/-- **A one-cell operator at a key cell of the key triple**, beside the other keys. -/
def keyCellOp : (cell : SpongeCell Rate Capacity) → Matrix cell.Value cell.Value ℂ →
      Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ
  | .capacityKeyIn block, A =>
    piKron (Pi.mulSingle block A) ⊗ₖ
      (1 : Matrix ((Rate → Capacity) × (Capacity → Rate)) ((Rate → Capacity) × (Capacity → Rate)) ℂ)
  | .capacityKeyOut rateMid, A =>
    (1 : Matrix (Rate → Capacity) (Rate → Capacity) ℂ) ⊗ₖ
      (piKron (Pi.mulSingle rateMid A) ⊗ₖ (1 : Matrix (Capacity → Rate) (Capacity → Rate) ℂ))
  | .rateKey capacity, A =>
    (1 : Matrix (Rate → Capacity) (Rate → Capacity) ℂ) ⊗ₖ
      ((1 : Matrix (Rate → Capacity) (Rate → Capacity) ℂ) ⊗ₖ
        piKron (Pi.mulSingle capacity A))

theorem keyCellOp_mul (cell : SpongeCell Rate Capacity) (A B : Matrix cell.Value cell.Value ℂ) :
    keyCellOp cell (A * B) = keyCellOp cell A * keyCellOp cell B := by
  cases cell <;>
    simp only [keyCellOp, piKron_mulSingle_mul, ← mul_kronecker_mul, Matrix.one_mul]

theorem keyCellOp_smul (cell : SpongeCell Rate Capacity) (c : ℂ)
    (A : Matrix cell.Value cell.Value ℂ) :
    keyCellOp cell (c • A) = c • keyCellOp cell A := by
  cases cell <;>
    simp only [keyCellOp, piKron_mulSingle_smul, Matrix.smul_kronecker, Matrix.kronecker_smul]

theorem keyCellOp_conjTranspose (cell : SpongeCell Rate Capacity)
    (A : Matrix cell.Value cell.Value ℂ) :
    keyCellOp cell Aᴴ = (keyCellOp cell A)ᴴ := by
  cases cell <;>
    simp only [keyCellOp, piKron_mulSingle_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one]

variable [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- The discard of a key cell is the embedded discard. -/
theorem keyDiscard_eq_keyCellOp (cell : SpongeCell Rate Capacity) (outcome : Option cell.Value) :
    keyDiscard cell outcome = keyCellOp cell (discardKey cell.Value outcome) := by
  cases cell <;> rfl

/-- **The read of a key cell not hardwired by the table projects the key on the value read.** -/
theorem keyProjector_eq_keyCellOp (table : HardwiredCells Rate Capacity)
    (cell : SpongeCell Rate Capacity) (htable : table.cell cell = none) (o : cell.Value) :
    keyProjector table cell (some o) = keyCellOp cell (valueProj cell.Value o) := by
  ext ⟨g, h, k⟩ ⟨g', h', k'⟩
  rw [keyProjector, diagonal_apply]
  simp only [Option.some.injEq, overwriteKeys_at, htable, Option.getD_none]
  cases cell <;>
  · simp only [keyCellOp, kroneckerMap_apply, piKron_mulSingle_valueProj_apply, Matrix.one_apply,
      KeyTriple.at, Prod.mk.injEq]
    by_cases h1 : g = g' <;> by_cases h2 : h = h' <;> by_cases h3 : k = k' <;>
      simp [h1, h2, h3, eq_comm]

end keyCell

end leanSphincs.Quantum

end
