module

public import Quantum.ReadOnce

@[expose] public section

/-!
# Known programs of any cell

The cell-generic core of steps 1 and 2 of the custom argument for the digest hop (h1)
(`quantum-security/OPEN-DECISIONS.md` §2), in the purified hardwired runtime, for any key cell.

A known program at a cell (`knownProgramAt cell A w`) is a one-cell operator `A` on the key of the
cell beside the classical move setting the hardwired cell to `w` on the states in which it is
unset. It commutes with the Kraus operators of every port that does not program the cell, when
the table leaves the cell free and every value the program reaches is seen alike before and
after (`A u' u ≠ 0 → w.getD u' = u`; `purifiedHardwiredKraus_mul_one_kronecker_knownProgramAt`).
Three cases matter:

* `A = 1`, `w = none`: the projection on the states with the cell unset (`unsetProj`);
* `A` the projector on a value `v`, `w = none`: the state after a read of `v`;
* `A` a discard after the projector on `v`, `w = some v`: the program of `v` after a read of
  `v` (`sum_conjTranspose_knownProgramAt_mul_self`: a complete family on the previous case).

Status: no security theorem is proved here.
-/

open Matrix
open scoped Kronecker ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## The ports that do not program a cell -/

section cellFree

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

variable (Rate Capacity Memory) in
/-- The ports other than the programs of the cell `cell`. -/
def CellFree (cell : SpongeCell Rate Capacity) : (hardwiredSpec Rate Capacity Memory).Port → Prop
  | .inl _ => True
  | .inr (.programCapacityKeyIn block _) => cell ≠ .capacityKeyIn block
  | .inr (.programCapacityKeyOut rateMid _) => cell ≠ .capacityKeyOut rateMid
  | .inr (.programRateKey capacity _) => cell ≠ .rateKey capacity

instance {Memory : Type} (cell : SpongeCell Rate Capacity) :
    DecidablePred (CellFree Rate Capacity Memory cell)
  | .inl _ => inferInstanceAs (Decidable True)
  | .inr (.programCapacityKeyIn block _) =>
    inferInstanceAs (Decidable (cell ≠ .capacityKeyIn block))
  | .inr (.programCapacityKeyOut rateMid _) =>
    inferInstanceAs (Decidable (cell ≠ .capacityKeyOut rateMid))
  | .inr (.programRateKey capacity _) => inferInstanceAs (Decidable (cell ≠ .rateKey capacity))

variable (Memory) in
/-- The classical states in which the hardwired cells leave `cell` unset. -/
def IsUnset (cell : SpongeCell Rate Capacity) (b : FixedRegister Rate Capacity Memory) : Prop :=
  b.1.cell cell = none

instance {Memory : Type} (cell : SpongeCell Rate Capacity) :
    DecidablePred (IsUnset Memory cell) := fun b ↦
  inferInstanceAs (Decidable (b.1.cell cell = none))

variable (Memory) in
/-- The classical move setting the hardwired cell `cell` to `w`. -/
def setMove (cell : SpongeCell Rate Capacity) (w : Option cell.Value)
    (b : FixedRegister Rate Capacity Memory) : FixedRegister Rate Capacity Memory :=
  (b.1.setCell cell w, b.2)

theorem SpongeDatabaseRegister.setCell_comm (register : SpongeDatabaseRegister Rate Capacity)
    {cell cell' : SpongeCell Rate Capacity} (h : cell ≠ cell') (w : Option cell.Value)
    (w' : Option cell'.Value) :
    (register.setCell cell w).setCell cell' w' = (register.setCell cell' w').setCell cell w := by
  refine SpongeDatabaseRegister.ext_cell fun c ↦ ?_
  by_cases hc : c = cell
  · subst hc
    rw [SpongeDatabaseRegister.cell_setCell_of_ne _ h, SpongeDatabaseRegister.cell_setCell_self,
      SpongeDatabaseRegister.cell_setCell_self]
  · by_cases hc' : c = cell'
    · subst hc'
      rw [SpongeDatabaseRegister.cell_setCell_self, SpongeDatabaseRegister.cell_setCell_of_ne _ hc,
        SpongeDatabaseRegister.cell_setCell_self]
    · rw [SpongeDatabaseRegister.cell_setCell_of_ne _ hc',
        SpongeDatabaseRegister.cell_setCell_of_ne _ hc,
        SpongeDatabaseRegister.cell_setCell_of_ne _ hc,
        SpongeDatabaseRegister.cell_setCell_of_ne _ hc']

/-- **Setting a cell to a value seen alike hides nothing**: through the hardwired cells with the
cell `cell` set to `w`, keys agreeing off `cell` read as through the hardwired cells with `cell`
unset, when the table leaves `cell` free and the view at `cell` agrees. -/
theorem overwriteKeys_hardwiredView_setCell_eq (table : HardwiredCells Rate Capacity)
    {cell : SpongeCell Rate Capacity} (htable : table.cell cell = none)
    {W : HardwiredCells Rate Capacity} (hW : W.cell cell = none) (w : Option cell.Value)
    {t t' : KeyTriple Rate Capacity} (hagree : AgreeOff cell t' t)
    (hview : w.getD (t'.at cell) = t.at cell) :
    overwriteKeys (hardwiredView (W.setCell cell w) table) t' =
      overwriteKeys (hardwiredView W table) t := by
  refine KeyTriple.ext_at fun c ↦ ?_
  rw [overwriteKeys_at, overwriteKeys_at, hardwiredView_cell, hardwiredView_cell]
  by_cases hc : c = cell
  · subst hc
    rw [htable, SpongeDatabaseRegister.cell_setCell_self, hW, Option.or_none, Option.or_none]
    exact hview
  · rw [hagree c hc, SpongeDatabaseRegister.cell_setCell_of_ne _ hc]

end cellFree

/-! ## The known programs -/

section known

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

variable (Memory) in
/-- **The known program at a cell**: the one-cell operator `A` on the key of `cell`, beside the
classical move setting the hardwired cell `cell` to `w` on the states in which it is unset. -/
noncomputable def knownProgramAt (cell : SpongeCell Rate Capacity)
    (A : Matrix cell.Value cell.Value ℂ) (w : Option cell.Value) :
    Matrix (PurifiedRegister Rate Capacity Memory) (PurifiedRegister Rate Capacity Memory) ℂ :=
  keyCellOp cell A ⊗ₖ classicalMove (IsUnset Memory cell) (setMove Memory cell w)

theorem knownProgramAt_eq_classicalKraus (cell : SpongeCell Rate Capacity)
    (A : Matrix cell.Value cell.Value ℂ) (w : Option cell.Value) :
    knownProgramAt Memory cell A w =
      classicalKraus (IsUnset Memory cell) (setMove Memory cell w) fun _ ↦ keyCellOp cell A :=
  (classicalKraus_const _ _ _).symm

/-- With no value set, the classical move is the projection on the unset states. -/
theorem classicalMove_isUnset_setMove_none (cell : SpongeCell Rate Capacity) :
    classicalMove (IsUnset Memory cell) (setMove Memory cell none) = unsetProj cell := by
  ext b' b
  simp only [classicalMove, of_apply, unsetProj, diagonal_apply]
  by_cases hb : b.1.cell cell = none
  · have hset : setMove Memory cell none b = b := by
      rw [setMove, ← hb, SpongeDatabaseRegister.setCell_cell_self]
    have hb' : IsUnset Memory cell b := hb
    rw [hset]
    by_cases hbb : b' = b <;> simp [hb', hb, hbb]
  · have hb' : ¬ IsUnset Memory cell b := hb
    simp only [hb', false_and, ite_false]
    split_ifs with hbb hc
    · exact absurd (hbb ▸ hc) hb
    · rfl
    · rfl

theorem knownProgramAt_none (cell : SpongeCell Rate Capacity)
    (A : Matrix cell.Value cell.Value ℂ) :
    knownProgramAt Memory cell A none = keyCellOp cell A ⊗ₖ unsetProj cell := by
  rw [knownProgramAt, classicalMove_isUnset_setMove_none]

/-- The key views on both sides of a nonzero entry of a known program agree. -/
theorem overwriteKeys_eq_of_knownProgramAt_ne_zero (table : HardwiredCells Rate Capacity)
    {cell : SpongeCell Rate Capacity} (htable : table.cell cell = none)
    {A : Matrix cell.Value cell.Value ℂ} {w : Option cell.Value}
    (hA : ∀ u' u, A u' u ≠ 0 → w.getD u' = u) {p p' : PurifiedRegister Rate Capacity Memory}
    (h : knownProgramAt Memory cell A w p p' ≠ 0) :
    overwriteKeys (hardwiredView p.2.1 table) p.1 =
      overwriteKeys (hardwiredView p'.2.1 table) p'.1 := by
  rw [knownProgramAt, kroneckerMap_apply] at h
  have hK := left_ne_zero_of_mul h
  have hM := right_ne_zero_of_mul h
  simp only [classicalMove, of_apply] at hM
  obtain ⟨hunset, hmove⟩ : IsUnset Memory cell p'.2 ∧ p.2 = setMove Memory cell w p'.2 := by
    by_contra hc
    exact hM (ite_eq_right_iff.mpr fun h ↦ absurd h hc)
  rw [hmove]
  exact overwriteKeys_hardwiredView_setCell_eq table htable hunset w
    (agreeOff_of_keyCellOp_ne_zero hK) (hA _ _ (ne_zero_at_of_keyCellOp_ne_zero hK))

/-- A read beside a known program: the classical Kraus form of every read port. -/
theorem classicalKraus_read_mul_knownProgramAt (table : HardwiredCells Rate Capacity)
    {cell : SpongeCell Rate Capacity} (htable : table.cell cell = none)
    {A : Matrix cell.Value cell.Value ℂ} {w : Option cell.Value}
    (hA : ∀ u' u, A u' u ≠ 0 → w.getD u' = u) (cell' : SpongeCell Rate Capacity)
    (o : Option cell'.Value) (m : Memory) (move : Memory) :
    classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦ b.2 = m) (fun b ↦ (b.1, move))
        (fun b ↦ keyProjector (hardwiredView b.1 table) cell' o) *
        knownProgramAt Memory cell A w =
      knownProgramAt Memory cell A w *
        classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦ b.2 = m)
          (fun b ↦ (b.1, move)) (fun b ↦ keyProjector (hardwiredView b.1 table) cell' o) := by
  rw [knownProgramAt_eq_classicalKraus]
  refine classicalKraus_mul_comm _ _ _ _ _ _ (fun b ↦ and_comm) (fun b _ _ ↦ rfl)
    fun b hb _ ↦ ?_
  ext t' t
  rw [keyProjector, keyProjector, diagonal_mul, mul_diagonal]
  by_cases hX : keyCellOp cell A t' t = 0
  · simp [hX]
  · rw [show (setMove Memory cell w b).1 = b.1.setCell cell w from rfl,
      overwriteKeys_hardwiredView_setCell_eq table htable hb w (agreeOff_of_keyCellOp_ne_zero hX)
        (hA _ _ (ne_zero_at_of_keyCellOp_ne_zero hX)), mul_comm]

/-- A program of another cell beside a known program: the classical Kraus form of every program
port. -/
theorem classicalKraus_program_mul_knownProgramAt {cell cell' : SpongeCell Rate Capacity}
    (hne : cell ≠ cell') (A : Matrix cell.Value cell.Value ℂ) (w : Option cell.Value)
    (W : Option cell'.Value) (value : Option cell'.Value) (K : Matrix (KeyTriple Rate Capacity)
      (KeyTriple Rate Capacity) ℂ)
    (hK : K * keyCellOp cell A = keyCellOp cell A * K) :
    classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦ b.1.cell cell' = W)
        (setMove Memory cell' value) (fun _ ↦ K) * knownProgramAt Memory cell A w =
      knownProgramAt Memory cell A w *
        classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦ b.1.cell cell' = W)
          (setMove Memory cell' value) (fun _ ↦ K) := by
  rw [knownProgramAt_eq_classicalKraus]
  refine classicalKraus_mul_comm _ _ _ _ _ _ (fun b ↦ ?_) (fun b _ _ ↦ ?_) fun b _ _ ↦ hK
  · simp only [IsUnset, setMove, SpongeDatabaseRegister.cell_setCell_of_ne _ hne,
      SpongeDatabaseRegister.cell_setCell_of_ne _ hne.symm]
    exact and_comm
  · simp only [setMove]
    rw [SpongeDatabaseRegister.setCell_comm _ hne]

/-- **A known program commutes with the Kraus operators of the purified runtime** on every port
that does not program its cell, when the table leaves the cell free and the program sees every
value it reaches alike. -/
theorem purifiedHardwiredKraus_mul_one_kronecker_knownProgramAt
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory) {cell : SpongeCell Rate Capacity}
    (htable : table.cell cell = none) {A : Matrix cell.Value cell.Value ℂ}
    {w : Option cell.Value} (hA : ∀ u' u, A u' u ≠ 0 → w.getD u' = u)
    (i : (hardwiredSpec Rate Capacity Memory).Port) (hi : CellFree Rate Capacity Memory cell i)
    (r : (hardwiredSpec Rate Capacity Memory).Result i) :
    purifiedHardwiredKraus Rate Capacity table memory₀ i r *
        ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).In i) _ ℂ) ⊗ₖ
          knownProgramAt Memory cell A w) =
      ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).Out i) _ ℂ) ⊗ₖ
          knownProgramAt Memory cell A w) *
        purifiedHardwiredKraus Rate Capacity table memory₀ i r := by
  rcases i with (port | port) | port
  · cases port with
    | capacityKeyIn =>
      exact tableOracle_mul_one_kronecker _ _ fun p p' h ↦
        congrArg Prod.fst (overwriteKeys_eq_of_knownProgramAt_ne_zero table htable hA h)
    | capacityKeyOut =>
      exact tableOracle_mul_one_kronecker _ _ fun p p' h ↦
        congrArg (fun t : KeyTriple Rate Capacity ↦ t.2.1)
          (overwriteKeys_eq_of_knownProgramAt_ne_zero table htable hA h)
    | rateKey =>
      exact tableOracle_mul_one_kronecker _ _ fun p p' h ↦
        congrArg (fun t : KeyTriple Rate Capacity ↦ t.2.2)
          (overwriteKeys_eq_of_knownProgramAt_ne_zero table htable hA h)
  · cases port <;>
    · simp only [purifiedHardwiredKraus, purifiedHardwiredReadKraus]
      erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
      exact congrArg _ (classicalKraus_read_mul_knownProgramAt table htable hA _ _ _ _)
  · cases port with
    | programCapacityKeyIn block value =>
      simp only [purifiedHardwiredKraus, purifiedProgramKraus]
      erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
      refine congrArg _ (classicalKraus_program_mul_knownProgramAt (cell' := .capacityKeyIn block)
        hi A w r.2 (some value) _ ?_)
      rw [keyDiscard_eq_keyCellOp]
      exact keyCellOp_mul_comm (Ne.symm hi) _ _
    | programCapacityKeyOut rateMid value =>
      simp only [purifiedHardwiredKraus, purifiedProgramKraus]
      erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
      refine congrArg _ (classicalKraus_program_mul_knownProgramAt
        (cell' := .capacityKeyOut rateMid) hi A w r.2 (some value) _ ?_)
      rw [keyDiscard_eq_keyCellOp]
      exact keyCellOp_mul_comm (Ne.symm hi) _ _
    | programRateKey capacity value =>
      simp only [purifiedHardwiredKraus, purifiedProgramKraus]
      erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
      refine congrArg _ (classicalKraus_program_mul_knownProgramAt (cell' := .rateKey capacity)
        hi A w r.2 (some value) _ ?_)
      rw [keyDiscard_eq_keyCellOp]
      exact keyCellOp_mul_comm (Ne.symm hi) _ _

end known

/-! ## The known programs of a value read -/

section value

variable {Value : Type} [Fintype Value] [DecidableEq Value]

theorem valueProj_conjTranspose_mul_self' [Nonempty Value] (v : Value) :
    (valueProj Value v)ᴴ * valueProj Value v = valueProj Value v := by
  ext y y'
  simp only [Matrix.mul_apply, conjTranspose_apply, valueProj, of_apply]
  rw [Finset.sum_eq_single v (fun b _ hb ↦ by simp [hb]) (by simp)]
  by_cases h1 : y = v <;> by_cases h2 : y' = v <;> simp [h1, h2]

theorem valueProj_mul_self [Nonempty Value] (v : Value) :
    valueProj Value v * valueProj Value v = valueProj Value v := by
  ext y y'
  simp only [Matrix.mul_apply, valueProj, of_apply]
  rw [Finset.sum_eq_single v (fun b _ hb ↦ by simp [hb]) (by simp)]
  by_cases h1 : y = v <;> by_cases h2 : y' = v <;> simp [h1, h2]

theorem eq_of_mul_valueProj_ne_zero [Nonempty Value] {B : Matrix Value Value ℂ} {v u' u : Value}
    (h : (B * valueProj Value v) u' u ≠ 0) : u = v := by
  by_contra hu
  refine h ?_
  simp [Matrix.mul_apply, valueProj, hu]

theorem eq_of_valueProj_ne_zero [Nonempty Value] {v u' u : Value}
    (h : valueProj Value v u' u ≠ 0) : u' = u := by
  simp only [valueProj, of_apply] at h
  split_ifs at h with hc
  · rw [hc.1, hc.2]
  · exact absurd rfl h

end value

section values

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- The classical move setting an unset cell is an isometry from the unset states. -/
theorem conjTranspose_classicalMove_setMove_mul_self (cell : SpongeCell Rate Capacity)
    (w : cell.Value) :
    (classicalMove (IsUnset Memory cell) (setMove Memory cell (some w)))ᴴ *
        classicalMove (IsUnset Memory cell) (setMove Memory cell (some w)) =
      unsetProj (Memory := Memory) cell := by
  ext b b'
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, classicalMove, of_apply, unsetProj, diagonal_apply]
  by_cases hb : IsUnset Memory cell b
  · rw [Finset.sum_eq_single (setMove Memory cell (some w) b) (fun x _ hx ↦ by simp [hx])
      (by simp)]
    by_cases hbb : b = b'
    · subst hbb
      have hb' : b.1.cell cell = none := hb
      simp [hb, hb']
    · have hne : ¬ (IsUnset Memory cell b' ∧
          setMove Memory cell (some w) b = setMove Memory cell (some w) b') := fun ⟨hb', he⟩ ↦ by
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
        refine hbb (Prod.ext (SpongeDatabaseRegister.ext_cell fun c ↦ ?_) h₂)
        by_cases hc : c = cell
        · subst hc
          exact (show b.1.cell c = none from hb).trans (show b'.1.cell c = none from hb').symm
        · have h₃ := congrArg (fun W : HardwiredCells Rate Capacity ↦ W.cell c) h₁
          simpa only [SpongeDatabaseRegister.cell_setCell_of_ne _ hc] using h₃
      simp [hbb, hne]
  · have hb' : ¬ b.1.cell cell = none := hb
    simp [hb, hb']

/-- **The known programs of the value `v` after its projector, over the outcomes of the discard,
form a complete family on the projector** on `v` and the unset states. -/
theorem sum_conjTranspose_knownProgramAt_mul_self (cell : SpongeCell Rate Capacity)
    (v : cell.Value) :
    ∑ o : Option cell.Value,
        (knownProgramAt Memory cell (discardKey cell.Value o * valueProj cell.Value v) (some v))ᴴ *
          knownProgramAt Memory cell (discardKey cell.Value o * valueProj cell.Value v) (some v) =
      knownProgramAt Memory cell (valueProj cell.Value v) none := by
  have h1 : ∀ o : Option cell.Value, keyCellOp cell (discardKey cell.Value o *
      valueProj cell.Value v) =
      keyDiscard cell o * keyCellOp cell (valueProj cell.Value v) := fun o ↦ by
    rw [keyCellOp_mul, keyDiscard_eq_keyCellOp]
  have hsum : ∑ o : Option cell.Value,
      (keyDiscard cell o * keyCellOp cell (valueProj cell.Value v))ᴴ *
        (keyDiscard cell o * keyCellOp cell (valueProj cell.Value v)) =
      (keyCellOp cell (valueProj cell.Value v))ᴴ *
        (∑ o : Option cell.Value, (keyDiscard (Rate := Rate) cell o)ᴴ * keyDiscard cell o) *
        keyCellOp cell (valueProj cell.Value v) := by
    simp only [conjTranspose_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
  simp only [knownProgramAt, conjTranspose_kronecker, ← mul_kronecker_mul]
  rw [sum_kronecker_left, conjTranspose_classicalMove_setMove_mul_self,
    classicalMove_isUnset_setMove_none]
  congr 1
  simp only [h1]
  rw [hsum, sum_conjTranspose_keyDiscard_mul_self, Matrix.mul_one, ← keyCellOp_conjTranspose,
    ← keyCellOp_mul, valueProj_conjTranspose_mul_self']

theorem knownProgramAt_valueProj_mul_self (cell : SpongeCell Rate Capacity) (v : cell.Value) :
    knownProgramAt Memory cell (valueProj cell.Value v) none *
        knownProgramAt Memory cell (valueProj cell.Value v) none =
      knownProgramAt Memory cell (valueProj cell.Value v) none := by
  rw [knownProgramAt_none, ← mul_kronecker_mul, ← keyCellOp_mul, valueProj_mul_self,
    unsetProj_mul_self]

/-- **The program of a cell, on the states with a known key and the cell unset**, is the known
program of the discard after the projector, on its unset outcome. -/
theorem classicalKraus_program_mul_knownProgramAt_valueProj (cell : SpongeCell Rate Capacity)
    (v : cell.Value) (o W : Option cell.Value) :
    classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦ b.1.cell cell = W)
        (setMove Memory cell (some v)) (fun _ ↦ keyDiscard cell o) *
        knownProgramAt Memory cell (valueProj cell.Value v) none =
      if W = none then
        knownProgramAt Memory cell (discardKey cell.Value o * valueProj cell.Value v) (some v)
      else 0 := by
  have hM : classicalMove (fun b : FixedRegister Rate Capacity Memory ↦ b.1.cell cell = W)
      (setMove Memory cell (some v)) * unsetProj cell =
      if W = none then classicalMove (IsUnset Memory cell) (setMove Memory cell (some v))
      else 0 := by
    ext b' b
    rw [unsetProj, mul_diagonal]
    cases W with
    | none =>
      by_cases hb : b.1.cell cell = none <;>
        simp [classicalMove, IsUnset, hb]
    | some c =>
      by_cases hb : b.1.cell cell = some c <;>
        simp [classicalMove, hb]
  rw [classicalKraus_const, knownProgramAt_none, ← mul_kronecker_mul, hM, keyDiscard_eq_keyCellOp,
    ← keyCellOp_mul]
  split_ifs
  · rfl
  · rw [kronecker_zero]

/-- **A read of a cell left free by the table and unset in the hardwired cells** is the
projector on the value read and the unset states. -/
theorem classicalKraus_read_mul_unsetProj (table : HardwiredCells Rate Capacity)
    (cell : SpongeCell Rate Capacity) (htable : table.cell cell = none)
    (update : Unit → Option cell.Value → Unit) (v : cell.Value) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (fun b : FixedRegister Rate Capacity Unit ↦
        b.2 = ()) (fun b ↦ (b.1, update () (some v)))
        fun b ↦ keyProjector (hardwiredView b.1 table) cell (some v)) *
        fixedLift (unsetProj cell) =
      (1 : Matrix Unit Unit ℂ) ⊗ₖ knownProgramAt Unit cell (valueProj cell.Value v) none := by
  have h := read_mul_fixedLift_unsetProj (Memory := Unit) table cell htable v
    (fun b ↦ b.2 = ()) (fun b ↦ (b.1, update () (some v)))
  rw [classicalMove_unitMemory, fixedLift_one, Matrix.mul_one] at h
  refine h.trans ?_
  rw [cellLift, fixedLift, ← mul_kronecker_mul, Matrix.one_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, knownProgramAt_none]

end values

/-! ## The trace through the known programs and the simulations -/

section runtime

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- **The known programs of a value read preserve the trace of a state its projector fixes.** -/
theorem sum_trace_amplifyLeft_conj_knownProgramAt {B : Type} [Fintype B] [DecidableEq B]
    (cell : SpongeCell Rate Capacity) (v : cell.Value)
    (X : Matrix (B × PurifiedRegister Rate Capacity Memory)
      (B × PurifiedRegister Rate Capacity Memory) ℂ)
    (hX : (MatrixMap.conj (knownProgramAt Memory cell (valueProj cell.Value v) none)).amplifyLeft
      B X = X) :
    ∑ o : Option cell.Value, ((MatrixMap.conj (knownProgramAt Memory cell
        (discardKey cell.Value o * valueProj cell.Value v) (some v))).amplifyLeft B X).trace =
      X.trace := by
  simp only [MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply] at hX ⊢
  have h : ∀ M : Matrix (PurifiedRegister Rate Capacity Memory)
      (PurifiedRegister Rate Capacity Memory) ℂ,
      (((1 : Matrix B B ℂ) ⊗ₖ M) * X * ((1 : Matrix B B ℂ) ⊗ₖ M)ᴴ).trace =
        (((1 : Matrix B B ℂ) ⊗ₖ (Mᴴ * M)) * X).trace := fun M ↦ by
    rw [Matrix.trace_mul_cycle, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul]
  have hsum : ∀ F : Option cell.Value → Matrix (PurifiedRegister Rate Capacity Memory)
      (PurifiedRegister Rate Capacity Memory) ℂ,
      ∑ o, (1 : Matrix B B ℂ) ⊗ₖ F o = (1 : Matrix B B ℂ) ⊗ₖ ∑ o, F o := fun F ↦
    (map_sum (kroneckerBilinear (R := ℂ) (1 : Matrix B B ℂ)) _ _).symm
  have hM : ((1 : Matrix B B ℂ) ⊗ₖ knownProgramAt Memory cell (valueProj cell.Value v) none) *
      ((1 : Matrix B B ℂ) ⊗ₖ knownProgramAt Memory cell (valueProj cell.Value v) none) =
      (1 : Matrix B B ℂ) ⊗ₖ knownProgramAt Memory cell (valueProj cell.Value v) none := by
    rw [← mul_kronecker_mul, Matrix.one_mul, knownProgramAt_valueProj_mul_self]
  simp only [h, ← Matrix.trace_sum, ← Finset.sum_mul]
  rw [hsum, sum_conjTranspose_knownProgramAt_mul_self, mul_eq_of_conj_eq hM hX]

variable {L : LocalSig.{u, v}} (I : L.Interp) {X : QReg → Type w} {A : QReg}

/-- **A program that never programs a cell intertwines with every known program of the cell**
that sees the values it reaches alike. -/
theorem knownProgramAt_run_branch (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    {cell : SpongeCell Rate Capacity} (htable : table.cell cell = none)
    {B : Matrix cell.Value cell.Value ℂ} {w : Option cell.Value}
    (hB : ∀ u' u, B u' u ≠ 0 → w.getD u' = u)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) X A)
    (hx : CallsOnly (CellFree Rate Capacity Memory cell) x) (p : Σ u, X u) :
    ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p ∘ₗ
        (MatrixMap.conj (knownProgramAt Memory cell B w)).amplifyLeft A =
      (MatrixMap.conj (knownProgramAt Memory cell B w)).amplifyLeft p.1 ∘ₗ
        ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p :=
  simulation_of_callsOnly I (R₁ := purifiedHardwiredRuntime Rate Capacity table memory₀)
    (R₂ := purifiedHardwiredRuntime Rate Capacity table memory₀)
    (CellFree Rate Capacity Memory cell)
    (fun i hi r ↦ purifiedHardwired_step_comp_conj table memory₀ i r _
      (purifiedHardwiredKraus_mul_one_kronecker_knownProgramAt table memory₀ htable hB i hi r))
    x hx p

/-- **The known programs of a value read preserve the leaf weights** of a program that never
programs their cell, on a state the projector fixes. -/
theorem leafWeight_sum_knownProgramAt (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    {cell : SpongeCell Rate Capacity} (htable : table.cell cell = none) (v : cell.Value)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) X A)
    (hx : CallsOnly (CellFree Rate Capacity Memory cell) x) (S : Set (Σ u, X u))
    (Y : Matrix (A × QReg.of (PurifiedRegister Rate Capacity Memory))
      (A × QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ)
    (hY : (MatrixMap.conj (knownProgramAt Memory cell (valueProj cell.Value v) none)).amplifyLeft
      A Y = Y) :
    leafWeight ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x) S
        (∑ o : Option cell.Value, (MatrixMap.conj (knownProgramAt Memory cell
          (discardKey cell.Value o * valueProj cell.Value v) (some v))).amplifyLeft A Y) =
      leafWeight ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x) S Y := by
  have htr : ∀ p, (((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p
      (∑ o : Option cell.Value, (MatrixMap.conj (knownProgramAt Memory cell
          (discardKey cell.Value o * valueProj cell.Value v) (some v))).amplifyLeft A Y)).trace =
      (((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p Y).trace := by
    intro p
    have hfix : (MatrixMap.conj (knownProgramAt Memory cell (valueProj cell.Value v)
        none)).amplifyLeft p.1
        (((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p Y) =
        ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p Y := by
      have h := LinearMap.congr_fun (knownProgramAt_run_branch I table memory₀ htable
        (B := valueProj cell.Value v) (w := none)
        (fun _ _ h ↦ eq_of_valueProj_ne_zero h) x hx p) Y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hY] at h
      exact h.symm
    rw [map_sum, Matrix.trace_sum, ← sum_trace_amplifyLeft_conj_knownProgramAt cell v _ hfix]
    refine Finset.sum_congr rfl fun o _ ↦ congrArg Matrix.trace ?_
    have h := LinearMap.congr_fun (knownProgramAt_run_branch I table memory₀ htable
      (B := discardKey cell.Value o * valueProj cell.Value v) (w := some v)
      (fun _ _ h ↦ (eq_of_mul_valueProj_ne_zero h).symm) x hx p) Y
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
    exact h
  simp only [leafWeight, htr]

omit [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]
  [Fintype Memory] [DecidableEq Memory] in
theorem keyCellOp_one' (cell : SpongeCell Rate Capacity) :
    keyCellOp cell (1 : Matrix cell.Value cell.Value ℂ) = 1 := by
  ext t t'
  rw [Matrix.one_apply]
  by_cases h : t = t'
  · subst h
    obtain ⟨g, h', k⟩ := t
    cases cell <;>
    · simp [keyCellOp]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    by_contra hne
    have ha := agreeOff_of_keyCellOp_ne_zero hne
    have hv := ne_zero_at_of_keyCellOp_ne_zero hne
    rw [Matrix.one_apply] at hv
    split_ifs at hv with hc
    · exact h (KeyTriple.ext_at fun c ↦ by
        by_cases hcc : c = cell
        · subst hcc
          exact hc
        · exact ha c hcc)
    · exact hv rfl

/-- The projection on the states with the cell unset fixes the initial state. -/
theorem unsetAt_init (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (cell : SpongeCell Rate Capacity) :
    MatrixMap.conj (knownProgramAt Memory cell 1 none)
        (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix =
      (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix := by
  rw [knownProgramAt_none, keyCellOp_one']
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
    have he : (emptyHardwiredCells Rate Capacity).cell cell = none := by
      cases cell <;> rfl
    simp [he]
  · simp [hab]

/-- **A Kraus operator of the purified runtime at a port that does not program a cell commutes
with the projection on the states in which the hardwired cells leave the cell unset.** -/
theorem purifiedHardwiredKraus_mul_one_kronecker_unsetAt (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (cell : SpongeCell Rate Capacity)
    (i : (hardwiredSpec Rate Capacity Memory).Port) (hi : CellFree Rate Capacity Memory cell i)
    (r : (hardwiredSpec Rate Capacity Memory).Result i) :
    purifiedHardwiredKraus Rate Capacity table memory₀ i r *
        ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).In i) _ ℂ) ⊗ₖ
          ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
            unsetProj (Memory := Memory) cell)) =
      ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).Out i) _ ℂ) ⊗ₖ
          ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
            unsetProj (Memory := Memory) cell)) *
        purifiedHardwiredKraus Rate Capacity table memory₀ i r := by
  have hd : (1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
      unsetProj (Memory := Memory) cell =
      (1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
        diagonal fun b : FixedRegister Rate Capacity Memory ↦
          if b.1.cell cell = none then 1 else 0 := rfl
  have hprog : ∀ (cell' : SpongeCell Rate Capacity), cell ≠ cell' → ∀ (W value : Option cell'.Value)
      (K : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ),
      classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦ b.1.cell cell' = W)
          (setMove Memory cell' value) (fun _ ↦ K) *
        ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
          diagonal fun b : FixedRegister Rate Capacity Memory ↦
            if b.1.cell cell = none then 1 else 0) =
      ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
          diagonal fun b : FixedRegister Rate Capacity Memory ↦
            if b.1.cell cell = none then 1 else 0) *
        classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦ b.1.cell cell' = W)
          (setMove Memory cell' value) (fun _ ↦ K) := by
    intro cell' hne W value K
    refine classicalKraus_mul_one_kronecker_diagonal_comm _ _ _ _ fun b _ ↦ ?_
    simp only [setMove, SpongeDatabaseRegister.cell_setCell_of_ne _ hne]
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
    | programCapacityKeyIn block value =>
      simp only [purifiedHardwiredKraus, purifiedProgramKraus]
      rw [hd]
      erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
      exact congrArg _ (hprog (.capacityKeyIn block) hi r.2 (some value) _)
    | programCapacityKeyOut rateMid value =>
      simp only [purifiedHardwiredKraus, purifiedProgramKraus]
      rw [hd]
      erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
      exact congrArg _ (hprog (.capacityKeyOut rateMid) hi r.2 (some value) _)
    | programRateKey capacity value =>
      simp only [purifiedHardwiredKraus, purifiedProgramKraus]
      rw [hd]
      erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
      exact congrArg _ (hprog (.rateKey capacity) hi r.2 (some value) _)

/-- **A cell never programmed stays unset**: against the purified runtime, a program that never
programs the cell ends in states in which the hardwired cells do not set it. -/
theorem unsetAt_run_branch (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    {cell : SpongeCell Rate Capacity}
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) X A)
    (hx : CallsOnly (CellFree Rate Capacity Memory cell) x) (ρ : SubState A) (p : Σ u, X u) :
    (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
        unsetProj (Memory := Memory) cell)).amplifyLeft p.1
        (((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p
          (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix)) =
      ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p
        (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix) := by
  have h := LinearMap.congr_fun (simulation_of_callsOnly I
    (R₁ := purifiedHardwiredRuntime Rate Capacity table memory₀)
    (R₂ := purifiedHardwiredRuntime Rate Capacity table memory₀)
    (CellFree Rate Capacity Memory cell)
    (fun i hi r ↦ purifiedHardwired_step_comp_conj table memory₀ i r _
      (purifiedHardwiredKraus_mul_one_kronecker_unsetAt table memory₀ cell i hi r)) x hx p)
    (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix)
  have hinit := unsetAt_init table memory₀ cell
  rw [knownProgramAt_none, keyCellOp_one'] at hinit
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_kronecker, hinit] at h
  exact h.symm

end runtime

end leanSphincs.Quantum
