module

public import Quantum.ReadProgram

@[expose] public section

/-!
# A program of the value just read changes nothing

Step 1 of the custom argument for the digest hop (h1) (`quantum-security/OPEN-DECISIONS.md` §2),
in the purified hardwired runtime. After a read of a `capacityKeyIn` cell that neither the table
nor the hardwired cells set, the key of the cell is projected on the value `v` read. The program
of the cell with `v` then sets the hardwired cell to `v` and discards the key, and every later
call that does not program the cell sees the same value `v` there: through the key before the
program, through the hardwired cell after it.

The program on such a state is the family of known programs `knownProgram`: a one-cell operator
on the key of the cell beside the classical move setting the cell
(`purifiedProgramKraus_mul_one_kronecker_knownProj`). Each known program commutes with the Kraus
operators of every port free of the cell (`purifiedHardwiredKraus_mul_one_kronecker_knownProgram`),
and the family is complete on the projector on the key `v` and the cell unset
(`sum_conjTranspose_knownProgram_mul_self`), which also commutes with those ports (`purifiedHardwiredKraus_mul_one_kronecker_knownProj`). So a
continuation that never programs the cell gives every set of leaves the same weight with or
without the program before it (`leafWeight_sum_knownProgram`), and a call reading the cell and
continuing with the program of the value read and then `k v` has the leaf weights of the call
continuing with `k v` alone (`leafWeight_run_read_program_eq`).

Status: no security theorem is proved here.
-/

open Matrix
open scoped Kronecker ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## Products of classical Kraus operators -/

section classical

variable {Q B : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]

/-- **The product of two classical Kraus operators** is the classical Kraus operator of the
composite step. -/
theorem classicalKraus_mul_classicalKraus (a : B → Prop) [DecidablePred a] (m : B → B)
    (act : B → Matrix Q Q ℂ) (a' : B → Prop) [DecidablePred a'] (m' : B → B)
    (act' : B → Matrix Q Q ℂ) :
    classicalKraus a m act * classicalKraus a' m' act' =
      classicalKraus (fun b ↦ a' b ∧ a (m' b)) (fun b ↦ m (m' b))
        (fun b ↦ act (m' b) * act' b) := by
  ext ⟨q'', b''⟩ ⟨q, b⟩
  simp only [Matrix.mul_apply, classicalKraus_apply, Fintype.sum_prod_type]
  have hinner : ∀ q', ∑ b', (if a b' ∧ b'' = m b' then act b' q'' q' else 0) *
      (if a' b ∧ b' = m' b then act' b q' q else 0) =
      if (a' b ∧ a (m' b)) ∧ b'' = m (m' b) then act (m' b) q'' q' * act' b q' q else 0 := by
    intro q'
    rw [Finset.sum_eq_single (m' b) (fun b' _ hb' ↦ by simp [hb'])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases h1 : a' b <;> by_cases h2 : a (m' b) <;> by_cases h3 : b'' = m (m' b) <;>
      simp [h1, h2, h3]
  simp only [hinner]
  split_ifs <;> simp

/-- **Two classical Kraus operators commute** when their acceptances, their moves and their
quantum parts commute on the classical states both accept. -/
theorem classicalKraus_mul_comm (a : B → Prop) [DecidablePred a] (m : B → B)
    (act : B → Matrix Q Q ℂ) (a' : B → Prop) [DecidablePred a'] (m' : B → B)
    (act' : B → Matrix Q Q ℂ) (hacc : ∀ b, (a' b ∧ a (m' b)) ↔ (a b ∧ a' (m b)))
    (hmove : ∀ b, a' b → a (m' b) → m (m' b) = m' (m b))
    (hact : ∀ b, a' b → a (m' b) → act (m' b) * act' b = act' (m b) * act b) :
    classicalKraus a m act * classicalKraus a' m' act' =
      classicalKraus a' m' act' * classicalKraus a m act := by
  rw [classicalKraus_mul_classicalKraus, classicalKraus_mul_classicalKraus]
  ext ⟨q', b'⟩ ⟨q, b⟩
  simp only [classicalKraus_apply]
  by_cases hb : a' b ∧ a (m' b)
  · have hb2 := (hacc b).1 hb
    rw [hmove b hb.1 hb.2, hact b hb.1 hb.2]
    simp only [hb, hb2, true_and]
  · have hb2 : ¬ (a b ∧ a' (m b)) := fun h ↦ hb ((hacc b).2 h)
    split_ifs with h1 h2 h2
    · exact absurd h1.1 hb
    · exact absurd h1.1 hb
    · exact absurd h2.1 hb2
    · rfl

end classical

/-! ## The program of a cell whose key is known -/

section known

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

omit [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity] in
/-- A one-cell operator links only key triples whose values at the cell it links. -/
theorem ne_zero_at_of_keyCellOp_ne_zero {cell : SpongeCell Rate Capacity}
    {A : Matrix cell.Value cell.Value ℂ} {t t' : KeyTriple Rate Capacity}
    (h : keyCellOp cell A t t' ≠ 0) : A (t.at cell) (t'.at cell) ≠ 0 := by
  obtain ⟨g, h', k⟩ := t
  obtain ⟨g', h'', k'⟩ := t'
  cases cell <;>
  · simp only [keyCellOp, kroneckerMap_apply, piKron_mulSingle_apply, Matrix.one_apply] at h
    split_ifs at h <;> simp_all [KeyTriple.at]

/-- The projector on a value of the key of a `capacityKeyIn` cell. -/
theorem keyCellOp_valueProj_capacityKeyIn (block : Rate) (v : Capacity) :
    keyCellOp (.capacityKeyIn block) (valueProj Capacity v) =
      keyProjKeys Rate Capacity block v := by
  refine (keyProjector_eq_keyCellOp (emptyHardwiredCells Rate Capacity) (.capacityKeyIn block)
    rfl v).symm.trans ?_
  rw [keyProjector, keyProjKeys]
  congr 1
  funext t
  rw [overwriteKeys_at]
  simp only [Option.some.injEq, eq_comm (a := v)]
  rfl

theorem valueProj_conjTranspose_mul_self (v : Capacity) :
    (valueProj Capacity v)ᴴ * valueProj Capacity v = valueProj Capacity v := by
  ext y y'
  simp only [Matrix.mul_apply, conjTranspose_apply, valueProj, of_apply]
  rw [Finset.sum_eq_single v (fun b _ hb ↦ by simp [hb]) (by simp)]
  by_cases h1 : y = v <;> by_cases h2 : y' = v <;> simp [h1, h2]

/-- **Setting a cell whose key is known to its value hides nothing**: through the hardwired cells
with the `capacityKeyIn` cell `block` set to `w`, keys agreeing off `block` read as through the
hardwired cells with `block` unset with a key of value `w`, when the table leaves `block` free. -/
theorem overwriteKeys_hardwiredView_update (table : HardwiredCells Rate Capacity) {block : Rate}
    (htable : table.cell (.capacityKeyIn block) = none) {W : HardwiredCells Rate Capacity}
    (hW : W.1 block = none) (w : Capacity) {t t' : KeyTriple Rate Capacity}
    (hagree : AgreeOff (.capacityKeyIn block) t' t) (ht : t.1 block = w) :
    overwriteKeys (hardwiredView (Function.update W.1 block (some w), W.2) table) t' =
      overwriteKeys (hardwiredView W table) t := by
  refine KeyTriple.ext_at fun cell ↦ ?_
  rw [overwriteKeys_at, overwriteKeys_at, hardwiredView_cell, hardwiredView_cell]
  by_cases hc : cell = .capacityKeyIn block
  · subst hc
    rw [htable]
    simp only [SpongeDatabaseRegister.cell, Function.update_self, hW]
    exact ht.symm
  · rw [hagree cell hc]
    congr 2
    cases cell with
    | capacityKeyIn b =>
      have hb : b ≠ block := fun h ↦ hc (h ▸ rfl)
      simp only [SpongeDatabaseRegister.cell, Function.update_of_ne hb]
    | capacityKeyOut _ => rfl
    | rateKey _ => rfl

variable (Capacity Memory) in
/-- The acceptance of the program of the `capacityKeyIn` cell `block` on an unset cell. -/
def unsetAt (block : Rate) (b : FixedRegister Rate Capacity Memory) : Prop :=
  b.1.1 block = none

instance (block : Rate) : DecidablePred (unsetAt Capacity Memory block) := fun b ↦
  inferInstanceAs (Decidable (b.1.1 block = none))

variable (Memory) in
/-- The move of the program of the `capacityKeyIn` cell `block` with `w`. -/
def setAt (block : Rate) (w : Capacity) (b : FixedRegister Rate Capacity Memory) :
    FixedRegister Rate Capacity Memory :=
  ((Function.update b.1.1 block (some w), b.1.2), b.2)

variable (Memory) in
/-- **The program of a cell whose key is known**: the one-cell operator `A` on the key of the
`capacityKeyIn` cell `block`, beside the program of `block` with `w` on the states in which the
hardwired cells leave `block` unset. -/
noncomputable def knownProgram (block : Rate) (A : Matrix Capacity Capacity ℂ) (w : Capacity) :
    Matrix (PurifiedRegister Rate Capacity Memory) (PurifiedRegister Rate Capacity Memory) ℂ :=
  keyCellOp (.capacityKeyIn block) A ⊗ₖ
    classicalMove (unsetAt Capacity Memory block) (setAt Memory block w)

theorem knownProgram_eq_classicalKraus (block : Rate) (A : Matrix Capacity Capacity ℂ)
    (w : Capacity) :
    knownProgram Memory block A w =
      classicalKraus (unsetAt Capacity Memory block) (setAt Memory block w)
        fun _ ↦ keyCellOp (.capacityKeyIn block) A :=
  (classicalKraus_const _ _ _).symm

/-- The key views on both sides of a nonzero entry of a known program agree. -/
theorem overwriteKeys_eq_of_knownProgram_ne_zero (table : HardwiredCells Rate Capacity)
    {block : Rate} (htable : table.cell (.capacityKeyIn block) = none)
    {A : Matrix Capacity Capacity ℂ} {w : Capacity} (hA : ∀ u' u, A u' u ≠ 0 → u = w)
    {p p' : PurifiedRegister Rate Capacity Memory}
    (h : knownProgram Memory block A w p p' ≠ 0) :
    overwriteKeys (hardwiredView p.2.1 table) p.1 =
      overwriteKeys (hardwiredView p'.2.1 table) p'.1 := by
  rw [knownProgram, kroneckerMap_apply] at h
  have hK := left_ne_zero_of_mul h
  have hM := right_ne_zero_of_mul h
  simp only [classicalMove, of_apply] at hM
  obtain ⟨hunset, hmove⟩ : unsetAt Capacity Memory block p'.2 ∧
      p.2 = setAt Memory block w p'.2 := by
    by_contra hc
    exact hM (ite_eq_right_iff.mpr fun h ↦ absurd h hc)
  rw [hmove]
  exact overwriteKeys_hardwiredView_update table htable hunset w
    (agreeOff_of_keyCellOp_ne_zero hK) (hA _ _ (ne_zero_at_of_keyCellOp_ne_zero hK))

end known

/-! ## The known program and the projector beside the steps of the runtime -/

section steps

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- The reads commute with a known program, when the table leaves the cell free. -/
theorem purifiedHardwiredReadKraus_mul_one_kronecker_knownProgram
    (table : HardwiredCells Rate Capacity) {block : Rate}
    (htable : table.cell (.capacityKeyIn block) = none) {A : Matrix Capacity Capacity ℂ}
    {w : Capacity} (hA : ∀ u' u, A u' u ≠ 0 → u = w) (port : ReadPort Rate Capacity Memory)
    (r : port.Result) :
    purifiedHardwiredReadKraus table port r *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ knownProgram Memory block A w) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ knownProgram Memory block A w) *
        purifiedHardwiredReadKraus table port r := by
  have hread : ∀ (cell : SpongeCell Rate Capacity) (o : Option cell.Value)
      (b : FixedRegister Rate Capacity Memory), unsetAt Capacity Memory block b →
      keyProjector (hardwiredView (Function.update b.1.1 block (some w), b.1.2) table) cell o *
          keyCellOp (.capacityKeyIn block) A =
        keyCellOp (.capacityKeyIn block) A * keyProjector (hardwiredView b.1 table) cell o := by
    intro cell o b hb
    ext t' t
    rw [keyProjector, keyProjector, diagonal_mul, mul_diagonal]
    by_cases hX : keyCellOp (.capacityKeyIn block) A t' t = 0
    · simp [hX]
    · rw [overwriteKeys_hardwiredView_update table htable hb w (agreeOff_of_keyCellOp_ne_zero hX)
        (hA _ _ (ne_zero_at_of_keyCellOp_ne_zero hX)), mul_comm]
  cases port <;>
  · simp only [purifiedHardwiredReadKraus, knownProgram_eq_classicalKraus]
    erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
    exact congrArg _ (classicalKraus_mul_comm _ _ _ _ _ _ (fun b ↦ and_comm) (fun b _ _ ↦ rfl)
      fun b hb _ ↦ hread _ _ b hb)

/-- The programs of the other cells commute with a known program. -/
theorem purifiedProgramKraus_mul_one_kronecker_knownProgram {block : Rate}
    (A : Matrix Capacity Capacity ℂ) (w : Capacity) (port : ProgramPort Rate Capacity)
    (hport : KeyFree Rate Capacity Memory block (.inr port)) (r : port.Result) :
    purifiedProgramKraus (Memory := Memory) port r *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ knownProgram Memory block A w) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ knownProgram Memory block A w) *
        purifiedProgramKraus (Memory := Memory) port r := by
  cases port with
  | programCapacityKeyIn block' value =>
    have hne : block' ≠ block := hport
    simp only [purifiedProgramKraus, knownProgram_eq_classicalKraus]
    erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
    refine congrArg _ (classicalKraus_mul_comm _ _ _ _ _ _ (fun b ↦ ?_) (fun b _ _ ↦ ?_)
      fun b _ _ ↦ ?_)
    · simp only [unsetAt, setAt, Function.update_of_ne hne, Function.update_of_ne hne.symm]
      exact and_comm
    · simp only [setAt]
      rw [Function.update_comm hne.symm]
    · rw [keyDiscard_eq_keyCellOp]
      exact keyCellOp_mul_comm (fun h ↦ hne (SpongeCell.capacityKeyIn.inj h)) _ _
  | programCapacityKeyOut rateMid value =>
    simp only [purifiedProgramKraus, knownProgram_eq_classicalKraus]
    erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
    refine congrArg _ (classicalKraus_mul_comm _ _ _ _ _ _ (fun b ↦ and_comm) (fun b _ _ ↦ rfl)
      fun b _ _ ↦ ?_)
    rw [keyDiscard_eq_keyCellOp]
    exact keyCellOp_mul_comm (fun h ↦ by cases h) _ _
  | programRateKey capacity value =>
    simp only [purifiedProgramKraus, knownProgram_eq_classicalKraus]
    erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
    refine congrArg _ (classicalKraus_mul_comm _ _ _ _ _ _ (fun b ↦ and_comm) (fun b _ _ ↦ rfl)
      fun b _ _ ↦ ?_)
    rw [keyDiscard_eq_keyCellOp]
    exact keyCellOp_mul_comm (fun h ↦ by cases h) _ _

/-- **A known program commutes with the Kraus operators of the purified runtime** on every port
that does not program its cell, when the table leaves the cell free and the program acts on keys
of the value it programs. -/
theorem purifiedHardwiredKraus_mul_one_kronecker_knownProgram
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory) {block : Rate}
    (htable : table.cell (.capacityKeyIn block) = none) {A : Matrix Capacity Capacity ℂ}
    {w : Capacity} (hA : ∀ u' u, A u' u ≠ 0 → u = w)
    (i : (hardwiredSpec Rate Capacity Memory).Port) (hi : KeyFree Rate Capacity Memory block i)
    (r : (hardwiredSpec Rate Capacity Memory).Result i) :
    purifiedHardwiredKraus Rate Capacity table memory₀ i r *
        ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).In i) _ ℂ) ⊗ₖ
          knownProgram Memory block A w) =
      ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).Out i) _ ℂ) ⊗ₖ
          knownProgram Memory block A w) *
        purifiedHardwiredKraus Rate Capacity table memory₀ i r := by
  rcases i with (port | port) | port
  · cases port with
    | capacityKeyIn =>
      exact tableOracle_mul_one_kronecker _ _ fun p p' h ↦
        congrArg Prod.fst (overwriteKeys_eq_of_knownProgram_ne_zero table htable hA h)
    | capacityKeyOut =>
      exact tableOracle_mul_one_kronecker _ _ fun p p' h ↦
        congrArg (fun t : KeyTriple Rate Capacity ↦ t.2.1)
          (overwriteKeys_eq_of_knownProgram_ne_zero table htable hA h)
    | rateKey =>
      exact tableOracle_mul_one_kronecker _ _ fun p p' h ↦
        congrArg (fun t : KeyTriple Rate Capacity ↦ t.2.2)
          (overwriteKeys_eq_of_knownProgram_ne_zero table htable hA h)
  · exact purifiedHardwiredReadKraus_mul_one_kronecker_knownProgram table htable hA port r
  · exact purifiedProgramKraus_mul_one_kronecker_knownProgram A w port hi r

variable (Memory) in
/-- The projector on the states with the key `v` at the `capacityKeyIn` cell `block` and with
`block` unset in the hardwired cells. -/
noncomputable def knownProj (block : Rate) (v : Capacity) :
    Matrix (PurifiedRegister Rate Capacity Memory) (PurifiedRegister Rate Capacity Memory) ℂ :=
  keyProj Rate Capacity Memory block v *
    ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
      unsetProj (Memory := Memory) (.capacityKeyIn block))

theorem knownProj_eq_kronecker (block : Rate) (v : Capacity) :
    knownProj Memory block v =
      keyProjKeys Rate Capacity block v ⊗ₖ unsetProj (Memory := Memory) (.capacityKeyIn block) := by
  rw [knownProj, keyProj_eq_kronecker, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The projector commutes with the Kraus operators of the purified runtime** on every port
that does not program its cell. -/
theorem purifiedHardwiredKraus_mul_one_kronecker_knownProj
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory) (block : Rate) (v : Capacity)
    (i : (hardwiredSpec Rate Capacity Memory).Port) (hi : KeyFree Rate Capacity Memory block i)
    (r : (hardwiredSpec Rate Capacity Memory).Result i) :
    purifiedHardwiredKraus Rate Capacity table memory₀ i r *
        ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).In i) _ ℂ) ⊗ₖ
          knownProj Memory block v) =
      ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).Out i) _ ℂ) ⊗ₖ
          knownProj Memory block v) *
        purifiedHardwiredKraus Rate Capacity table memory₀ i r := by
  have hsplit : ∀ (X : Type) [Fintype X] [DecidableEq X],
      (1 : Matrix X X ℂ) ⊗ₖ knownProj Memory block v =
        ((1 : Matrix X X ℂ) ⊗ₖ keyProj Rate Capacity Memory block v) *
          ((1 : Matrix X X ℂ) ⊗ₖ
            ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
              unsetProj (Memory := Memory) (.capacityKeyIn block))) := fun X _ _ ↦ by
    rw [knownProj, ← mul_kronecker_mul, Matrix.one_mul]
  rw [hsplit, ← Matrix.mul_assoc,
    purifiedHardwiredKraus_mul_one_kronecker_keyProj table table memory₀ block v
      (fun _ _ _ ↦ rfl) i hi r, Matrix.mul_assoc,
    purifiedHardwiredKraus_mul_one_kronecker_unset table memory₀ block i hi r, Matrix.mul_assoc]

/-- The classical move of a program on unset states is an isometry onto its image there. -/
theorem conjTranspose_classicalMove_setAt_mul_self (block : Rate) (w : Capacity) :
    (classicalMove (unsetAt Capacity Memory block) (setAt Memory block w))ᴴ *
        classicalMove (unsetAt Capacity Memory block) (setAt Memory block w) =
      unsetProj (Memory := Memory) (.capacityKeyIn block) := by
  ext b b'
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, classicalMove, of_apply, unsetProj, diagonal_apply]
  by_cases hb : unsetAt Capacity Memory block b
  · rw [Finset.sum_eq_single (setAt Memory block w b) (fun x _ hx ↦ by simp [hx]) (by simp)]
    by_cases hbb : b = b'
    · subst hbb
      have hb' : b.1.1 block = none := hb
      simp [hb, SpongeDatabaseRegister.cell, hb']
    · have hne : ¬ (unsetAt Capacity Memory block b' ∧
          setAt Memory block w b = setAt Memory block w b') := fun ⟨hb', he⟩ ↦ by
        obtain ⟨h₁₂, h₃⟩ := Prod.mk.inj he
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h₁₂
        exact hbb (Prod.ext (Prod.ext (update_eq_update_iff ((hb : b.1.1 block = none).trans
          (hb' : b'.1.1 block = none).symm) h₁) h₂) h₃)
      simp [hbb, hne]
  · have hb' : ¬ b.1.1 block = none := hb
    simp [hb, hb', SpongeDatabaseRegister.cell]

/-- **The known programs of the value of a known key, over the outcomes of the discard, form a
complete family on the projector.** -/
theorem sum_conjTranspose_knownProgram_mul_self (block : Rate) (v : Capacity) :
    ∑ o : Option Capacity,
        (knownProgram Memory block (discardKey Capacity o * valueProj Capacity v) v)ᴴ *
          knownProgram Memory block (discardKey Capacity o * valueProj Capacity v) v =
      knownProj Memory block v := by
  have h1 : ∀ o : Option Capacity, keyCellOp (.capacityKeyIn block)
      (discardKey Capacity o * valueProj Capacity v) =
      keyDiscard (.capacityKeyIn block) o *
        keyCellOp (.capacityKeyIn block) (valueProj Capacity v) := fun o ↦ by
    rw [keyCellOp_mul, keyDiscard_eq_keyCellOp]
  have hsum : ∑ o : Option Capacity,
      (keyDiscard (.capacityKeyIn block) o *
        keyCellOp (.capacityKeyIn block) (valueProj Capacity v))ᴴ *
        (keyDiscard (.capacityKeyIn block) o *
          keyCellOp (.capacityKeyIn block) (valueProj Capacity v)) =
      (keyCellOp (.capacityKeyIn block) (valueProj Capacity v))ᴴ *
        (∑ o : Option Capacity, (keyDiscard (Rate := Rate) (.capacityKeyIn block) o)ᴴ *
          keyDiscard (.capacityKeyIn block) o) *
        keyCellOp (.capacityKeyIn block) (valueProj Capacity v) := by
    simp only [conjTranspose_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
  simp only [knownProgram, conjTranspose_kronecker, ← mul_kronecker_mul]
  rw [sum_kronecker_left, knownProj_eq_kronecker, conjTranspose_classicalMove_setAt_mul_self]
  congr 1
  simp only [h1]
  rw [hsum]
  erw [sum_conjTranspose_keyDiscard_mul_self (.capacityKeyIn block)]
  rw [Matrix.mul_one, ← keyCellOp_conjTranspose, ← keyCellOp_mul,
    valueProj_conjTranspose_mul_self, keyCellOp_valueProj_capacityKeyIn]

end steps

/-! ## The trace through the known programs -/

section trace

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

omit [AddCommGroup Capacity] [Nonempty Capacity] in
theorem mul_valueProj_ne_zero {B : Matrix Capacity Capacity ℂ} {v u' u : Capacity}
    (h : (B * valueProj Capacity v) u' u ≠ 0) : u = v := by
  by_contra hu
  refine h ?_
  simp [Matrix.mul_apply, valueProj, hu]

omit [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity] in
theorem keyProjKeys_mul_self (block : Rate) (v : Capacity) :
    keyProjKeys Rate Capacity block v * keyProjKeys Rate Capacity block v =
      keyProjKeys Rate Capacity block v := by
  rw [keyProjKeys, diagonal_mul_diagonal]
  congr 1
  funext t
  split_ifs <;> simp

theorem knownProj_mul_self (block : Rate) (v : Capacity) :
    knownProj Memory block v * knownProj Memory block v = knownProj Memory block v := by
  rw [knownProj_eq_kronecker, ← mul_kronecker_mul, keyProjKeys_mul_self, unsetProj_mul_self]

theorem mul_eq_of_conj_eq {n : Type} [Fintype n] {M X : Matrix n n ℂ} (hM : M * M = M)
    (h : M * X * Mᴴ = X) : M * X = X := by
  rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM]

/-- **The known programs preserve the trace of a state the projector fixes.** -/
theorem sum_trace_amplifyLeft_conj_knownProgram {B : Type} [Fintype B] [DecidableEq B]
    (block : Rate) (v : Capacity)
    (X : Matrix (B × PurifiedRegister Rate Capacity Memory)
      (B × PurifiedRegister Rate Capacity Memory) ℂ)
    (hX : (MatrixMap.conj (knownProj Memory block v)).amplifyLeft B X = X) :
    ∑ o : Option Capacity, ((MatrixMap.conj (knownProgram Memory block
        (discardKey Capacity o * valueProj Capacity v) v)).amplifyLeft B X).trace = X.trace := by
  simp only [MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply] at hX ⊢
  have h : ∀ M : Matrix (PurifiedRegister Rate Capacity Memory)
      (PurifiedRegister Rate Capacity Memory) ℂ,
      (((1 : Matrix B B ℂ) ⊗ₖ M) * X * ((1 : Matrix B B ℂ) ⊗ₖ M)ᴴ).trace =
        (((1 : Matrix B B ℂ) ⊗ₖ (Mᴴ * M)) * X).trace := fun M ↦ by
    rw [Matrix.trace_mul_cycle, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul]
  have hsum : ∀ F : Option Capacity → Matrix (PurifiedRegister Rate Capacity Memory)
      (PurifiedRegister Rate Capacity Memory) ℂ,
      ∑ o, (1 : Matrix B B ℂ) ⊗ₖ F o = (1 : Matrix B B ℂ) ⊗ₖ ∑ o, F o := fun F ↦
    (map_sum (kroneckerBilinear (R := ℂ) (1 : Matrix B B ℂ)) _ _).symm
  have hM : ((1 : Matrix B B ℂ) ⊗ₖ knownProj Memory block v) *
      ((1 : Matrix B B ℂ) ⊗ₖ knownProj Memory block v) =
      (1 : Matrix B B ℂ) ⊗ₖ knownProj Memory block v := by
    rw [← mul_kronecker_mul, Matrix.one_mul, knownProj_mul_self]
  simp only [h, ← Matrix.trace_sum, ← Finset.sum_mul]
  rw [hsum, sum_conjTranspose_knownProgram_mul_self, mul_eq_of_conj_eq hM hX]

omit [AddCommGroup Rate] [Nonempty Rate] in
/-- The classical move of the program of `block` on the unset states. -/
theorem classicalMove_mul_unsetProj (block : Rate) (w : Capacity) (W : Option Capacity) :
    classicalMove (fun b : FixedRegister Rate Capacity Memory ↦ b.1.1 block = W)
        (setAt Memory block w) * unsetProj (.capacityKeyIn block) =
      if W = none then classicalMove (unsetAt Capacity Memory block) (setAt Memory block w)
      else 0 := by
  ext b' b
  rw [unsetProj, mul_diagonal]
  have hc : b.1.cell (.capacityKeyIn block) = b.1.1 block := rfl
  cases W with
  | none =>
    by_cases hb : b.1.1 block = none <;>
      simp [classicalMove, unsetAt, hc, hb]
  | some c =>
    by_cases hb : b.1.1 block = some c <;>
      simp [classicalMove, hc, hb]

/-- **The program of a cell, on the states with a known key and the cell unset**, is the known
program of the discard after the projector, on its unset outcome. -/
theorem purifiedProgramKraus_mul_one_kronecker_knownProj (block : Rate) (v : Capacity)
    (r : Option Capacity × Option Capacity) :
    purifiedProgramKraus (Memory := Memory) (.programCapacityKeyIn block v) r *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ knownProj Memory block v) =
      if r.2 = none then (1 : Matrix Unit Unit ℂ) ⊗ₖ
        knownProgram Memory block (discardKey Capacity r.1 * valueProj Capacity v) v else 0 := by
  have hK : keyDiscard (.capacityKeyIn block) r.1 * keyProjKeys Rate Capacity block v =
      keyCellOp (.capacityKeyIn block) (discardKey Capacity r.1 * valueProj Capacity v) := by
    rw [← keyCellOp_valueProj_capacityKeyIn, keyDiscard_eq_keyCellOp, ← keyCellOp_mul]
  have hM := classicalMove_mul_unsetProj (Memory := Memory) block v r.2
  simp only [purifiedProgramKraus, classicalKraus_const, knownProj_eq_kronecker]
  erw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, hK, hM]
  split_ifs
  · rfl
  · rw [kronecker_zero, kronecker_zero]

/-- **A read of a cell left free by the table and unset in the hardwired cells** is the
projector on the value read and the unset states. -/
theorem purifiedHardwiredReadKraus_mul_fixedLift_unsetProj (table : HardwiredCells Rate Capacity)
    (block : Rate) (htable : table.cell (.capacityKeyIn block) = none)
    (update : Unit → Option Capacity → Unit) (v : Capacity) :
    purifiedHardwiredReadKraus (Memory := Unit) table (.readCapacityKeyIn block update)
        (some v, ()) * fixedLift (unsetProj (.capacityKeyIn block)) =
      (1 : Matrix Unit Unit ℂ) ⊗ₖ knownProj Unit block v := by
  have h := read_mul_fixedLift_unsetProj (Memory := Unit) table (.capacityKeyIn block) htable v
    (fun b ↦ b.2 = ()) (fun b ↦ (b.1, update () (some v)))
  rw [classicalMove_unitMemory, fixedLift_one, Matrix.mul_one] at h
  refine h.trans ?_
  rw [cellLift, fixedLift, ← mul_kronecker_mul, Matrix.one_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, knownProj_eq_kronecker]
  congr 2
  exact keyCellOp_valueProj_capacityKeyIn block v

end trace

/-! ## Through the calls of the runtime -/

section runtime

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

variable {L : LocalSig.{u, v}} (I : L.Interp) {X : QReg → Type w} {A : QReg}

/-- A program that never programs the cell `block` intertwines with a known program of
`block`. -/
theorem knownProgram_run_branch (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    {block : Rate} (htable : table.cell (.capacityKeyIn block) = none)
    {B : Matrix Capacity Capacity ℂ} {w : Capacity} (hB : ∀ u' u, B u' u ≠ 0 → u = w)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) X A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block) x) (p : Σ u, X u) :
    ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p ∘ₗ
        (MatrixMap.conj (knownProgram Memory block B w)).amplifyLeft A =
      (MatrixMap.conj (knownProgram Memory block B w)).amplifyLeft p.1 ∘ₗ
        ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p :=
  simulation_of_callsOnly I (R₁ := purifiedHardwiredRuntime Rate Capacity table memory₀)
    (R₂ := purifiedHardwiredRuntime Rate Capacity table memory₀)
    (KeyFree Rate Capacity Memory block)
    (fun i hi r ↦ purifiedHardwired_step_comp_conj table memory₀ i r _
      (purifiedHardwiredKraus_mul_one_kronecker_knownProgram table memory₀ htable hB i hi r))
    x hx p

/-- A program that never programs the cell `block` intertwines with the projector on a known
key at `block` and on `block` unset. -/
theorem knownProj_run_branch (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (block : Rate) (v : Capacity) (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) X A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block) x) (p : Σ u, X u) :
    ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p ∘ₗ
        (MatrixMap.conj (knownProj Memory block v)).amplifyLeft A =
      (MatrixMap.conj (knownProj Memory block v)).amplifyLeft p.1 ∘ₗ
        ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p :=
  simulation_of_callsOnly I (R₁ := purifiedHardwiredRuntime Rate Capacity table memory₀)
    (R₂ := purifiedHardwiredRuntime Rate Capacity table memory₀)
    (KeyFree Rate Capacity Memory block)
    (fun i hi r ↦ purifiedHardwired_step_comp_conj table memory₀ i r _
      (purifiedHardwiredKraus_mul_one_kronecker_knownProj table memory₀ block v i hi r))
    x hx p

/-- **The known programs preserve the leaf weights** of a program that never programs their
cell, on a state the projector fixes. -/
theorem leafWeight_sum_knownProgram (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    {block : Rate} (htable : table.cell (.capacityKeyIn block) = none) (v : Capacity)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) X A)
    (hx : CallsOnly (KeyFree Rate Capacity Memory block) x) (S : Set (Σ u, X u))
    (Y : Matrix (A × QReg.of (PurifiedRegister Rate Capacity Memory))
      (A × QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ)
    (hY : (MatrixMap.conj (knownProj Memory block v)).amplifyLeft A Y = Y) :
    leafWeight ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x) S
        (∑ o : Option Capacity, (MatrixMap.conj (knownProgram Memory block
          (discardKey Capacity o * valueProj Capacity v) v)).amplifyLeft A Y) =
      leafWeight ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x) S Y := by
  have htr : ∀ p, (((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p
      (∑ o : Option Capacity, (MatrixMap.conj (knownProgram Memory block
          (discardKey Capacity o * valueProj Capacity v) v)).amplifyLeft A Y)).trace =
      (((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p Y).trace := by
    intro p
    have hfix : (MatrixMap.conj (knownProj Memory block v)).amplifyLeft p.1
        (((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p Y) =
        ((purifiedHardwiredRuntime Rate Capacity table memory₀).run I x).branch p Y := by
      have h := LinearMap.congr_fun (knownProj_run_branch I table memory₀ block v x hx p) Y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hY] at h
      exact h.symm
    rw [map_sum, Matrix.trace_sum, ← sum_trace_amplifyLeft_conj_knownProgram block v _ hfix]
    refine Finset.sum_congr rfl fun o _ ↦ congrArg Matrix.trace ?_
    have h := LinearMap.congr_fun (knownProgram_run_branch I table memory₀ htable
      (B := discardKey Capacity o * valueProj Capacity v) (w := v)
      (fun _ _ h ↦ mul_valueProj_ne_zero h) x hx p) Y
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
    exact h
  simp only [leafWeight, htr]

end runtime

/-! ## A read followed by the program of the value read -/

section call

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity]

variable {L : LocalSig.{u, v}} (I : L.Interp) {Y : QReg → Type w}

omit [Fintype Rate] [DecidableEq Rate] [DecidableEq Capacity] [AddCommGroup Rate]
  [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity] in
theorem sum_ite_snd_eq_none {M : Type*} [AddCommMonoid M] (F : Option Capacity → M) :
    ∑ r : Option Capacity × Option Capacity, (if r.2 = none then F r.1 else 0) = ∑ o, F o := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Fintype.sum_option]
  simp

/-- **A program of the value just read changes nothing.** In the purified runtime with a trivial
memory and a table not setting the `capacityKeyIn` cell `block`, a call reading `block` and
continuing on each value `v` read with the program of `block` with `v` and then `k v` gives the
leaves in any set the weight of the call continuing with `k v` alone, when no `k v` programs
`block`. This holds on a state supported on the classical states in which the hardwired cells do
not set `block`. -/
theorem leafWeight_run_read_program_eq (table : HardwiredCells Rate Capacity) (block : Rate)
    (htable : table.cell (.capacityKeyIn block) = none) (update : Unit → Option Capacity → Unit)
    {A E : QReg}
    (ℓ : A ≃ (hardwiredSpec Rate Capacity Unit).In (readInPort block update) × E)
    (g₁ g₂ : (hardwiredSpec Rate Capacity Unit).Result (readInPort block update) →
      QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update) × E)))
    (k : Capacity → QuantumComp L (hardwiredSpec Rate Capacity Unit) Y (QReg.of
        ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update) × E)))
    (hk : ∀ v, CallsOnly (KeyFree Rate Capacity Unit block) (k v))
    (hg₁ : ∀ v, g₁ (some v, ()) = QuantumComp.queryBind (programInPort block v) E
      (Equiv.refl _) fun _ ↦ k v)
    (hg₂ : ∀ v, g₂ (some v, ()) = k v)
    (S : Set (Σ u, Y u))
    {Z : Matrix (A × QReg.of (PurifiedRegister Rate Capacity Unit))
      (A × QReg.of (PurifiedRegister Rate Capacity Unit)) ℂ} (hZ : Z.PosSemidef)
    (hunset : (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ)
      ⊗ₖ unsetProj (Memory := Unit) (.capacityKeyIn block))).amplifyLeft A Z = Z) :
    leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I
        (QuantumComp.queryBind (readInPort block update) E ℓ g₁)) S Z =
      leafWeight ((purifiedHardwiredRuntime Rate Capacity table ()).run I
        (QuantumComp.queryBind (readInPort block update) E ℓ g₂)) S Z := by
  classical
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
  rw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind, leafWeight_bind _ _ _ hZ,
    leafWeight_bind _ _ _ hZ]
  refine tsum_congr fun r ↦ ?_
  obtain ⟨o, u⟩ := r
  cases u
  cases o with
  | none => rw [hnone, leafWeight_zero, leafWeight_zero]
  | some v =>
  rw [hg₁ v, hg₂ v]
  let _ : Fintype ((hardwiredSpec Rate Capacity Unit).Result (programInPort block v)) :=
    inferInstanceAs (Fintype (Option Capacity × Option Capacity))
  have hQ := ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep (readInPort block update)
    E ℓ).posSemidef_branch_apply (some v, ()) hZ
  have hY := queryStep_purifiedHardwired_branch_apply table (readInPort block update) E ℓ
    (some v, ()) Z
  -- the state of the call after the read is fixed by the projector
  have h2 := LinearMap.congr_fun (QuantumRuntime.intertwines_relabel_queryEquivIn
    (MatrixMap.conj ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
      unsetProj (Memory := Unit) (.capacityKeyIn block))) ℓ ()) Z
  simp only [LinearMap.comp_apply] at h2
  rw [hunset] at h2
  have hRK : purifiedHardwiredKraus Rate Capacity table () (readInPort block update) (some v, ()) *
      ((1 : Matrix ((hardwiredSpec Rate Capacity Unit).In (readInPort block update)) _ ℂ) ⊗ₖ
        ((1 : Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ) ⊗ₖ
          unsetProj (Memory := Unit) (.capacityKeyIn block))) =
      (1 : Matrix ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update)) _ ℂ) ⊗ₖ
        knownProj Unit block v :=
    purifiedHardwiredReadKraus_mul_fixedLift_unsetProj table block htable update v
  have hY₀ : (MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table ()
      (readInPort block update) (some v, ()))).amplify E
        ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
          (PurifiedRegister Rate Capacity Unit))).branch () Z) =
      ((MatrixMap.conj (knownProj Unit block v)).amplifyLeft
        ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update))).amplify E
        ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
          (PurifiedRegister Rate Capacity Unit))).branch () Z) := by
    conv_lhs => rw [h2]
    rw [← LinearMap.comp_apply, ← MatrixMap.amplify_comp]
    refine congrArg (fun Φ ↦ MatrixMap.amplify Φ E _) ?_
    rw [MatrixMap.amplifyLeft_conj, MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, hRK]
  have hfixY : ∀ W, ((MatrixMap.conj (knownProj Unit block v)).amplifyLeft
        ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update))).amplify E
        (((MatrixMap.conj (knownProj Unit block v)).amplifyLeft
          ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update))).amplify E W) =
      ((MatrixMap.conj (knownProj Unit block v)).amplifyLeft
        ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update))).amplify E W := by
    intro W
    rw [← LinearMap.comp_apply, ← MatrixMap.amplify_comp, MatrixMap.amplifyLeft_conj,
      ← MatrixMap.conj_mul, ← mul_kronecker_mul, Matrix.one_mul, knownProj_mul_self]
  have hfix₀ := hfixY ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
    (PurifiedRegister Rate Capacity Unit))).branch () Z)
  rw [hY₀] at hY
  generalize ((MatrixMap.conj (knownProj Unit block v)).amplifyLeft
      ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update))).amplify E
      ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ
        (PurifiedRegister Rate Capacity Unit))).branch () Z) = Y₀ at hY hfix₀
  rw [hY] at hQ ⊢
  erw [QuantumRuntime.run_queryBind]
  rw [leafWeight_bind _ _ _ hQ, tsum_fintype,
    ← leafWeight_sum _ _ _ _ fun r ↦ DSubInstrument.posSemidef_branch_apply _ r hQ]
  have hfix : (MatrixMap.conj (knownProj Unit block v)).amplifyLeft
      (QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update) × E))
      ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
        ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update))
        (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀) =
      (SubInstrument.relabel (QuantumRuntime.queryEquivOut
        ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update))
        (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀ := by
    have h := LinearMap.congr_fun (QuantumRuntime.intertwines_relabel_queryEquivOut
      (MatrixMap.conj (knownProj Unit block v))
      ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update)) E ()) Y₀
    simp only [LinearMap.comp_apply] at h
    rw [hfix₀] at h
    exact h.symm
  have hr : ∀ r : Option Capacity × Option Capacity,
      ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep (programInPort block v) E
        (Equiv.refl (QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update) ×
          E)).carrier)).branch r
        ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
          ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update))
          (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀) =
      if r.2 = none then (MatrixMap.conj (knownProgram Unit block
          (discardKey Capacity r.1 * valueProj Capacity v) v)).amplifyLeft
          (QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update) × E))
          ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
            ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update))
            (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀)
      else 0 := by
    intro r
    have hP : purifiedHardwiredKraus Rate Capacity table () (programInPort block v) r *
        ((1 : Matrix ((hardwiredSpec Rate Capacity Unit).In (programInPort block v))
          ((hardwiredSpec Rate Capacity Unit).In (programInPort block v)) ℂ) ⊗ₖ
          knownProj Unit block v) =
        if r.2 = none then
          (1 : Matrix ((hardwiredSpec Rate Capacity Unit).Out (programInPort block v))
            ((hardwiredSpec Rate Capacity Unit).Out (programInPort block v)) ℂ) ⊗ₖ
            knownProgram Unit block (discardKey Capacity r.1 * valueProj Capacity v) v
        else 0 :=
      purifiedProgramKraus_mul_one_kronecker_knownProj block v r
    have hcomp : MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table ()
        (programInPort block v) r) ∘ₗ (MatrixMap.conj (knownProj Unit block v)).amplifyLeft
          ((hardwiredSpec Rate Capacity Unit).In (programInPort block v)) =
        if r.2 = none then (MatrixMap.conj (knownProgram Unit block
          (discardKey Capacity r.1 * valueProj Capacity v) v)).amplifyLeft
          ((hardwiredSpec Rate Capacity Unit).Out (programInPort block v)) else 0 := by
      rw [MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, hP]
      split_ifs
      · rw [MatrixMap.amplifyLeft_conj]
      · exact hconj0
    have hstep : ((purifiedHardwiredRuntime Rate Capacity table ()).queryStep
        (programInPort block v) E (Equiv.refl (QReg.of
          ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update) × E)).carrier)).branch r
        ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
          ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update))
          (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀) =
        (SubInstrument.relabel (QuantumRuntime.queryEquivOut
          ((hardwiredSpec Rate Capacity Unit).Out (programInPort block v))
          (PurifiedRegister Rate Capacity Unit) E)).branch ()
          ((MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table () (programInPort block v)
            r)).amplify E Y₀) :=
      (queryStep_purifiedHardwired_branch_apply table (programInPort block v)
        (A := QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update) × E)) E
        (Equiv.refl _) r _).trans
        (congrArg _ (congrArg _ (relabel_queryEquivIn_refl_queryEquivOut _)))
    have h3 : (MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table () (programInPort block v)
        r)).amplify E Y₀ =
        MatrixMap.amplify (if r.2 = none then (MatrixMap.conj (knownProgram Unit block
          (discardKey Capacity r.1 * valueProj Capacity v) v)).amplifyLeft
          ((hardwiredSpec Rate Capacity Unit).Out (programInPort block v)) else 0) E Y₀ := by
      calc _ = (MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table ()
              (programInPort block v) r)).amplify E
              (((MatrixMap.conj (knownProj Unit block v)).amplifyLeft
                ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update))).amplify E Y₀) :=
            by rw [hfix₀]
        _ = MatrixMap.amplify (MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table ()
              (programInPort block v) r) ∘ₗ (MatrixMap.conj (knownProj Unit block v)).amplifyLeft
                ((hardwiredSpec Rate Capacity Unit).In (programInPort block v))) E Y₀ := by
            rw [MatrixMap.amplify_comp]
            rfl
        _ = _ := by rw [hcomp]
    rw [hstep, h3]
    split_ifs
    · have h := LinearMap.congr_fun (QuantumRuntime.intertwines_relabel_queryEquivOut
        (MatrixMap.conj (knownProgram Unit block (discardKey Capacity r.1 * valueProj Capacity v)
          v)) ((hardwiredSpec Rate Capacity Unit).Out (programInPort block v)) E ()) Y₀
      exact h
    · rw [MatrixMap.amplify_zero]
      exact map_zero _
  refine (congrArg (fun Y ↦ leafWeight _ S Y) ?_).trans
    (leafWeight_sum_knownProgram I table () htable v (k v) (hk v) S _ hfix)
  change ∑ r : Option Capacity × Option Capacity, _ = _
  simp only [hr]
  exact sum_ite_snd_eq_none fun o ↦ (MatrixMap.conj (knownProgram Unit block
    (discardKey Capacity o * valueProj Capacity v) v)).amplifyLeft
    (QReg.of ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update) × E))
    ((SubInstrument.relabel (QuantumRuntime.queryEquivOut
      ((hardwiredSpec Rate Capacity Unit).Out (readInPort block update))
      (PurifiedRegister Rate Capacity Unit) E)).branch () Y₀)

end call

end leanSphincs.Quantum
