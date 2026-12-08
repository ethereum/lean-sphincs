module

public import leanSphincs.Quantum.SpongeEvent
public import leanSphincs.Quantum.MixedEventBound

@[expose] public section

/-!
# The hardwired runtime

Slice T3 of `quantum-security/qrpm-design.md` (§3.3, G3, and the program calls of §3.4, G4).
The register `HardwiredRegister Rate Capacity Memory` holds the three compressed databases, the
classical *hardwired cells* (`HardwiredCells`: cells of the three key tables whose value is fixed,
the design note's `LazyTable` domain), and a classical memory. The ports (`hardwiredSpec`):

* The three sponge ports (`spongeHardwired`): the compressed oracle on cells that are not
  hardwired, the fixed function on hardwired ones. Each is the table oracle of
  `(hardwired cell).getD (databases.lookup cell)` conjugated by the compression of every database
  cell (`hardwiredPort`).
* The read ports (`ReadPort`): the projective read of a cell in the decompressed basis,
  `Comp_cell |outcome⟩⟨outcome| Comp_cell` (`cellRead`), or the hardwired value; the outcome and
  the memory before the read are returned, and the memory becomes `update memory outcome`. These
  are the design note's "classical read ports" by which the challenger's searches read a cell
  (§3.3).
* The program ports (`ProgramPort`): hardwire a cell to a value, discarding the database content
  of the cell (`cellDiscard`); the old database content and the old hardwired value are
  returned. These are the design note's "program calls" by which a disclosed value fixes a cell
  (§3.4).

Runtime 1 (`spongeHardwiredReadRuntime`, signature `hardwiredReadSpec`) has the sponge and read
ports; the hardwired runtime (`spongeHardwiredRuntime`, signature `hardwiredSpec`) adds the
program ports. Every classical port is a complete family of Kraus operators classical on the
hardwired cells and the memory (`classicalKraus`). Nothing in this file depends on the scheme.
-/

open Matrix
open scoped Kronecker ENNReal

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## Classical Kraus operators -/

section classical

variable {QuantumPart ClassicalPart : Type} [Fintype QuantumPart] [DecidableEq QuantumPart]
  [Fintype ClassicalPart] [DecidableEq ClassicalPart]

/-- A Kraus operator classical on the factor `ClassicalPart`: on the classical states `b` with
`accepts b` it moves `b` to `move b` and applies `act b` to the factor `QuantumPart`; it
annihilates the other classical states. -/
def classicalKraus (accepts : ClassicalPart → Prop) [DecidablePred accepts]
    (move : ClassicalPart → ClassicalPart)
    (act : ClassicalPart → Matrix QuantumPart QuantumPart ℂ) :
    Matrix (QuantumPart × ClassicalPart) (QuantumPart × ClassicalPart) ℂ :=
  Matrix.of fun s' s ↦ if accepts s.2 ∧ s'.2 = move s.2 then act s.2 s'.1 s.1 else 0

omit [Fintype QuantumPart] [DecidableEq QuantumPart] [Fintype ClassicalPart] in
theorem classicalKraus_apply (accepts : ClassicalPart → Prop) [DecidablePred accepts]
    (move : ClassicalPart → ClassicalPart) (act : ClassicalPart → Matrix QuantumPart QuantumPart ℂ)
    (s' s : QuantumPart × ClassicalPart) :
    classicalKraus accepts move act s' s =
      if accepts s.2 ∧ s'.2 = move s.2 then act s.2 s'.1 s.1 else 0 :=
  rfl

omit [DecidableEq QuantumPart] in
/-- If `move` is injective on `accepts`, the Gram operator of a classical Kraus operator is block
diagonal. -/
theorem conjTranspose_classicalKraus_mul_self (accepts : ClassicalPart → Prop)
    [DecidablePred accepts] (move : ClassicalPart → ClassicalPart)
    (act : ClassicalPart → Matrix QuantumPart QuantumPart ℂ)
    (hmove : ∀ b b', accepts b → accepts b' → move b = move b' → b = b') :
    (classicalKraus accepts move act)ᴴ * classicalKraus accepts move act =
      blockDiagonal fun b ↦ if accepts b then (act b)ᴴ * act b else 0 := by
  ext ⟨t, b⟩ ⟨t'', b''⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, classicalKraus_apply, blockDiagonal_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  by_cases hb : accepts b
  · rw [Finset.sum_eq_single (move b) (fun b' _ hb' ↦ by
        have : ¬ (accepts b ∧ b' = move b) := fun h ↦ hb' h.2
        simp [this]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hb'' : accepts b'' ∧ move b = move b''
    · obtain ⟨hp'', he⟩ := hb''
      obtain rfl := hmove b b'' hb hp'' he
      simp [hb, Matrix.mul_apply, conjTranspose_apply]
    · have hne : b ≠ b'' := fun h ↦ hb'' ⟨h ▸ hb, h ▸ rfl⟩
      simp only [hb, true_and, ↓reduceIte, hne]
      refine Finset.sum_eq_zero fun t' _ ↦ ?_
      have : ¬ (accepts b'' ∧ move b = move b'') := hb''
      simp only [this, ↓reduceIte, mul_zero]
  · simp [hb]

/-- **Completeness of a classical Kraus family.** If every `move r` is injective on `accepts r`
and, for every classical state, the Gram operators of the branches that accept it add up to the
identity, the Kraus operators (with a trivial public register) form a complete family. -/
theorem sum_conjTranspose_classicalKraus_mul_self {ι : Type} [Fintype ι]
    (accepts : ι → ClassicalPart → Prop) [∀ r, DecidablePred (accepts r)]
    (move : ι → ClassicalPart → ClassicalPart)
    (act : ι → ClassicalPart → Matrix QuantumPart QuantumPart ℂ)
    (hmove : ∀ r b b', accepts r b → accepts r b' → move r b = move r b' → b = b')
    (hact : ∀ b, ∑ r, (if accepts r b then (act r b)ᴴ * act r b else 0) = 1) :
    ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (accepts r) (move r) (act r))ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (accepts r) (move r) (act r)) = 1 := by
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    conjTranspose_classicalKraus_mul_self _ _ _ (hmove _)]
  ext ⟨u, t, b⟩ ⟨u', t', b'⟩
  have h := congrFun (congrFun (hact b) t) t'
  simp only [Matrix.sum_apply, kroneckerMap_apply, blockDiagonal_apply] at h ⊢
  rw [← Finset.mul_sum, Matrix.one_apply, Matrix.one_apply]
  by_cases hbb : b = b'
  · subst hbb
    simp only [↓reduceIte, h, Matrix.one_apply, Prod.mk.injEq, Subsingleton.elim u u', true_and,
      one_mul, and_true]
  · simp [hbb]

end classical

/-- A sum of Kronecker products with a common right factor. -/
theorem sum_kronecker_left {ι l m : Type*} (s : Finset ι) (A : ι → Matrix l l ℂ)
    (B : Matrix m m ℂ) : ∑ r ∈ s, A r ⊗ₖ B = (∑ r ∈ s, A r) ⊗ₖ B := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

/-- A sum of Kronecker products with a common left factor. -/
theorem sum_kronecker_right {ι l m : Type*} (s : Finset ι) (A : Matrix l l ℂ)
    (B : ι → Matrix m m ℂ) : ∑ r ∈ s, A ⊗ₖ B r = A ⊗ₖ ∑ r ∈ s, B r := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]

/-! ## One-cell operators on a database -/

section cell

variable {Cell Value : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Value] [DecidableEq Value]

/-- The read of `cell` in the decompressed basis with outcome `outcome`, on a database whose
`cell` is hardwired to `hardwired cell`: the projector `Comp_cell |outcome⟩⟨outcome| Comp_cell`
when `cell` is not hardwired; when it is hardwired to `v`, the identity on the outcome `some v`
and zero on the others. -/
noncomputable def cellRead (hardwired : Database Cell Value) (cell : Cell)
    (outcome : Option Value) :
    Matrix (Database Cell Value) (Database Cell Value) ℂ :=
  match hardwired cell with
  | some v => if outcome = some v then 1 else 0
  | none =>
    compressAt Value cell * diagonal (fun D ↦ if D cell = outcome then 1 else 0) *
      compressAt Value cell

/-- Discarding the content `outcome` of `cell`: `|D[cell ↦ ⊥]⟩⟨D|` on the databases with
`D cell = outcome`. -/
def cellDiscard (cell : Cell) (outcome : Option Value) :
    Matrix (Database Cell Value) (Database Cell Value) ℂ :=
  Matrix.of fun D' D ↦ if D cell = outcome ∧ D' = Function.update D cell none then 1 else 0

theorem conjTranspose_cellRead (hardwired : Database Cell Value) (cell : Cell)
    (outcome : Option Value) :
    (cellRead hardwired cell outcome)ᴴ = cellRead hardwired cell outcome := by
  unfold cellRead
  split
  · split_ifs <;> simp
  · have hd : (diagonal fun D : Database Cell Value ↦ if D cell = outcome then (1 : ℂ) else 0)ᴴ =
        diagonal fun D ↦ if D cell = outcome then 1 else 0 := by
      rw [diagonal_conjTranspose]
      congr 1
      funext D
      simp only [Pi.star_apply]
      split_ifs <;> simp
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_compressAt, hd, Matrix.mul_assoc]

variable [Nonempty Value]

/-- The reads of a cell form a complete projective measurement. -/
theorem sum_conjTranspose_cellRead_mul_self (hardwired : Database Cell Value) (cell : Cell) :
    ∑ outcome, (cellRead hardwired cell outcome)ᴴ * cellRead hardwired cell outcome = 1 := by
  simp only [conjTranspose_cellRead]
  unfold cellRead
  split
  · next v _ =>
    rw [Finset.sum_eq_single (some v) (fun outcome _ ho ↦ by simp [ho]) (by simp)]
    simp
  · have hd : ∀ outcome : Option Value,
        diagonal (fun D : Database Cell Value ↦ if D cell = outcome then (1 : ℂ) else 0) *
          diagonal (fun D ↦ if D cell = outcome then 1 else 0) =
        diagonal fun D ↦ if D cell = outcome then 1 else 0 :=
      fun outcome ↦ by
        rw [diagonal_mul_diagonal]
        congr 1
        funext D
        split_ifs <;> simp
    have hsum : ∑ outcome : Option Value, diagonal (fun D : Database Cell Value ↦
        if D cell = outcome then (1 : ℂ) else 0) = 1 := by
      ext D D'
      by_cases he : D = D'
      · subst he
        simp [Matrix.sum_apply]
      · simp [Matrix.sum_apply, he]
    calc ∑ outcome, compressAt Value cell * diagonal (fun D ↦ if D cell = outcome then 1 else 0) *
          compressAt Value cell *
          (compressAt Value cell * diagonal (fun D ↦ if D cell = outcome then 1 else 0) *
            compressAt Value cell)
        = ∑ outcome, compressAt Value cell *
            diagonal (fun D : Database Cell Value ↦ if D cell = outcome then (1 : ℂ) else 0) *
            compressAt Value cell := by
          refine Finset.sum_congr rfl fun outcome _ ↦ ?_
          calc _ = compressAt Value cell * diagonal (fun D ↦ if D cell = outcome then 1 else 0) *
                (compressAt Value cell * compressAt Value cell) *
                diagonal (fun D ↦ if D cell = outcome then 1 else 0) * compressAt Value cell := by
                simp only [Matrix.mul_assoc]
            _ = _ := by
                rw [compressAt_mul_self, Matrix.mul_one, Matrix.mul_assoc
                  (compressAt Value cell), hd]
      _ = 1 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, Matrix.mul_one, compressAt_mul_self]

omit [Nonempty Value] in
/-- Discarding the content of a cell is a complete family. -/
theorem sum_conjTranspose_cellDiscard_mul_self (cell : Cell) :
    ∑ outcome, (cellDiscard (Value := Value) cell outcome)ᴴ * cellDiscard cell outcome = 1 := by
  ext D D''
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, cellDiscard, of_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single (Function.update D cell none)]
  · rw [Finset.sum_eq_single (D cell) (fun outcome _ ho ↦ by simp [Ne.symm ho]) (by simp)]
    by_cases he : D = D''
    · subst he
      simp
    · have : ¬ (D'' cell = D cell ∧
          Function.update D cell none = Function.update D'' cell none) := by
        rintro ⟨h₁, h₂⟩
        refine he (funext fun x ↦ ?_)
        by_cases hx : x = cell
        · subst hx
          exact h₁.symm
        · simpa [Function.update_of_ne hx] using congrFun h₂ x
      simp [this, he]
  · intro D' _ hD'
    refine Finset.sum_eq_zero fun outcome _ ↦ ?_
    have : ¬ (D cell = outcome ∧ D' = Function.update D cell none) := fun h ↦ hD' h.2
    simp [this]
  · simp

omit [Nonempty Value] in
/-- A nonzero entry of a one-cell compression leaves the other cells unchanged. -/
theorem compressAt_apply_ne_zero {cell : Cell} {D D' : Database Cell Value}
    (h : compressAt Value cell D D' ≠ 0) (x : Cell) (hx : x ≠ cell) : D x = D' x := by
  rw [compressAt, piKron_apply] at h
  have h' := (Finset.prod_ne_zero_iff.mp h) x (Finset.mem_univ x)
  rw [Pi.mulSingle_eq_of_ne hx, Matrix.one_apply] at h'
  by_contra hne
  exact h' (by simp [hne])

omit [Nonempty Value] in
/-- A nonzero entry of a read leaves the other cells unchanged. -/
theorem cellRead_apply_ne_zero {hardwired : Database Cell Value} {cell : Cell}
    {outcome : Option Value} {D' D : Database Cell Value}
    (h : cellRead hardwired cell outcome D' D ≠ 0) (x : Cell) (hx : x ≠ cell) : D' x = D x := by
  rcases hw : hardwired cell with _ | v
  · simp only [cellRead, hw] at h
    rw [Matrix.mul_apply] at h
    obtain ⟨D₁, -, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [mul_diagonal] at h₁
    have ha := left_ne_zero_of_mul (left_ne_zero_of_mul h₁)
    have hb := right_ne_zero_of_mul h₁
    rw [compressAt_apply_ne_zero ha x hx, compressAt_apply_ne_zero hb x hx]
  · simp only [cellRead, hw] at h
    split_ifs at h
    · rw [Matrix.one_apply] at h
      split_ifs at h with hD
      · rw [hD]
      · exact absurd rfl h
    · exact absurd rfl h

omit [Fintype Value] [DecidableEq Value] [Nonempty Value] in
/-- A database that differs from `D` at most at `cell` has at most one more entry. -/
theorem size_le_of_eq_off {cell : Cell} {D D' : Database Cell Value}
    (h : ∀ x, x ≠ cell → D' x = D x) : D'.size ≤ D.size + 1 := by
  have hD : D' = Function.update D cell (D' cell) := by
    funext x
    by_cases hx : x = cell
    · subst hx
      simp
    · rw [Function.update_of_ne hx, h x hx]
  rw [hD]
  exact Database.size_update_le D cell _

omit [Fintype Value] [Nonempty Value] in
theorem cellDiscard_apply_ne_zero {cell : Cell} {outcome : Option Value}
    {D' D : Database Cell Value} (h : cellDiscard cell outcome D' D ≠ 0) (x : Cell)
    (hx : x ≠ cell) : D' x = D x := by
  simp only [cellDiscard, of_apply] at h
  split_ifs at h with hD
  · rw [hD.2, Function.update_of_ne hx]
  · exact absurd rfl h

end cell

/-! ## Hardwired cells and the register -/

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity]

variable (Rate Capacity) in
/-- The hardwired cells of the three key tables, with their values: three classical partial
functions, in the order of `SpongeDatabaseRegister`. -/
abbrev HardwiredCells := SpongeDatabaseRegister Rate Capacity

variable (Rate Capacity) in
/-- The register of the hardwired runtime: the databases, the hardwired cells, and a classical
memory. -/
abbrev HardwiredRegister (Memory : Type) :=
  SpongeDatabaseRegister Rate Capacity × HardwiredCells Rate Capacity × Memory

/-- The hardwired cells over the database cells. -/
def hardwiredView (hardwired : HardwiredCells Rate Capacity)
    (databases : SpongeDatabaseRegister Rate Capacity) : SpongeDatabaseRegister Rate Capacity :=
  (fun block ↦ (hardwired.1 block).or (databases.1 block),
    fun rateMid ↦ (hardwired.2.1 rateMid).or (databases.2.1 rateMid),
    fun capacity ↦ (hardwired.2.2 capacity).or (databases.2.2 capacity))

/-- The hardwired cells over the database cells, as database triples. -/
def hardwiredUnion (hardwired : HardwiredCells Rate Capacity)
    (databases : SpongeDatabaseRegister Rate Capacity) : SpongeDatabases Rate Capacity :=
  (hardwiredView hardwired databases).toSpongeDatabases

/-- The database triples of an event of the hardwired register at the classical data
`(hardwired, memory)`. -/
def eventSlice {Memory : Type} (event : Set (HardwiredRegister Rate Capacity Memory))
    (hardwired : HardwiredCells Rate Capacity) (memory : Memory) :
    Set (SpongeDatabases Rate Capacity) :=
  {databases |
    ((databases.capacityKeyIn, databases.capacityKeyOut, databases.rateKey), hardwired, memory) ∈
      event}

/-! ## The classical ports -/

variable (Rate Capacity) in
/-- The read ports of the hardwired runtime. -/
inductive ReadPort (Memory : Type) where
  /-- Read the cell `block` of `capacityKeyIn`, updating the memory with `update`. -/
  | readCapacityKeyIn (block : Rate) (update : Memory → Option Capacity → Memory)
  /-- Read the cell `rateMid` of `capacityKeyOut`, updating the memory with `update`. -/
  | readCapacityKeyOut (rateMid : Rate) (update : Memory → Option Capacity → Memory)
  /-- Read the cell `capacity` of `rateKey`, updating the memory with `update`. -/
  | readRateKey (capacity : Capacity) (update : Memory → Option Rate → Memory)

/-- The classical result of a read: the outcome and the memory before the read. -/
@[reducible]
def ReadPort.Result {Memory : Type} : ReadPort Rate Capacity Memory → Type
  | .readCapacityKeyIn .. => Option Capacity × Memory
  | .readCapacityKeyOut .. => Option Capacity × Memory
  | .readRateKey .. => Option Rate × Memory

variable (Rate Capacity) in
/-- The program ports of the hardwired runtime. -/
inductive ProgramPort where
  /-- Hardwire the cell `block` of `capacityKeyIn` to `value`. -/
  | programCapacityKeyIn (block : Rate) (value : Capacity)
  /-- Hardwire the cell `rateMid` of `capacityKeyOut` to `value`. -/
  | programCapacityKeyOut (rateMid : Rate) (value : Capacity)
  /-- Hardwire the cell `capacity` of `rateKey` to `value`. -/
  | programRateKey (capacity : Capacity) (value : Rate)

/-- The classical result of programming a cell: its database content and hardwired value
before. -/
@[reducible]
def ProgramPort.Result : ProgramPort Rate Capacity → Type
  | .programCapacityKeyIn .. => Option Capacity × Option Capacity
  | .programCapacityKeyOut .. => Option Capacity × Option Capacity
  | .programRateKey .. => Option Rate × Option Rate

variable (Rate Capacity) in
/-- The signature of the read ports: trivial public registers, classical results. -/
@[reducible]
def readPortSpec (Memory : Type) : QuantumOracleSpec.{0, 0} where
  Port := ReadPort Rate Capacity Memory
  In _ := QReg.of Unit
  Out _ := QReg.of Unit
  Result := ReadPort.Result

variable (Rate Capacity) in
/-- The signature of the program ports: trivial public registers, classical results. -/
@[reducible]
def programPortSpec : QuantumOracleSpec.{0, 0} where
  Port := ProgramPort Rate Capacity
  In _ := QReg.of Unit
  Out _ := QReg.of Unit
  Result := ProgramPort.Result

variable (Rate Capacity) in
/-- The signature of runtime 1: the three sponge ports, then the read ports. -/
@[reducible]
def hardwiredReadSpec (Memory : Type) : QuantumOracleSpec.{0, 0} :=
  (spongeKeySpec Rate Capacity).sum (readPortSpec Rate Capacity Memory)

variable (Rate Capacity) in
/-- The signature of the hardwired runtime: the sponge and read ports, then the program ports. -/
@[reducible]
def hardwiredSpec (Memory : Type) : QuantumOracleSpec.{0, 0} :=
  (hardwiredReadSpec Rate Capacity Memory).sum (programPortSpec Rate Capacity)

/-- The classical ports: `false` on the sponge ports, `true` on the read and program ports. -/
def hardwiredIsClassical {Memory : Type} : (hardwiredSpec Rate Capacity Memory).Port → Bool
  | .inl (.inl _) => false
  | .inl (.inr _) => true
  | .inr _ => true

variable {Memory : Type} [Fintype Memory] [DecidableEq Memory]

/-- Decidable equality of the hardwired register, named so that instance search stays small. -/
instance (priority := high) HardwiredRegister.instDecidableEq :
    DecidableEq (HardwiredRegister Rate Capacity Memory) :=
  inferInstanceAs (DecidableEq
    (SpongeDatabaseRegister Rate Capacity × SpongeDatabaseRegister Rate Capacity × Memory))

/-- The hardwired register is finite. -/
instance (priority := high) HardwiredRegister.instFintype :
    Fintype (HardwiredRegister Rate Capacity Memory) :=
  inferInstanceAs (Fintype
    (SpongeDatabaseRegister Rate Capacity × SpongeDatabaseRegister Rate Capacity × Memory))

/-- The Kraus operator of a read of the cell `block` of `capacityKeyIn` with outcome
`r = (outcome, memory)`. -/
noncomputable def readKrausCapacityKeyIn (block : Rate)
    (update : Memory → Option Capacity → Memory) (r : Option Capacity × Memory) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.2 = r.2)
    (fun b ↦ (b.1, update r.2 r.1))
    fun b ↦ cellRead b.1.1 block r.1 ⊗ₖ
      (1 : Matrix (Database Rate Capacity × Database Capacity Rate) _ ℂ)

/-- The Kraus operator of a read of the cell `rateMid` of `capacityKeyOut` with outcome
`r = (outcome, memory)`. -/
noncomputable def readKrausCapacityKeyOut (rateMid : Rate)
    (update : Memory → Option Capacity → Memory) (r : Option Capacity × Memory) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.2 = r.2)
    (fun b ↦ (b.1, update r.2 r.1))
    fun b ↦ (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      (cellRead b.1.2.1 rateMid r.1 ⊗ₖ
        (1 : Matrix (Database Capacity Rate) (Database Capacity Rate) ℂ))

/-- The Kraus operator of a read of the cell `capacity` of `rateKey` with outcome
`r = (outcome, memory)`. -/
noncomputable def readKrausRateKey (capacity : Capacity)
    (update : Memory → Option Rate → Memory) (r : Option Rate × Memory) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.2 = r.2)
    (fun b ↦ (b.1, update r.2 r.1))
    fun b ↦ (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      ((1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
        cellRead b.1.2.2 capacity r.1)

/-- The Kraus operator of hardwiring the cell `block` of `capacityKeyIn` to `value`, with outcome
`r = (old database content, old hardwired value)`. -/
noncomputable def programKrausCapacityKeyIn (block : Rate) (value : Capacity)
    (r : Option Capacity × Option Capacity) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.1.1 block = r.2)
    (fun b ↦ ((Function.update b.1.1 block (some value), b.1.2), b.2))
    fun _ ↦ cellDiscard block r.1 ⊗ₖ
      (1 : Matrix (Database Rate Capacity × Database Capacity Rate) _ ℂ)

/-- The Kraus operator of hardwiring the cell `rateMid` of `capacityKeyOut` to `value`, with
outcome `r = (old database content, old hardwired value)`. -/
noncomputable def programKrausCapacityKeyOut (rateMid : Rate) (value : Capacity)
    (r : Option Capacity × Option Capacity) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.1.2.1 rateMid = r.2)
    (fun b ↦ ((b.1.1, Function.update b.1.2.1 rateMid (some value), b.1.2.2), b.2))
    fun _ ↦ (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      (cellDiscard rateMid r.1 ⊗ₖ (1 : Matrix (Database Capacity Rate) (Database Capacity Rate) ℂ))

/-- The Kraus operator of hardwiring the cell `capacity` of `rateKey` to `value`, with outcome
`r = (old database content, old hardwired value)`. -/
noncomputable def programKrausRateKey (capacity : Capacity) (value : Rate)
    (r : Option Rate × Option Rate) :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  classicalKraus (fun b : HardwiredCells Rate Capacity × Memory ↦ b.1.2.2 capacity = r.2)
    (fun b ↦ ((b.1.1, b.1.2.1, Function.update b.1.2.2 capacity (some value)), b.2))
    fun _ ↦ (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
      ((1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
        cellDiscard capacity r.1)

/-- The Kraus operators of a read of `capacityKeyIn` form a complete family. -/
theorem sum_readKrausCapacityKeyIn [Nonempty Capacity] (block : Rate)
    (update : Memory → Option Capacity → Memory) :
    ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausCapacityKeyIn block update r)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausCapacityKeyIn block update r) = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ Prod.ext (Prod.mk.inj he).1 (hb.trans hb'.symm)) fun b ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [sum_kronecker_left, sum_conjTranspose_cellRead_mul_self, one_kronecker_one]

omit [Fintype Memory] [DecidableEq Memory] in
/-- Updating a cell to a fixed value is injective on the functions with a fixed value there. -/
theorem update_eq_update_iff {α β : Type*} [DecidableEq α] {f g : α → β} {a : α} {v : β}
    (ha : f a = g a) (h : Function.update f a v = Function.update g a v) : f = g := by
  funext x
  by_cases hx : x = a
  · subst hx
    exact ha
  · simpa [Function.update_of_ne hx] using congrFun h x

/-- The Kraus operators of a read of `capacityKeyOut` form a complete family. -/
theorem sum_readKrausCapacityKeyOut [Nonempty Capacity] (rateMid : Rate)
    (update : Memory → Option Capacity → Memory) :
    ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausCapacityKeyOut rateMid update r)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausCapacityKeyOut rateMid update r) = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ Prod.ext (Prod.mk.inj he).1 (hb.trans hb'.symm)) fun b ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [sum_kronecker_right, sum_kronecker_left, sum_conjTranspose_cellRead_mul_self,
    one_kronecker_one, one_kronecker_one]

/-- The Kraus operators of a read of `rateKey` form a complete family. -/
theorem sum_readKrausRateKey [Nonempty Rate] (capacity : Capacity)
    (update : Memory → Option Rate → Memory) :
    ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausRateKey capacity update r)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausRateKey capacity update r) = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ Prod.ext (Prod.mk.inj he).1 (hb.trans hb'.symm)) fun b ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [sum_kronecker_right, sum_kronecker_right, sum_conjTranspose_cellRead_mul_self,
    one_kronecker_one, one_kronecker_one]

/-- The Kraus operators of programming a cell of `capacityKeyIn` form a complete family. -/
theorem sum_programKrausCapacityKeyIn (block : Rate) (value : Capacity) :
    ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ programKrausCapacityKeyIn (Memory := Memory) block value r)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ programKrausCapacityKeyIn block value r) = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ ?_) fun b ↦ ?_
  · obtain ⟨h₁₂, h₃⟩ := Prod.mk.inj he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h₁₂
    exact Prod.ext (Prod.ext (update_eq_update_iff (hb.trans hb'.symm) h₁) h₂) h₃
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    rw [sum_kronecker_left, sum_conjTranspose_cellDiscard_mul_self, one_kronecker_one]

/-- The Kraus operators of programming a cell of `capacityKeyOut` form a complete family. -/
theorem sum_programKrausCapacityKeyOut (rateMid : Rate) (value : Capacity) :
    ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ
        programKrausCapacityKeyOut (Memory := Memory) rateMid value r)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ programKrausCapacityKeyOut rateMid value r) = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ ?_) fun b ↦ ?_
  · obtain ⟨h₁, h₃⟩ := Prod.mk.inj he
    obtain ⟨h₀, h₁⟩ := Prod.mk.inj h₁
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h₁
    exact Prod.ext (Prod.ext h₀ (Prod.ext (update_eq_update_iff (hb.trans hb'.symm) h₁) h₂)) h₃
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    rw [sum_kronecker_right, sum_kronecker_left, sum_conjTranspose_cellDiscard_mul_self,
      one_kronecker_one, one_kronecker_one]

/-- The Kraus operators of programming a cell of `rateKey` form a complete family. -/
theorem sum_programKrausRateKey (capacity : Capacity) (value : Rate) :
    ∑ r, ((1 : Matrix Unit Unit ℂ) ⊗ₖ programKrausRateKey (Memory := Memory) capacity value r)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ programKrausRateKey capacity value r) = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ ?_) fun b ↦ ?_
  · obtain ⟨h₁, h₃⟩ := Prod.mk.inj he
    obtain ⟨h₀, h₁⟩ := Prod.mk.inj h₁
    obtain ⟨h₂, h₁⟩ := Prod.mk.inj h₁
    exact Prod.ext (Prod.ext h₀ (Prod.ext h₂ (update_eq_update_iff (hb.trans hb'.symm) h₁))) h₃
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    rw [sum_kronecker_right, sum_kronecker_right, sum_conjTranspose_cellDiscard_mul_self,
      one_kronecker_one, one_kronecker_one]

/-- The Kraus operators of the read ports, with their trivial public register. -/
noncomputable def readPortKraus : (port : ReadPort Rate Capacity Memory) → port.Result →
    Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ
  | .readCapacityKeyIn block update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausCapacityKeyIn block update r
  | .readCapacityKeyOut rateMid update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausCapacityKeyOut rateMid update r
  | .readRateKey capacity update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausRateKey capacity update r

/-- The Kraus operators of the program ports, with their trivial public register. -/
noncomputable def programPortKraus : (port : ProgramPort Rate Capacity) → port.Result →
    Matrix (Unit × HardwiredRegister Rate Capacity Memory)
      (Unit × HardwiredRegister Rate Capacity Memory) ℂ
  | .programCapacityKeyIn block value, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ programKrausCapacityKeyIn block value r
  | .programCapacityKeyOut rateMid value, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ programKrausCapacityKeyOut rateMid value r
  | .programRateKey capacity value, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ programKrausRateKey capacity value r

/-- The read ports as subinstruments: complete families of Kraus operators. -/
noncomputable def readPortStep [Nonempty Rate] [Nonempty Capacity] :
    (port : ReadPort Rate Capacity Memory) →
      SubInstrument (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) port.Result
  | .readCapacityKeyIn block update =>
    SubInstrument.ofKraus (readPortKraus (.readCapacityKeyIn block update))
      (sum_readKrausCapacityKeyIn block update)
  | .readCapacityKeyOut rateMid update =>
    SubInstrument.ofKraus (readPortKraus (.readCapacityKeyOut rateMid update))
      (sum_readKrausCapacityKeyOut rateMid update)
  | .readRateKey capacity update =>
    SubInstrument.ofKraus (readPortKraus (.readRateKey capacity update))
      (sum_readKrausRateKey capacity update)

/-- The program ports as subinstruments: complete families of Kraus operators. -/
noncomputable def programPortStep :
    (port : ProgramPort Rate Capacity) →
      SubInstrument (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) port.Result
  | .programCapacityKeyIn block value =>
    SubInstrument.ofKraus (programPortKraus (.programCapacityKeyIn block value))
      (sum_programKrausCapacityKeyIn block value)
  | .programCapacityKeyOut rateMid value =>
    SubInstrument.ofKraus (programPortKraus (.programCapacityKeyOut rateMid value))
      (sum_programKrausCapacityKeyOut rateMid value)
  | .programRateKey capacity value =>
    SubInstrument.ofKraus (programPortKraus (.programRateKey capacity value))
      (sum_programKrausRateKey capacity value)

/-- The branches of a read port are the Kraus maps of `readPortKraus`. -/
theorem readPortStep_branch [Nonempty Rate] [Nonempty Capacity]
    (port : ReadPort Rate Capacity Memory) (r : port.Result) :
    (readPortStep port).branch r = MatrixMap.conj (readPortKraus port r) := by
  cases port <;> rfl

/-- The branches of a program port are the Kraus maps of `programPortKraus`. -/
theorem programPortStep_branch (port : ProgramPort Rate Capacity) (r : port.Result) :
    (programPortStep (Memory := Memory) port).branch r =
      MatrixMap.conj (programPortKraus port r) := by
  cases port <;> rfl

/-! ## The sponge ports -/

variable [AddCommGroup Rate] [AddCommGroup Capacity]

variable (Rate Capacity Memory) in
/-- Compressing every database cell of the hardwired register. -/
noncomputable def compressHardwiredRegister :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  compressSpongeDatabases Rate Capacity ⊗ₖ
    (1 : Matrix (HardwiredCells Rate Capacity × Memory) (HardwiredCells Rate Capacity × Memory) ℂ)

omit [Fintype Memory] [DecidableEq Memory] [AddCommGroup Rate] [AddCommGroup Capacity] in
theorem conjTranspose_compressHardwiredRegister [Fintype Memory] [DecidableEq Memory] :
    (compressHardwiredRegister Rate Capacity Memory)ᴴ =
      compressHardwiredRegister Rate Capacity Memory := by
  rw [compressHardwiredRegister, conjTranspose_kronecker, conjTranspose_compressSpongeDatabases,
    conjTranspose_one]

theorem compressHardwiredRegister_mul_self :
    compressHardwiredRegister Rate Capacity Memory *
      compressHardwiredRegister Rate Capacity Memory = 1 := by
  rw [compressHardwiredRegister, ← mul_kronecker_mul, compressSpongeDatabases_mul_self,
    Matrix.one_mul, one_kronecker_one]

/-- A port of the hardwired runtime: the table oracle of `read` conjugated by the compression of
every database cell. -/
noncomputable def hardwiredPort {Cell Value : Type} [Fintype Cell] [DecidableEq Cell]
    [Fintype Value] [DecidableEq Value] [AddCommGroup Value]
    (read : HardwiredRegister Rate Capacity Memory → Cell → Value) :
    Matrix ((Cell × Value) × HardwiredRegister Rate Capacity Memory)
      ((Cell × Value) × HardwiredRegister Rate Capacity Memory) ℂ :=
  ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressHardwiredRegister Rate Capacity Memory) *
    tableOracle read *
    ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressHardwiredRegister Rate Capacity Memory)

theorem hardwiredPort_mem_unitaryGroup {Cell Value : Type} [Fintype Cell] [DecidableEq Cell]
    [Fintype Value] [DecidableEq Value] [AddCommGroup Value]
    (read : HardwiredRegister Rate Capacity Memory → Cell → Value) :
    hardwiredPort read ∈
      unitaryGroup ((Cell × Value) × HardwiredRegister Rate Capacity Memory) ℂ := by
  have hCh : ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
      compressHardwiredRegister Rate Capacity Memory)ᴴ =
      (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
        compressHardwiredRegister Rate Capacity Memory := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_compressHardwiredRegister]
  have hCC : ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
      compressHardwiredRegister Rate Capacity Memory) *
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
        compressHardwiredRegister Rate Capacity Memory) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, compressHardwiredRegister_mul_self,
      one_kronecker_one]
  have hC : ∀ N : Matrix ((Cell × Value) × HardwiredRegister Rate Capacity Memory)
      ((Cell × Value) × HardwiredRegister Rate Capacity Memory) ℂ,
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
        compressHardwiredRegister Rate Capacity Memory) *
        (((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
          compressHardwiredRegister Rate Capacity Memory) * N) = N := fun N ↦ by
    rw [← Matrix.mul_assoc, hCC, Matrix.one_mul]
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hardwiredPort]
  simp only [conjTranspose_mul, hCh, Matrix.mul_assoc, hC]
  rw [← Matrix.mul_assoc (tableOracle read)ᴴ, conjTranspose_tableOracle_mul_self, Matrix.one_mul,
    hCC]

variable (Rate Capacity) in
/-- **The hardwired sponge oracles.** The register holds the databases, the hardwired cells and
the memory, started at `(∅, hardwired₀, memory₀)`; each port answers with the hardwired value on
a hardwired cell and as the compressed oracle on the others. -/
@[reducible]
noncomputable def spongeHardwired (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    EmulatedOracle SpongeKeyPort (spongeKeyRegister Rate Capacity) where
  S := QReg.of (HardwiredRegister Rate Capacity Memory)
  init := SubState.basis ((Database.empty, Database.empty, Database.empty), hardwired₀, memory₀)
  U
    | .capacityKeyIn => hardwiredPort fun s : HardwiredRegister Rate Capacity Memory ↦
        fun block ↦ (s.2.1.1 block).getD (s.1.1.lookup block)
    | .capacityKeyOut => hardwiredPort fun s : HardwiredRegister Rate Capacity Memory ↦
        fun rateMid ↦ (s.2.1.2.1 rateMid).getD (s.1.2.1.lookup rateMid)
    | .rateKey => hardwiredPort fun s : HardwiredRegister Rate Capacity Memory ↦
        fun capacity ↦ (s.2.1.2.2 capacity).getD (s.1.2.2.lookup capacity)
  unitary
    | .capacityKeyIn => hardwiredPort_mem_unitaryGroup _
    | .capacityKeyOut => hardwiredPort_mem_unitaryGroup _
    | .rateKey => hardwiredPort_mem_unitaryGroup _

variable (Rate Capacity) in
/-- **Runtime 1.** The sponge ports of `spongeHardwired` and the read ports of `readPortStep`,
on one register started at `(∅, hardwired₀, memory₀)`. -/
noncomputable def spongeHardwiredReadRuntime [Nonempty Rate] [Nonempty Capacity]
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    QuantumRuntime (hardwiredReadSpec Rate Capacity Memory) :=
  ((spongeHardwired Rate Capacity hardwired₀ memory₀).toRuntime :
    QuantumRuntime (spongeKeySpec Rate Capacity)).extend
    (t := readPortSpec Rate Capacity Memory) readPortStep

variable (Rate Capacity) in
/-- **The hardwired runtime.** Runtime 1 with the program ports of `programPortStep`. -/
noncomputable def spongeHardwiredRuntime [Nonempty Rate] [Nonempty Capacity]
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    QuantumRuntime (hardwiredSpec Rate Capacity Memory) :=
  (spongeHardwiredReadRuntime Rate Capacity hardwired₀ memory₀).extend
    (t := programPortSpec Rate Capacity) programPortStep

theorem spongeHardwiredRuntime_step_sponge [Nonempty Rate] [Nonempty Capacity]
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) (port : SpongeKeyPort)
    (r : Unit) :
    ((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).step (.inl (.inl port))).branch r =
      MatrixMap.conj ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port) :=
  (spongeHardwired Rate Capacity hardwired₀ memory₀).toRuntime_step_branch port r

theorem spongeHardwiredRuntime_step_read [Nonempty Rate] [Nonempty Capacity]
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : ReadPort Rate Capacity Memory) (r : port.Result) :
    ((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).step (.inl (.inr port))).branch r =
      MatrixMap.conj (readPortKraus port r) :=
  readPortStep_branch port r

theorem spongeHardwiredRuntime_step_program [Nonempty Rate] [Nonempty Capacity]
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : ProgramPort Rate Capacity) (r : port.Result) :
    ((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).step (.inr port)).branch r =
      MatrixMap.conj (programPortKraus port r) :=
  programPortStep_branch port r

end leanSphincs.Quantum

end
