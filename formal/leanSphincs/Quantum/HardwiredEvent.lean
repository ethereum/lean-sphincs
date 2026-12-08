module

public import leanSphincs.Quantum.HardwiredRuntime

@[expose] public section

/-!
# The graded event bound for the hardwired runtime

Slice T3 of `quantum-security/qrpm-design.md` (§3.3, G3): the one-cell transition bound for the
hardwired runtime, with the capacity events of §3.4 in mind. Let `event` be a set of states
`(databases, hardwired, memory)` of the hardwired register whose slice at every classical datum
`(hardwired, memory)` (`eventSlice`) is upward closed in the databases, and which does not
contain the start `(∅, hardwired₀, memory₀)`. Let a program make at most `quantumCalls` sponge
calls and `classicalCalls` read and program calls. If at its `n`-th sponge call a fresh cell of
a database with at most `n + classicalCalls` entries enters `event` with probability at most
`ε n`, and every read call `port` raises the weight of `event` by at most `readCost port σ` on
its input `σ`, every program call by at most `programCost port σ`, then the final weight of
`event` is at most `(∑_{n < quantumCalls} √(6 ε n) + √(∑ cost))²`
(`eventWeight_spongeHardwiredRuntime_le`), where `∑ cost` sums the classical costs along the run
(`Quantum.QuantumRuntime.totalWeight`).

The sponge ports act on the block of `(hardwired, memory)` as
`(1 - Π_hardwired) O + Π_hardwired (S_hardwired ⊗ 1)` (`spongeHardwired_U`): `O` is the
compressed oracle of `spongeCompressed`, `Π_hardwired` projects on the query inputs that are
hardwired cells, and `S_hardwired` is the oracle unitary of the hardwired values. The commutator
with the event is `(1 - Π_hardwired) [Q, O]`, so the certificate of `spongeCompressed`
(`posSemidef_spongeCompressed_certificate`) bounds it on every block
(`posSemidef_spongeHardwired_certificate`). The classical steps are added up under one square
root by `rpow_inv_two_eventWeight_le_mixed`.

Status: a toolkit result. No security statement about leanSphincs is proved in this file.
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime

/-! ## Projectors -/

section projectors

variable {Left Index Label : Type*} [Fintype Left] [DecidableEq Left] [Fintype Index]
  [DecidableEq Index] [DecidableEq Label]

omit [Fintype Left] [Fintype Index] in
/-- The identity next to a label projector is the label projector of the second factor. -/
theorem one_kronecker_labelProjector (labelling : Index → Label) (label : Label) :
    (1 : Matrix Left Left ℂ) ⊗ₖ (labelProjector labelling label : Matrix Index Index ℂ) =
      labelProjector (fun q : Left × Index ↦ labelling q.2) label := by
  ext ⟨a, c⟩ ⟨b, d⟩
  by_cases hab : a = b <;> by_cases hcd : c = d <;>
    simp [labelProjector, kroneckerMap_apply, hab, hcd]

omit [Fintype Left] [DecidableEq Left] in
/-- Label projectors commute. -/
theorem labelProjector_mul_comm {Label' : Type*} [DecidableEq Label'] (labelling : Index → Label)
    (label : Label) (labelling' : Index → Label') (label' : Label') :
    (labelProjector labelling label : Matrix Index Index ℂ) * labelProjector labelling' label' =
      labelProjector labelling' label' * labelProjector labelling label := by
  simp only [labelProjector, diagonal_mul_diagonal, mul_comm]

/-- **A masked port.** Let `U = L O + N`, with `L = labelProjector mask false` a diagonal
projector, and `Q` commuting with `L` and `N`. Then `[Q, U] = L [Q, O]`, so a commutator
certificate for `O` is one for `U`. -/
theorem posSemidef_masked_certificate (mask : Index → Bool) (O N Q P : Matrix Index Index ℂ)
    (hQL : Q * labelProjector mask false = labelProjector mask false * Q) (hQN : Q * N = N * Q)
    {r : ℝ} (hcert : (r • (1 : Matrix Index Index ℂ) -
      ((Q * O - O * Q) * P)ᴴ * ((Q * O - O * Q) * P)).PosSemidef) :
    (r • (1 : Matrix Index Index ℂ) -
      ((Q * (labelProjector mask false * O + N) - (labelProjector mask false * O + N) * Q) * P)ᴴ *
        ((Q * (labelProjector mask false * O + N) - (labelProjector mask false * O + N) * Q) *
          P)).PosSemidef := by
  set L : Matrix Index Index ℂ := labelProjector mask false
  set L' : Matrix Index Index ℂ := labelProjector mask true
  set Y := (Q * O - O * Q) * P
  have hX : (Q * (L * O + N) - (L * O + N) * Q) * P = L * Y := by
    simp only [Y, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hQL, hQN, Matrix.mul_sub,
      Matrix.sub_mul]
    abel
  have hL : Lᴴ * L + L'ᴴ * L' = 1 := by
    simp only [L, L', labelProjector, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_add,
      ← diagonal_one]
    congr 1
    funext q
    cases hc : mask q <;> simp [hc]
  have hY : r • (1 : Matrix Index Index ℂ) - (L * Y)ᴴ * (L * Y) =
      (r • 1 - Yᴴ * Y) + (L' * Y)ᴴ * (L' * Y) := by
    have h : Yᴴ * Y = Yᴴ * (Lᴴ * L + L'ᴴ * L') * Y := by rw [hL, Matrix.mul_one]
    rw [h]
    simp only [conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [hX, hY]
  exact hcert.add (posSemidef_conjTranspose_mul_self _)

end projectors

/-! ## The sponge ports on blocks -/

section blockForm

variable {Cell Value Register : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Value]
  [DecidableEq Value] [AddCommGroup Value] [Fintype Register] [DecidableEq Register]

/-- The table oracle of a read that is fixed on the hardwired cells `hardwired` is the table
oracle of the underlying read on the other query inputs, and the oracle unitary of the hardwired
values on the hardwired ones. -/
theorem tableOracle_getD (lookup : Register → Cell → Value) (hardwired : Cell → Option Value) :
    tableOracle (fun register cell ↦ (hardwired cell).getD (lookup register cell)) =
      labelProjector (fun q : (Cell × Value) × Register ↦ (hardwired q.1.1).isSome) false *
          tableOracle lookup +
        (labelProjector (fun p : Cell × Value ↦ (hardwired p.1).isSome) true *
          oracleUnitary fun cell ↦ (hardwired cell).getD 0) ⊗ₖ
          (1 : Matrix Register Register ℂ) := by
  ext ⟨⟨a, y⟩, t⟩ ⟨⟨a', y'⟩, t'⟩
  simp only [Matrix.add_apply, labelProjector, diagonal_mul, kroneckerMap_apply,
    tableOracle_apply, tableOracleEquiv_apply, oracleEquiv_apply, oracleUnitary_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a = a'
  · subst ha
    rcases Option.eq_none_or_eq_some (hardwired a) with hw | ⟨v, hw⟩
    · simp [hw]
    · by_cases ht : t = t' <;> simp [hw, ht]
  · simp [ha]

/-- **The hardwired port, masked.** Conjugating by an involution `C` of the table register, the
table oracle of `(hardwired cell).getD (lookup register cell)` is
`(1 - Π_hardwired) (C T_lookup C) + Π_hardwired (S_hardwired ⊗ 1)`. -/
theorem conj_tableOracle_getD (C : Matrix Register Register ℂ) (hCC : C * C = 1)
    (lookup : Register → Cell → Value) (hardwired : Cell → Option Value) :
    ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C) *
        tableOracle (fun register cell ↦ (hardwired cell).getD (lookup register cell)) *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C) =
      labelProjector (fun q : (Cell × Value) × Register ↦ (hardwired q.1.1).isSome) false *
          (((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C) * tableOracle lookup *
            ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C)) +
        (labelProjector (fun p : Cell × Value ↦ (hardwired p.1).isSome) true *
          oracleUnitary fun cell ↦ (hardwired cell).getD 0) ⊗ₖ
          (1 : Matrix Register Register ℂ) := by
  set L : Matrix (Cell × Value) (Cell × Value) ℂ :=
    labelProjector (fun p : Cell × Value ↦ (hardwired p.1).isSome) false
  set N : Matrix (Cell × Value) (Cell × Value) ℂ :=
    labelProjector (fun p : Cell × Value ↦ (hardwired p.1).isSome) true *
      oracleUnitary fun cell ↦ (hardwired cell).getD 0
  have hL : labelProjector (fun q : (Cell × Value) × Register ↦ (hardwired q.1.1).isSome) false =
      L ⊗ₖ (1 : Matrix Register Register ℂ) :=
    (labelProjector_kronecker_one (fun p : Cell × Value ↦ (hardwired p.1).isSome) false).symm
  have h1 : ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C) *
      (L ⊗ₖ (1 : Matrix Register Register ℂ)) =
      (L ⊗ₖ (1 : Matrix Register Register ℂ)) *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  have h2 : ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C) *
      (N ⊗ₖ (1 : Matrix Register Register ℂ)) *
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ C) =
      N ⊗ₖ (1 : Matrix Register Register ℂ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, hCC]
  rw [tableOracle_getD, hL, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, h1, h2]
  simp only [Matrix.mul_assoc]

end blockForm

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]

variable (Rate Capacity Memory) in
/-- Splitting the hardwired register next to a query register into the databases and the
classical data `(hardwired, memory)`. -/
def hardwiredSplit (Query : Type) :
    Query × HardwiredRegister Rate Capacity Memory ≃
      (Query × SpongeDatabaseRegister Rate Capacity) × (HardwiredCells Rate Capacity × Memory) :=
  (Equiv.prodAssoc Query (SpongeDatabaseRegister Rate Capacity)
    (HardwiredCells Rate Capacity × Memory)).symm

/-- Whether the query input of `port` is a hardwired cell of `hardwired`. -/
def hardwiredMask (hardwired : HardwiredCells Rate Capacity) :
    (port : SpongeKeyPort) → spongeKeyRegister Rate Capacity port → Bool
  | .capacityKeyIn => fun p ↦ (hardwired.1 p.1).isSome
  | .capacityKeyOut => fun p ↦ (hardwired.2.1 p.1).isSome
  | .rateKey => fun p ↦ (hardwired.2.2 p.1).isSome

variable [AddCommGroup Rate] [AddCommGroup Capacity]

/-- The oracle unitary of the hardwired values of `port`, on its hardwired query inputs. -/
noncomputable def hardwiredShift (hardwired : HardwiredCells Rate Capacity) :
    (port : SpongeKeyPort) →
      Matrix (spongeKeyRegister Rate Capacity port) (spongeKeyRegister Rate Capacity port) ℂ
  | .capacityKeyIn => labelProjector (fun p : Rate × Capacity ↦ (hardwired.1 p.1).isSome) true *
      oracleUnitary fun block ↦ (hardwired.1 block).getD 0
  | .capacityKeyOut => labelProjector (fun p : Rate × Capacity ↦ (hardwired.2.1 p.1).isSome) true *
      oracleUnitary fun rateMid ↦ (hardwired.2.1 rateMid).getD 0
  | .rateKey => labelProjector (fun p : Capacity × Rate ↦ (hardwired.2.2 p.1).isSome) true *
      oracleUnitary fun capacity ↦ (hardwired.2.2 capacity).getD 0

omit [AddCommGroup Rate] [AddCommGroup Capacity] in
/-- A port of the hardwired runtime acts block by block on the classical data. -/
theorem hardwiredPort_eq_liftBlocks {Cell Value : Type} [Fintype Cell] [DecidableEq Cell]
    [Fintype Value] [DecidableEq Value] [AddCommGroup Value]
    (read : HardwiredRegister Rate Capacity Memory → Cell → Value) :
    hardwiredPort read = liftBlocks (hardwiredSplit Rate Capacity Memory (Cell × Value)) fun b ↦
      ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressSpongeDatabases Rate Capacity) *
        tableOracle (fun D ↦ read (D, b)) *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity) := by
  have h1 : liftBlocks (hardwiredSplit Rate Capacity Memory (Cell × Value))
      (fun _ ↦ (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
        compressSpongeDatabases Rate Capacity) =
      (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
        compressHardwiredRegister Rate Capacity Memory := by
    ext ⟨p, D, b⟩ ⟨p', D', b'⟩
    by_cases hb : b = b' <;>
      simp [liftBlocks, blockDiagonal_apply, hardwiredSplit, compressHardwiredRegister,
        kroneckerMap_apply, Matrix.one_apply, hb]
  have h2 : liftBlocks (hardwiredSplit Rate Capacity Memory (Cell × Value))
      (fun b ↦ tableOracle fun D ↦ read (D, b)) = tableOracle read := by
    ext ⟨p, D, b⟩ ⟨p', D', b'⟩
    by_cases hb : b = b'
    · subst hb
      simp [liftBlocks, blockDiagonal_apply, hardwiredSplit, tableOracle_apply]
    · simp [liftBlocks, blockDiagonal_apply, hardwiredSplit, tableOracle_apply, hb]
  rw [show (fun b ↦ ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
        compressSpongeDatabases Rate Capacity) * tableOracle (fun D ↦ read (D, b)) *
        ((1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ compressSpongeDatabases Rate Capacity)) =
      (fun _ ↦ (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity) *
        (fun b ↦ tableOracle fun D ↦ read (D, b)) *
        (fun _ ↦ (1 : Matrix (Cell × Value) (Cell × Value) ℂ) ⊗ₖ
          compressSpongeDatabases Rate Capacity) from rfl,
    liftBlocks_mul, liftBlocks_mul, h1, h2, hardwiredPort]

/-- **The sponge ports on blocks.** On the block of `(hardwired, memory)`, `port` is the
compressed oracle on the query inputs that are not hardwired in `hardwired`, and the oracle
unitary of the hardwired values on the others. -/
theorem spongeHardwired_U (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : SpongeKeyPort) :
    (spongeHardwired Rate Capacity hardwired₀ memory₀).U port =
      liftBlocks (hardwiredSplit Rate Capacity Memory (spongeKeyRegister Rate Capacity port))
        fun b ↦
          labelProjector (fun q : spongeKeyRegister Rate Capacity port ×
            SpongeDatabaseRegister Rate Capacity ↦ hardwiredMask b.1 port q.1) false *
              (spongeCompressed Rate Capacity).U port +
            hardwiredShift b.1 port ⊗ₖ
              (1 : Matrix (SpongeDatabaseRegister Rate Capacity)
                (SpongeDatabaseRegister Rate Capacity) ℂ) := by
  cases port
  · change hardwiredPort _ = _
    rw [hardwiredPort_eq_liftBlocks, spongeCompressed_U_capacityKeyIn]
    congr 1
    funext b
    exact conj_tableOracle_getD (compressSpongeDatabases Rate Capacity)
      compressSpongeDatabases_mul_self
      (fun D : SpongeDatabaseRegister Rate Capacity ↦ D.1.lookup) b.1.1
  · change hardwiredPort _ = _
    rw [hardwiredPort_eq_liftBlocks, spongeCompressed_U_capacityKeyOut]
    congr 1
    funext b
    exact conj_tableOracle_getD (compressSpongeDatabases Rate Capacity)
      compressSpongeDatabases_mul_self
      (fun D : SpongeDatabaseRegister Rate Capacity ↦ D.2.1.lookup) b.1.2.1
  · change hardwiredPort _ = _
    rw [hardwiredPort_eq_liftBlocks, spongeCompressed_U_rateKey]
    congr 1
    funext b
    exact conj_tableOracle_getD (compressSpongeDatabases Rate Capacity)
      compressSpongeDatabases_mul_self
      (fun D : SpongeDatabaseRegister Rate Capacity ↦ D.2.2.lookup) b.1.2.2

/-- Every sponge port raises the grade of the databases by at most one. -/
theorem databaseGrade_le_of_spongeHardwired_U_ne_zero (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : SpongeKeyPort) (a a' : spongeKeyRegister Rate Capacity port)
    (s s' : HardwiredRegister Rate Capacity Memory)
    (h : (spongeHardwired Rate Capacity hardwired₀ memory₀).U port (a', s') (a, s) ≠ 0) :
    databaseGrade s'.1 ≤ databaseGrade s.1 + 1 := by
  rw [spongeHardwired_U] at h
  have key := databaseGrade_le_of_spongeCompressed_U_ne_zero port a a' s.1 s'.1
  generalize (spongeCompressed Rate Capacity).U port = O at h key
  obtain ⟨D', b'⟩ := s'
  obtain ⟨D, b⟩ := s
  simp only [liftBlocks, submatrix_apply, hardwiredSplit, Equiv.prodAssoc_symm_apply,
    blockDiagonal_apply] at h
  split_ifs at h with hb
  · rw [Matrix.add_apply, labelProjector, diagonal_mul, kroneckerMap_apply, Matrix.one_apply] at h
    by_cases hO : O (a', D') (a, D) = 0
    · rw [hO, mul_zero, zero_add] at h
      have h' := right_ne_zero_of_mul h
      split_ifs at h' with hD
      · have hD' : D' = D := hD
        subst hD'
        exact Nat.le_succ _
      · exact absurd rfl h'
    · exact key hO
  · exact absurd rfl h

/-! ## The certificate -/

/-- The projector of the hardwired register on an event. -/
noncomputable def hardwiredProjector (event : Set (HardwiredRegister Rate Capacity Memory))
    [DecidablePred (· ∈ event)] :
    Matrix (HardwiredRegister Rate Capacity Memory) (HardwiredRegister Rate Capacity Memory) ℂ :=
  labelProjector (fun s : HardwiredRegister Rate Capacity Memory ↦ decide (s ∈ event)) true

/-- Membership in a slice is decidable when membership in the event is. -/
instance (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (hardwired : HardwiredCells Rate Capacity) (memory : Memory) :
    DecidablePred (· ∈ eventSlice event hardwired memory) :=
  fun D ↦ inferInstanceAs (Decidable
    (((D.capacityKeyIn, D.capacityKeyOut, D.rateKey), hardwired, memory) ∈ event))

omit [Fintype Memory] [AddCommGroup Rate] [AddCommGroup Capacity] in
/-- The event projector next to a query register, block by block. -/
theorem one_kronecker_hardwiredProjector_eq_liftBlocks
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (Query : Type) [Fintype Query] [DecidableEq Query] :
    (1 : Matrix Query Query ℂ) ⊗ₖ hardwiredProjector event =
      liftBlocks (hardwiredSplit Rate Capacity Memory Query) fun b ↦
        (1 : Matrix Query Query ℂ) ⊗ₖ databasesProjector (eventSlice event b.1 b.2) := by
  ext ⟨a, D, b⟩ ⟨a', D', b'⟩
  by_cases hb : b = b' <;> by_cases hD : D = D' <;> by_cases ha : a = a' <;>
    simp [liftBlocks, blockDiagonal_apply, hardwiredSplit, kroneckerMap_apply,
      hardwiredProjector, databasesProjector, labelProjector, eventSlice,
      SpongeDatabaseRegister.toSpongeDatabases, hb, hD, ha]

/-- **The per-port certificate of the hardwired runtime**, at the `n`-th call, with rate `6 ε`:
upward closure and fresh-cell bounds of every slice of the event. -/
theorem posSemidef_spongeHardwired_certificate
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (hup : ∀ hardwired memory, UpwardClosed (eventSlice event hardwired memory)) {n : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ hardwired memory, FreshCellBound (eventSlice event hardwired memory) (n + 1) ε)
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) (port : SpongeKeyPort) :
    let U := (spongeHardwired Rate Capacity hardwired₀ memory₀).U port
    let Q := (1 : Matrix (spongeKeyRegister Rate Capacity port)
      (spongeKeyRegister Rate Capacity port) ℂ) ⊗ₖ hardwiredProjector event
    let P : Matrix (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory)
      (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory) ℂ :=
      diagonal fun q ↦ if databaseGrade q.2.1 ≤ n then (1 : ℂ) else 0
    ((6 * ε.toReal) •
        (1 : Matrix (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory)
          (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory) ℂ) -
      ((Q * U - U * Q) * P)ᴴ * ((Q * U - U * Q) * P)).PosSemidef := by
  intro U Q P
  let e := hardwiredSplit Rate Capacity Memory (spongeKeyRegister Rate Capacity port)
  let Ub : HardwiredCells Rate Capacity × Memory →
      Matrix (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity)
        (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity) ℂ :=
    fun b ↦
      labelProjector (fun q : spongeKeyRegister Rate Capacity port ×
        SpongeDatabaseRegister Rate Capacity ↦ hardwiredMask b.1 port q.1) false *
          (spongeCompressed Rate Capacity).U port +
        hardwiredShift b.1 port ⊗ₖ
          (1 : Matrix (SpongeDatabaseRegister Rate Capacity)
            (SpongeDatabaseRegister Rate Capacity) ℂ)
  let Qb : HardwiredCells Rate Capacity × Memory →
      Matrix (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity)
        (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity) ℂ :=
    fun b ↦ (1 : Matrix (spongeKeyRegister Rate Capacity port)
      (spongeKeyRegister Rate Capacity port) ℂ) ⊗ₖ databasesProjector (eventSlice event b.1 b.2)
  let Pb : HardwiredCells Rate Capacity × Memory →
      Matrix (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity)
        (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity) ℂ :=
    fun _ ↦ diagonal fun q : spongeKeyRegister Rate Capacity port ×
      SpongeDatabaseRegister Rate Capacity ↦ if databaseGrade q.2 ≤ n then (1 : ℂ) else 0
  have hu : U = liftBlocks e Ub := spongeHardwired_U hardwired₀ memory₀ port
  have hq : Q = liftBlocks e Qb := one_kronecker_hardwiredProjector_eq_liftBlocks event _
  have hp : P = liftBlocks e Pb := (liftBlocks_diagonal e _).symm
  have hb (b : HardwiredCells Rate Capacity × Memory) :
      ((6 * ε.toReal) •
        (1 : Matrix (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity)
          (spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity) ℂ) -
        (((Qb * Ub - Ub * Qb) * Pb) b)ᴴ * (((Qb * Ub - Ub * Qb) * Pb) b)).PosSemidef := by
    have hQL : Qb b * labelProjector (fun q : spongeKeyRegister Rate Capacity port ×
        SpongeDatabaseRegister Rate Capacity ↦ hardwiredMask b.1 port q.1) false =
        labelProjector (fun q : spongeKeyRegister Rate Capacity port ×
          SpongeDatabaseRegister Rate Capacity ↦ hardwiredMask b.1 port q.1) false * Qb b := by
      simp only [Qb, databasesProjector, one_kronecker_labelProjector]
      exact labelProjector_mul_comm _ _ _ _
    have hQN : Qb b * (hardwiredShift b.1 port ⊗ₖ
        (1 : Matrix (SpongeDatabaseRegister Rate Capacity)
          (SpongeDatabaseRegister Rate Capacity) ℂ)) =
        (hardwiredShift b.1 port ⊗ₖ
          (1 : Matrix (SpongeDatabaseRegister Rate Capacity)
            (SpongeDatabaseRegister Rate Capacity) ℂ)) * Qb b := by
      simp only [Qb, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    exact posSemidef_masked_certificate
      (fun q : spongeKeyRegister Rate Capacity port × SpongeDatabaseRegister Rate Capacity ↦
        hardwiredMask b.1 port q.1)
      ((spongeCompressed Rate Capacity).U port) _ (Qb b) (Pb b) hQL hQN
      (posSemidef_spongeCompressed_certificate (eventSlice event b.1 b.2) (hup b.1 b.2) hεtop
        (hε b.1 b.2) port)
  have hh := posSemidef_liftBlocks e hb
  change (liftBlocks e ((6 * ε.toReal) • 1 -
    (fun b ↦ (((Qb * Ub - Ub * Qb) * Pb) b)ᴴ) * ((Qb * Ub - Ub * Qb) * Pb))).PosSemidef at hh
  rw [liftBlocks_sub, liftBlocks_smul, liftBlocks_one] at hh
  change (_ - liftBlocks e ((fun b ↦ (((Qb * Ub - Ub * Qb) * Pb) b)ᴴ) *
    ((Qb * Ub - Ub * Qb) * Pb))).PosSemidef at hh
  rw [liftBlocks_mul, liftBlocks_adjoint, liftBlocks_mul, liftBlocks_sub, liftBlocks_mul,
    liftBlocks_mul, ← hq, ← hp, ← hu] at hh
  exact hh

/-! ## Grades -/

section grades

omit [Fintype Rate] [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Rate]
  [AddCommGroup Capacity] [Fintype Memory] in
/-- A nonzero entry of a classical Kraus operator is a nonzero entry of its block. -/
theorem classicalKraus_ne_zero {QuantumPart ClassicalPart : Type} [DecidableEq ClassicalPart]
    {accepts : ClassicalPart → Prop} [DecidablePred accepts] {move : ClassicalPart → ClassicalPart}
    {act : ClassicalPart → Matrix QuantumPart QuantumPart ℂ} {s s' : QuantumPart × ClassicalPart}
    (h : classicalKraus accepts move act s' s ≠ 0) : act s.2 s'.1 s.1 ≠ 0 := by
  rw [classicalKraus_apply] at h
  split_ifs at h
  · exact h
  · exact absurd rfl h

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Fintype Memory] [DecidableEq Memory] in
/-- A nonzero entry of `A ⊗ 1` is a nonzero entry of `A` on equal second indices. -/
theorem kronecker_one_ne_zero {m n : Type*} [DecidableEq n] {A : Matrix m m ℂ} {a a' : m}
    {b b' : n} (h : (A ⊗ₖ (1 : Matrix n n ℂ)) (a', b') (a, b) ≠ 0) : A a' a ≠ 0 ∧ b' = b := by
  rw [kroneckerMap_apply, Matrix.one_apply] at h
  split_ifs at h with hb
  · exact ⟨left_ne_zero_of_mul h, hb⟩
  · exact absurd (mul_zero _) h

omit [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Fintype Memory] [DecidableEq Memory] in
/-- A nonzero entry of `1 ⊗ A` is a nonzero entry of `A` on equal first indices. -/
theorem one_kronecker_ne_zero {m n : Type*} [DecidableEq m] {A : Matrix n n ℂ} {a a' : m}
    {b b' : n} (h : ((1 : Matrix m m ℂ) ⊗ₖ A) (a', b') (a, b) ≠ 0) : a' = a ∧ A b' b ≠ 0 := by
  rw [kroneckerMap_apply, Matrix.one_apply] at h
  split_ifs at h with ha
  · exact ⟨ha, right_ne_zero_of_mul h⟩
  · exact absurd (zero_mul _) h

omit [DecidableEq Rate] [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity]
  [Fintype Memory] [DecidableEq Memory] in
/-- The grade grows by at most one when every database does. -/
theorem databaseGrade_le_of_sizes {D D' : SpongeDatabaseRegister Rate Capacity}
    (h₁ : D'.1.size ≤ D.1.size + 1) (h₂ : D'.2.1.size ≤ D.2.1.size + 1)
    (h₃ : D'.2.2.size ≤ D.2.2.size + 1) : databaseGrade D' ≤ databaseGrade D + 1 := by
  simp only [databaseGrade]
  omega

omit [AddCommGroup Rate] [AddCommGroup Capacity] [Fintype Memory] in
/-- Every read port changes at most one database cell. -/
theorem databaseGrade_le_of_readPortKraus_ne_zero (port : ReadPort Rate Capacity Memory)
    (r : port.Result) (u u' : Unit) (s s' : HardwiredRegister Rate Capacity Memory)
    (h : readPortKraus port r (u', s') (u, s) ≠ 0) :
    databaseGrade s'.1 ≤ databaseGrade s.1 + 1 := by
  obtain ⟨⟨dIn', dOut', dRate'⟩, b'⟩ := s'
  obtain ⟨⟨dIn, dOut, dRate⟩, b⟩ := s
  cases port with
  | readCapacityKeyIn block update =>
    simp only [readPortKraus, readKrausCapacityKeyIn] at h
    have h₁ := classicalKraus_ne_zero (one_kronecker_ne_zero h).2
    obtain ⟨h₂, h₃⟩ := kronecker_one_ne_zero h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₃
    exact databaseGrade_le_of_sizes (size_le_of_eq_off (cellRead_apply_ne_zero h₂)) (by simp)
      (by simp)
  | readCapacityKeyOut rateMid update =>
    simp only [readPortKraus, readKrausCapacityKeyOut] at h
    have h₁ := classicalKraus_ne_zero (one_kronecker_ne_zero h).2
    obtain ⟨rfl, h₂⟩ := one_kronecker_ne_zero h₁
    obtain ⟨h₃, rfl⟩ := kronecker_one_ne_zero h₂
    exact databaseGrade_le_of_sizes (by simp) (size_le_of_eq_off (cellRead_apply_ne_zero h₃))
      (by simp)
  | readRateKey capacity update =>
    simp only [readPortKraus, readKrausRateKey] at h
    have h₁ := classicalKraus_ne_zero (one_kronecker_ne_zero h).2
    obtain ⟨rfl, h₂⟩ := one_kronecker_ne_zero h₁
    obtain ⟨rfl, h₃⟩ := one_kronecker_ne_zero h₂
    exact databaseGrade_le_of_sizes (by simp) (by simp)
      (size_le_of_eq_off (cellRead_apply_ne_zero h₃))

omit [AddCommGroup Rate] [AddCommGroup Capacity] [Fintype Memory] in
/-- Every program port changes at most one database cell. -/
theorem databaseGrade_le_of_programPortKraus_ne_zero (port : ProgramPort Rate Capacity)
    (r : port.Result) (u u' : Unit) (s s' : HardwiredRegister Rate Capacity Memory)
    (h : programPortKraus port r (u', s') (u, s) ≠ 0) :
    databaseGrade s'.1 ≤ databaseGrade s.1 + 1 := by
  obtain ⟨⟨dIn', dOut', dRate'⟩, b'⟩ := s'
  obtain ⟨⟨dIn, dOut, dRate⟩, b⟩ := s
  cases port with
  | programCapacityKeyIn block value =>
    simp only [programPortKraus, programKrausCapacityKeyIn] at h
    have h₁ := classicalKraus_ne_zero (one_kronecker_ne_zero h).2
    obtain ⟨h₂, h₃⟩ := kronecker_one_ne_zero h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₃
    exact databaseGrade_le_of_sizes (size_le_of_eq_off (cellDiscard_apply_ne_zero h₂)) (by simp)
      (by simp)
  | programCapacityKeyOut rateMid value =>
    simp only [programPortKraus, programKrausCapacityKeyOut] at h
    have h₁ := classicalKraus_ne_zero (one_kronecker_ne_zero h).2
    obtain ⟨rfl, h₂⟩ := one_kronecker_ne_zero h₁
    obtain ⟨h₃, rfl⟩ := kronecker_one_ne_zero h₂
    exact databaseGrade_le_of_sizes (by simp) (size_le_of_eq_off (cellDiscard_apply_ne_zero h₃))
      (by simp)
  | programRateKey capacity value =>
    simp only [programPortKraus, programKrausRateKey] at h
    have h₁ := classicalKraus_ne_zero (one_kronecker_ne_zero h).2
    obtain ⟨rfl, h₂⟩ := one_kronecker_ne_zero h₁
    obtain ⟨rfl, h₃⟩ := one_kronecker_ne_zero h₂
    exact databaseGrade_le_of_sizes (by simp) (by simp)
      (size_le_of_eq_off (cellDiscard_apply_ne_zero h₃))

variable [Nonempty Rate] [Nonempty Capacity]

/-- Every step of the hardwired runtime raises the grade of the databases by at most one. -/
theorem querySupportedOn_spongeHardwiredRuntime_step (hardwired₀ : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) (t : ℕ)
    (σ : Matrix ((hardwiredSpec Rate Capacity Memory).In port ×
        (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).D)
      ((hardwiredSpec Rate Capacity Memory).In port ×
        (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).D) ℂ)
    (hσ : QuerySupportedOn (fun q : (hardwiredSpec Rate Capacity Memory).In port ×
      (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).D ↦ databaseGrade q.2.1)
      (Set.Iic t) σ) :
    QuerySupportedOn (fun q : (hardwiredSpec Rate Capacity Memory).Out port ×
      (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).D ↦ databaseGrade q.2.1)
      (Set.Iic (t + 1))
      (((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).step port).branch r σ) := by
  rcases port with (p | c) | c
  · exact (spongeHardwired Rate Capacity hardwired₀ memory₀).querySupportedOn_toRuntime_step
      (fun s : HardwiredRegister Rate Capacity Memory ↦ databaseGrade s.1)
      (fun i a a' d d' h ↦
        databaseGrade_le_of_spongeHardwired_U_ne_zero hardwired₀ memory₀ i a a' d d' h) p r t σ hσ
  · have hb : ((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).step
        (.inl (.inr c))).branch r σ = MatrixMap.conj (readPortKraus c r) σ :=
      LinearMap.congr_fun (spongeHardwiredRuntime_step_read hardwired₀ memory₀ c r) σ
    refine (congrArg (QuerySupportedOn _ _) hb).mpr ?_
    exact QuerySupportedOn.conj hσ fun q' q hK hq ↦
      (databaseGrade_le_of_readPortKraus_ne_zero c r q.1 q'.1 q.2 q'.2 hK).trans
        (Nat.add_le_add_right hq 1)
  · have hb : ((spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).step
        (.inr c)).branch r σ = MatrixMap.conj (programPortKraus c r) σ :=
      LinearMap.congr_fun (spongeHardwiredRuntime_step_program hardwired₀ memory₀ c r) σ
    refine (congrArg (QuerySupportedOn _ _) hb).mpr ?_
    exact QuerySupportedOn.conj hσ fun q' q hK hq ↦
      (databaseGrade_le_of_programPortKraus_ne_zero c r q.1 q'.1 q.2 q'.2 hK).trans
        (Nat.add_le_add_right hq 1)

end grades

/-! ## The event bound -/

/-- Conjugating by a unitary keeps the trace. -/
theorem trace_conj_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (σ : Matrix n n ℂ) : (MatrixMap.conj U σ).trace = σ.trace := by
  rw [MatrixMap.trace_conj_apply, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU,
    Matrix.one_mul]

/-- **One sponge call.** On inputs supported on grades at most `N`, with every slice of `event`
upward closed and with fresh-cell bound `ε` below `N + 1`, a sponge port raises the square root
of the weight of `event` by at most `√(6 ε tr σ)`. -/
theorem rpow_inv_two_potential_spongeHardwired_le
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (hup : ∀ hardwired memory, UpwardClosed (eventSlice event hardwired memory)) {N : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ hardwired memory, FreshCellBound (eventSlice event hardwired memory) (N + 1) ε)
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) (port : SpongeKeyPort)
    {σ : Matrix (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory)
      (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory) ℂ}
    (hσ : σ.PosSemidef)
    (hσg : QuerySupportedOn (fun q : spongeKeyRegister Rate Capacity port ×
      HardwiredRegister Rate Capacity Memory ↦ databaseGrade q.2.1) (Set.Iic N) σ) :
    potential (hardwiredProjector event)
        (MatrixMap.conj ((spongeHardwired Rate Capacity hardwired₀ memory₀).U port) σ) ^
          (2⁻¹ : ℝ) ≤
      potential (hardwiredProjector event) σ ^ (2⁻¹ : ℝ) +
        (6 * ε * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ) := by
  set U := (spongeHardwired Rate Capacity hardwired₀ memory₀).U port
  set Q := (1 : Matrix (spongeKeyRegister Rate Capacity port)
    (spongeKeyRegister Rate Capacity port) ℂ) ⊗ₖ hardwiredProjector event
  have hpot : ∀ τ : Matrix (spongeKeyRegister Rate Capacity port ×
      HardwiredRegister Rate Capacity Memory)
      (spongeKeyRegister Rate Capacity port × HardwiredRegister Rate Capacity Memory) ℂ,
      potential (hardwiredProjector event) τ = ENNReal.ofReal (MatrixMap.conj Q τ).trace.re :=
    fun τ ↦ by rw [potential, MatrixMap.amplifyLeft_conj]
  rw [hpot, hpot, ← LinearMap.comp_apply, ← MatrixMap.conj_mul,
    show Q * U = U * Q + (Q * U - U * Q) by abel]
  refine (MatrixMap.ofReal_trace_conj_add_rpow_le hσ _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [MatrixMap.conj_mul, LinearMap.comp_apply,
      trace_conj_of_mem_unitaryGroup ((spongeHardwired Rate Capacity hardwired₀ memory₀).unitary
        port)]
  · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have hr0 : (0 : ℝ) ≤ 6 * ε.toReal := by positivity
    refine (ofReal_trace_conj_le_of_certificate _ _ hr0
      (posSemidef_spongeHardwired_certificate event hup hεtop hε hardwired₀ memory₀ port) hσ
      (hσg.conj_diagonal_eq_self fun q hq ↦ by simp [Set.mem_Iic.mp hq])).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hεtop]
    norm_num

/-- The classical costs on the ports of the hardwired runtime: zero on the sponge ports,
`readCost port` on the read port `port` and `programCost port` on the program port `port`. -/
def hardwiredCost {D : Type} [Fintype D]
    (readCost : ReadPort Rate Capacity Memory → Matrix (Unit × D) (Unit × D) ℂ → ℝ≥0∞)
    (programCost : ProgramPort Rate Capacity → Matrix (Unit × D) (Unit × D) ℂ → ℝ≥0∞) :
    ∀ port, Matrix ((hardwiredSpec Rate Capacity Memory).In port × D)
      ((hardwiredSpec Rate Capacity Memory).In port × D) ℂ → ℝ≥0∞
  | .inl (.inl _), _ => 0
  | .inl (.inr c), σ => readCost c σ
  | .inr c, σ => programCost c σ

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

variable [Nonempty Rate] [Nonempty Capacity]

/-- The start state of the hardwired runtime at `(hardwired₀, memory₀)`. -/
abbrev hardwiredStart (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory) :
    HardwiredRegister Rate Capacity Memory :=
  ((Database.empty, Database.empty, Database.empty), hardwired₀, memory₀)

/-- **The graded event bound for the hardwired runtime.** Let `event` be a set of states of the
hardwired register whose slices `eventSlice event hardwired memory` are upward closed, without
the start `(∅, hardwired₀, memory₀)`. Let a program make at most `quantumCalls` sponge calls and
`classicalCalls` classical calls, let a fresh cell enter `event` with probability at most `ε n`
at the `n`-th sponge call, for databases below `n + classicalCalls + 1` entries, and let every
read call `port` raise the weight of `event` by at most `readCost port σ` and every program call
`port` by at most `programCost port σ`. Then
`√w ≤ ∑_{n < quantumCalls} √(6 ε n) + √(∑ cost)`, where `∑ cost` sums the costs of the
classical calls along the run. -/
theorem rpow_inv_two_eventWeight_spongeHardwiredRuntime_le
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (hup : ∀ hardwired memory, UpwardClosed (eventSlice event hardwired memory))
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (hempty : hardwiredStart hardwired₀ memory₀ ∉ event) {quantumCalls classicalCalls : ℕ}
    (ε : ℕ → ℝ≥0∞) (hεtop : ∀ n < quantumCalls, ε n ≠ ⊤)
    (hε : ∀ n < quantumCalls, ∀ hardwired memory,
      FreshCellBound (eventSlice event hardwired memory) (n + classicalCalls + 1) (ε n))
    (readCost : ReadPort Rate Capacity Memory →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ → ℝ≥0∞)
    (programCost : ProgramPort Rate Capacity →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ → ℝ≥0∞)
    (hread : ∀ port σ, σ.PosSemidef → ∑' r, potential (hardwiredProjector event)
      (MatrixMap.conj (readPortKraus port r) σ) ≤
        potential (hardwiredProjector event) σ + readCost port σ)
    (hprogram : ∀ port σ, σ.PosSemidef → ∑' r, potential (hardwiredProjector event)
      (MatrixMap.conj (programPortKraus port r) σ) ≤
        potential (hardwiredProjector event) σ + programCost port σ)
    (I : L.Interp) (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hxq : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsClassical port then 0 else 1) quantumCalls)
    (hxK : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsClassical port then 1 else 0) classicalCalls)
    (ρ : SubState A) :
    (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).eventWeight I
        (hardwiredProjector event) x
        (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).init.matrix) ^
          (2⁻¹ : ℝ) ≤
      ∑ n ∈ Finset.range quantumCalls, (6 * ε n) ^ (2⁻¹ : ℝ) +
        (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).totalWeight I
          (hardwiredCost readCost programCost) x
          (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).init.matrix) ^
            (2⁻¹ : ℝ) := by
  set R := spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀
  have hρ0 : (ρ.matrix ⊗ₖ R.init.matrix).PosSemidef := (ρ.prod R.init).posSemidef
  have htr : ENNReal.ofReal (ρ.matrix ⊗ₖ R.init.matrix).trace.re ≤ 1 := by
    rw [← SubState.matrix_prod]
    exact ENNReal.ofReal_le_one.mpr (ρ.prod R.init).trace_re_le_one
  have hz : hardwiredProjector event *
      (SubState.basis (hardwiredStart hardwired₀ memory₀)).matrix = 0 := by
    rw [hardwiredProjector, labelProjector, SubState.matrix_basis]
    ext a b
    rw [diagonal_mul, Matrix.single_apply, Matrix.zero_apply]
    by_cases h : hardwiredStart hardwired₀ memory₀ = a ∧ hardwiredStart hardwired₀ memory₀ = b
    · rcases h with ⟨rfl, rfl⟩
      simp [hempty]
    · simp [h]
  have hzero : potential (hardwiredProjector event)
      (ρ.matrix ⊗ₖ (SubState.basis (hardwiredStart hardwired₀ memory₀)).matrix) = 0 := by
    rw [potential, MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply,
      ← mul_kronecker_mul, hz, kronecker_zero, Matrix.zero_mul, Matrix.trace_zero,
      Complex.zero_re, ENNReal.ofReal_zero]
  have hgrade : QuerySupportedOn
      (fun m : A × HardwiredRegister Rate Capacity Memory ↦ databaseGrade m.2.1) (Set.Iic 0)
      (ρ.matrix ⊗ₖ (SubState.basis (hardwiredStart hardwired₀ memory₀)).matrix) := by
    intro m m' hm
    rw [SubState.matrix_basis, kroneckerMap_apply] at hm
    have h := right_ne_zero_of_mul hm
    rw [Matrix.single_apply] at h
    split_ifs at h with he
    · constructor <;> simp [← he.1, ← he.2, databaseGrade, Database.size_empty]
    · exact False.elim (h rfl)
  have h := rpow_inv_two_eventWeight_le_mixed R I (hardwiredProjector event)
    hardwiredIsClassical (fun s : HardwiredRegister Rate Capacity Memory ↦ databaseGrade s.1)
    (fun i r t σ hσ ↦ querySupportedOn_spongeHardwiredRuntime_step hardwired₀ memory₀ i r t σ hσ)
    (fun n ↦ 6 * ε n) (hardwiredCost readCost programCost) quantumCalls classicalCalls
    (fun n hn i hi σ hσ hσg ↦ ?_) (fun i hi σ hσ ↦ ?_) x hxq hxK hρ0 hgrade
  · refine h.trans (add_le_add (Finset.sum_le_sum fun n _ ↦ ?_)
      (le_of_eq (congrArg (· ^ (2⁻¹ : ℝ)) ((congrArg (· + _) hzero).trans (zero_add _)))))
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    calc 6 * ε n * ENNReal.ofReal (ρ.matrix ⊗ₖ R.init.matrix).trace.re ≤ 6 * ε n * 1 := by
          gcongr
      _ = 6 * ε n := mul_one _
  · rcases i with (p | c) | c
    · have hs : ∑' r : Unit, potential (hardwiredProjector event)
          ((R.step (.inl (.inl p))).branch r σ) =
          potential (hardwiredProjector event)
            (MatrixMap.conj ((spongeHardwired Rate Capacity hardwired₀ memory₀).U p) σ) := by
        rw [tsum_fintype, Fintype.sum_unique, spongeHardwiredRuntime_step_sponge]
        rfl
      exact (congrArg (· ^ (2⁻¹ : ℝ)) hs).trans_le
        (rpow_inv_two_potential_spongeHardwired_le event hup (hεtop n hn) (hε n hn) hardwired₀
          memory₀ p hσ hσg)
    · exact absurd hi (by simp [hardwiredIsClassical])
    · exact absurd hi (by simp [hardwiredIsClassical])
  · rcases i with (p | c) | c
    · exact absurd hi (by simp [hardwiredIsClassical])
    · have hs : ∑' r : c.Result, potential (hardwiredProjector event)
          ((R.step (.inl (.inr c))).branch r σ) =
          ∑' r : c.Result, potential (hardwiredProjector event)
            (MatrixMap.conj (readPortKraus c r) σ) :=
        tsum_congr fun r ↦ by rw [spongeHardwiredRuntime_step_read]; rfl
      exact hs.trans_le (hread c σ hσ)
    · have hs : ∑' r : c.Result, potential (hardwiredProjector event)
          ((R.step (.inr c)).branch r σ) =
          ∑' r : c.Result, potential (hardwiredProjector event)
            (MatrixMap.conj (programPortKraus c r) σ) :=
        tsum_congr fun r ↦ by rw [spongeHardwiredRuntime_step_program]; rfl
      exact hs.trans_le (hprogram c σ hσ)

/-- **The graded event bound**, squared: the final weight of `event` is at most
`(∑_{n < quantumCalls} √(6 ε n) + √(∑ cost))²`. -/
theorem eventWeight_spongeHardwiredRuntime_le
    (event : Set (HardwiredRegister Rate Capacity Memory)) [DecidablePred (· ∈ event)]
    (hup : ∀ hardwired memory, UpwardClosed (eventSlice event hardwired memory))
    (hardwired₀ : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (hempty : hardwiredStart hardwired₀ memory₀ ∉ event) {quantumCalls classicalCalls : ℕ}
    (ε : ℕ → ℝ≥0∞) (hεtop : ∀ n < quantumCalls, ε n ≠ ⊤)
    (hε : ∀ n < quantumCalls, ∀ hardwired memory,
      FreshCellBound (eventSlice event hardwired memory) (n + classicalCalls + 1) (ε n))
    (readCost : ReadPort Rate Capacity Memory →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ → ℝ≥0∞)
    (programCost : ProgramPort Rate Capacity →
      Matrix (Unit × HardwiredRegister Rate Capacity Memory)
        (Unit × HardwiredRegister Rate Capacity Memory) ℂ → ℝ≥0∞)
    (hread : ∀ port σ, σ.PosSemidef → ∑' r, potential (hardwiredProjector event)
      (MatrixMap.conj (readPortKraus port r) σ) ≤
        potential (hardwiredProjector event) σ + readCost port σ)
    (hprogram : ∀ port σ, σ.PosSemidef → ∑' r, potential (hardwiredProjector event)
      (MatrixMap.conj (programPortKraus port r) σ) ≤
        potential (hardwiredProjector event) σ + programCost port σ)
    (I : L.Interp) (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A)
    (hxq : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsClassical port then 0 else 1) quantumCalls)
    (hxK : IPFunctor.IFreeM.IsChargeBound x
      (portCharge fun port ↦ if hardwiredIsClassical port then 1 else 0) classicalCalls)
    (ρ : SubState A) :
    (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).eventWeight I
        (hardwiredProjector event) x
        (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).init.matrix) ≤
      (∑ n ∈ Finset.range quantumCalls, (6 * ε n) ^ (2⁻¹ : ℝ) +
        (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).totalWeight I
          (hardwiredCost readCost programCost) x
          (ρ.matrix ⊗ₖ (spongeHardwiredRuntime Rate Capacity hardwired₀ memory₀).init.matrix) ^
            (2⁻¹ : ℝ)) ^ 2 := by
  have h := ENNReal.rpow_le_rpow (rpow_inv_two_eventWeight_spongeHardwiredRuntime_le event hup
    hardwired₀ memory₀ hempty ε hεtop hε readCost programCost hread hprogram I x hxq hxK ρ)
    (by norm_num : (0 : ℝ) ≤ 2)
  rwa [rpow_inv_two_rpow_two, ENNReal.rpow_two] at h

end leanSphincs.Quantum

end
