module

public import Quantum.FixedTableRuntime
public import Quantum.RowsWeight

@[expose] public section

/-!
# The purified hardwired runtime

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 6). The table runtime of
`Quantum/HiddenHybrid.lean` answers the sponge ports from the hardwired cells over the table
over the compressed databases, and its program calls overwrite the hardwired cells and discard
the database cell. `Quantum/FixedTableRuntime.lean` purifies the fixed-table runtime, whose
program calls only record. The free-key route needs the purification of the **table runtime
itself**, program calls included: the databases are tabulated into a uniform key triple
(`tabulateBeside`), the sponge ports read the keys through the hardwired cells over the table
(`viewKeys`), the read ports project the keys (`keyProjector`), and a program call discards the
key of its cell into the uniform superposition weighted by the decompressed-basis amplitude of
the outcome it found (`discardKey`, `keyDiscard`). Tabulating intertwines every step
(`tableKraus_mul_tabulateBeside`), so the laws and the query weights of a program against the
table runtime are those against the purified hardwired runtime
(`evalDistMap_tableRuntime_eq_purifiedHardwired`, `queryWeight_tableRuntime_eq_purifiedHardwired`).

Status: no security theorem is proved here.
-/

open Matrix
open scoped Kronecker ENNReal NNReal

universe u v w

namespace leanSphincs.Quantum

open _root_.Quantum

/-! ## Classical Kraus operators beside an intertwiner -/

section classical

variable {Q Q' C : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] [Fintype C]
  [DecidableEq C]

/-- A classical Kraus operator whose quantum parts intertwine with `V` through `act'`
intertwines with `V ⊗ 1`. -/
theorem classicalKraus_mul_kronecker_one (accepts : C → Prop) [DecidablePred accepts]
    (move : C → C) (act : C → Matrix Q Q ℂ) (act' : C → Matrix Q' Q' ℂ) (V : Matrix Q Q' ℂ)
    (h : ∀ b, act b * V = V * act' b) :
    classicalKraus accepts move act * (V ⊗ₖ (1 : Matrix C C ℂ)) =
      (V ⊗ₖ (1 : Matrix C C ℂ)) * classicalKraus accepts move act' := by
  ext ⟨q', c'⟩ ⟨q, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, classicalKraus_apply, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  by_cases hc : accepts c ∧ c' = move c
  · have := congrFun (congrFun (h c) q') q
    simp only [Matrix.mul_apply] at this
    simp [hc, this]
  · by_cases ha : accepts c
    · have hne : c' ≠ move c := fun h' ↦ hc ⟨ha, h'⟩
      simp [ha, hne]
    · simp [ha]

end classical

/-! ## The discard of a key -/

section discard

variable {Value : Type} [Fintype Value] [DecidableEq Value]

variable (Value) in
/-- The discard of one cell in the decompressed basis, as a one-cell operator: `outcome ↦ ⊥`. -/
noncomputable def discardOne (outcome : Option Value) :
    Matrix (Option Value) (Option Value) ℂ :=
  Matrix.of fun u u' ↦ if u' = outcome ∧ u = none then 1 else 0

variable (Value) in
/-- **The discard of a key**: every value sent to the uniform superposition, weighted by the
decompressed-basis amplitude of the discarded outcome at the value. -/
noncomputable def discardKey (outcome : Option Value) : Matrix Value Value ℂ :=
  Matrix.of fun _ y ↦ cellAmp Value * cellCompress Value outcome (some y)

/-- The compressed sandwich of a discard has the entries `C u ⊥ · C outcome u'`. -/
theorem cellCompress_mul_discardOne_mul_cellCompress (outcome : Option Value) :
    cellCompress Value * discardOne Value outcome * cellCompress Value =
      Matrix.of fun u u' ↦ cellCompress Value u none * cellCompress Value outcome u' := by
  ext u u'
  simp only [Matrix.mul_apply, discardOne, of_apply]
  rw [Finset.sum_eq_single outcome (fun b _ hb ↦ by simp [hb]) (by simp),
    Finset.sum_eq_single none (fun a _ ha ↦ by simp [ha]) (by simp)]
  simp

variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]

/-- The entry of a one-key operator: the entry of `K` at the cell when the two keys agree away
from it, and zero otherwise. -/
theorem piKron_mulSingle_apply (cell : Cell) (K : Matrix Value Value ℂ) (g f : Cell → Value) :
    piKron (Pi.mulSingle cell K) g f =
      if ∀ j ≠ cell, g j = f j then K (g cell) (f cell) else 0 := by
  rw [piKron_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ cell), Pi.mulSingle_eq_same,
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply],
    Finset.prod_boole]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, mul_boole]

/-- **Tabulating carries the compressed discard of a cell to the discard of its key.** -/
theorem oneCell_discard_mul_basisMatrix_ofFun (cell : Cell) (outcome : Option Value) :
    oneCell cell (cellCompress Value * discardOne Value outcome * cellCompress Value) *
        basisMatrix (Database.ofFun : (Cell → Value) → Database Cell Value) =
      basisMatrix (Database.ofFun : (Cell → Value) → Database Cell Value) *
        piKron (Pi.mulSingle cell (discardKey Value outcome)) := by
  rw [cellCompress_mul_discardOne_mul_cellCompress]
  ext D f
  rw [mul_basisMatrix_apply, oneCell_apply, Matrix.mul_apply]
  by_cases htotal : ∀ j, (D j).isSome
  · have hD : D = Database.ofFun fun j ↦ (D j).get (htotal j) :=
      funext fun j ↦ (Option.some_get (htotal j)).symm
    rw [Finset.sum_eq_single (fun j ↦ (D j).get (htotal j))
      (fun g _ hg ↦ by
        rw [basisMatrix_apply,
          ite_eq_right fun h ↦ hg (Database.ofFun_injective (hD.symm.trans h)).symm, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [basisMatrix_apply, ite_eq_left hD, one_mul, piKron_mulSingle_apply]
    simp only [of_apply, discardKey]
    have hiff : (∀ j ≠ cell, D j = Database.ofFun f j) ↔
        ∀ j ≠ cell, (D j).get (htotal j) = f j := by
      refine forall_congr' fun j ↦ imp_congr Iff.rfl ?_
      show D j = some (f j) ↔ (D j).get (htotal j) = f j
      constructor
      · intro h
        simp [h]
      · intro h
        rw [← h, Option.some_get]
    by_cases hc : ∀ j ≠ cell, D j = Database.ofFun f j
    · rw [ite_eq_left hc, ite_eq_left (hiff.1 hc), ← Option.some_get (htotal cell),
        cellCompress_some_none]
      rfl
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.2 hc)]
  · obtain ⟨j, hj⟩ := not_forall.1 htotal
    have hj' : D j = none := Option.not_isSome_iff_eq_none.1 hj
    rw [Finset.sum_eq_zero fun g _ ↦ by
      rw [basisMatrix_apply, ite_eq_right fun h ↦ by simp [h] at hj', zero_mul]]
    by_cases hjc : j = cell
    · subst hjc
      rw [hj']
      simp
    · rw [ite_eq_right fun h ↦ by simp [h j hjc] at hj']

end discard

section keyDiscard

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate]
  [Nonempty Capacity]

/-- The discard of the key of a cell of the three key tables. -/
noncomputable def keyDiscard :
    (cell : SpongeCell Rate Capacity) → Option cell.Value →
      Matrix (KeyTriple Rate Capacity) (KeyTriple Rate Capacity) ℂ
  | .capacityKeyIn block, outcome =>
    piKron (Pi.mulSingle block (discardKey Capacity outcome)) ⊗ₖ
      (1 : Matrix ((Rate → Capacity) × (Capacity → Rate)) ((Rate → Capacity) × (Capacity → Rate)) ℂ)
  | .capacityKeyOut rateMid, outcome =>
    (1 : Matrix (Rate → Capacity) (Rate → Capacity) ℂ) ⊗ₖ
      (piKron (Pi.mulSingle rateMid (discardKey Capacity outcome)) ⊗ₖ
        (1 : Matrix (Capacity → Rate) (Capacity → Rate) ℂ))
  | .rateKey capacity, outcome =>
    (1 : Matrix (Rate → Capacity) (Rate → Capacity) ℂ) ⊗ₖ
      ((1 : Matrix (Rate → Capacity) (Rate → Capacity) ℂ) ⊗ₖ
        piKron (Pi.mulSingle capacity (discardKey Rate outcome)))

/-- **Tabulating carries the discard of a database cell to the discard of its key.** -/
theorem spongeCellOp_discardOne_mul_tabulateKeys (cell : SpongeCell Rate Capacity)
    (outcome : Option cell.Value) :
    spongeCellOp cell (discardOne cell.Value outcome) * tabulateKeys Rate Capacity =
      tabulateKeys Rate Capacity * keyDiscard cell outcome := by
  calc spongeCellOp cell (discardOne cell.Value outcome) * tabulateKeys Rate Capacity
      = compressSpongeDatabases Rate Capacity *
          (spongeCellOp cell (cellCompress cell.Value * discardOne cell.Value outcome *
            cellCompress cell.Value) * basisMatrix ofKeyTriple) := by
        rw [tabulateKeys, ← Matrix.mul_assoc, ← compressSpongeDatabases_mul_spongeCellOp_sandwich,
          Matrix.mul_assoc]
    _ = compressSpongeDatabases Rate Capacity *
          (basisMatrix ofKeyTriple * keyDiscard cell outcome) := by
        congr 1
        rw [basisMatrix_ofKeyTriple]
        cases cell <;>
          simp only [spongeCellOp, keyDiscard, SpongeCell.Value, ← mul_kronecker_mul,
            Matrix.one_mul, Matrix.mul_one, oneCell_discard_mul_basisMatrix_ofFun]
    _ = tabulateKeys Rate Capacity * keyDiscard cell outcome := by
        rw [tabulateKeys, Matrix.mul_assoc]

end keyDiscard

/-! ## The discards of the keys form a complete family -/

section complete

variable {Value : Type} [Fintype Value] [DecidableEq Value] [Nonempty Value]

/-- The discards of a key over the outcomes form a complete family. -/
theorem sum_conjTranspose_discardKey_mul_self :
    ∑ outcome, (discardKey Value outcome)ᴴ * discardKey Value outcome = 1 := by
  have hC : ∀ y' y : Value, ∑ outcome, (cellCompress Value (some y') outcome *
      cellCompress Value outcome (some y)) = if y' = y then (1 : ℂ) else 0 := fun y' y ↦ by
    have h := congrFun (congrFun (cellCompress_mul_self Value) (some y')) (some y)
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa using h
  ext y' y
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, discardKey, of_apply,
    star_mul', star_cellAmp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Matrix.one_apply]
  have hstar : ∀ outcome, star (cellCompress Value outcome (some y')) =
      cellCompress Value (some y') outcome := fun outcome ↦ by
    have h := congrFun (congrFun (conjTranspose_cellCompress Value) (some y')) outcome
    rwa [conjTranspose_apply] at h
  simp only [hstar]
  rw [← hC y' y]
  refine Finset.sum_congr rfl fun outcome _ ↦ ?_
  have hN : (Fintype.card Value : ℂ) * (cellAmp Value * cellAmp Value) = 1 := by
    rw [cellAmp_mul_self, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  linear_combination (cellCompress Value (some y') outcome * cellCompress Value outcome (some y)) *
    hN

variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]

/-- The one-key operators at a cell multiply and sum at the cell. -/
theorem piKron_mulSingle_conjTranspose_mul (cell : Cell) (K : Matrix Value Value ℂ) :
    (piKron (Pi.mulSingle cell K))ᴴ * piKron (Pi.mulSingle cell K) =
      piKron (Pi.mulSingle cell (Kᴴ * K)) := by
  rw [conjTranspose_piKron, piKron_mul]
  congr 1
  funext j
  by_cases h : j = cell
  · subst h
    simp
  · simp [Pi.mulSingle_eq_of_ne h]

theorem sum_piKron_mulSingle {ι : Type*} (s : Finset ι) (cell : Cell)
    (K : ι → Matrix Value Value ℂ) :
    ∑ i ∈ s, piKron (Pi.mulSingle cell (K i)) = piKron (Pi.mulSingle cell (∑ i ∈ s, K i)) := by
  ext g f
  simp only [Matrix.sum_apply, piKron_mulSingle_apply]
  split_ifs <;> simp

/-- The discards of the key of a cell form a complete family. -/
theorem sum_conjTranspose_piKron_discardKey (cell : Cell) :
    ∑ outcome, (piKron (Pi.mulSingle cell (discardKey Value outcome)))ᴴ *
      piKron (Pi.mulSingle cell (discardKey Value outcome)) = 1 := by
  simp only [piKron_mulSingle_conjTranspose_mul]
  rw [sum_piKron_mulSingle, sum_conjTranspose_discardKey_mul_self, Pi.mulSingle_one]
  exact piKron_one

end complete

/-! ## The purified hardwired runtime -/

section runtime

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] {Memory : Type} [Fintype Memory] [DecidableEq Memory]
  [AddCommGroup Rate] [AddCommGroup Capacity] [Nonempty Rate] [Nonempty Capacity]

/-- Decidable equality of the purified register, named so that instance search on the sponge
port registers beside it stays small. -/
instance (priority := high) instDecidableEqPurifiedRegister :
    DecidableEq (PurifiedRegister Rate Capacity Memory) :=
  instDecidableEqProd

variable (Rate Capacity Memory) in
/-- **The keys read through the hardwired cells over the table.** -/
def viewKeys (table : HardwiredCells Rate Capacity) (p : PurifiedRegister Rate Capacity Memory) :
    KeyTriple Rate Capacity :=
  overwriteKeys (hardwiredView p.2.1 table) p.1

variable (Rate Capacity Memory) in
/-- Tabulating the keys beside the classical register, as a function on basis states. -/
def tabulateRegister (p : PurifiedRegister Rate Capacity Memory) :
    HardwiredRegister Rate Capacity Memory :=
  (ofKeyTriple p.1, p.2)

/-- Tabulating beside the classical register is compressing after tabulating the basis. -/
theorem tabulateBeside_eq_mul_basisMatrix :
    tabulateBeside Rate Capacity Memory =
      compressHardwiredRegister Rate Capacity Memory *
        basisMatrix (tabulateRegister Rate Capacity Memory) := by
  have h : basisMatrix (tabulateRegister Rate Capacity Memory) =
      basisMatrix ofKeyTriple ⊗ₖ (1 : Matrix (FixedRegister Rate Capacity Memory) _ ℂ) := by
    ext ⟨D, b⟩ ⟨t, b'⟩
    simp only [basisMatrix_apply, tabulateRegister, kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq]
    by_cases hD : D = ofKeyTriple t <;> by_cases hb : b = b' <;> simp [hD, hb]
  rw [h, tabulateBeside, tabulateKeys, compressHardwiredRegister, ← mul_kronecker_mul,
    Matrix.one_mul]

variable (Rate Capacity) in
/-- The sponge ports of the purified hardwired runtime: the keys read through the hardwired
cells over the table, beside the classical register started at `(∅, memory₀)`. -/
@[reducible]
noncomputable def purifiedHardwiredSponge (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) : EmulatedOracle SpongeKeyPort (spongeKeyRegister Rate Capacity) where
  S := QReg.of (PurifiedRegister Rate Capacity Memory)
  init := (spongePurified Rate Capacity).init.prod
    (SubState.basis (emptyHardwiredCells Rate Capacity, memory₀))
  U
    | .capacityKeyIn => tableOracle fun p ↦ (viewKeys Rate Capacity Memory table p).1
    | .capacityKeyOut => tableOracle fun p ↦ (viewKeys Rate Capacity Memory table p).2.1
    | .rateKey => tableOracle fun p ↦ (viewKeys Rate Capacity Memory table p).2.2
  unitary
    | .capacityKeyIn =>
      (@Matrix.mem_unitaryGroup_iff' _ _ _ _ _ _ _).mpr (conjTranspose_tableOracle_mul_self _)
    | .capacityKeyOut =>
      (@Matrix.mem_unitaryGroup_iff' _ _ _ _ _ _ _).mpr (conjTranspose_tableOracle_mul_self _)
    | .rateKey =>
      (@Matrix.mem_unitaryGroup_iff' _ _ _ _ _ _ _).mpr (conjTranspose_tableOracle_mul_self _)

/-- The sponge ports of the table runtime after tabulating are tabulating after the purified
sponge ports. -/
theorem tableSponge_U_mul_tabulateBeside (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : SpongeKeyPort) :
    (tableSponge Rate Capacity table memory₀).U port *
        (1 ⊗ₖ tabulateBeside Rate Capacity Memory) =
      (1 ⊗ₖ tabulateBeside Rate Capacity Memory) *
        (purifiedHardwiredSponge Rate Capacity table memory₀).U port := by
  rw [tabulateBeside_eq_mul_basisMatrix]
  have hread : ∀ p : PurifiedRegister Rate Capacity Memory,
      (ofKeyTriple p.1).1.lookup = p.1.1 ∧ (ofKeyTriple p.1).2.1.lookup = p.1.2.1 ∧
        (ofKeyTriple p.1).2.2.lookup = p.1.2.2 :=
    fun p ↦ ⟨Database.lookup_ofFun _, Database.lookup_ofFun _, Database.lookup_ofFun _⟩
  cases port with
  | capacityKeyIn =>
    change hardwiredPort (fun s : HardwiredRegister Rate Capacity Memory ↦ fun block ↦
      ((hardwiredView s.2.1 table).1 block).getD (s.1.1.lookup block)) * _ = _ * tableOracle _
    unfold hardwiredPort
    exact conj_tableOracle_mul_one_kronecker _ _ _ compressHardwiredRegister_mul_self _
      fun p ↦ funext fun block ↦ by
        simp only [tabulateRegister, viewKeys, overwriteKeys, (hread p).1]
  | capacityKeyOut =>
    change hardwiredPort (fun s : HardwiredRegister Rate Capacity Memory ↦ fun rateMid ↦
      ((hardwiredView s.2.1 table).2.1 rateMid).getD (s.1.2.1.lookup rateMid)) * _ =
        _ * tableOracle _
    unfold hardwiredPort
    exact conj_tableOracle_mul_one_kronecker _ _ _ compressHardwiredRegister_mul_self _
      fun p ↦ funext fun rateMid ↦ by
        simp only [tabulateRegister, viewKeys, overwriteKeys, (hread p).2.1]
  | rateKey =>
    change hardwiredPort (fun s : HardwiredRegister Rate Capacity Memory ↦ fun capacity ↦
      ((hardwiredView s.2.1 table).2.2 capacity).getD (s.1.2.2.lookup capacity)) * _ =
        _ * tableOracle _
    unfold hardwiredPort
    exact conj_tableOracle_mul_one_kronecker _ _ _ compressHardwiredRegister_mul_self _
      fun p ↦ funext fun capacity ↦ by
        simp only [tabulateRegister, viewKeys, overwriteKeys, (hread p).2.2]

/-- The Kraus operators of the read ports of the purified hardwired runtime: the projector of
the keys read through the hardwired cells, beside the memory update. -/
noncomputable def purifiedHardwiredReadKraus (table : HardwiredCells Rate Capacity) :
    (port : ReadPort Rate Capacity Memory) → port.Result →
      Matrix (Unit × PurifiedRegister Rate Capacity Memory)
        (Unit × PurifiedRegister Rate Capacity Memory) ℂ
  | .readCapacityKeyIn block update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦
      b.2 = r.2) (fun b ↦ (b.1, update r.2 r.1))
      fun b ↦ keyProjector (hardwiredView b.1 table) (.capacityKeyIn block) r.1
  | .readCapacityKeyOut rateMid update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦
      b.2 = r.2) (fun b ↦ (b.1, update r.2 r.1))
      fun b ↦ keyProjector (hardwiredView b.1 table) (.capacityKeyOut rateMid) r.1
  | .readRateKey capacity update, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦
      b.2 = r.2) (fun b ↦ (b.1, update r.2 r.1))
      fun b ↦ keyProjector (hardwiredView b.1 table) (.rateKey capacity) r.1

/-- A read of a key cell through the hardwired cells beside any memory update is a complete
family. -/
theorem sum_keyProjector_hardwiredView_classicalKraus (table : HardwiredCells Rate Capacity)
    (cell : SpongeCell Rate Capacity) (update : Memory → Option cell.Value → Memory) :
    ∑ r : Option cell.Value × Memory,
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦
        b.2 = r.2) (fun b ↦ (b.1, update r.2 r.1))
        fun b ↦ keyProjector (hardwiredView b.1 table) cell r.1)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦
        b.2 = r.2) (fun b ↦ (b.1, update r.2 r.1))
        fun b ↦ keyProjector (hardwiredView b.1 table) cell r.1) = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ Prod.ext (Prod.mk.inj he).1 (hb.trans hb'.symm)) fun b ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact sum_conjTranspose_keyProjector_mul_self (hardwiredView b.1 table) cell

/-- The read ports of the purified hardwired runtime as subinstruments. -/
noncomputable def purifiedHardwiredReadStep (table : HardwiredCells Rate Capacity) :
    (port : ReadPort Rate Capacity Memory) →
      SubInstrument (Unit × PurifiedRegister Rate Capacity Memory)
        (Unit × PurifiedRegister Rate Capacity Memory) port.Result
  | .readCapacityKeyIn block update =>
    SubInstrument.ofKraus (purifiedHardwiredReadKraus table (.readCapacityKeyIn block update))
      (sum_keyProjector_hardwiredView_classicalKraus table (.capacityKeyIn block) update)
  | .readCapacityKeyOut rateMid update =>
    SubInstrument.ofKraus (purifiedHardwiredReadKraus table (.readCapacityKeyOut rateMid update))
      (sum_keyProjector_hardwiredView_classicalKraus table (.capacityKeyOut rateMid) update)
  | .readRateKey capacity update =>
    SubInstrument.ofKraus (purifiedHardwiredReadKraus table (.readRateKey capacity update))
      (sum_keyProjector_hardwiredView_classicalKraus table (.rateKey capacity) update)

theorem purifiedHardwiredReadStep_branch (table : HardwiredCells Rate Capacity)
    (port : ReadPort Rate Capacity Memory) (r : port.Result) :
    (purifiedHardwiredReadStep table port).branch r =
      MatrixMap.conj (purifiedHardwiredReadKraus table port r) := by
  cases port <;> rfl

/-- The read ports of the table runtime after tabulating are tabulating after the purified read
ports. -/
theorem tableReadPortKraus_mul_tabulateBeside (table : HardwiredCells Rate Capacity)
    (port : ReadPort Rate Capacity Memory) (r : port.Result) :
    tableReadPortKraus table port r *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ tabulateBeside Rate Capacity Memory) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ tabulateBeside Rate Capacity Memory) *
        purifiedHardwiredReadKraus table port r := by
  cases port with
  | readCapacityKeyIn block update =>
    simp only [tableReadPortKraus, purifiedHardwiredReadKraus, tableReadKrausCapacityKeyIn,
      tabulateBeside, ← mul_kronecker_mul, Matrix.mul_one]
    refine congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun b ↦ ?_)
    rw [(fixedTableRead_eq_spongeCellOp (hardwiredView b.1 table)).1 block r.1,
      spongeCellOp_readCell_mul_tabulateKeys]
    rfl
  | readCapacityKeyOut rateMid update =>
    simp only [tableReadPortKraus, purifiedHardwiredReadKraus, tableReadKrausCapacityKeyOut,
      tabulateBeside, ← mul_kronecker_mul, Matrix.mul_one]
    refine congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun b ↦ ?_)
    rw [(fixedTableRead_eq_spongeCellOp (hardwiredView b.1 table)).2.1 rateMid r.1,
      spongeCellOp_readCell_mul_tabulateKeys]
    rfl
  | readRateKey capacity update =>
    simp only [tableReadPortKraus, purifiedHardwiredReadKraus, tableReadKrausRateKey,
      tabulateBeside, ← mul_kronecker_mul, Matrix.mul_one]
    refine congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun b ↦ ?_)
    rw [(fixedTableRead_eq_spongeCellOp (hardwiredView b.1 table)).2.2 capacity r.1,
      spongeCellOp_readCell_mul_tabulateKeys]
    rfl

/-- The Kraus operators of the program ports of the purified hardwired runtime: the hardwired
cells overwritten, the key of the cell discarded. -/
noncomputable def purifiedProgramKraus :
    (port : ProgramPort Rate Capacity) → port.Result →
      Matrix (Unit × PurifiedRegister Rate Capacity Memory)
        (Unit × PurifiedRegister Rate Capacity Memory) ℂ
  | .programCapacityKeyIn block value, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦
      b.1.1 block = r.2) (fun b ↦ ((Function.update b.1.1 block (some value), b.1.2), b.2))
      fun _ ↦ keyDiscard (.capacityKeyIn block) r.1
  | .programCapacityKeyOut rateMid value, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦
      b.1.2.1 rateMid = r.2)
      (fun b ↦ ((b.1.1, Function.update b.1.2.1 rateMid (some value), b.1.2.2), b.2))
      fun _ ↦ keyDiscard (.capacityKeyOut rateMid) r.1
  | .programRateKey capacity value, r =>
    (1 : Matrix Unit Unit ℂ) ⊗ₖ classicalKraus (fun b : FixedRegister Rate Capacity Memory ↦
      b.1.2.2 capacity = r.2)
      (fun b ↦ ((b.1.1, b.1.2.1, Function.update b.1.2.2 capacity (some value)), b.2))
      fun _ ↦ keyDiscard (.rateKey capacity) r.1

/-- The discards of the key of a cell form a complete family. -/
theorem sum_conjTranspose_keyDiscard_mul_self (cell : SpongeCell Rate Capacity) :
    ∑ outcome, (keyDiscard (Rate := Rate) (Capacity := Capacity) cell outcome)ᴴ *
      keyDiscard cell outcome = 1 := by
  cases cell <;>
    simp only [keyDiscard, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, sum_kronecker_left, sum_kronecker_right,
      sum_conjTranspose_piKron_discardKey, one_kronecker_one]

theorem sum_purifiedProgramKraus_capacityKeyIn (block : Rate) (value : Capacity) :
    ∑ r, (purifiedProgramKraus (Memory := Memory) (.programCapacityKeyIn block value) r)ᴴ *
      purifiedProgramKraus (.programCapacityKeyIn block value) r = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ ?_) fun b ↦ ?_
  · obtain ⟨h₁₂, h₃⟩ := Prod.mk.inj he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h₁₂
    exact Prod.ext (Prod.ext (update_eq_update_iff (hb.trans hb'.symm) h₁) h₂) h₃
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact sum_conjTranspose_keyDiscard_mul_self (.capacityKeyIn block)

theorem sum_purifiedProgramKraus_capacityKeyOut (rateMid : Rate) (value : Capacity) :
    ∑ r, (purifiedProgramKraus (Memory := Memory) (.programCapacityKeyOut rateMid value) r)ᴴ *
      purifiedProgramKraus (.programCapacityKeyOut rateMid value) r = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ ?_) fun b ↦ ?_
  · obtain ⟨h₁, h₃⟩ := Prod.mk.inj he
    obtain ⟨h₀, h₁⟩ := Prod.mk.inj h₁
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h₁
    exact Prod.ext (Prod.ext h₀ (Prod.ext (update_eq_update_iff (hb.trans hb'.symm) h₁) h₂)) h₃
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact sum_conjTranspose_keyDiscard_mul_self (.capacityKeyOut rateMid)

theorem sum_purifiedProgramKraus_rateKey (capacity : Capacity) (value : Rate) :
    ∑ r, (purifiedProgramKraus (Memory := Memory) (.programRateKey capacity value) r)ᴴ *
      purifiedProgramKraus (.programRateKey capacity value) r = 1 := by
  refine sum_conjTranspose_classicalKraus_mul_self _ _ _
    (fun r b b' hb hb' he ↦ ?_) fun b ↦ ?_
  · obtain ⟨h₁, h₃⟩ := Prod.mk.inj he
    obtain ⟨h₀, h₁⟩ := Prod.mk.inj h₁
    obtain ⟨h₂, h₁⟩ := Prod.mk.inj h₁
    exact Prod.ext (Prod.ext h₀ (Prod.ext h₂ (update_eq_update_iff (hb.trans hb'.symm) h₁))) h₃
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact sum_conjTranspose_keyDiscard_mul_self (.rateKey capacity)

/-- The program ports of the purified hardwired runtime as subinstruments. -/
noncomputable def purifiedProgramStep :
    (port : ProgramPort Rate Capacity) →
      SubInstrument (Unit × PurifiedRegister Rate Capacity Memory)
        (Unit × PurifiedRegister Rate Capacity Memory) port.Result
  | .programCapacityKeyIn block value =>
    SubInstrument.ofKraus (purifiedProgramKraus (.programCapacityKeyIn block value))
      (sum_purifiedProgramKraus_capacityKeyIn block value)
  | .programCapacityKeyOut rateMid value =>
    SubInstrument.ofKraus (purifiedProgramKraus (.programCapacityKeyOut rateMid value))
      (sum_purifiedProgramKraus_capacityKeyOut rateMid value)
  | .programRateKey capacity value =>
    SubInstrument.ofKraus (purifiedProgramKraus (.programRateKey capacity value))
      (sum_purifiedProgramKraus_rateKey capacity value)

theorem purifiedProgramStep_branch (port : ProgramPort Rate Capacity) (r : port.Result) :
    (purifiedProgramStep (Memory := Memory) port).branch r =
      MatrixMap.conj (purifiedProgramKraus port r) := by
  cases port <;> rfl

/-- The program ports of the table runtime after tabulating are tabulating after the purified
program ports. -/
theorem programPortKraus_mul_tabulateBeside (port : ProgramPort Rate Capacity)
    (r : port.Result) :
    programPortKraus (Memory := Memory) port r *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ tabulateBeside Rate Capacity Memory) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ tabulateBeside Rate Capacity Memory) *
        purifiedProgramKraus port r := by
  cases port with
  | programCapacityKeyIn block value =>
    simp only [programPortKraus, purifiedProgramKraus, programKrausCapacityKeyIn, tabulateBeside,
      ← mul_kronecker_mul, Matrix.mul_one]
    refine congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun _ ↦ ?_)
    rw [show cellDiscard block r.1 ⊗ₖ
        (1 : Matrix (Database Rate Capacity × Database Capacity Rate)
          (Database Rate Capacity × Database Capacity Rate) ℂ) =
        spongeCellOp (.capacityKeyIn block) (discardOne Capacity r.1) by
      rw [cellDiscard_eq_oneCell]; rfl]
    exact spongeCellOp_discardOne_mul_tabulateKeys _ _
  | programCapacityKeyOut rateMid value =>
    simp only [programPortKraus, purifiedProgramKraus, programKrausCapacityKeyOut, tabulateBeside,
      ← mul_kronecker_mul, Matrix.mul_one]
    refine congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun _ ↦ ?_)
    rw [show (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
        (cellDiscard rateMid r.1 ⊗ₖ
          (1 : Matrix (Database Capacity Rate) (Database Capacity Rate) ℂ)) =
        spongeCellOp (.capacityKeyOut rateMid) (discardOne Capacity r.1) by
      rw [cellDiscard_eq_oneCell]; rfl]
    exact spongeCellOp_discardOne_mul_tabulateKeys _ _
  | programRateKey capacity value =>
    simp only [programPortKraus, purifiedProgramKraus, programKrausRateKey, tabulateBeside,
      ← mul_kronecker_mul, Matrix.mul_one]
    refine congrArg _ (classicalKraus_mul_kronecker_one _ _ _ _ _ fun _ ↦ ?_)
    rw [show (1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
        ((1 : Matrix (Database Rate Capacity) (Database Rate Capacity) ℂ) ⊗ₖ
          cellDiscard capacity r.1) =
        spongeCellOp (.rateKey capacity) (discardOne Rate r.1) by
      rw [cellDiscard_eq_oneCell]; rfl]
    exact spongeCellOp_discardOne_mul_tabulateKeys _ _

variable (Rate Capacity) in
/-- **The purified hardwired runtime.** The table runtime with the databases replaced by a
uniform key triple read through the hardwired cells over the table, the read ports projecting
the keys so read, and the program ports overwriting the hardwired cells and discarding the key. -/
@[reducible]
noncomputable def purifiedHardwiredRuntime (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) : QuantumRuntime (hardwiredSpec Rate Capacity Memory) where
  D := QReg.of (PurifiedRegister Rate Capacity Memory)
  init := (spongePurified Rate Capacity).init.prod
    (SubState.basis (emptyHardwiredCells Rate Capacity, memory₀))
  step := ((((purifiedHardwiredSponge Rate Capacity table memory₀).toRuntime :
    QuantumRuntime (spongeKeySpec Rate Capacity)).extend
      (t := readPortSpec Rate Capacity Memory) (purifiedHardwiredReadStep table)).extend
      (t := programPortSpec Rate Capacity) purifiedProgramStep).step

variable (Rate Capacity) in
/-- The Kraus operators of the purified hardwired runtime. -/
noncomputable def purifiedHardwiredKraus (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) :
    ∀ port : (hardwiredSpec Rate Capacity Memory).Port,
      (hardwiredSpec Rate Capacity Memory).Result port →
        Matrix ((hardwiredSpec Rate Capacity Memory).Out port ×
            QReg.of (PurifiedRegister Rate Capacity Memory))
          ((hardwiredSpec Rate Capacity Memory).In port ×
            QReg.of (PurifiedRegister Rate Capacity Memory)) ℂ
  | .inl (.inl port), _ => (purifiedHardwiredSponge Rate Capacity table memory₀).U port
  | .inl (.inr port), r => purifiedHardwiredReadKraus table port r
  | .inr port, r => purifiedProgramKraus port r

theorem purifiedHardwiredRuntime_branch (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    ((purifiedHardwiredRuntime Rate Capacity table memory₀).step port).branch r =
      MatrixMap.conj (purifiedHardwiredKraus Rate Capacity table memory₀ port r) := by
  rcases port with (port | port) | port
  · exact (purifiedHardwiredSponge Rate Capacity table memory₀).toRuntime_step_branch port r
  · exact purifiedHardwiredReadStep_branch table port r
  · exact purifiedProgramStep_branch port r

/-- **Every step of the table runtime after tabulating is tabulating after the matching step of
the purified hardwired runtime.** -/
theorem tableKraus_mul_tabulateBeside (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    tableKraus Rate Capacity table memory₀ port r *
        ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).In port) _ ℂ) ⊗ₖ
          tabulateBeside Rate Capacity Memory) =
      ((1 : Matrix ((hardwiredSpec Rate Capacity Memory).Out port) _ ℂ) ⊗ₖ
          tabulateBeside Rate Capacity Memory) *
        purifiedHardwiredKraus Rate Capacity table memory₀ port r := by
  rcases port with (port | port) | port
  · exact tableSponge_U_mul_tabulateBeside table memory₀ port
  · exact tableReadPortKraus_mul_tabulateBeside table port r
  · exact programPortKraus_mul_tabulateBeside port r

theorem tableRuntime_step_tabulate (table : HardwiredCells Rate Capacity) (memory₀ : Memory)
    (port : (hardwiredSpec Rate Capacity Memory).Port)
    (r : (hardwiredSpec Rate Capacity Memory).Result port) :
    ((tableRuntime Rate Capacity table memory₀).step port).branch r ∘ₗ
        (MatrixMap.conj (tabulateBeside Rate Capacity Memory)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).In port) =
      (MatrixMap.conj (tabulateBeside Rate Capacity Memory)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).Out port) ∘ₗ
        ((purifiedHardwiredRuntime Rate Capacity table memory₀).step port).branch r := by
  rw [tableRuntime_branch, purifiedHardwiredRuntime_branch]
  simp only [MatrixMap.amplifyLeft_conj]
  rw [← MatrixMap.conj_mul, ← MatrixMap.conj_mul, tableKraus_mul_tabulateBeside]

/-- Tabulating the uniform keys gives the empty databases: the initial states match. -/
theorem conj_tabulateBeside_init_purifiedHardwired (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) :
    MatrixMap.conj (tabulateBeside Rate Capacity Memory)
        (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix =
      (tableRuntime Rate Capacity table memory₀).init.matrix :=
  conj_tabulateBeside_init table memory₀

variable {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- **The table runtime is the purified hardwired runtime**, in law. -/
theorem evalDistMap_tableRuntime_eq_purifiedHardwired {γ : Type*} [MeasurableSpace γ]
    (table : HardwiredCells Rate Capacity) (memory₀ : Memory) (I : L.Interp)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A) (ρ : SubState A)
    (f : (Σ u, W u) → γ) :
    (tableRuntime Rate Capacity table memory₀).evalDistMap I x ρ f =
      (purifiedHardwiredRuntime Rate Capacity table memory₀).evalDistMap I x ρ f := by
  refine ((evalDistMap_eq_sum_of_rows (purifiedHardwiredRuntime Rate Capacity table memory₀)
    (fun _ : Unit ↦ tableRuntime Rate Capacity table memory₀)
    (fun _ ↦ tabulateBeside Rate Capacity Memory) (fun _ ↦ 1)
    (by simp [conjTranspose_tabulateBeside_mul_self])
    (fun _ port r ↦ tableRuntime_step_tabulate table memory₀ port r)
    (fun _ ↦ by rw [conj_tabulateBeside_init_purifiedHardwired]; simp) I x ρ f).trans ?_).symm
  simp

/-- **The table runtime is the purified hardwired runtime**, in the query weights: a weight on
the inputs of the table runtime is a weight on the inputs of the purified runtime through
tabulating. -/
theorem queryWeight_tableRuntime_eq_purifiedHardwired (table : HardwiredCells Rate Capacity)
    (memory₀ : Memory) (I : L.Interp)
    (w : ∀ i, Matrix ((hardwiredSpec Rate Capacity Memory).In i ×
        QReg.of (HardwiredRegister Rate Capacity Memory))
      ((hardwiredSpec Rate Capacity Memory).In i ×
        QReg.of (HardwiredRegister Rate Capacity Memory)) ℂ → ℝ≥0∞)
    (hw : ∀ i (c : ℝ≥0) σ, w i (((c : ℝ) : ℂ) • σ) = c * w i σ)
    (x : QuantumComp L (hardwiredSpec Rate Capacity Memory) W A) (ρ : SubState A) (j : ℕ) :
    (tableRuntime Rate Capacity table memory₀).queryWeight I w x
        (ρ.matrix ⊗ₖ (tableRuntime Rate Capacity table memory₀).init.matrix) j =
      (purifiedHardwiredRuntime Rate Capacity table memory₀).queryWeight I
        (fun i σ ↦ w i ((MatrixMap.conj (tabulateBeside Rate Capacity Memory)).amplifyLeft
          ((hardwiredSpec Rate Capacity Memory).In i) σ)) x
        (ρ.matrix ⊗ₖ (purifiedHardwiredRuntime Rate Capacity table memory₀).init.matrix) j := by
  have h := queryWeight_eq_sum_of_rows I (purifiedHardwiredRuntime Rate Capacity table memory₀)
    (fun _ : Unit ↦ tableRuntime Rate Capacity table memory₀)
    (fun _ ↦ tabulateBeside Rate Capacity Memory) (fun _ ↦ 1)
    (fun _ port r ↦ tableRuntime_step_tabulate table memory₀ port r)
    (fun _ ↦ by rw [conj_tabulateBeside_init_purifiedHardwired]; simp)
    (fun i σ ↦ w i ((MatrixMap.conj (tabulateBeside Rate Capacity Memory)).amplifyLeft
      ((hardwiredSpec Rate Capacity Memory).In i) σ)) (fun _ ↦ w)
    (fun i σ ↦ by simp) (fun _ ↦ hw) x ρ j
  rw [h]
  simp

end runtime

end leanSphincs.Quantum
