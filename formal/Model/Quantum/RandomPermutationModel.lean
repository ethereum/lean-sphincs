module

public import Model.SignatureScheme
public import VCVio.Quantum.Oracle.Model
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Defs

/-!
# The random permutation model with quantum queries

The scheme and the adversary share one permutation of the Keccak state. A forward query sends
`(x, y)` to `(x, y XOR π x)`; an inverse query uses `π⁻¹` instead. A round acts on all its slots
at once, even when their inputs coincide or are entangled with one another or the workspace.
-/

@[expose] public section

open _root_.Quantum OracleComp

namespace leanSphincs.Model.Quantum

/-! ## The state as a register of bits, with addition modulo two -/

/-- The first 17 lanes, used for absorbing input and squeezing output. -/
abbrev KeccakRate := Fin 1088 → ZMod 2
/-- The remaining eight lanes. -/
abbrev KeccakCapacity := Fin 512 → ZMod 2

/-- Encode a Boolean as a bit. -/
def bitOf (b : Bool) : ZMod 2 := if b then 1 else 0
/-- Pack the bits starting at the least significant bit. -/
def ofBits {n : ℕ} (f : Fin n → ZMod 2) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn fun i ↦ decide (f i = 1))).cast List.length_ofFn

/-- Bit vectors in coordinates where addition is XOR. -/
def bitsEquiv (n : ℕ) : BitVec n ≃ (Fin n → ZMod 2) where
  toFun v i := bitOf (v.getLsbD i)
  invFun := ofBits
  left_inv v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have decode (b : Bool) : decide (bitOf b = 1) = b := by cases b <;> decide
    simp only [ofBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hi, Option.getD_some, decode]
  right_inv f := by
    funext i
    have encode : ∀ z : ZMod 2, bitOf (decide (z = 1)) = z := by decide
    simp only [ofBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some, encode]

/-- The 64 bits of a Keccak lane. -/
def laneEquiv : UInt64 ≃ (Fin 64 → ZMod 2) :=
  (⟨UInt64.toBitVec, UInt64.ofBitVec, fun _ ↦ rfl, fun _ ↦ rfl⟩ : UInt64 ≃ BitVec 64).trans
    (bitsEquiv 64)

/-- Split the state into rate and capacity, in lane order and least significant bit first. -/
def keccakStateEquiv : KeccakState ≃ KeccakRate × KeccakCapacity where
  toFun s := (fun j ↦ laneEquiv (s.toArray.getD (j / 64) 0) ⟨j % 64, by omega⟩,
    fun j ↦ laneEquiv (s.toArray.getD (17 + j / 64) 0) ⟨j % 64, by omega⟩)
  invFun p := Vector.ofFn fun i ↦ laneEquiv.symm fun b ↦
    if h : i.val < 17 then p.1 ⟨64 * i + b, by omega⟩ else p.2 ⟨64 * (i - 17) + b, by omega⟩
  left_inv s := by
    ext i hi
    have lane : s.toArray.getD i 0 = s[i] := by simp [hi]
    simp only [Vector.getElem_ofFn]
    rw [Equiv.symm_apply_eq, ← lane]
    funext b
    split_ifs
    · simp only [show (64 * i + b) / 64 = i by omega, show (64 * i + b) % 64 = b by omega]
    · simp only [show 17 + (64 * (i - 17) + b) / 64 = i by omega,
        show (64 * (i - 17) + b) % 64 = b by omega]
  right_inv p := by
    have lane (f : Fin 25 → UInt64) (i : ℕ) (hi : i < 25) :
        (Vector.ofFn f).toArray.getD i 0 = f ⟨i, hi⟩ := by simp [hi]
    obtain ⟨x, z⟩ := p
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    all_goals
      simp only
      rw [lane _ _ (by omega), Equiv.apply_symm_apply]
      simp only
      split_ifs
    · exact congrArg x (Fin.ext (by simp only; omega))
    · omega
    · omega
    · exact congrArg z (Fin.ext (by simp only; omega))

/-! ## One coherent oracle for both directions -/

/-- A slot holds the direction bit, the input and the register to XOR the answer into. -/
abbrev Slot := Bool × (KeccakRate × KeccakCapacity) × (KeccakRate × KeccakCapacity)

/-- Apply `σ` for `false` and `σ⁻¹` for `true` without measuring either the direction or the input.
The same permutation serves every slot, with no intervening computation. -/
def permutationOracle (width : ℕ) (σ : Equiv.Perm KeccakState) : Equiv.Perm (Fin width → Slot) :=
  let π := keccakStateEquiv.symm.trans (σ.trans keccakStateEquiv)
  let split := Equiv.boolProdEquivSum ((KeccakRate × KeccakCapacity) × (KeccakRate × KeccakCapacity))
  let query := (split.trans (Equiv.sumCongr (oracleEquiv π) (oracleEquiv π.symm))).trans split.symm
  Equiv.piCongrRight fun _ ↦ query

/-- Run an algorithm at `σ`. The seed supplies the randomness; any further coin request gets zero. -/
def deterministic {α : Type} (σ : Equiv.Perm KeccakState)
    (algorithm : OracleComp RandomPermutationOracles α) : α :=
  evalWithAnswerFn (fun _ ↦ 0) (simulateQ (permutationImpl σ) algorithm)

/-! ## The adversary's oracles, signing transcript and counts -/

/-- A register carrying no quantum information. -/
abbrev UnitRegister := QReg.of Unit

/-- A quantum computation with a classical result and no external quantum input or output. -/
abbrev QuantumComp (spec : QuantumOracleSpec.{0, 0}) (α : Type) := QComp spec UnitRegister UnitRegister α

/-- One call updates all `width` slots in place, returning no classical information. -/
abbrev QuantumPermutationOracles (width : ℕ) : QuantumOracleSpec.{0, 0} where
  Port := Unit
  In _ := QReg.of (Fin width → Slot)
  Out _ := QReg.of (Fin width → Slot)
  Result _ := Unit

/-- An oracle with a classical query and a classical answer. -/
abbrev classicalOracle (Query Answer : Type) : QuantumOracleSpec.{0, 0} where
  Port := Query
  In _ := UnitRegister
  Out _ := UnitRegister
  Result _ := Answer

/-- The caller selects one of the two interfaces for each call. -/
@[reducible] scoped instance : Add QuantumOracleSpec.{0, 0} where
  add left right :=
    { Port := left.Port ⊕ right.Port
      In := Sum.elim left.In right.In
      Out := Sum.elim left.Out right.Out
      Result := Sum.elim left.Result right.Result }

/-- A parallel permutation round or a classical signing request. -/
abbrev gameSpec (width : ℕ) (Message Signature : Type) :=
  QuantumPermutationOracles width + classicalOracle Message (Option Signature)

variable {Message Signature : Type}

/-- Answer both kinds of request without changing the adversary's private workspace. -/
noncomputable def gameOracles (width : ℕ) (σ : Equiv.Perm KeccakState) (sign : Message → Option Signature) :
    QuantumRuntime (gameSpec width Message Signature) where
  D := UnitRegister
  init := SubState.basis ()
  step
    | .inl _ => (SubInstrument.relabel (permutationOracle width σ)).frame Unit
    | .inr message => (SubInstrument.pure (sign message) : SubInstrument Unit Unit (Option Signature)).frame Unit

/-- Run the program from the unit state. Count each round once and record every signing attempt,
including failures. Local operations affect neither count. -/
noncomputable def runWithCounts (width : ℕ) (σ : Equiv.Perm KeccakState) (sign : Message → Option Signature)
    (program : QuantumComp (gameSpec width Message Signature) (Message × Signature)) :
    @MeasureTheory.Measure (((Message × Signature) × List (Message × Option Signature)) × ℕ × ℕ) ⊤ :=
  letI : MeasurableSpace (((Message × Signature) × List (Message × Option Signature)) × ℕ × ℕ) := ⊤
  (gameOracles width σ sign).evalDist₂ .instruments (record program [] 0) (SubState.basis ())
where
  record : {A : QReg} → QComp (gameSpec width Message Signature) A UnitRegister (Message × Signature) →
      List (Message × Option Signature) → ℕ → QComp (gameSpec width Message Signature) A UnitRegister
        (((Message × Signature) × List (Message × Option Signature)) × ℕ × ℕ)
    | _, .pure forgery, log, calls => .pure ((forgery, log), calls, log.length)
    | _, .liftBind (.prim op) next, log, calls =>
        .liftBind (.prim op) fun answer ↦ record (next answer) log calls
    | _, .liftBind (.query (.inl port) a b) next, log, calls =>
        .liftBind (.query (.inl port) a b) fun answer ↦ record (next answer) log (calls + 1)
    | _, .liftBind (.query (.inr message) a b) next, log, calls =>
        .liftBind (.query (.inr message) a b) fun answer ↦
          let entry : Message × Option Signature := (message, answer.down)
          record (next answer) (log ++ [entry]) calls

end leanSphincs.Model.Quantum
