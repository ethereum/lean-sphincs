module

public import Model.Quantum.Parallel.SufCma
public import Proof.Quantum.Parallel.Inject

@[expose] public section

/-!
# Width one is the scalar game, width zero is the identity

At `P = 1` a port vector is its entry at `0` (`Equiv.funUnique`) and the register over a vector
is its entry (`Equiv.piUnique`); conjugating `act 1 A` by the latter is the scalar permutation.
Both translations are compilers whose block conjugates one call by that bijection:

* `toScalar` replaces each width-one layer by one scalar call (`down`),
* `ofScalar` replaces each scalar call by one width-one layer (`up`).

Each keeps signing requests, local operations and continuations, so the fixed-world law, including
the chronological signing log, is unchanged (`lawOf_toScalar`, `lawOf_ofScalar`), for every
sampled family of actions (`sampledWin_toScalar`, `sampledWin_ofScalar`), at the same `q` and `s`
(`bounded_toScalar`, `bounded_ofScalar`). Hence the two security notions coincide
(`secure_one_iff`).

At `P = 0` the register is the singleton and the action is the identity (`act_zero`); a layer
still costs one.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum

variable {I Ω : Type} {R : I → QReg}

/-! ## Width zero -/

instance (R : I → QReg) (b : Fin 0 → I) : Unique (reg 0 R b) :=
  Pi.uniqueOfIsEmpty _

/-- A layer of width zero acts as the identity. -/
theorem act_zero (A : QuantumGame.Action R) (b : Fin 0 → I) : act 0 A b = Equiv.refl _ :=
  Subsingleton.elim _ _

/-! ## Width one -/

/-- A port vector of width one is its only entry; its inverse is the constant vector. -/
def portOne : (Fin 1 → I) ≃ I where
  toFun b := b default
  invFun i _ := i
  left_inv b := funext fun j ↦ congrArg b (Subsingleton.elim default j)
  right_inv _ := rfl

/-- The register over a width-one vector is the register of its entry. -/
def regOne (b : Fin 1 → I) : reg 1 R b ≃ R (b default) :=
  Equiv.piUnique fun j ↦ R (b j)

/-- The register of a scalar port is the register over the constant width-one vector. -/
def regConst (i : I) : R i ≃ reg 1 R (portOne.symm i) where
  toFun x _ := x
  invFun v := v default
  left_inv _ := rfl
  right_inv v := funext fun j ↦ by obtain rfl : default = j := Subsingleton.elim _ _; rfl

theorem regOne_act (A : QuantumGame.Action R) (b : Fin 1 → I) (v : reg 1 R b) :
    regOne b (act 1 A b v) = A (b default) (regOne b v) :=
  rfl

theorem regConst_apply (A : QuantumGame.Action R) (i : I) (x : R i) :
    regConst (R := R) i (A i x) = act 1 A (portOne.symm i) (regConst i x) :=
  rfl

/-- A width-one layer is one scalar call, conjugated by `regOne`. -/
noncomputable def down : Compiler (reg 1 R) R 1 where
  blk b := injBlock (b default) (regOne b) (regOne b).injective
  cost _ := injBlock_cost _ _ _

/-- A scalar call is one width-one layer, conjugated by `regConst`. -/
noncomputable def up : Compiler R (reg 1 R) 1 where
  blk i := injBlock (portOne.symm i) (regConst (R := R) i) (regConst i).injective
  cost _ := injBlock_cost _ _ _

/-- The scalar adversary that makes each width-one layer as one scalar call. -/
noncomputable def toScalar (a : Adversary 1 R) : QuantumGame.Adversary R :=
  down.compile a

/-- The width-one adversary that makes each scalar call as one layer. -/
noncomputable def ofScalar (a : QuantumGame.Adversary R) : Adversary 1 R :=
  up.compile a

theorem oracle_down (A : QuantumGame.Action R) :
    down.oracle (unitaryOracle A) = oracle 1 A :=
  down.oracle_unitary fun b ↦ run₂_injBlock A (b default) (regOne b).injective
    (regOne_act A b)

theorem oracle_up (A : QuantumGame.Action R) :
    up.oracle (oracle 1 A) = unitaryOracle A :=
  up.oracle_unitary fun i ↦ run₂_injBlock (act 1 A) (portOne.symm i) (regConst i).injective
    (regConst_apply A i)

/-! ## Fixed-world laws -/

/-- **Fixed-world law, width one to scalar**: forgery and chronological signing log. -/
theorem lawOf_toScalar (A : QuantumGame.Action R) (h : Honest) (a : Adversary 1 R) :
    lawOf (unitaryOracle A) h (toScalar a) = lawOf (oracle 1 A) h a := by
  rw [toScalar, Compiler.lawOf_compile, oracle_down]

/-- **Fixed-world law, scalar to width one.** -/
theorem lawOf_ofScalar (A : QuantumGame.Action R) (h : Honest) (a : QuantumGame.Adversary R) :
    lawOf (oracle 1 A) h (ofScalar a) = lawOf (unitaryOracle A) h a := by
  rw [ofScalar, Compiler.lawOf_compile, oracle_up]

theorem winOf_toScalar (A : QuantumGame.Action R) (h : Honest) (a : Adversary 1 R) :
    winOf (unitaryOracle A) h (toScalar a) = winOf (oracle 1 A) h a := by
  rw [winOf, winOf, lawOf_toScalar]

theorem winOf_ofScalar (A : QuantumGame.Action R) (h : Honest) (a : QuantumGame.Adversary R) :
    winOf (oracle 1 A) h (ofScalar a) = winOf (unitaryOracle A) h a := by
  rw [winOf, winOf, lawOf_ofScalar]

theorem win_toScalar (A : QuantumGame.Action R) (h : Honest) (a : Adversary 1 R) :
    win A h (toScalar a) = win (act 1 A) h a :=
  winOf_toScalar A h a

theorem win_ofScalar (A : QuantumGame.Action R) (h : Honest) (a : QuantumGame.Adversary R) :
    win (act 1 A) h (ofScalar a) = win A h a :=
  winOf_ofScalar A h a

/-! ## Costs -/

/-- `toScalar` keeps the number of layers as the number of calls, and the signing requests. -/
theorem bounded_toScalar {a : Adversary 1 R} {q s : ℕ} (ha : Bounded a q s) :
    QuantumGame.Bounded (toScalar a) q s := by
  have hb := down.bounded ha
  rw [one_mul] at hb
  exact hb

/-- `ofScalar` keeps the number of calls as the number of layers, and the signing requests. -/
theorem bounded_ofScalar {a : QuantumGame.Adversary R} {q s : ℕ}
    (ha : QuantumGame.Bounded a q s) : Bounded (ofScalar a) q s := by
  have hb := up.bounded ha
  rw [one_mul] at hb
  exact hb

/-! ## Sampled worlds -/

/-- Width one to scalar, after sampling the actions and the honest algorithms. -/
theorem sampledWin_toScalar (μ : Distribution Ω) (A : Ω → QuantumGame.Action R)
    (h : Ω → Honest) (a : Adversary 1 R) :
    QuantumGame.sampledWin μ (fun ω ↦ unitaryOracle (A ω)) h (toScalar a) =
      sampledWin μ (fun ω ↦ oracle 1 (A ω)) h a :=
  tsum_congr fun ω ↦ congrArg (μ.val ω * ·) (winOf_toScalar (A ω) (h ω) a)

/-- Scalar to width one, after sampling the actions and the honest algorithms. -/
theorem sampledWin_ofScalar (μ : Distribution Ω) (A : Ω → QuantumGame.Action R)
    (h : Ω → Honest) (a : QuantumGame.Adversary R) :
    sampledWin μ (fun ω ↦ oracle 1 (A ω)) h (ofScalar a) =
      QuantumGame.sampledWin μ (fun ω ↦ unitaryOracle (A ω)) h a :=
  tsum_congr fun ω ↦ congrArg (μ.val ω * ·) (winOf_ofScalar (A ω) (h ω) a)

/-- **Width-one security is scalar security**, for every sampled family of actions, honest
algorithms, signing limit and bound. -/
theorem secure_one_iff (μ : Distribution Ω) (A : Ω → QuantumGame.Action R) (h : Ω → Honest)
    (s : ℕ) (bound : ℕ → ℝ≥0∞) :
    Secure 1 R μ (fun ω ↦ oracle 1 (A ω)) h s bound ↔
      QuantumGame.Secure μ (fun ω ↦ unitaryOracle (A ω)) h s bound :=
  ⟨fun hs q a ha ↦
      (sampledWin_ofScalar μ A h a).symm.trans_le (hs q (ofScalar a) (bounded_ofScalar ha)),
    fun hs q a ha ↦
      (sampledWin_toScalar μ A h a).symm.trans_le (hs q (toScalar a) (bounded_toScalar ha))⟩

end leanSphincs.QuantumGame.Parallel
