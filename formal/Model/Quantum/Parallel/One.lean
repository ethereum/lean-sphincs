module

public import Model.Quantum.Parallel.SufCma

@[expose] public section

/-!
# Width one as the scalar game

At `P = 1` a port vector is its entry at `default` (`portOne`), and the register over a vector is
the register of its entry (`regOne`, `regConst`).

`reindex j e` sends a program over the scalar interface of `R` to one over the interface of `R'`,
along a map of ports `j` and bijections `e i : R i ≃ R' (j i)` of their registers. It keeps every
leaf, local operation and signing request, and recurses under each response. A direct call of port
`i` through the view `ℓ` becomes one direct call of port `j i` through the view `ℓ` followed by
`e i`; before the continuation, a local relabelling by the inverse of `e i` on the called factor
restores the original register. No query is measured, and no register is cast.

`toScalar` and `ofScalar` are the two instances at width one: a width-one layer is one scalar call,
and a scalar call is one width-one layer on the constant vector.
-/

namespace leanSphincs.QuantumGame.Parallel

open IPFunctor _root_.Quantum

variable {I J : Type} {R : I → QReg} {R' : J → QReg}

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

/-- The local operation that undoes `e` on the called factor of the register after a direct call. -/
noncomputable def restore {A B : QReg} (e : A ≃ B) (E : QReg) :
    LocalSig.instruments.{0}.Op (QReg.of (B × E)) :=
  ⟨Unit, fun _ ↦ QReg.of (A × E), SubInstrument.relabel (e.symm.prodCongr (Equiv.refl E))⟩

/-- Reindex the ports of a program along `j`, and their registers along `e`. Each direct call
stays one direct call, followed by a local relabelling that restores the original register. -/
noncomputable def reindex (j : I → J) (e : ∀ i, R i ≃ R' (j i)) {X : QReg → Type} :
    {A : QReg} → IFreeM (Cmds (QuantumGame.spec R)) X A →
      IFreeM (Cmds (QuantumGame.spec R')) X A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun b ↦ reindex j e (k b)
  | _, .liftBind (.query (.sign m) E ℓ) k =>
      .liftBind (.query (.sign m) E ℓ) fun b ↦ reindex j e (k b)
  | _, .liftBind (.query (.direct i) E ℓ) k =>
      .liftBind (.query (.direct (j i)) E (ℓ.trans ((e i).prodCongr (Equiv.refl E)))) fun b ↦
        .liftBind (.prim (restore (e i) E)) fun _ ↦ reindex j e (k b)

/-- The scalar adversary that makes each width-one layer as one scalar call. -/
noncomputable def toScalar (a : Adversary 1 R) : QuantumGame.Adversary R :=
  fun pk ↦ reindex (fun b : Fin 1 → I ↦ b default) regOne (a pk)

/-- The width-one adversary that makes each scalar call as one layer. -/
noncomputable def ofScalar (a : QuantumGame.Adversary R) : Adversary 1 R :=
  fun pk ↦ reindex portOne.symm regConst (a pk)

end leanSphincs.QuantumGame.Parallel
