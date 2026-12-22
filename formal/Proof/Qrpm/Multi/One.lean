module

public import Proof.Quantum.Compat.MultiRpmSecurity
public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Games.Instances
public import Proof.Quantum.Parallel.DirectToChoice
public import Proof.Quantum.Parallel.Double
public import Proof.Quantum.Compat.Security
public import Proof.Quantum.Multi.Within
public import Proof.Quantum.Multi.Compile
public import Proof.Quantum.Multi.OneLaw

/-! # Erasing the unique user index preserves the coherent winning mass -/

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum QuantumBridge Model Spec
open scoped ENNReal

variable {P : ℕ}

def OneUser.permWorld : QuantumGame.PermWorld ≃ PermWorld 1 where
  toFun w := (w.1, fun _ ↦ w.2)
  invFun w := (w.1, w.2 0)
  left_inv _ := rfl
  right_inv w := Prod.ext rfl (funext fun i ↦ congrArg w.2 (Subsingleton.elim 0 i))

theorem OneUser.permHonest_permWorld (p : Profile) (w : QuantumGame.PermWorld) :
    permHonest p (OneUser.permWorld w) = fun _ ↦ QuantumGame.permHonest p w :=
  funext fun _ ↦ rfl

end leanSphincs.QuantumGame.Multi
