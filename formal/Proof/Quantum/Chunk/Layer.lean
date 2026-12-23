module

public import Proof.Quantum.Parallel.Compiler
public import Proof.Quantum.Parallel.Width

/-!
# The register and the action of a round of any width

A round of `w` slots on a register `C` has the register `Fin w → C` (`wideReg`) and acts by the
same permutation `σ` on every slot (`wideAct`).

Nothing here depends on the scheme: `C` is any register and `σ` any permutation of it.
-/

@[expose] public section

open _root_.Quantum IPFunctor

namespace leanSphincs.QuantumGame.Chunk

variable {C : QReg}

/-- The register of a round of width `w`. -/
abbrev wideReg (C : QReg) (w : ℕ) : QReg := QReg.of (Fin w → C)

/-- A round acts by `σ` on each of its slots. -/
def wideAct (σ : Equiv.Perm C) : Action (wideReg C) :=
  fun _ ↦ Equiv.piCongrRight fun _ ↦ σ

end leanSphincs.QuantumGame.Chunk
