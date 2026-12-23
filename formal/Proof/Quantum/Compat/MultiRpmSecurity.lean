module

public import Proof.Quantum.Compat.MultiSufCma
public import Proof.Quantum.Compat.Security

/-!
# A common permutation and independent key seeds

This file belongs to the proof-internal reformulation of `Model/Quantum/SufCma.lean`.
`ModelBridge` proves equivalence for the coherent permutation experiment. These definitions
are not part of the security model.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum QuantumBridge Model Spec
open scoped ENNReal

variable {n P : ℕ}

abbrev PermWorld (n : ℕ) := World n (Equiv.Perm KeccakState)

/-- Every user runs `Spec.scheme p` at its own seed with the shared permutation. -/
noncomputable def permHonest (p : Profile) (w : PermWorld n) : Honest n :=
  fun i ↦ QuantumGame.permHonest p (w.1, w.2 i)

end leanSphincs.QuantumGame.Multi
