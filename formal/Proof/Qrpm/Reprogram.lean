module

public import Proof.Qrpm.Switch
public import Proof.Qrpm.Cost

@[expose] public section

/-! Exact permutation coupling and the reference-world estimate, before any sponge
simulation. The index `J` can include deliberate chains: fitting determines the path, but
an output need not be disjoint from the domain. -/

namespace leanSphincs.QuantumGame.Qrpm

open Model Spec Private Compare
open scoped ENNReal

variable {J A B : Type} [Fintype J] [DecidableEq J] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B]

def project (e : KeccakState ≃ A × B) (v : J → KeccakState) : J → A := fun j ↦ (e (v j)).1

def reassemble (e : KeccakState ≃ A × B) (r : J → A) (z : J → B) : J → KeccakState :=
  fun j ↦ e.symm (r j,z j)

noncomputable def swapAt (e : KeccakState ≃ A × B)
    (u : Seed → (J → KeccakState) → J → KeccakState) (r : J → A)
    (π : Permutation) (θ : Seed × (J → B)) : Permutation :=
  let v := reassemble e r θ.2
  force (u θ.1 v) v π

end leanSphincs.QuantumGame.Qrpm
