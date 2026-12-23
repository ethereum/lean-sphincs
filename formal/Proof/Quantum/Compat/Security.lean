module

public import Proof.Quantum.Compat.Oracles

/-!
# Single-key permutation experiments and internal oracles

This file belongs to the proof-internal reformulation of `Model/Quantum/SufCma.lean`.
`ModelBridge` proves equivalence for the coherent permutation experiment. These definitions
are not part of the security model.
-/

@[expose] public section

/-!
## Sampled worlds and honest algorithms

`HashWorld` supplies the independent tables of the ideal `HashScheme`; `PermWorld` supplies the
single permutation used by `Spec.scheme`. Both include an independent key seed. Only the public
key and oracle interfaces are given to the adversary.
-/

namespace leanSphincs.QuantumGame

open _root_.Quantum _root_.Quantum.Qrom Model QuantumBridge Spec
open scoped ENNReal

noncomputable def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Distribution Ω :=
  ⟨fun _ ↦ (Fintype.card Ω : ℝ≥0∞)⁻¹, by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (by simp) (by simp)]⟩

def rpmAction (σ : Equiv.Perm KeccakState) : Action (rpmReg (X × Z)) :=
  rpmAct (keccakStateEquiv.symm.trans (σ.trans keccakStateEquiv))

abbrev PermWorld := Equiv.Perm KeccakState × Seed
abbrev HashWorld (D : Type) := (D → DigestResponse) × (D → ExpansionResponse) × Seed

noncomputable def permHonest (p : Profile) (w : PermWorld) : Honest := schemeAt p w.2 w.1

noncomputable def quantumPermutation (w : PermWorld) := unitaryOracle (rpmAction w.1)

variable {D : Type} [Fintype D] [DecidableEq D]

noncomputable def quantumHashes (w : HashWorld D) := unitaryOracle (romAct w.1 w.2.1)

noncomputable def rpmWin (p : Profile) (a : Adversary (rpmReg (X × Z))) : ℝ≥0∞ :=
  avg fun σ ↦ avg fun s ↦ win (rpmAction σ) (schemeAt p s σ) a

end leanSphincs.QuantumGame

namespace leanSphincs.QuantumGame.Choice

open _root_.Quantum _root_.Quantum.Qrom Spec QuantumBridge
open scoped ENNReal

variable {R : Bool → QReg} {C : QReg}

/-- The action of a coherent-choice call: the action of port `b` on the summand `R b`. -/
def perm (e : C ≃ R false ⊕ R true) (act : Action R) : Equiv.Perm C :=
  (e.trans (Equiv.sumCongr (act false) (act true))).trans e.symm

/-- The coherent-choice interface: a single direct port on `C`, acting by `perm e act`. -/
def choiceAct (e : C ≃ R false ⊕ R true) (act : Action R) : Action (fun _ : Unit ↦ C) :=
  fun _ ↦ perm e act

section rpm

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The QRPM coherent-choice register: a direction bit and the `S × S` register. -/
abbrev rpmChoiceReg (S : Type) [Fintype S] [DecidableEq S] : QReg := QReg.of (Bool × (S × S))

/-- `(false, p)` is a forward call on `p`, `(true, p)` an inverse call. -/
def rpmSplit (S : Type) [Fintype S] [DecidableEq S] :
    rpmChoiceReg S ≃ rpmReg S false ⊕ rpmReg S true :=
  Equiv.boolProdEquivSum (S × S)

end rpm

/-- The QRPM game with coherently chosen direction. -/
noncomputable def rpmChoiceWin (p : Profile) (a : Adversary (fun _ : Unit ↦ rpmChoiceReg (X × Z))) :
    ℝ≥0∞ :=
  avg fun σ ↦ avg fun s ↦ win (choiceAct (rpmSplit _) (rpmAction σ)) (schemeAt p s σ) a

section rom

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The QROM coherent-choice register: the typed sum of the digest and expansion registers. -/
abbrev romChoiceReg (D : Type) [Fintype D] [DecidableEq D] : QReg :=
  QReg.of ((D × DigestResponse) ⊕ (D × ExpansionResponse))

def romSplit (D : Type) [Fintype D] [DecidableEq D] :
    romChoiceReg D ≃ romReg D false ⊕ romReg D true :=
  Equiv.refl _

end rom

end leanSphincs.QuantumGame.Choice

/-!
## Parallel oracle access

A direct layer uses a classical vector of ports. With coherent choice each slot can select its port
in superposition. All slots and all rounds share the world used by the honest algorithms. The
observations ending in `Within` count rounds and signing requests in the winning event.
-/

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum _root_.Quantum.Qrom QuantumBridge Model Spec
open scoped ENNReal

variable {D : Type} [Fintype D] [DecidableEq D] {P : ℕ}

/-- In the controlled game every lane has its own coherent summand tag. -/
abbrev choiceReg (D : Type) [Fintype D] [DecidableEq D] : Unit → QReg :=
  fun _ ↦ Choice.romChoiceReg D

abbrev Rpm := rpmReg (X × Z)

end leanSphincs.QuantumGame.Parallel
