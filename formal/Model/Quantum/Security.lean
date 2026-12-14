module

public import Model.Quantum.HashScheme

/-!
# One-user quantum security

The parallel experiments bound the probability of a fresh, verifying forgery on a run with at
most `q` layers of `P` oracle calls and at most `limit` signing requests. Both counts are tested
on that run, not imposed on the adversary. The measured experiment counts individual calls.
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

def hashHonest {D : Type} (enc : Bytes → D) (p : Profile) (w : HashWorld D) : Honest :=
  HashScheme.honest p w.2.2 (HashScheme.romHashes enc w.1 w.2.1)

noncomputable def classicalPermutation (w : PermWorld) :=
  classicalRpmOracle (keccakStateEquiv.symm.trans (w.1.trans keccakStateEquiv))

noncomputable def quantumPermutation (w : PermWorld) := unitaryOracle (rpmAction w.1)

variable {D : Type} [Fintype D] [DecidableEq D]

noncomputable def classicalHashes (w : HashWorld D) := classicalRomOracle w.1 w.2.1
noncomputable def quantumHashes (w : HashWorld D) := unitaryOracle (romAct w.1 w.2.1)

noncomputable def romAt {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)
    (p : Profile) (a : Adversary (romReg D)) : ℝ≥0∞ :=
  avg fun H ↦ avg fun X ↦ avg fun s ↦ win (romAct H X) (HashScheme.honest p s (HashScheme.romHashes enc H X)) a

noncomputable def rpmWin (p : Profile) (a : Adversary (rpmReg (X × Z))) : ℝ≥0∞ :=
  avg fun σ ↦ avg fun s ↦ win (rpmAction σ) (schemeAt p s σ) a

noncomputable def romAtWithin (enc : Bytes → D) (p : Profile) (q s : ℕ)
    (a : Adversary (romReg D)) : ℝ≥0∞ :=
  sampledWinWithin (uniform (HashWorld D)) quantumHashes (hashHonest enc p) q s a

noncomputable def rpmWinWithin (p : Profile) (q s : ℕ) (a : Adversary (rpmReg (X × Z))) : ℝ≥0∞ :=
  sampledWinWithin (uniform PermWorld) quantumPermutation (permHonest p) q s a

end leanSphincs.QuantumGame

/-! ## Coherent choice of port -/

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

noncomputable def rpmChoiceWinWithin (p : Profile) (q s : ℕ)
    (a : Adversary (fun _ : Unit ↦ rpmChoiceReg (X × Z))) : ℝ≥0∞ :=
  sampledWinWithin (uniform PermWorld)
    (fun w ↦ unitaryOracle (choiceAct (rpmSplit _) (rpmAction w.1))) (permHonest p) q s a

section rom

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The QROM coherent-choice register: the typed sum of the digest and expansion registers. -/
abbrev romChoiceReg (D : Type) [Fintype D] [DecidableEq D] : QReg :=
  QReg.of ((D × DigestResponse) ⊕ (D × ExpansionResponse))

def romSplit (D : Type) [Fintype D] [DecidableEq D] :
    romChoiceReg D ≃ romReg D false ⊕ romReg D true :=
  Equiv.refl _

/-- The QROM game at the address map `enc` with coherently chosen port. -/
noncomputable def romChoiceAt (enc : Bytes → D) (p : Profile)
    (a : Adversary (fun _ : Unit ↦ romChoiceReg D)) : ℝ≥0∞ :=
  avg fun H ↦ avg fun Xp ↦ avg fun s ↦
    win (choiceAct (romSplit D) (romAct H Xp)) (HashScheme.honest p s (HashScheme.romHashes enc H Xp)) a

noncomputable def romChoiceAtWithin (enc : Bytes → D) (p : Profile) (q s : ℕ)
    (a : Adversary (fun _ : Unit ↦ romChoiceReg D)) : ℝ≥0∞ :=
  sampledWinWithin (uniform (HashWorld D))
    (fun w ↦ unitaryOracle (choiceAct (romSplit D) (romAct w.1 w.2.1))) (hashHonest enc p) q s a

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

/-- A classical vector of port indices, with one pair of fixed tables for all lanes. -/
noncomputable def hashes (P : ℕ) (w : HashWorld D) := oracle P (romAct w.1 w.2.1)

/-- In the controlled game every lane has its own coherent summand tag. -/
abbrev choiceReg (D : Type) [Fintype D] [DecidableEq D] : Unit → QReg :=
  fun _ ↦ Choice.romChoiceReg D

noncomputable def choiceHashes (P : ℕ) (w : HashWorld D) :=
  oracle P (Choice.choiceAct (Choice.romSplit D) (romAct w.1 w.2.1))

noncomputable def romAt (enc : Bytes → D) (p : Profile) (a : Adversary P (romReg D)) : ℝ≥0∞ :=
  sampledWin (uniform (HashWorld D)) (hashes P) (hashHonest enc p) a

noncomputable def romChoiceAt (enc : Bytes → D) (p : Profile) (a : Adversary P (choiceReg D)) :
    ℝ≥0∞ := sampledWin (uniform (HashWorld D)) (choiceHashes P) (hashHonest enc p) a

noncomputable def romAtWithin (enc : Bytes → D) (p : Profile) (q s : ℕ)
    (a : Adversary P (romReg D)) : ℝ≥0∞ :=
  sampledWinWithin (uniform (HashWorld D)) (hashes P) (hashHonest enc p) q s a

noncomputable def romChoiceAtWithin (enc : Bytes → D) (p : Profile) (q s : ℕ)
    (a : Adversary P (choiceReg D)) :
    ℝ≥0∞ := sampledWinWithin (uniform (HashWorld D)) (choiceHashes P) (hashHonest enc p) q s a

abbrev Rpm := rpmReg (X × Z)
/-- Each slot selects forward or inverse access coherently. -/
abbrev CoherentPermutationPorts : Unit → QReg := fun _ => QuantumGame.Choice.rpmChoiceReg (X × Z)
abbrev RpmC := CoherentPermutationPorts

noncomputable def permutations (P : ℕ) (w : PermWorld) := oracle P (rpmAction w.1)

noncomputable def choicePermutations (P : ℕ) (w : PermWorld) :=
  oracle P (QuantumGame.Choice.choiceAct (QuantumGame.Choice.rpmSplit (X × Z)) (rpmAction w.1))

noncomputable def rpmWin (p : Profile) (a : Adversary P Rpm) : ℝ≥0∞ :=
  sampledWin (uniform PermWorld) (permutations P) (permHonest p) a

noncomputable def rpmChoiceWin (p : Profile) (a : Adversary P CoherentPermutationPorts) : ℝ≥0∞ :=
  sampledWin (uniform PermWorld) (choicePermutations P) (permHonest p) a

/-- The permutation is sampled once for the scheme, every lane and both directions. -/
noncomputable def permutationWin {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (e : KeccakState ≃ S) (p : Profile) (a : Adversary P (rpmReg S)) : ℝ≥0∞ :=
  avg fun σ : Equiv.Perm KeccakState => avg fun s : Seed =>
    win (act P (rpmAct (e.symm.trans (σ.trans e)))) (schemeAt p s σ) a

noncomputable def rpmWinWithin (p : Profile) (q s : ℕ)
    (a : Adversary P Rpm) : ℝ≥0∞ :=
  sampledWinWithin (uniform PermWorld) (permutations P) (permHonest p) q s a

noncomputable def rpmChoiceWinWithin (p : Profile) (q s : ℕ)
    (a : Adversary P CoherentPermutationPorts) : ℝ≥0∞ :=
  sampledWinWithin (uniform PermWorld) (choicePermutations P) (permHonest p) q s a

noncomputable def permutationWinWithin {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (e : KeccakState ≃ S) (p : Profile) (q s : ℕ)
    (a : Adversary P (rpmReg S)) : ℝ≥0∞ :=
  avg fun σ : Equiv.Perm KeccakState => avg fun seed : Seed =>
    winWithin (oracle P (rpmAct (e.symm.trans (σ.trans e)))) (schemeAt p seed σ) q s a

end leanSphincs.QuantumGame.Parallel

/-! ## Security predicates -/

namespace leanSphincs.QuantumGame

open Spec
open scoped ENNReal

/-- `HashScheme` with two independent random functions queried by XOR. The bound holds both for
classically selected ports and for coherent port choice in each slot. Any finite input register
is allowed if the encoding distinguishes all inputs used by the honest algorithms. -/
def QromSecure (p : Profile) (P q limit : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D),
    Set.InjOn enc {m | m.length ≤ 688} →
      (∀ a : Parallel.Adversary P (romReg D), Parallel.romAtWithin enc p q limit a ≤ bound) ∧
      (∀ a : Parallel.Adversary P (Parallel.choiceReg D),
        Parallel.romChoiceAtWithin enc p q limit a ≤ bound)

/-- `Spec.scheme p` with one uniform permutation of the Keccak state. Each layer selects a
classical vector of directions; the inputs and answers can be entangled across slots. -/
def QrpmDirectSecure (p : Profile) (P q limit : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ a : Parallel.Adversary P Parallel.Rpm, Parallel.rpmWinWithin p q limit a ≤ bound

/-- `Spec.scheme p` with one uniform permutation of the Keccak state. Each slot can coherently
select the permutation or its inverse. The width counts slots, not simulated calls. -/
def QrpmCoherentSecure (p : Profile) (P q limit : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ a : Parallel.Adversary P Parallel.CoherentPermutationPorts,
    Parallel.rpmChoiceWinWithin p q limit a ≤ bound

/-- `Spec.scheme p` with one uniform permutation of the Keccak state. Each forward or inverse
call measures its input in the computational basis. The adversary retains its quantum workspace. -/
def MeasuredRpmSecure (p : Profile) (limit : ℕ) (bound : ℕ → ℝ≥0∞) : Prop :=
  QuantumGame.Secure (uniform PermWorld) classicalPermutation (permHonest p) limit bound

end leanSphincs.QuantumGame
