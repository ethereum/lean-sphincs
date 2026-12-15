module

public import Model.Quantum.HashScheme

/-!
# Security of one key against a quantum adversary

The QROM gives `HashScheme` two independent random functions. The QRPM and measured RPM
run `Spec.scheme` with one random permutation. In each case the adversary gets the public
key and oracle access, not the seed or the sampled tables.
-/

@[expose] public section

namespace leanSphincs.QuantumGame
open _root_.Quantum _root_.Quantum.Qrom Model QuantumBridge Spec
open scoped ENNReal

/-! ## One world for the honest algorithms and all oracle calls -/

/-- Give each possible world the same probability. -/
noncomputable def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Distribution Ω :=
  ⟨fun _ ↦ (Fintype.card Ω : ℝ≥0∞)⁻¹, by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (by simp) (by simp)]⟩
/-- Independent digest and expansion tables and a key seed. -/
abbrev HashWorld (D : Type) := (D → DigestResponse) × (D → ExpansionResponse) × Seed
/-- One permutation of the Keccak state and an independent key seed. -/
abbrev PermWorld := Equiv.Perm KeccakState × Seed

/-- The ideal scheme looks up both hashes at addresses given by `enc`. -/
def hashHonest {D : Type} (enc : Bytes → D) (profile : Profile) (world : HashWorld D) : Honest :=
  let digest := world.1
  let expansion := world.2.1
  let seed := world.2.2
  HashScheme.honest profile seed (HashScheme.romHashes enc digest expansion)
/-- Key generation, signing and verification use the same permutation. -/
noncomputable def permHonest (profile : Profile) (world : PermWorld) : Honest :=
  let permutation := world.1
  let seed := world.2
  schemeAt profile seed permutation
/-- Forward and inverse queries in rate and capacity coordinates. -/
def rpmAction (permutation : Equiv.Perm KeccakState) : Action (rpmReg (X × Z)) :=
  rpmAct (keccakStateEquiv.symm.trans (permutation.trans keccakStateEquiv))
/-- Measure only the input register before answering in either direction. -/
noncomputable def classicalPermutation (world : PermWorld) :=
  let permutation := world.1
  classicalRpmOracle (keccakStateEquiv.symm.trans (permutation.trans keccakStateEquiv))

/-! ## Coherent choice of port -/
namespace Choice
variable {R : Bool → QReg} {C : QReg}

/-- Apply each port's action on its own summand, without measuring the tag. -/
def perm (e : C ≃ R false ⊕ R true) (act : Action R) : Equiv.Perm C :=
  (e.trans (Equiv.sumCongr (act false) (act true))).trans e.symm
/-- A single port lets the query register control which action runs. -/
def choiceAct (e : C ≃ R false ⊕ R true) (act : Action R) : Action (fun _ : Unit ↦ C) :=
  fun _ ↦ perm e act

/-- The two hash ports have different response lengths. -/
abbrev romChoiceReg (D : Type) [Fintype D] [DecidableEq D] : QReg :=
  QReg.of ((D × DigestResponse) ⊕ (D × ExpansionResponse))
/-- The left summand selects digest (`false`), the right expansion (`true`). -/
def romSplit (D : Type) [Fintype D] [DecidableEq D] :
    romChoiceReg D ≃ romReg D false ⊕ romReg D true := Equiv.refl _
/-- A direction bit alongside the permutation input and answer. -/
abbrev rpmChoiceReg (S : Type) [Fintype S] [DecidableEq S] : QReg := QReg.of (Bool × (S × S))
/-- `false` selects the forward permutation and `true` its inverse. -/
def rpmSplit (S : Type) [Fintype S] [DecidableEq S] :
    rpmChoiceReg S ≃ rpmReg S false ⊕ rpmReg S true := Equiv.boolProdEquivSum (S × S)

end Choice

/-! ## Winning within `q` layers of `P` slots and `limit` signing requests -/
namespace Parallel
variable {D : Type} [Fintype D] [DecidableEq D] {P : ℕ}

/-- Each layer specifies a classical vector of hash ports. -/
noncomputable def hashes (P : ℕ) (world : HashWorld D) := oracle P (romAct world.1 world.2.1)
/-- One coherent hash selector per slot. -/
abbrev choiceReg (D : Type) [Fintype D] [DecidableEq D] : Unit → QReg :=
  fun _ ↦ Choice.romChoiceReg D
/-- All slots consult the same two tables, even in superposition. -/
noncomputable def choiceHashes (P : ℕ) (world : HashWorld D) :=
  oracle P (Choice.choiceAct (Choice.romSplit D) (romAct world.1 world.2.1))
/-- Winning probability with classically selected hash ports. -/
noncomputable def romAtWithin (enc : Bytes → D) (profile : Profile) (q limit : ℕ)
    (adversary : Adversary P (romReg D)) : ℝ≥0∞ :=
  sampledWinWithin (uniform (HashWorld D)) (hashes P) (hashHonest enc profile) q limit adversary
/-- Winning probability with coherently selected hash ports. -/
noncomputable def romChoiceAtWithin (enc : Bytes → D) (profile : Profile) (q limit : ℕ)
    (adversary : Adversary P (choiceReg D)) : ℝ≥0∞ :=
  sampledWinWithin (uniform (HashWorld D)) (choiceHashes P) (hashHonest enc profile) q limit adversary

/-- Separate forward and inverse ports on the Keccak state. -/
abbrev Rpm := rpmReg (X × Z)
/-- One coherent direction bit per slot. -/
abbrev CoherentPermutationPorts : Unit → QReg := fun _ ↦ Choice.rpmChoiceReg (X × Z)
/-- Each layer specifies a classical vector of directions. -/
noncomputable def permutations (P : ℕ) (world : PermWorld) := oracle P (rpmAction world.1)
/-- Each slot controls its direction without measuring the bit. -/
noncomputable def choicePermutations (P : ℕ) (world : PermWorld) :=
  oracle P (Choice.choiceAct (Choice.rpmSplit (X × Z)) (rpmAction world.1))
/-- Winning probability with classically selected directions. -/
noncomputable def rpmWinWithin (profile : Profile) (q limit : ℕ)
    (adversary : Adversary P Rpm) : ℝ≥0∞ :=
  sampledWinWithin (uniform PermWorld) (permutations P) (permHonest profile) q limit adversary
/-- Winning probability with coherently selected directions. -/
noncomputable def rpmChoiceWinWithin (profile : Profile) (q limit : ℕ)
    (adversary : Adversary P CoherentPermutationPorts) : ℝ≥0∞ :=
  sampledWinWithin (uniform PermWorld) (choicePermutations P) (permHonest profile) q limit adversary

end Parallel

/-! ## Security bounds at logical width `P` and depth `q` -/

/-- `HashScheme` with classical or coherent port choice, for every finite address space whose
encoding distinguishes all inputs of at most 842 bytes. -/
def QromSecure (profile : Profile) (P q limit : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D),
    Set.InjOn enc {message | message.length ≤ 842} →
      (∀ adversary : Parallel.Adversary P (romReg D),
        Parallel.romAtWithin enc profile q limit adversary ≤ bound) ∧
      (∀ adversary : Parallel.Adversary P (Parallel.choiceReg D),
        Parallel.romChoiceAtWithin enc profile q limit adversary ≤ bound)

/-- `Spec.scheme` with classically selected directions and possibly entangled query registers. -/
def QrpmDirectSecure (profile : Profile) (P q limit : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ adversary : Parallel.Adversary P Parallel.Rpm,
    Parallel.rpmWinWithin profile q limit adversary ≤ bound
/-- `Spec.scheme` with a coherent choice of direction in each of the `P` slots. -/
def QrpmCoherentSecure (profile : Profile) (P q limit : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ adversary : Parallel.Adversary P Parallel.CoherentPermutationPorts,
    Parallel.rpmChoiceWinWithin profile q limit adversary ≤ bound
/-- `Spec.scheme` with individually measured query inputs. The workspace remains quantum. -/
def MeasuredRpmSecure (profile : Profile) (limit : ℕ) (bound : ℕ → ℝ≥0∞) : Prop :=
  QuantumGame.Secure (uniform PermWorld) classicalPermutation (permHonest profile) limit bound

end leanSphincs.QuantumGame
