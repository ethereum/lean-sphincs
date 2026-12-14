module

public import Model.Quantum.Permutation
public import Model.Quantum.Keccak
public import Model.Quantum.HashScheme

/-!
# Sampled worlds and honest algorithms

`HashWorld` supplies the independent tables of the ideal `HashScheme`; `PermWorld` supplies the
single permutation used by `Spec.scheme`. Both include an independent key seed. Only the public
key and oracle interfaces are given to the adversary.
-/

@[expose] public section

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

noncomputable def romWin (p : Profile) (a : Adversary (romReg Address)) : ℝ≥0∞ :=
  romAt address p a

noncomputable def rpmWin (p : Profile) (a : Adversary (rpmReg (X × Z))) : ℝ≥0∞ :=
  avg fun σ ↦ avg fun s ↦ win (rpmAction σ) (schemeAt p s σ) a

noncomputable def romAtWithin (enc : Bytes → D) (p : Profile) (q s : ℕ)
    (a : Adversary (romReg D)) : ℝ≥0∞ :=
  sampledWinWithin (uniform (HashWorld D)) quantumHashes (hashHonest enc p) q s a

noncomputable def romWinWithin (p : Profile) (q s : ℕ) (a : Adversary (romReg Address)) : ℝ≥0∞ :=
  romAtWithin address p q s a

noncomputable def rpmWinWithin (p : Profile) (q s : ℕ) (a : Adversary (rpmReg (X × Z))) : ℝ≥0∞ :=
  sampledWinWithin (uniform PermWorld) quantumPermutation (permHonest p) q s a

end leanSphincs.QuantumGame
