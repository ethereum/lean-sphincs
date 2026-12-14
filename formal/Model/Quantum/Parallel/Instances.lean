module

public import Model.Quantum.Parallel.SufCma
public import Model.Quantum.Choice

/-!
# Parallel oracle access

A direct layer uses a classical vector of ports. With coherent choice each slot can select its port
in superposition. All slots and all rounds share the world used by the honest algorithms. The
observations ending in `Within` count rounds and signing requests in the winning event.
-/

@[expose] public section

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

noncomputable def romWin (p : Profile) (a : Adversary P (romReg Address)) : ℝ≥0∞ :=
  romAt address p a

noncomputable def romChoiceWin (p : Profile) (a : Adversary P (choiceReg Address)) : ℝ≥0∞ :=
  romChoiceAt address p a

noncomputable def romAtWithin (enc : Bytes → D) (p : Profile) (q s : ℕ)
    (a : Adversary P (romReg D)) : ℝ≥0∞ :=
  sampledWinWithin (uniform (HashWorld D)) (hashes P) (hashHonest enc p) q s a

noncomputable def romChoiceAtWithin (enc : Bytes → D) (p : Profile) (q s : ℕ)
    (a : Adversary P (choiceReg D)) :
    ℝ≥0∞ := sampledWinWithin (uniform (HashWorld D)) (choiceHashes P) (hashHonest enc p) q s a

noncomputable def romWinWithin (p : Profile) (q s : ℕ)
    (a : Adversary P (romReg Address)) : ℝ≥0∞ :=
  romAtWithin address p q s a

noncomputable def romChoiceWinWithin (p : Profile) (q s : ℕ)
    (a : Adversary P (choiceReg Address)) : ℝ≥0∞ :=
  romChoiceAtWithin address p q s a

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
