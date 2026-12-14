module

public import Model.Quantum.Instances

@[expose] public section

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

/-- The headline QROM game with coherently chosen port. -/
noncomputable def romChoiceWin (p : Profile) (a : Adversary (fun _ : Unit ↦ romChoiceReg Address)) :
    ℝ≥0∞ :=
  romChoiceAt address p a

noncomputable def romChoiceWinWithin (p : Profile) (q s : ℕ)
    (a : Adversary (fun _ : Unit ↦ romChoiceReg Address)) : ℝ≥0∞ :=
  romChoiceAtWithin address p q s a

end leanSphincs.QuantumGame.Choice
