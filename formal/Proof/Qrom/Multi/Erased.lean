module

public import Proof.Qrom.Multi.ReadSigns
public import Proof.Qrom.Multi.Template
public import Proof.Quantum.Multi.Lift

@[expose] public section

/-! # Erasing the tagged scalar template to the translated adversary

The multi-user analogue of `Qrom.Assembly.erased_eq`. On the `H` wires the erasure target
`Multi.taggedErased hOnly sy` of the tagged template is the translated adversary `readSigns sy`
over runtime 1's ports (`taggedErased_eq`). Hence, if every user's signing block on the template
machine erases to a read-port program, the tagged scalar template `templateH sg` of any tagged
adversary erases to `readSigns sy` (`erases_templateH`, from `Multi.erases_template`). -/

namespace leanSphincs.QuantumGame.Multi.Shared

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Qrom QuantumBridge Stopped QuantumGame.Qrom
open QuantumGame.Qrom.Assembly (Rd)
open QuantumGame.Qrom.Parallel (hOnly)

variable {n : ℕ}

/-- **On the `H` wires the erasure target of the tagged template is the translated adversary.** -/
theorem taggedErased_eq (sy : Fin n → Answer (Rd Unit)) {A B : QReg} {α : Type}
    (x : QComp (taggedSpec n OnlyH) A B α) : taggedErased hOnly sy x = readSigns sy x := by
  induction x using QuantumComp₂.inductionOn with
  | pure => rfl
  | primBind A B o k ih =>
    change QuantumComp₂.primBind o (fun r ↦ taggedErased hOnly sy (k r)) =
      QuantumComp₂.primBind o (fun r ↦ readSigns sy (k r))
    rw [funext ih]
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      change (QuantumComp₂.queryBind (.inl .h) E e (fun r ↦ taggedErased hOnly sy (k r)) :
        QComp (Rd Unit) A _ _) =
        (QuantumComp₂.queryBind (.inl .h) E e (fun r ↦ readSigns sy (k r)) :
          QComp (Rd Unit) A _ _)
      congr 1
      exact funext ih
    | sign u m =>
      change QuantumComp₂.bind (framed (sy u) m E e) (fun r ↦ taggedErased hOnly sy (k r)) =
        QuantumComp₂.bind (framed (sy u) m E e) (fun r ↦ readSigns sy (k r))
      rw [funext ih]

variable {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg DigestResponse Address S D → Prop} {v : (s : S) → D s}
  {L : Hw DigestResponse Address} {sg : Fin n → Answer (tmplSpec DigestResponse Address S D M good)}
  {sy : Fin n → Answer (Rd Unit)}

/-- **The tagged scalar template erases to the translated adversary.** -/
theorem erases_templateH (hs : ∀ u m A, Erases L v (sg u m A) (sy u m A)) {A B : QReg} {α : Type}
    (x : QComp (taggedSpec n OnlyH) A B α) : Erases L v (templateH sg x) (readSigns sy x) := by
  rw [← taggedErased_eq]
  exact erases_template hOnly hs x

end leanSphincs.QuantumGame.Multi.Shared

end
