module

public import Proof.Qrom.Multi.Factor
public import Proof.Qrom.Multi.GraphLaw
public import Proof.Qrom.Multi.Erased

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.Graph
  Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Qrom.Assembly Coordinates Security.GraphView
open scoped ENNReal

variable (p : Profile) {n : ℕ} {A : Fin n → Word} (hA : Function.Injective A)
    (w : @Worldₙ p.params n)

section
variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {good : LazyProg X Z S D → Prop}
  {α β : Type} {L : Hw X Z} {v : (s : S) → D s}

/-- A resolved setup is constant in its classical result. The continuation need only erase on
that result, not for arbitrary inconsistent combinations of public keys and private rows. -/
theorem erases_resolved {x : QComp (tmplSpec X Z S D M good) U U α}
    {a : α} {pre : QComp (recHwSpec X Z S M) U U Unit}
    {k : α → QComp (tmplSpec X Z S D M good) U U β}
    {y : QComp (hwReadSpec X Z Unit) U U β}
    (h : Erases L v x (QuantumComp₂.pure a))
    (hr : realizeT v x = pre.bind fun _ ↦ QuantumComp₂.pure a) (hk : Erases L v (k a) y) :
    Erases L v (x.bind k) y := by
  have he : realizeT v (x.bind k) = realizeT v (x.bind fun _ ↦ k a) := by
    erw [realizeT_bind₂, realizeT_bind₂, hr, QuantumComp₂.bind_assoc, QuantumComp₂.bind_assoc]
    rfl
  unfold Erases
  rw [he]
  exact h.bind (k := fun _ ↦ k a) (k' := fun _ ↦ y) fun _ ↦ hk

end

variable (A) in
theorem publicBytes_eq (u : Fin n) :
    letI := p.params
    Staged.publicBytes p (A u) (restrict w u) = pkₙ p A (rowsₙ w) u := by
  let _ := p.params
  let v := rows (restrict w u)
  let T := tab (restrict w u)
  have hf := (Staged.correct p (A u) T v).root
  dsimp only [v, T] at hf
  rw [assign_rows_tab] at hf
  have hr : bytesLE hashBytes (publicData (Staged.Y p (A u) T v)).root = Qrom.Graph.rootV p v := by
    rw [Qrom.Graph.rootV, Qrom.Graph.take_bytesLE]
    exact congrArg (fun o ↦ bytesLE hashBytes (truncateHash o))
      (Qrom.Graph.labels_active _ v Qrom.Graph.rootAct)
  unfold Staged.publicBytes Staged.data
  rw [hf, hr]
  rfl

theorem user_erases (R : Fin n → Bases) (b : TaggedAdversary n Qrom.OnlyH) :
    letI := p.params
    let T := fun u ↦ tab (restrict w u)
    let Y := Ranked.labelsₙ p A T (rowsₙ w)
    Erases (rowsHwₙ p hA w) w (templateH (issueₙ p A (dataₙ p A w) R) (userAt p A w b))
      (readSigns (fun u m B ↦ Qrpm.Core.compile (gcall B)
        (GraphSigner.request p (A u) (T u) (R u) (Y u) m))
        (logged (b fun u ↦ pkₙ p A (rowsₙ w) u ++ (Surrogates.nodes p (T u)).flatten))) := by
  let _ := p.params
  dsimp only [userAt]
  simp only [publicBytes_eq p A w]
  exact erases_templateH (fun u ↦ issueₙ_erases p (dataₙ p A w) R hA w u
    (dataₙ_slot p (A := A) w u)) _

end leanSphincs.QuantumGame.Multi.Shared
