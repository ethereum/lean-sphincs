module

public import Proof.Quantum.Multi.Wide.Basic
public import Proof.Quantum.Multi.Stop
public import Proof.Quantum.Wide.Widen
public import Proof.Quantum.Chunk.Count

/-!
# Multi-user coherent rounds of any width from direct rounds of twice the width

The tagged lift of `QuantumGame.Wide.wdouble`: each coherent round of `w` slots becomes one direct
round of `2 w` slots at the paired port vector. If the action fixes the dummies, the law of
forgery and tagged log is unchanged (`winOf_wwiden`); rounds and the total and target signing caps
are kept and the slots double (`bounded_wwiden`). Stopping keeps every charge read off the
commands (`isChargeBound_stopFrom_of`).
-/

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum IPFunctor

variable {J : Type} {T : J → QReg} {n : ℕ}

/-- Stopping keeps a bound for a charge read off the commands. -/
theorem isChargeBound_stopFrom_of {e : Charge (taggedSpec n T)} (he : e.OnQueries) {A : QReg}
    {x : QComp (taggedSpec n T) A U (Forgery n)} {b : ℕ} (h : IFreeM.IsChargeBound x e b)
    (rq rb s : ℕ) (used : Fin n → ℕ) :
    IFreeM.IsChargeBound (stopFrom rq rb s used x) e b := by
  induction x using IFreeM.inductionOn generalizing rq rb used b with
  | pure _ l =>
    rw [stopFrom]
    split_ifs
    · trivial
    · exact isChargeBound_abort he b
  | liftBind _ a k ih =>
    rw [IFreeM.isChargeBound_liftBind_iff] at h
    rw [stopFrom]
    split_ifs
    · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h.1, fun r ↦ ih r (h.2 r) _ _ _⟩
    · exact isChargeBound_abort he b

end leanSphincs.QuantumGame.Multi

namespace leanSphincs.QuantumGame.Multi.Wide

open _root_.Quantum IPFunctor
open _root_.Quantum.Sponge (portCharge)

variable {n : ℕ}

/-- An embedded program pays at each round its width. -/
theorem isChargeBound_embed_slots {I : Type} {R : I → QReg} {X : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (directSpec (QuantumGame.Wide.reg R)) X A} {m : ℕ}
    (h : IFreeM.IsChargeBound x (portCharge fun y : QuantumGame.Wide.Port I ↦ y.1) m) :
    IFreeM.IsChargeBound (embed (n := n) x) (charge slots) m := by
  induction x using QuantumComp.inductionOn generalizing m with
  | pure _ _ => exact IFreeM.isChargeBound_pure _ _
  | primBind _ o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at h
    exact ⟨Nat.zero_le _, fun b ↦ ih b.down (h.2 b)⟩
  | queryBind _ i E ℓ k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at h
    exact ⟨h.1, fun r ↦ ih r.down (h.2 r)⟩

variable {R : Bool → QReg} {C : QReg} (e : C ≃ R false ⊕ R true) (D : Choice.Dummies R)

/-- The widened adversary: each coherent round of `w` slots as one direct round of `2 w`. -/
noncomputable def wwiden (a : TaggedAdversary n (Chunk.wideReg C)) : Adversary n R :=
  compile (QuantumGame.Wide.wdouble e D) a

/-- **The coherent wide game, exactly**, for every vector of honest users. -/
theorem winOf_wwiden {A : QuantumGame.Action R} (hD : D.Fixed A) (h : Honest n)
    (a : TaggedAdversary n (Chunk.wideReg C)) :
    winOf (QuantumGame.Wide.oracle A) h (wwiden e D a) =
      winOf (unitaryOracle (Chunk.wideAct (Choice.perm e A))) h a := by
  rw [winOf, winOf, wwiden, lawOf_compile]
  congr 2
  exact (QuantumGame.Wide.wdouble e D).oracle_unitary
    fun w ↦ QuantumGame.Wide.run₂_doubleBlk e D hD w

/-- A path with at most `W` coherent slots widens to at most `2 W` direct slots. -/
theorem isChargeBound_wwiden_slots {X : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (taggedSpec n (Chunk.wideReg C)) X A} {W : ℕ}
    (h : IFreeM.IsChargeBound x (charge Chunk.work) W) :
    IFreeM.IsChargeBound (Compile.translate (QuantumGame.Wide.wdouble e D) x) (charge slots)
      (2 * W) :=
  IFreeM.IsChargeBound.substitute (Compile.subst (QuantumGame.Wide.wdouble e D)) (fun A a ↦ by
      rcases a with o | ⟨w | ⟨u, m⟩, E, ℓ⟩
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩
      · have h1 := QuantumGame.Wide.isChargeBound_frameBlock_port _
          (QuantumGame.Wide.isChargeBound_doubleBlk_slots e D w) E ℓ
        refine (IFreeM.isChargeBound_bind (isChargeBound_embed_slots (n := n) h1)
          fun _ _ ↦ IFreeM.isChargeBound_pure _ 0).mono ?_
        show 2 * w * 1 + 0 ≤ 2 * w
        omega
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩)
    (QuantumGame.Wide.isChargeBound_mul_left 2 h :
      IFreeM.IsChargeBound x (fun A a ↦ 2 * charge Chunk.work A a) (2 * W))

/-- **Rounds, slots and signing caps of the widened adversary.** -/
theorem bounded_wwiden {a : TaggedAdversary n (Chunk.wideReg C)} {d W B s : ℕ}
    (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge direct) d ∧
      IFreeM.IsChargeBound (a pk) (charge Chunk.work) W ∧
      IFreeM.IsChargeBound (a pk) (charge signing) B ∧ TargetBound s 0 (a pk)) :
    Bounded (wwiden e D a) d (2 * W) B s := fun pk ↦ by
  have hd := isChargeBound_compile_direct (QuantumGame.Wide.wdouble e D) (ha pk).1
  rw [one_mul] at hd
  exact ⟨hd, isChargeBound_wwiden_slots e D (ha pk).2.1,
    isChargeBound_compile_signing _ (ha pk).2.2.1,
    Compile.targetBound_translate _ (ha pk).2.2.2⟩

end leanSphincs.QuantumGame.Multi.Wide

end
