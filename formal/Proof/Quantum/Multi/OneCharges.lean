module

public import Proof.Quantum.Multi.OneLaw

@[expose] public section

/-!
# One user: exact charge transfer

`OneUser.forget` and `OneUser.tag u` change only the signing port, so a charge bound on one
side is a charge bound on the other for any pair of costs that agree port by port
(`OneUser.isChargeBound_forget_iff`, `OneUser.isChargeBound_tag_iff`). At one user the per-user
signing count `atUser u` is the total signing count, so the two signing caps of the multi-key
game are one cap `min B s` of the single-key game, in both directions:

* `bounded_toParallel`: `Bounded a q B s` gives `QuantumGame.Bounded (toParallel a) q (min B s)`,
* `bounded_ofParallel`: `QuantumGame.Bounded a q (min B s)` gives `Bounded (ofParallel a) q B s`.

Both hold on every path and at every key vector, including zero-mass branches; the depth `q` is
unchanged. -/

open IPFunctor

universe w

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum _root_.Quantum.QuantumComp

variable {J : Type} {T : J → QReg} {n : ℕ}

namespace OneUser

variable {X : QReg → Type w}

/-- `forget` preserves a charge bound, in both directions, for costs that agree on each port. -/
theorem isChargeBound_forget_iff {c : TaggedPort n J → ℕ} {c' : QuantumGame.Port J → ℕ}
    (hd : ∀ b, c' (.direct b) = c (.direct b)) (hs : ∀ u m, c' (.sign m) = c (.sign u m))
    {A : QReg} (x : QuantumComp LocalSig.instruments (taggedSpec n T) X A) (k : ℕ) :
    IFreeM.IsChargeBound (forget x) (QuantumGame.charge c') k ↔
      IFreeM.IsChargeBound x (charge c) k := by
  induction x using QuantumComp.inductionOn generalizing k with
  | pure _ y => exact Iff.rfl
  | primBind _ o f ih =>
    exact and_congr Iff.rfl (forall_congr' fun b ↦ ih b.down _)
  | queryBind _ i E ℓ f ih =>
    cases i with
    | direct b =>
      rw [forget_queryBind_direct]
      unfold QuantumComp.queryBind
      refine (IFreeM.isChargeBound_liftBind_iff _ _ _).trans
        (Iff.trans ?_ (IFreeM.isChargeBound_liftBind_iff _ _ _).symm)
      change c' (.direct b) ≤ k ∧ (∀ y : ULift _, IFreeM.IsChargeBound (forget (f y.down))
          (QuantumGame.charge c') (k - c' (.direct b))) ↔
        c (.direct b) ≤ k ∧ ∀ y : ULift _, IFreeM.IsChargeBound (f y.down)
          (charge c) (k - c (.direct b))
      rw [hd]
      exact and_congr Iff.rfl (forall_congr' fun y ↦ ih y.down _)
    | sign u m =>
      rw [forget_queryBind_sign]
      unfold QuantumComp.queryBind
      refine (IFreeM.isChargeBound_liftBind_iff _ _ _).trans
        (Iff.trans ?_ (IFreeM.isChargeBound_liftBind_iff _ _ _).symm)
      change c' (.sign m) ≤ k ∧ (∀ y : ULift _, IFreeM.IsChargeBound (forget (f y.down))
          (QuantumGame.charge c') (k - c' (.sign m))) ↔
        c (.sign u m) ≤ k ∧ ∀ y : ULift _, IFreeM.IsChargeBound (f y.down)
          (charge c) (k - c (.sign u m))
      rw [hs u]
      exact and_congr Iff.rfl (forall_congr' fun y ↦ ih y.down _)

/-- `tag u` preserves a charge bound, in both directions, for costs that agree on each port. -/
theorem isChargeBound_tag_iff (u : Fin n) {c : QuantumGame.Port J → ℕ}
    {c' : TaggedPort n J → ℕ} (hd : ∀ b, c' (.direct b) = c (.direct b))
    (hs : ∀ m, c' (.sign u m) = c (.sign m))
    {A : QReg} (x : QuantumComp LocalSig.instruments (QuantumGame.spec T) X A) (k : ℕ) :
    IFreeM.IsChargeBound (tag u x) (charge c') k ↔
      IFreeM.IsChargeBound x (QuantumGame.charge c) k := by
  induction x using QuantumComp.inductionOn generalizing k with
  | pure _ y => exact Iff.rfl
  | primBind _ o f ih =>
    exact and_congr Iff.rfl (forall_congr' fun b ↦ ih b.down _)
  | queryBind _ i E ℓ f ih =>
    cases i with
    | direct b =>
      rw [tag_queryBind_direct]
      unfold QuantumComp.queryBind
      refine (IFreeM.isChargeBound_liftBind_iff _ _ _).trans
        (Iff.trans ?_ (IFreeM.isChargeBound_liftBind_iff _ _ _).symm)
      change c' (.direct b) ≤ k ∧ (∀ y : ULift _, IFreeM.IsChargeBound (tag u (f y.down))
          (charge c') (k - c' (.direct b))) ↔
        c (.direct b) ≤ k ∧ ∀ y : ULift _, IFreeM.IsChargeBound (f y.down)
          (QuantumGame.charge c) (k - c (.direct b))
      rw [hd]
      exact and_congr Iff.rfl (forall_congr' fun y ↦ ih y.down _)
    | sign m =>
      rw [tag_queryBind_sign]
      unfold QuantumComp.queryBind
      refine (IFreeM.isChargeBound_liftBind_iff _ _ _).trans
        (Iff.trans ?_ (IFreeM.isChargeBound_liftBind_iff _ _ _).symm)
      change c' (.sign u m) ≤ k ∧ (∀ y : ULift _, IFreeM.IsChargeBound (tag u (f y.down))
          (charge c') (k - c' (.sign u m))) ↔
        c (.sign m) ≤ k ∧ ∀ y : ULift _, IFreeM.IsChargeBound (f y.down)
          (QuantumGame.charge c) (k - c (.sign m))
      rw [hs]
      exact and_congr Iff.rfl (forall_congr' fun y ↦ ih y.down _)

/-- Relabelling the leaves does not change a charge bound. -/
theorem isChargeBound_imap_iff {Y : QReg → Type w} {spec : QuantumOracleSpec.{0, 0}}
    (f : ∀ A, X A → Y A) {A : QReg} (x : QuantumComp LocalSig.instruments spec X A)
    (c : (A : QReg) → Cmd LocalSig.instruments spec A → ℕ) (k : ℕ) :
    IFreeM.IsChargeBound (x.imap f) c k ↔ IFreeM.IsChargeBound x c k :=
  IFreeM.isRollBound_imap_iff f x k

/-- At one user, the count of user `u` is the total signing count. -/
theorem atUser_one (u v : Fin 1) (m : Req) : atUser (J := J) u (.sign v m) = 1 :=
  by simp [atUser, Subsingleton.elim v u]

/-- Of two bounds on the same charge, the smaller holds. -/
theorem isChargeBound_min {ι : Type*} {Y : IPFunctor.Endo ι} {Z : ι → Type*} {i : ι}
    {x : IFreeM Y Z i} {c : (i : ι) → Y.A i → ℕ} {b k : ℕ} (hb : x.IsChargeBound c b)
    (hk : x.IsChargeBound c k) : x.IsChargeBound c (min b k) := by
  rcases min_choice b k with h | h <;> rw [h] <;> assumption

end OneUser

open OneUser

variable {I : Type} {P : ℕ} {R : I → QReg}

/-- **Charges, one user to single key**: the same depth, and both signing caps become the single
cap `min B s`. -/
theorem bounded_toParallel {a : Adversary 1 P R} {q B s : ℕ} (ha : Bounded a q B s) :
    QuantumGame.Bounded (toParallel a) q (min B s) := fun pk ↦ by
  obtain ⟨hq, hB, hs⟩ := ha fun _ ↦ pk
  refine ⟨(isChargeBound_forget_iff (c := direct) (fun _ ↦ rfl) (fun _ _ ↦ rfl) _ q).2
      ((isChargeBound_imap_iff _ _ _ q).2 hq),
    isChargeBound_min
      ((isChargeBound_forget_iff (c := signing) (fun _ ↦ rfl) (fun _ _ ↦ rfl) _ B).2
        ((isChargeBound_imap_iff _ _ _ B).2 hB))
      ((isChargeBound_forget_iff (c := atUser 0) (fun _ ↦ rfl)
        (fun u m ↦ (atUser_one 0 u m).symm) _ s).2 ((isChargeBound_imap_iff _ _ _ s).2 (hs 0)))⟩

/-- **Charges, single key to one user**: the same depth, at most `B` signing attempts in total
and at most `s` at the (unique) user. -/
theorem bounded_ofParallel {a : Parallel.Adversary P R} {q B s : ℕ}
    (ha : QuantumGame.Bounded a q (min B s)) : Bounded (ofParallel a) q B s := fun pk ↦ by
  obtain ⟨hq, hs⟩ := ha (pk 0)
  refine ⟨(isChargeBound_tag_iff 0 (c' := direct) (fun _ ↦ rfl) (fun _ ↦ rfl) _ q).2
      ((isChargeBound_imap_iff _ _ _ q).2 hq),
    (isChargeBound_tag_iff 0 (c' := signing) (fun _ ↦ rfl) (fun _ ↦ rfl) _ B).2
      ((isChargeBound_imap_iff _ _ _ B).2 (hs.mono (min_le_left B s))),
    fun u ↦ (isChargeBound_tag_iff 0 (c' := atUser u) (fun _ ↦ rfl)
      (fun m ↦ atUser_one u 0 m) _ s).2
        ((isChargeBound_imap_iff _ _ _ s).2 (hs.mono (min_le_right B s)))⟩

end leanSphincs.QuantumGame.Multi
