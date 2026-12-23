module

public import Proof.Qrpm.Wide.MixPairs
public import Proof.Qrpm.Parallel.Hidden
public import Proof.Quantum.Wide.Basic

@[expose] public section

/-!
# The grouped template of a wide permutation adversary

`Round.gtemplate` for an adversary whose rounds have any width: the round `⟨w, i⟩` becomes the
layer-major block `blk w i E ℓ` of width `w`, embedded among the sublayers of every width up to
the slot budget `W` (`wblock`). The scalar side is the realized template of the simulated serial
expansion `Wide.expand W`. With at most `W` slots in all, every round has width at most `W`, so the
serial expansion of each round is its call macro and the pairing of `Round` applies round by round
(`wpairs_gtemplate`); each round costs one block (`wcost_gtemplate`).
-/

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Round

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel Stopped
open leanSphincs.QuantumGame.Parallel (reg callMacro)
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler)

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} {B : QReg} {α : Type}

/-- The wide permutation game. -/
abbrev wspec (X Z : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] :=
  QuantumGame.spec (Wide.reg (rpmReg (X × Z)))

/-- A block of every width. -/
abbrev WBlocks (X Z S M : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] :=
  ∀ w : ℕ, Blocks X Z S M w

variable (W : ℕ) (v : (s : S) → D s) (sg : Answer (tmplSpec X Z S D M good))
  (blk : WBlocks X Z S M) (π : Equiv.Perm (X × Z))

/-- **The block of a round of width `w`**: the block of width `w`, embedded, when `w ≤ W`; the
lifted lane-major tree otherwise (never reached under a slot budget `W`). -/
noncomputable def wblock {A : QReg} (w : ℕ) (i : Fin w → Bool) (E : QReg)
    (e : A ≃ reg w (rpmReg (X × Z)) i × E) :
    QComp (wmixSpec X Z S M W) A (QReg.of (reg w (rpmReg (X × Z)) i × E)) Unit :=
  if h : w ≤ W then emb ⟨w, Nat.lt_succ_of_le h⟩ (blk w i E e)
  else liftL (t := wlayerSpec X Z W) (realizeT v (template (good := good) id sg
    ((simCompiler π).translate (callMacro i E e))))

/-- The recursion of `wgtemplate`. -/
noncomputable def wgtemplateAux :
    {A : QReg} → IFreeM (SignTree (wspec X Z)) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (wmixSpec X Z S M W)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun r ↦ wgtemplateAux (k r)
  | _, .liftBind (.query (.direct ⟨w, i⟩) E e) k =>
    QuantumComp₂.bind (wblock W v sg blk π w i E e) fun _ ↦ wgtemplateAux (k (ULift.up ()))
  | _, .liftBind (.query (.sign m) E e) k =>
    QuantumComp₂.bind (liftL (t := wlayerSpec X Z W) (realizeT v (framed sg m E e))) fun r ↦
      wgtemplateAux (k (ULift.up r))

/-- **The wide grouped template.** -/
noncomputable def wgtemplate {A : QReg} (x : QComp (wspec X Z) A B α) :
    QComp (wmixSpec X Z S M W) A B α :=
  wgtemplateAux W v sg blk π x

/-- The scalar side: the realized template of the simulated serial expansion. -/
noncomputable def wstemplate {A : QReg} (x : QComp (wspec X Z) A B α) :
    QComp (recHwSpec X Z S M) A B α :=
  realizeT v (template id sg ((simCompiler π).translate (Wide.expand W x)))

variable [Nonempty X] [Nonempty Z]

/-- **The wide grouped template is paired with the scalar template** under a slot budget `n ≤ W`,
as soon as every block of width at most `W` is paired with its lane-major tree. -/
theorem wpairs_gtemplate (m₀ : Finset S × M)
    (hblk : ∀ w ≤ W, ∀ (i : Fin w → Bool) (E : QReg) {A : QReg}
      (ℓ : A ≃ reg w (rpmReg (X × Z)) i × E),
      Pairs w m₀ (blk w i E ℓ) (realizeT v (template (good := good) id sg
        ((simCompiler π).translate (callMacro i E ℓ)))))
    {A : QReg} (x : QComp (wspec X Z) A B α) {n : ℕ} (hnW : n ≤ W)
    (hn : IFreeM.IsChargeBound x (charge Wide.slots) n) :
    WPairs W m₀ (wgtemplate W v sg blk π x) (wstemplate W v sg π x) := by
  induction x using QuantumComp₂.inductionOn generalizing n with
  | pure A a => exact WPairs.pure a
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hn
    exact WPairs.primBind o fun c ↦ ih c hnW (hn.2 (ULift.up c))
  | queryBind A B i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hn
    cases i with
    | direct x =>
      obtain ⟨w, i⟩ := x
      have hw : w ≤ n := hn.1
      have hwW : w ≤ W := hw.trans hnW
      have hb : wblock W v sg blk π w i E e = emb ⟨w, Nat.lt_succ_of_le hwW⟩ (blk w i E e) :=
        dite_eq_left hwW
      have h := WPairs.bind (Pairs.toW (N := W) (w := ⟨w, Nat.lt_succ_of_le hwW⟩) (hblk w hwW i E e)) fun _ ↦
        ih () (n := n - w) (Nat.sub_le_of_le_add (by omega)) (hn.2 (ULift.up ()))
      have e1 := (congrArg (simCompiler π).translate
        (Wide.expand_queryBind_direct W hwW i E e k)).trans
        (compiler_translate_bind (simCompiler π) (callMacro i E e) fun _ ↦ Wide.expand W (k ()))
      have e2 : wstemplate W v sg π (QuantumComp₂.queryBind (.direct ⟨w, i⟩) E e k) =
          QuantumComp₂.bind (realizeT v (template (good := good) id sg
            ((simCompiler π).translate (callMacro i E e)))) fun _ ↦ wstemplate W v sg π (k ()) :=
        (congrArg (fun y ↦ realizeT v (template id sg y)) e1).trans
          ((congrArg (realizeT v) (template_bind id sg _ _)).trans (realizeT_bind₂ v _ _))
      have e3 : wgtemplate W v sg blk π (QuantumComp₂.queryBind (.direct ⟨w, i⟩) E e k) =
          QuantumComp₂.bind (wblock W v sg blk π w i E e) fun _ ↦
            wgtemplate W v sg blk π (k ()) :=
        rfl
      rw [e2, e3, hb]
      exact h
    | sign m =>
      have h := WPairs.bind (WPairs.liftL (N := W) (m₀ := m₀) (realizeT v (framed sg m E e)))
        fun r ↦ ih r hnW (hn.2 (ULift.up r))
      have e2 : wstemplate W v sg π (QuantumComp₂.queryBind (.sign m) E e k) =
          QuantumComp₂.bind (realizeT v (framed sg m E e)) fun r ↦ wstemplate W v sg π (k r) :=
        realizeT_bind₂ v _ _
      rw [e2]
      exact h

omit [Nonempty X] [Nonempty Z] in
/-- **The charges of the wide grouped template**: `e` per round for blocks of charge `e`, `c` per
signing request, under a slot budget `n ≤ W`. -/
theorem wcost_gtemplate {e c q s : ℕ}
    (he : ∀ w ≤ W, ∀ (i : Fin w → Bool) (E : QReg) {A : QReg}
      (ℓ : A ≃ reg w (rpmReg (X × Z)) i × E),
      IFreeM.IsChargeBound (blk w i E ℓ) (portCharge (mixClock X Z S M w)) e)
    (hc : ∀ m B, IFreeM.IsChargeBound (realizeT v (sg m B))
      (portCharge fun i ↦ wmixClock X Z S M W (.inl i)) c)
    {A : QReg} (x : QComp (wspec X Z) A B α) (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : IFreeM.IsChargeBound x (charge signing) s) {n : ℕ} (hnW : n ≤ W)
    (hn : IFreeM.IsChargeBound x (charge Wide.slots) n) :
    IFreeM.IsChargeBound (wgtemplate W v sg blk π x) (portCharge (wmixClock X Z S M W))
      (e * q + c * s) := by
  induction x using QuantumComp₂.inductionOn generalizing q s n with
  | pure => trivial
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs hn
    exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun b ↦
      ih b.down (hq.2 b) (hs.2 b) hnW (hn.2 b)⟩
  | queryBind A B i E e' k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs hn
    cases i with
    | direct x =>
      obtain ⟨w, i⟩ := x
      have h1 : 1 ≤ q := hq.1
      have hw : w ≤ n := hn.1
      have hwW : w ≤ W := hw.trans hnW
      have hb : wblock W v sg blk π w i E e' = emb ⟨w, Nat.lt_succ_of_le hwW⟩ (blk w i E e') :=
        dite_eq_left hwW
      show IFreeM.IsChargeBound (QuantumComp₂.bind (wblock W v sg blk π w i E e') fun _ ↦
        wgtemplate W v sg blk π (k ())) _ _
      rw [hb]
      refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₂ := e * (q - 1) + c * s)
        (isChargeBound_emb _ (fun _ ↦ rfl) (fun _ ↦ rfl) (he w hwW i E e')) fun _ ↦ ?_) ?_
      · exact ih () (hq.2 (ULift.up ())) (hs.2 (ULift.up ())) (n := n - w) (by omega)
          (hn.2 (ULift.up ()))
      · have eq : e * q = e * (q - 1) + e := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
        omega
    | sign m =>
      have h1 : 1 ≤ s := hs.1
      have eq : c * s = c * (s - 1) + c := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      show IFreeM.IsChargeBound (QuantumComp₂.bind (liftL (t := wlayerSpec X Z W)
        (realizeT v (framed sg m E e'))) fun r ↦ wgtemplate W v sg blk π (k r)) _ _
      refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₂ := e * q + c * (s - 1))
        (isChargeBound_liftL' (wmixClock X Z S M W) (cost_framed sg v _ E e' (hc m A)))
        fun r ↦ ?_) (by omega)
      exact ih r (hq.2 (ULift.up r)) (hs.2 (ULift.up r)) hnW (hn.2 (ULift.up r))

/-! ## Wide grouped stages -/

section stages

open StaticWave.GraphSigner

/-- **A wide grouped witness** for a stage at the values `w`. -/
def WGroups (m₀ : Finset S × M) (n : ℕ) (w : (s : S) → D s) {A : QReg}
    (x : QComp (tmplSpec X Z S D M good) A B α) : Prop :=
  ∃ z : QComp (wmixSpec X Z S M W) A B α, WPairs W m₀ z (realizeT w x) ∧
    IFreeM.IsChargeBound z (portCharge (wmixClock X Z S M W)) n

variable {W} {m₀ : Finset S × M} {w : (s : S) → D s} {A : QReg}

theorem WGroups.localStage {x : QComp (tmplSpec X Z S D M good) A B α}
    (h : IFreeM.IsChargeBound (realizeT w x)
      (portCharge fun i ↦ if extCls X Z (Finset S × M) (recSpec S M) i then 0 else 1) 0) :
    WGroups W m₀ 0 w x :=
  ⟨liftL (t := wlayerSpec X Z W) (realizeT w x), WPairs.liftL _,
    isChargeBound_liftL' (wmixClock X Z S M W) h⟩

theorem WGroups.bind {β : Type} {C : QReg} {x : QComp (tmplSpec X Z S D M good) A B α}
    {k : α → QComp (tmplSpec X Z S D M good) B C β} {q r : ℕ} (hx : WGroups W m₀ q w x)
    (hk : ∀ a, WGroups W m₀ r w (k a)) : WGroups W m₀ (q + r) w (x.bind k) := by
  obtain ⟨z, hz, hc⟩ := hx
  choose ks hks using hk
  refine ⟨z.bind ks, ?_, ?_⟩
  · rw [realizeT_bind₂]
    exact hz.bind fun a ↦ (hks a).1
  · exact FreeM₂.isChargeBound_bind hc fun a ↦ (hks a).2

theorem WGroups.next {β : Type} (f : Fetch D α)
    {k : α → Stage X Z D M good B β} {q : ℕ} (hk : ∀ a, WGroups W m₀ q w (k a)) :
    WGroups W m₀ q w (f.next k) := by
  have h : WGroups W m₀ 0 w (f.next (QuantumComp₂.pure (spec := tmplSpec X Z S D M good)
      (A := B))) := WGroups.localStage (Fetch.cost w _ (fun _ ↦ rfl) f
        (fun _ ↦ IFreeM.isChargeBound_pure _ _))
  exact (Nat.zero_add q) ▸ (h.bind hk)

/-- **The simulated serial expansion of a wide adversary is grouped**, with `6` quantum calls per
round. -/
theorem WGroups.logged (π : Equiv.Perm (X × Z))
    (hblk : ∀ w' ≤ W, ∀ (i : Fin w' → Bool) (E : QReg) {A : QReg}
      (ℓ : A ≃ reg w' (rpmReg (X × Z)) i × E),
      Pairs w' m₀ (blk w' i E ℓ) (realizeT w (template (good := good) id sg
        ((simCompiler π).translate (callMacro i E ℓ)))))
    (hcost : ∀ w' ≤ W, ∀ (i : Fin w' → Bool) (E : QReg) {A : QReg}
      (ℓ : A ≃ reg w' (rpmReg (X × Z)) i × E),
      IFreeM.IsChargeBound (blk w' i E ℓ) (portCharge (mixClock X Z S M w')) 6)
    (hs : ∀ m B, IFreeM.IsChargeBound (realizeT w (sg m B))
      (portCharge fun i ↦ if extCls X Z (Finset S × M) (recSpec S M) i then 0 else 1) 0)
    {a : Wide.Adversary (rpmReg (X × Z))} {d s : ℕ} (ha : Wide.Bounded a d W s) (pk : PK) :
    WGroups W m₀ (6 * d) w (template id sg
      (QuantumGame.logged ((simCompiler π).compile (Wide.serial W a) pk))) := by
  have he : QuantumGame.logged ((simCompiler π).compile (Wide.serial W a) pk) =
      (simCompiler π).translate (Wide.expand W (QuantumGame.logged (a pk))) :=
    ((simCompiler π).logSigns_translate _ _ []).trans
      (congrArg (simCompiler π).translate (Wide.logSigns_expand W _ (a pk) []))
  refine ⟨wgtemplate W w sg blk π (QuantumGame.logged (a pk)), ?_, ?_⟩
  · rw [he]
    exact wpairs_gtemplate W w sg blk π m₀ hblk _ le_rfl (charge_logSigns _ [] (ha pk).2.1)
  · exact (wcost_gtemplate W w sg blk π (c := 0) hcost hs _
      (charge_logSigns _ [] (ha pk).1) (charge_logSigns _ [] (ha pk).2.2) le_rfl
      (charge_logSigns _ [] (ha pk).2.1)).mono (by simp)

end stages

end leanSphincs.QuantumGame.Parallel.Qrpm.Round

end
