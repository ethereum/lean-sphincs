module

public import Proof.Qrpm.Multi.Macro
public import Proof.Qrpm.Multi.Simulate
public import Proof.Qrpm.Wide.Grouped
public import Proof.Quantum.Multi.Inline
public import Proof.Quantum.Multi.Wide.Basic

@[expose] public section

/-!
# The grouped template of a wide multi-user permutation adversary

The tagged scalar template `Keyed.template id sgs` runs the six-call simulation of the serial
expansion of a wide multi-user adversary: each round `⟨w, i⟩` of at most `W` slots becomes the
**lane-major** tree `simMacro π i E ℓ` of `6 w` sponge calls and each tagged signing request
`(u, m)` the framed signer `sgs u` of user `u`. The grouped template `gtemplate W v sgs blk` keeps
every local operation, answers each tagged signing request `(u, m)` by the realized signer of user
`u` on the old ports (`liftL`), and makes each round of `w ≤ W` slots the **layer-major** block
`blk w i E ℓ` of width `w` (six synchronized sublayers), embedded among the sublayers of every
width up to `W` (`wmixSpec`). No scalar encoding of users: the user is the tag of the port, and the
same block serves every user.

* `pairs_gtemplate`: under a slot budget `W`, the two templates are paired as soon as every block
  of width at most `W` is paired with the tagged lane-major layer it replaces, by induction under
  local operations, tagged signing requests and rounds (`WPairs.bind`).
* `cost_gtemplate`: `e` per round for blocks of clock `e`, the clock `c` of the realized signer of
  any user per signing request.
* `groups_logged`: for blocks satisfying the scalar `Round.Grouping` at every width up to `W` (for
  example `Schedule.layerBlock`), the tagged template of the logged simulated serial adversary is
  grouped with `6 d` quantum calls for `d` rounds, as soon as no signer makes a scalar sponge call.
-/

open IPFunctor

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly
open _root_.Quantum.Parallel (liftL)
open Stopped (Answer framed cost_framed)
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler)
open leanSphincs.QuantumGame.Parallel.Qrpm.Round (wmixSpec wlayerSpec WPairs WGroups WBlocks
  wmixClock mixClock emb isChargeBound_emb Pairs Pairs.toW Grouping isChargeBound_liftL')
open leanSphincs.QuantumGame.Parallel (reg)

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} {n : ℕ} {B : QReg} {α : Type}

/-- The wide multi-user permutation game. -/
abbrev pspec (X Z : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] (n : ℕ) :=
  taggedSpec n (QuantumGame.Wide.reg (rpmReg (X × Z)))

variable (W : ℕ) (v : (s : S) → D s) (sgs : Fin n → Answer (tmplSpec X Z S D M good))
  (blk : WBlocks X Z S M) (π : Equiv.Perm (X × Z))

/-- **The block of a round of width `w`**: the block of width `w`, embedded, when `w ≤ W`; the
lifted lane-major tree otherwise (never reached under a slot budget `W`). -/
noncomputable def wblock {A : QReg} (w : ℕ) (i : Fin w → Bool) (E : QReg)
    (e : A ≃ reg w (rpmReg (X × Z)) i × E) :
    QComp (wmixSpec X Z S M W) A (QReg.of (reg w (rpmReg (X × Z)) i × E)) Unit :=
  if h : w ≤ W then emb ⟨w, Nat.lt_succ_of_le h⟩ (blk w i E e)
  else liftL (t := wlayerSpec X Z W) (realizeT v (Keyed.template id sgs (simMacro π i E e)))

/-- The recursion of `gtemplate`. -/
noncomputable def gtemplateAux :
    {A : QReg} → IFreeM (SignTree (pspec X Z n)) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (wmixSpec X Z S M W)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun r ↦ gtemplateAux (k r)
  | _, .liftBind (.query (.direct ⟨w, i⟩) E e) k =>
    QuantumComp₂.bind (wblock W v sgs blk π w i E e) fun _ ↦ gtemplateAux (k (ULift.up ()))
  | _, .liftBind (.query (.sign u m) E e) k =>
    QuantumComp₂.bind (liftL (t := wlayerSpec X Z W) (realizeT v (framed (sgs u) m E e))) fun r ↦
      gtemplateAux (k (ULift.up r))

/-- **The grouped template**: local operations kept, each tagged signing request `(u, m)`
answered by the realized signer of user `u` on the old ports, each round replaced by its block. -/
noncomputable def gtemplate {A : QReg} (x : QComp (pspec X Z n) A B α) :
    QComp (wmixSpec X Z S M W) A B α :=
  gtemplateAux W v sgs blk π x

/-- The scalar side: the realized tagged template of the simulated serial expansion. -/
noncomputable def stemplate {A : QReg} (x : QComp (pspec X Z n) A B α) :
    QComp (recHwSpec X Z S M) A B α :=
  realizeT v (Keyed.template id sgs (Compile.translate (simCompiler π) (Wide.expand W x)))

variable [Nonempty X] [Nonempty Z]

/-- **The grouped template is paired with the tagged scalar template** under a slot budget
`m ≤ W`, as soon as every block of width at most `W` is paired with the tagged lane-major layer it
replaces. -/
theorem pairs_gtemplate (m₀ : Finset S × M)
    (hblk : ∀ w ≤ W, ∀ (i : Fin w → Bool) (E : QReg) {A : QReg}
      (ℓ : A ≃ reg w (rpmReg (X × Z)) i × E),
      Pairs w m₀ (blk w i E ℓ) (realizeT v (Keyed.template id sgs (simMacro π i E ℓ))))
    {A : QReg} (x : QComp (pspec X Z n) A B α) {m : ℕ} (hmW : m ≤ W)
    (hm : IFreeM.IsChargeBound x (charge Wide.slots) m) :
    WPairs W m₀ (gtemplate W v sgs blk π x) (stemplate W v sgs π x) := by
  induction x using QuantumComp₂.inductionOn generalizing m with
  | pure A a => exact WPairs.pure a
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hm
    exact WPairs.primBind o fun c ↦ ih c hmW (hm.2 (ULift.up c))
  | queryBind A B i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hm
    cases i with
    | direct x =>
      obtain ⟨w, i⟩ := x
      have hw : w ≤ m := hm.1
      have hwW : w ≤ W := hw.trans hmW
      have hb : wblock W v sgs blk π w i E e = emb ⟨w, Nat.lt_succ_of_le hwW⟩ (blk w i E e) :=
        dite_eq_left hwW
      have h := WPairs.bind (Pairs.toW (N := W) (w := ⟨w, Nat.lt_succ_of_le hwW⟩)
        (hblk w hwW i E e)) fun _ ↦
          ih () (m := m - w) (Nat.sub_le_of_le_add (by omega)) (hm.2 (ULift.up ()))
      have e1 := (congrArg (Compile.translate (simCompiler π))
        (Wide.expand_queryBind_direct hwW i E e k)).trans
        (translate_bind (simCompiler π) (callMacro i E e) fun _ ↦ Wide.expand W (k ()))
      have e2 : stemplate W v sgs π (QuantumComp₂.queryBind (.direct ⟨w, i⟩) E e k) =
          QuantumComp₂.bind (realizeT v (Keyed.template id sgs (simMacro π i E e))) fun _ ↦
            stemplate W v sgs π (k ()) :=
        (congrArg (fun y ↦ realizeT v (Keyed.template id sgs y)) e1).trans
          ((congrArg (realizeT v) (template_bind id sgs _ _)).trans (realizeT_bind₂ v _ _))
      have e3 : gtemplate W v sgs blk π (QuantumComp₂.queryBind (.direct ⟨w, i⟩) E e k) =
          QuantumComp₂.bind (wblock W v sgs blk π w i E e) fun _ ↦
            gtemplate W v sgs blk π (k ()) :=
        rfl
      rw [e2, e3, hb]
      exact h
    | sign u m' =>
      have h := WPairs.bind (WPairs.liftL (N := W) (m₀ := m₀) (realizeT v (framed (sgs u) m' E e)))
        fun r ↦ ih r hmW (hm.2 (ULift.up r))
      have e2 : stemplate W v sgs π (QuantumComp₂.queryBind (.sign u m') E e k) =
          QuantumComp₂.bind (realizeT v (framed (sgs u) m' E e)) fun r ↦
            stemplate W v sgs π (k r) :=
        realizeT_bind₂ v _ _
      rw [e2]
      exact h

omit [Nonempty X] [Nonempty Z] in
/-- **The charges of the grouped template**: `e` per round for blocks of charge `e`, the charge `c`
of the realized signer of any user on the old ports per signing request, under a slot budget
`m ≤ W`. -/
theorem cost_gtemplate {e c q s : ℕ}
    (he : ∀ w ≤ W, ∀ (i : Fin w → Bool) (E : QReg) {A : QReg}
      (ℓ : A ≃ reg w (rpmReg (X × Z)) i × E),
      IFreeM.IsChargeBound (blk w i E ℓ) (portCharge (mixClock X Z S M w)) e)
    (hc : ∀ u m B, IFreeM.IsChargeBound (realizeT v (sgs u m B))
      (portCharge fun i ↦ wmixClock X Z S M W (.inl i)) c)
    {A : QReg} (x : QComp (pspec X Z n) A B α) (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : IFreeM.IsChargeBound x (charge signing) s) {m : ℕ} (hmW : m ≤ W)
    (hm : IFreeM.IsChargeBound x (charge Wide.slots) m) :
    IFreeM.IsChargeBound (gtemplate W v sgs blk π x) (portCharge (wmixClock X Z S M W))
      (e * q + c * s) := by
  induction x using QuantumComp₂.inductionOn generalizing q s m with
  | pure => trivial
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs hm
    exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun b ↦
      ih b.down (hq.2 b) (hs.2 b) hmW (hm.2 b)⟩
  | queryBind A B i E e' k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs hm
    cases i with
    | direct x =>
      obtain ⟨w, i⟩ := x
      have h1 : 1 ≤ q := hq.1
      have hw : w ≤ m := hm.1
      have hwW : w ≤ W := hw.trans hmW
      have hb : wblock W v sgs blk π w i E e' = emb ⟨w, Nat.lt_succ_of_le hwW⟩ (blk w i E e') :=
        dite_eq_left hwW
      show IFreeM.IsChargeBound (QuantumComp₂.bind (wblock W v sgs blk π w i E e') fun _ ↦
        gtemplate W v sgs blk π (k ())) _ _
      rw [hb]
      refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₂ := e * (q - 1) + c * s)
        (isChargeBound_emb _ (fun _ ↦ rfl) (fun _ ↦ rfl) (he w hwW i E e')) fun _ ↦ ?_) ?_
      · exact ih () (hq.2 (ULift.up ())) (hs.2 (ULift.up ())) (m := m - w) (by omega)
          (hm.2 (ULift.up ()))
      · have eq : e * q = e * (q - 1) + e := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
        omega
    | sign u m' =>
      have h1 : 1 ≤ s := hs.1
      have eq : c * s = c * (s - 1) + c := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      show IFreeM.IsChargeBound (QuantumComp₂.bind (liftL (t := wlayerSpec X Z W)
        (realizeT v (framed (sgs u) m' E e'))) fun r ↦ gtemplate W v sgs blk π (k r)) _ _
      refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₂ := e * q + c * (s - 1))
        (isChargeBound_liftL' (wmixClock X Z S M W) (cost_framed (sgs u) v _ E e' (hc u m' A)))
        fun r ↦ ?_) (by omega)
      exact ih r (hq.2 (ULift.up r)) (hs.2 (ULift.up r)) hmW (hm.2 (ULift.up r))

/-! ## The grouped witness of the simulated serial adversary -/

/-- **The tagged simulated serial adversary is grouped**, with `6` quantum calls per round, for
blocks satisfying the scalar `Grouping` at every width up to `W`, as soon as no signer makes a
scalar sponge call. -/
theorem groups_logged {m₀ : Finset S × M} (hg : ∀ w ≤ W, Grouping D good π m₀ (blk w))
    (w : (s : S) → D s) (sgs : Fin n → Answer (tmplSpec X Z S D M good))
    (hs : ∀ u m B, IFreeM.IsChargeBound (realizeT w (sgs u m B))
      (portCharge fun i ↦ if extCls X Z (Finset S × M) (recSpec S M) i then 0 else 1) 0)
    {a : Wide.Adversary n (rpmReg (X × Z))} {d B s : ℕ} (ha : Wide.Bounded a d W B s)
    (pk : Fin n → PK) :
    WGroups W m₀ (6 * d) w (Keyed.template id sgs (logged (simulate π (Wide.serial W a) pk))) := by
  have he : logged (simulate π (Wide.serial W a) pk) =
      Compile.translate (simCompiler π) (Wide.expand W (logged (a pk))) :=
    (Compile.logged_translate (simCompiler π) (Wide.expand W (a pk))).trans
      (congrArg (Compile.translate (simCompiler π)) (Wide.logSigns_expand W _ (a pk) []))
  refine ⟨gtemplate W w sgs blk π (logged (a pk)), ?_, ?_⟩
  · rw [he]
    exact pairs_gtemplate W w sgs blk π m₀ (fun w' hw' i E _ ℓ ↦ grouping_tpairs (hg w' hw') w sgs
      i E ℓ) _ le_rfl (Multi.charge_logSigns _ [] (ha pk).2.1)
  · exact (cost_gtemplate W w sgs blk π (c := 0) (fun w' hw' ↦ (hg w' hw').cost) hs _
      (Multi.charge_logSigns _ [] (ha pk).1) (Multi.charge_logSigns _ [] (ha pk).2.2.1) le_rfl
      (Multi.charge_logSigns _ [] (ha pk).2.1)).mono (by simp)

end leanSphincs.QuantumGame.Multi.Qrpm

end
