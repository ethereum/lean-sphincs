module

public import Proof.Qrom.Multi.Regroup
public import Proof.Quantum.Multi.Award

@[expose] public section

/-!
# The grouped template of a multi-user parallel adversary

The multi-user analogue of `Qrom/Parallel/Template`. The scalar tagged template
`Keyed.template hOnly sg` runs a tagged adversary on the `h` wires over the template ports and
answers each signing request `(u, m)` by the framed signer `sg u` of user `u`. For a multi-user
parallel adversary of width `P`, the grouped template `gtemplate v sg` keeps every local
operation, answers each tagged signing request `(u, m)` by the realized signer of user `u` on the
old ports (`liftL`), and makes each direct layer **one** call of the batch port of `roundSpec`,
after which the batch register is moved back to the wire register (`Qrom.Parallel.toBatch`).
No scalar encoding of users or signatures: the user is the tag of the port.

* `template_bind`, `realizeT_template_embed`, `realizeT_template_callMacro`: the tagged scalar
  template commutes with sequencing; on a direct block it is the lift to the `h` port.
* **Exact expansion** (`seqBatch_gtemplate`): the scalar expansion `seqBatch` of the grouped
  template is the realized tagged scalar template of the serial expansion `Multi.expand` of
  `regroupT y` (the regrouping relabels included).
* **Logs** (`logged_expand_regroupT`, `seqBatch_gtemplate_logged`): logging the tagged requests
  commutes with regrouping and expansion, so the grouped template of the logged adversary expands
  to the realized template of the logged serial adversary `Multi.serial P (regroup b)`.
* **Charges** (`cost_gtemplate`): `e` per direct layer and the charge `c` of the realized signer of
  any user on the old ports per signing request, `e * q + c * B` for `q` layers and `B` signing
  requests in total.
-/

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Shared

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly
open _root_.Quantum.Parallel (roundSpec batchSpec tupEquiv seqBatch liftL hLift
  seqBatch_queryBind_inr₂ seqBatch_bind₂ seqBatch_liftL)
open leanSphincs.QuantumGame.Stopped (Answer framed cost_framed)
open leanSphincs.QuantumGame.Qrom.Parallel (move toBatch hOnly isChargeBound_liftL)
open leanSphincs.QuantumGame.Parallel (reg wiresOf serialPrefix)

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {n P : ℕ}

/-! ## The tagged scalar template on the `h` wires -/

section scalar

variable {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} {B : QReg} {α : Type}
  (v : (s : S) → D s) (sg : Fin n → Answer (tmplSpec X Z S D M good))

/-- The tagged scalar template on the `h` wires: user `u` answers with `sg u`. -/
noncomputable def templateH {A : QReg} (y : QComp (taggedSpec n (wiresOf Z X)) A B α) :
    QComp (tmplSpec X Z S D M good) A B α :=
  Keyed.template hOnly sg y

section unfold

variable {A C : QReg}

theorem templateH_primBind (o : LocalSig.instruments.{0}.Op A)
    (k : (c : LocalSig.instruments.{0}.Outcome o) →
      QComp (taggedSpec n (wiresOf Z X)) (LocalSig.instruments.{0}.next o c) B α) :
    templateH sg (QuantumComp₂.primBind o k) =
      QuantumComp₂.primBind o fun c ↦ templateH sg (k c) :=
  rfl

theorem templateH_queryBind_sign (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E)
    (k : Resp → QComp (taggedSpec n (wiresOf Z X)) (QReg.of (U × E)) B α) :
    templateH sg (QuantumComp₂.queryBind (spec := taggedSpec n (wiresOf Z X)) (.sign u m) E e k) =
      QuantumComp₂.bind (framed (sg u) m E e) fun r ↦ templateH sg (k r) :=
  rfl

theorem templateH_move (e : A ≃ C) (k : QComp (taggedSpec n (wiresOf Z X)) C B α) :
    templateH sg (move e k) = move e (templateH sg k) :=
  rfl

theorem expand_move (e : A ≃ C) (k : QComp (wspec n X Z P) C B α) :
    Multi.expand (move e k) = move e (Multi.expand k) :=
  rfl

end unfold

/-- The tagged scalar template commutes with sequencing. -/
theorem templateH_bind {A C : QReg} {β : Type} (x : QComp (taggedSpec n (wiresOf Z X)) A B α)
    (k : α → QComp (taggedSpec n (wiresOf Z X)) B C β) :
    templateH sg (x.bind k) = QuantumComp₂.bind (templateH sg x) fun a ↦ templateH sg (k a) := by
  induction x using QuantumComp₂.inductionOn with
  | pure _ _ => rfl
  | primBind _ _ o k' ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down k)
  | queryBind _ _ i E e k' ih =>
    cases i with
    | direct i => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down k)
    | sign u m =>
      change QuantumComp₂.bind (framed (sg u) m E e) (fun r ↦ templateH sg ((k' r).bind k)) =
        QuantumComp₂.bind (QuantumComp₂.bind (framed (sg u) m E e) fun r ↦ templateH sg (k' r))
          fun a ↦ templateH sg (k a)
      rw [QuantumComp₂.bind_assoc]
      exact congrArg _ (funext fun r ↦ ih r k)

/-- The realized tagged scalar template of a direct block is its lift to the `h` port. -/
theorem realizeT_templateH_embed {A : QReg}
    (z : QComp (directSpec (wiresOf Z X)) A B α) :
    realizeT v (templateH (good := good) sg (Multi.embed (n := n) z)) = hLift X Z S M z := by
  induction z using QuantumComp₂.inductionOn with
  | pure _ _ => rfl
  | primBind _ _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down)
  | queryBind _ _ i E e k ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down)

/-- The realized tagged scalar template of a serialized layer: the serialized layer at the `h`
port. -/
theorem realizeT_templateH_callMacro {A : QReg} (i : Fin P → Unit) (E : QReg)
    (e : A ≃ reg P (wiresOf Z X) i × E) :
    realizeT v (templateH (good := good) sg (Multi.callMacro (n := n) i E e)) =
      hLift X Z S M (frameBlock (serialPrefix (wiresOf Z X) i P le_rfl) E e) :=
  realizeT_templateH_embed v sg _

end scalar

/-! ## The grouped template -/

section grouped

variable {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} {B : QReg} {α : Type}
  (v : (s : S) → D s) (sg : Fin n → Answer (tmplSpec X Z S D M good))

/-- The recursion of `gtemplate`. -/
noncomputable def gtemplateAux :
    {A : QReg} → IFreeM (SignTree (wspec n X Z P)) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (roundSpec X Z S M P)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun r ↦ gtemplateAux (k r)
  | _, .liftBind (.query (.direct i) E e) k =>
    .liftBind (.query (.inr ()) E (e.trans (toBatch X Z P i E))) fun r ↦
      move (toBatch X Z P i E).symm (gtemplateAux (k r))
  | _, .liftBind (.query (.sign u m) E e) k =>
    QuantumComp₂.bind (liftL (t := batchSpec X Z P) (realizeT v (framed (sg u) m E e))) fun r ↦
      gtemplateAux (k (ULift.up r))

/-- **The grouped template**: local operations kept, each tagged signing request `(u, m)`
answered by the realized signer of user `u` on the old ports, each direct layer one batch call,
then the batch register moved back to the wire register. -/
noncomputable def gtemplate {A : QReg} (x : QComp (wspec n X Z P) A B α) :
    QComp (roundSpec X Z S M P) A B α :=
  gtemplateAux v sg x

section unfold

variable {A : QReg}

theorem gtemplate_pure (a : α) :
    gtemplate v sg (QuantumComp₂.pure a : QComp (wspec n X Z P) B B α) = QuantumComp₂.pure a :=
  rfl

theorem gtemplate_primBind (o : LocalSig.instruments.{0}.Op A)
    (k : (c : LocalSig.instruments.{0}.Outcome o) →
      QComp (wspec n X Z P) (LocalSig.instruments.{0}.next o c) B α) :
    gtemplate v sg (QuantumComp₂.primBind o k) =
      QuantumComp₂.primBind o fun c ↦ gtemplate v sg (k c) :=
  rfl

theorem gtemplate_queryBind_direct (i : Fin P → Unit) (E : QReg)
    (e : A ≃ reg P (wiresOf Z X) i × E)
    (k : Unit → QComp (wspec n X Z P) (QReg.of (reg P (wiresOf Z X) i × E)) B α) :
    gtemplate v sg (QuantumComp₂.queryBind (spec := wspec n X Z P) (.direct i) E e k) =
      QuantumComp₂.queryBind (spec := roundSpec X Z S M P) (.inr ()) E
        (e.trans (toBatch X Z P i E)) fun r ↦ move (toBatch X Z P i E).symm (gtemplate v sg (k r)) :=
  rfl

theorem gtemplate_queryBind_sign (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E)
    (k : Resp → QComp (wspec n X Z P) (QReg.of (U × E)) B α) :
    gtemplate v sg (QuantumComp₂.queryBind (spec := wspec n X Z P) (.sign u m) E e k) =
      QuantumComp₂.bind (liftL (t := batchSpec X Z P) (realizeT v (framed (sg u) m E e)))
        fun r ↦ gtemplate v sg (k r) :=
  rfl

end unfold

/-- **Exact expansion of the grouped template.** The scalar expansion of the grouped template is
the realized tagged scalar template of the serial expansion of the regrouped program. -/
theorem seqBatch_gtemplate {A : QReg} (y : QComp (wspec n X Z P) A B α) :
    seqBatch (gtemplate v sg y) =
      realizeT v (templateH (good := good) sg (Multi.expand (regroupT y))) := by
  induction y using QuantumComp₂.inductionOn with
  | pure _ _ => rfl
  | primBind _ _ o k ih =>
    rw [gtemplate_primBind, regroupT_primBind, expand_primBind]
    exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down)
  | queryBind _ _ i E e k ih =>
    cases i with
    | direct i =>
      have he : (e.trans (toBatch X Z P i E)).trans
          ((tupEquiv X Z P).symm.prodCongr (Equiv.refl E)) = e :=
        Equiv.ext fun x ↦ Prod.ext ((tupEquiv X Z P).symm_apply_apply _) rfl
      have hF : hLift X Z S M (frameBlock
          (serialPrefix (wiresOf Z X) (fun _ ↦ ()) P le_rfl) E
            ((e.trans (toBatch X Z P i E)).trans
              ((tupEquiv X Z P).symm.prodCongr (Equiv.refl E)))) =
          hLift X Z S M (frameBlock (serialPrefix (wiresOf Z X) i P le_rfl) E e) :=
        congrArg (fun ℓ ↦ hLift X Z S M (frameBlock
          (serialPrefix (wiresOf Z X) (fun _ ↦ ()) P le_rfl) E ℓ)) he
      have hR : realizeT v (templateH (good := good) sg (Multi.expand
          (regroupT (QuantumComp₂.queryBind (spec := wspec n X Z P) (.direct i) E e k)))) =
          QuantumComp₂.bind (hLift X Z S M (frameBlock
            (serialPrefix (wiresOf Z X) i P le_rfl) E e)) fun _ ↦
              move (toBatch X Z P i E) (move (toBatch X Z P i E).symm
                (realizeT v (templateH sg (Multi.expand (regroupT (k ())))))) := by
        rw [regroupT_queryBind_direct, expand_queryBind_direct]
        refine (congrArg (realizeT v) (templateH_bind sg _ _)).trans ?_
        rw [realizeT_bind₂, realizeT_templateH_callMacro]
        rfl
      refine (seqBatch_queryBind_inr₂ (S := S) (M' := M) E (e.trans (toBatch X Z P i E))
        fun r ↦ move (toBatch X Z P i E).symm (gtemplate v sg (k r))).trans ?_
      refine ((QuantumComp₂.bind_assoc _ _ _).trans ?_).trans hR.symm
      refine (congrArg (fun y ↦ QuantumComp₂.bind y fun _ ↦ move (toBatch X Z P i E)
        (move (toBatch X Z P i E).symm (seqBatch (gtemplate v sg (k ()))))) hF).trans ?_
      rw [ih]
    | sign u m =>
      refine (seqBatch_bind₂ (liftL (t := batchSpec X Z P) (realizeT v (framed (sg u) m E e)))
        fun r ↦ gtemplate v sg (k r)).trans ?_
      erw [seqBatch_liftL]
      change _ = realizeT v (QuantumComp₂.bind (framed (sg u) m E e) fun r ↦
        templateH sg (Multi.expand (regroupT (k r))))
      exact (congrArg _ (funext fun r ↦ ih r)).trans (realizeT_bind₂ v _ _).symm

/-! ## Logs -/

/-- Logging the tagged signing requests commutes with regrouping and the serial expansion. -/
theorem logged_expand_regroupT {A : QReg} (y : QComp (wspec n X Z P) A B α) :
    logged (Multi.expand (regroupT y)) = Multi.expand (regroupT (logged y)) := by
  rw [← logged_regroupT]
  exact logSigns_expand _ _ []

/-- The logged serial expansion of the regrouped adversary, at a public-key vector. -/
theorem logged_serial_regroup (b : Multi.Adversary n P (wiresOf Z X)) (pk : Fin n → PK) :
    logged (Multi.serial P (regroup b) pk) = Multi.expand (regroupT (logged (b pk))) :=
  logged_expand_regroupT (b pk)

/-- **Exact expansion of the logged grouped template.** At every public-key vector the scalar
expansion of the grouped template of the logged adversary is the realized tagged scalar template
of the logged serial expansion of the regrouped adversary. -/
theorem seqBatch_gtemplate_logged (b : Multi.Adversary n P (wiresOf Z X)) (pk : Fin n → PK) :
    seqBatch (gtemplate v sg (logged (b pk))) =
      realizeT v (templateH (good := good) sg (logged (Multi.serial P (regroup b) pk))) := by
  rw [logged_serial_regroup]
  exact seqBatch_gtemplate v sg _

/-! ## Charges -/

/-- **The charges of the grouped template**: `e` per direct layer, the charge `c` of the realized
signer of any user on the old ports per signing request. -/
theorem cost_gtemplate (κ : (roundSpec X Z S M P).Port → ℕ) {e c q s : ℕ}
    (he : κ (.inr ()) ≤ e)
    (hc : ∀ u m B, IFreeM.IsChargeBound (realizeT v (sg u m B))
      (portCharge fun i ↦ κ (.inl i)) c)
    {A : QReg} (x : QComp (wspec n X Z P) A B α) (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : IFreeM.IsChargeBound x (charge signing) s) :
    IFreeM.IsChargeBound (gtemplate v sg x) (portCharge κ) (e * q + c * s) := by
  induction x using QuantumComp₂.inductionOn generalizing q s with
  | pure => trivial
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun b ↦
      ih b.down (hq.2 b) (hs.2 b)⟩
  | queryBind A B i E e' k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    cases i with
    | direct i =>
      have h1 : 1 ≤ q := hq.1
      have eq : e * q = e * (q - 1) + e := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨he.trans (by omega), fun b ↦ ?_⟩
      refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ ?_⟩
      refine (ih b.down (hq.2 b) (hs.2 b)).mono ?_
      change e * (q - 1) + c * s ≤ e * q + c * s - κ (.inr ()) - 0
      omega
    | sign u m =>
      rw [gtemplate_queryBind_sign]
      have h1 : 1 ≤ s := hs.1
      have eq : c * s = c * (s - 1) + c := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₂ := e * q + c * (s - 1))
        (isChargeBound_liftL κ (cost_framed (sg u) v _ E e' (hc u m A))) fun r ↦ ?_) (by omega)
      exact ih r (hq.2 (ULift.up r)) (hs.2 (ULift.up r))

end grouped

end leanSphincs.QuantumGame.Multi.Shared
