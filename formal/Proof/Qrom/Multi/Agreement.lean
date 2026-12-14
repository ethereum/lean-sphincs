module

public import Proof.Qrom.Multi.Static
public import Proof.Qrom.Multi.Graph

@[expose] public section

/-!
# Agreement of the global wired table with every local honest computation

One global assignment `v : Fin n × Act → DigestResponse` of all users' retained positions is
hardwired into one residual digest function `H` (`wiredₙ`, runtime 1 of `Shared.tableₙ`). The
adversary queries this global table. For every user:

* the global table agrees with that user's local override on its owned addresses
  (`wiredₙ_owned`) and with the residual `H` outside all rows (`wiredₙ_unowned`);
* the local structural table of the user read off the global table is the restriction of the
  assignment (`tab_wiredₙ`), so is its root (`root_wiredₙ`) and public key (`pk_wiredₙ`);
* the capped signer of the user, against the global table, is the graph signer on the labels of
  the restriction, for every message and bases (`cappedₙ_wiredₙ`): `GraphSigner.capped_from_table`
  pointwise;
* the honest `H_msg` trials of the user are free cells of the global table (`trials_freeₙ`): they
  are owned by the user and are not structural positions.
-/

namespace leanSphincs.QuantumGame.Multi.Ranked

open Spec Private StaticWave Stopped Shared QuantumBridge _root_.Quantum _root_.Quantum.Qrom
  Qrom.Graph Security.Graph
open scoped ENNReal

variable (p : Profile) {n : ℕ} {A : Fin n → Word} (hA : Function.Injective A)
  (T : Fin n → Table)

/-- **The global wired table**: all users' rows hardwired to `v` into the residual `H`. -/
noncomputable def wiredₙ (v : Fin n × @Act p.params → DigestResponse) (H : Qrom.Digests) :
    Qrom.Digests :=
  (tableₙ p hA T).toLazy.fill v v H

variable (A) in
/-- The labels of a user's restriction of the global assignment. -/
noncomputable def labelsₙ (v : Fin n × @Act p.params → DigestResponse) (u : Fin n) :
    @CanonicalGraphLabels p.params :=
  letI := p.params
  labels (surT (shakeOf (A u) (T u)) (decSeed zeros)) (Tagged.restrict v u)

variable (A) in
/-- The honest party of every key signing from the labels of the global assignment. -/
noncomputable def labeledₙ (G : Hash) (R : Fin n → Bases)
    (v : Fin n × @Act p.params → DigestResponse) : Honest n :=
  fun u ↦ { detached p G (A u) (T u) (R u) with
    sign := GraphSigner.fromLabels p (A u) (T u) (R u) G (labelsₙ p A T v u) }

variable (v : Fin n × @Act p.params → DigestResponse) (H : Qrom.Digests)

/-- **Owned addresses**: the global table is the owner's local override. -/
theorem wiredₙ_owned {z : Address} {u : Fin n} (hz : owner A z = some u) :
    wiredₙ p hA T v H z = wired p (A u) (T u) (Tagged.restrict v u) H z :=
  Tagged.fill_owned _ _ _ hz v v H

/-- **Unowned addresses**: the global table is the residual oracle. -/
theorem wiredₙ_unowned {z : Address} (hz : owner A z = none) : wiredₙ p hA T v H z = H z :=
  Tagged.fill_unowned _ _ _ hz v v H

/-- The global table of the wired oracle is the assignment. -/
theorem tabₙ_wiredₙ : (tableₙ p hA T).tab (wiredₙ p hA T v H) = v :=
  RankedTable.tab_fill _ v H

/-- **Each local table of the global wired oracle is the user's restriction.** -/
theorem tab_wiredₙ (u : Fin n) :
    (Tg p (A u) (T u)).tab (wiredₙ p hA T v H) = Tagged.restrict v u := by
  have h := tabₙ_wiredₙ p hA T v H
  rw [tableₙ, Tagged.tab_eq] at h
  funext s
  exact congrFun h (u, s)

/-- The root of each user's key on the global wired oracle. -/
theorem root_wiredₙ (u : Fin n) :
    Stopped.root p (Qrom.publicH (wiredₙ p hA T v H)) (A u) (T u) =
      rootV p (Tagged.restrict v u) := by
  rw [root_eq, tab_wiredₙ]

/-- The public key of each user on the global wired oracle, for every bases. -/
theorem pk_wiredₙ (u : Fin n) (R : Bases) :
    (detached p (Qrom.publicH (wiredₙ p hA T v H)) (A u) (T u) R).pk =
      (A u).toList ++ rootV p (Tagged.restrict v u) := by
  rw [pk_tab, tab_wiredₙ]

/-- **The capped signers on the global wired oracle** sign from the labels of the restrictions. -/
theorem cappedₙ_wiredₙ (R : Fin n → Bases) :
    cappedₙ p (Qrom.publicH (wiredₙ p hA T v H)) A T R =
      labeledₙ p A T (Qrom.publicH (wiredₙ p hA T v H)) R v := by
  funext u
  let _ := p.params
  have h := GraphSigner.capped_from_table p (A u) (T u) (R u) (wiredₙ p hA T v H)
  change _ = GraphSigner.fromLabels p (A u) (T u) (R u) _
    (labels (surT (shakeOf (A u) (T u)) (decSeed zeros))
      ((Tg p (A u) (T u)).tab (wiredₙ p hA T v H))) at h
  rw [tab_wiredₙ] at h
  change { detached p _ (A u) (T u) (R u) with
    sign := (capped p (Qrom.publicH (wiredₙ p hA T v H)) (A u) (T u) (R u)).sign } = _
  rw [h]
  rfl

/-- **The honest trials of a user are free cells of the global table.** -/
theorem trials_freeₙ (u : Fin n) (w : @Act p.params → DigestResponse) (m : Req) (b : Base) :
    ∀ z ∈ trials p (A u) w m b, (tableₙ p hA T).addr z = none := by
  intro z hz
  have hf := QuantumGame.Qrom.Graph.trials_free p (A u) (T u) w m b z hz
  rw [addr_tableₙ]
  let _ := p.params
  change (owner A z).bind (fun u' ↦ (posOf z).map (u', ·)) = none
  change posOf z = none at hf
  rw [hf]
  cases owner A z <;> rfl

end leanSphincs.QuantumGame.Multi.Ranked

end
