module

public import Proof.Qrom.Multi.Owner
public import Proof.Quantum.Games.Restriction
public import Proof.Quantum.StaticWave.SectorCut

@[expose] public section

/-!
# The static trials of all users

For one assignment of the empty comparison game, each user `u` has the static trial set
`trialSet p (A u) (w u)`: the first `selectionCutoff` counter cells of every active key, built from
the label-derived reference messages `trialData`. Their union `trials p A w` is the one global
trial set of the shared `H`.

* **Owners** (`owner_of_mem_trialsAt`, `trialsAt_disjoint`, `eq_of_mem_trialsAt`): under distinct
  public fields every local trial is owned by its user, so the local sets are pairwise disjoint.
* **Shape** (`trials_length`, `location_notMem_trials`, `window_notMem_trials`): every trial is a
  `66`-byte encoding input, so no digest location of any user, root or message lies in the union.
* **Projection** (`restrictAt`, `extendFn_restrictAt`, `secEvent_restrictAt`, `avg_restrictAt`):
  a global sector assignment restricts to each user's trial set, the extended tables agree there,
  the global sector event implies the local one, and the restriction of a uniform global
  assignment is uniform.
* **Product split** (`sectorEquiv`): under distinct fields a global assignment is the family of its
  local restrictions.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom Qrom.Graph Qrom.Assembly Qrom.Assembly.Coordinates
  Qrom.Assembly.Staged Security.GraphView _root_.Quantum.Sponge
open scoped ENNReal Classical

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : Fin n → @Staged.World p.params)

/-- The static trials of user `u`. -/
noncomputable abbrev trialsAt (u : Fin n) : Finset Address :=
  trialSet p (A u) (w u)

/-- **The global static trial set**: the union of all users' trial sets. -/
noncomputable def trials : Finset Address :=
  Finset.univ.biUnion (trialsAt p A w)

variable {p A w}

theorem mem_trials {z : Address} : z ∈ trials p A w ↔ ∃ u, z ∈ trialsAt p A w u := by
  simp [trials]

theorem trialsAt_subset (u : Fin n) : trialsAt p A w u ⊆ trials p A w :=
  fun _ hz ↦ mem_trials.mpr ⟨u, hz⟩

/-! ## Owners -/

theorem owner_of_mem_trialsAt (hA : Function.Injective A) {u : Fin n} {z : Address}
    (hz : z ∈ trialsAt p A w u) : owner A z = some u :=
  owner_trialSet p hA u (w u) hz

theorem eq_of_mem_trialsAt (hA : Function.Injective A) {u v : Fin n} {z : Address}
    (hu : z ∈ trialsAt p A w u) (hv : z ∈ trialsAt p A w v) : u = v :=
  Option.some_injective _ ((owner_of_mem_trialsAt hA hu).symm.trans (owner_of_mem_trialsAt hA hv))

/-- **Distinct owners' trial sets are disjoint.** -/
theorem trialsAt_disjoint (hA : Function.Injective A) {u v : Fin n} (huv : u ≠ v) :
    Disjoint (trialsAt p A w u) (trialsAt p A w v) :=
  Finset.disjoint_left.mpr fun _ hu hv ↦ huv (eq_of_mem_trialsAt hA hu hv)

/-- A global trial is owned by a user, and lies in that user's trial set. -/
theorem owner_of_mem_trials (hA : Function.Injective A) {z : Address} (hz : z ∈ trials p A w) :
    ∃ u, owner A z = some u ∧ z ∈ trialsAt p A w u := by
  obtain ⟨u, hu⟩ := mem_trials.mp hz
  exact ⟨u, owner_of_mem_trialsAt hA hu, hu⟩

/-! ## Shape -/

theorem trials_length {z : Address} (hz : z ∈ trials p A w) : z.1 = 66 := by
  let _ := p.params
  obtain ⟨u, hu⟩ := mem_trials.mp hz
  exact trial_length _ _ hu

/-- **No digest location is a trial**, for any user, public parameter, data, message or base. -/
theorem location_notMem_trials (P' : @PublicParameter p.params) (d : @PublicData p.params)
    (m : Req) (b : Base) :
    letI := p.params
    location P' d m b ∉ trials p A w := by
  let _ := p.params
  intro ht
  have hl := trials_length ht
  change ((digestInput P' d _ _).val.length : ZMod 843) = 66 at hl
  rw [location_len] at hl
  exact (by decide : (120 : ZMod 843) ≠ 66) hl

/-- **A clear window never meets the global trials.** -/
theorem window_notMem_trials (P' : @PublicParameter p.params) (d : @PublicData p.params)
    (m : Req) (b : Base) (L : ℕ) {z : Address}
    (hz : letI := p.params; z ∈ window (location P' d m) b L) : z ∉ trials p A w := by
  let _ := p.params
  obtain ⟨i, _, rfl⟩ := Diagonal.mem_window.mp hz
  exact location_notMem_trials P' d m _

/-! ## Projection to one user -/

variable {X : Type}

/-- **The local trial record** of a global sector assignment. -/
def restrictAt (u : Fin n) (f : ↥(trials p A w) → X) : ↥(trialsAt p A w u) → X :=
  fun z ↦ f ⟨z.1, trialsAt_subset u z.2⟩

theorem restrictAt_apply (u : Fin n) (f : ↥(trials p A w) → X) (z : ↥(trialsAt p A w u)) :
    restrictAt u f z = f ⟨z.1, trialsAt_subset u z.2⟩ :=
  rfl

/-- On a user's trials the global extended table is the local extended table of the restriction. -/
theorem extendFn_restrictAt [Fintype X] [DecidableEq X] [AddCommGroup X] (u : Fin n) (f : ↥(trials p A w) → X) {z : Address}
    (hz : z ∈ trialsAt p A w u) :
    Sector.extendFn (trials p A w) f z = Sector.extendFn (trialsAt p A w u) (restrictAt u f) z := by
  rw [Sector.extendFn_of_mem f (trialsAt_subset u hz), Sector.extendFn_of_mem _ hz,
    restrictAt_apply]

/-- **The global sector implies each local sector**, with the same table. -/
theorem secEvent_restrictAt {Z : Type} [DecidableEq X] {T T' : Finset Z} (hT : T' ⊆ T)
    (h : Z → X) {D : DbReg X Z} (hD : Sector.SecEvent T h D) : Sector.SecEvent T' h D :=
  fun z hz ↦ hD z (hT hz)

/-- **The restriction of a uniform global sector assignment is uniform**: split off the
complement. -/
theorem avg_restrictAt [Fintype X] [Nonempty X] (u : Fin n)
    (g : (↥(trialsAt p A w u) → X) → ℝ≥0∞) :
    avg (fun f : ↥(trials p A w) → X ↦ g (restrictAt u f)) = avg g := by
  let r : ↥(trialsAt p A w u) ↪ ↥(trials p A w) :=
    ⟨fun z ↦ ⟨z.1, trialsAt_subset u z.2⟩, fun a b h ↦ Subtype.ext (congrArg Subtype.val h :)⟩
  exact avg_restrict r g

/-! ## The product split -/

/-- The owner of a global trial. -/
noncomputable def trialOwner {z : Address} (hz : z ∈ trials p A w) : Fin n :=
  (mem_trials.mp hz).choose

theorem mem_trialOwner {z : Address} (hz : z ∈ trials p A w) :
    z ∈ trialsAt p A w (trialOwner hz) :=
  (mem_trials.mp hz).choose_spec

theorem trialOwner_eq (hA : Function.Injective A) {u : Fin n} {z : Address}
    (hz : z ∈ trials p A w) (hu : z ∈ trialsAt p A w u) : trialOwner hz = u :=
  eq_of_mem_trialsAt hA (mem_trialOwner hz) hu

/-- **A global sector assignment is the family of its local records**, under distinct fields. -/
noncomputable def sectorEquiv (hA : Function.Injective A) :
    (↥(trials p A w) → X) ≃ ((u : Fin n) → ↥(trialsAt p A w u) → X) where
  toFun f u := restrictAt u f
  invFun g z := g (trialOwner z.2) ⟨z.1, mem_trialOwner z.2⟩
  left_inv f := rfl
  right_inv g := by
    funext u z
    obtain ⟨z, hz⟩ := z
    change g (trialOwner (trialsAt_subset u hz)) ⟨z, _⟩ = g u ⟨z, hz⟩
    generalize_proofs h₁ h₂
    have e := trialOwner_eq hA h₁ hz
    revert h₂
    rw [e]
    intro _
    rfl

theorem sectorEquiv_apply (hA : Function.Injective A) (f : ↥(trials p A w) → X) (u : Fin n) :
    sectorEquiv hA f u = restrictAt u f :=
  rfl

end leanSphincs.QuantumGame.Multi.Shared

end
