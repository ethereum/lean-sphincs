module

public import Proof.Qrom.Multi.Targets
public import Proof.Qrom.Assembly.Predicted

@[expose] public section

/-!
# The frozen global target operator

For fixed local worlds `w u`, journals `j u` and completed disclosure multisets `d u`, the
global target of an address is the staged target (`Staged.targets`) of its owner, empty without
owner (`targetsₙ`). No predicted page creates a fictional row: every component is the actual local
registry. The bank event is `eventₙ = CellTargetBad (fun _ _ z ↦ targetsₙ d z)` on the one global
store.

* `mem_targetsₙ_iff`, `eventₙ_eq_iUnion`: the global target is the union of the local targets, the
  global event the union of the local hits (`localEvent`): a local target is owned.
* `targetsₙ_empty`: the target vanishes at every installed, visited or static cell of **any**
  user, including other users' exclusions.
* `card_targetsₙ_div_le`: `#T(z)/2^256 ≤ 2^-144 + sup_u price (d u) = rateₙ d` at every address,
  with no user-dependent prefactor.
* `eventₙ_mono`, `rateₙ_mono`: monotone in the completions; `eventₙ_change`: growing journals
  shrink the event on stores agreeing off the exemptions.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.GraphView Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge Qrom.Graph Qrom.Assembly
  Qrom.Assembly.Coordinates Qrom.Assembly.Staged leanSphincs.Quantum.Fibers TargetAssignment
open scoped ENNReal Classical

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : Fin n → @Staged.World p.params)
  (H : Address → DigestResponse)

/-! ## The rate -/

/-- **The global fresh rate** of the completions `d`: `2^-144` plus the largest local price. -/
noncomputable def rateₙ (d : Fin n → Multiset (@ForsPrice.View p.params)) : ℝ≥0∞ :=
  (2 ^ 144)⁻¹ + ⨆ u, @ForsPrice.price p.params (d u)

theorem rateₙ_le (d : Fin n → Multiset (@ForsPrice.View p.params)) :
    rateₙ p d ≤ (2 ^ 144)⁻¹ + @ForsPrice.landing p.params :=
  add_le_add le_rfl (iSup_le fun u ↦ @ForsPrice.price_le_landing p.params (d u))

theorem rateₙ_ne_top (d : Fin n → Multiset (@ForsPrice.View p.params)) : rateₙ p d ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨by simp,
    ne_top_of_le_ne_top ENNReal.one_ne_top (@ForsPrice.landing_le_one p.params)⟩) (rateₙ_le p d)

theorem rateₙ_mono {d d' : Fin n → Multiset (@ForsPrice.View p.params)} (hd : ∀ u, d u ≤ d' u) :
    rateₙ p d ≤ rateₙ p d' :=
  add_le_add le_rfl (iSup_mono fun u ↦ @ForsPrice.price_mono p.params _ _ (hd u))

/-- A pooled completion, one multiset for every user, costs at most the scalar rate. -/
theorem rateₙ_const_le (D : Multiset (@ForsPrice.View p.params)) :
    rateₙ p (n := n) (fun _ ↦ D) ≤ @rateH p.params D := by
  unfold rateₙ rateH
  exact add_le_add le_rfl (iSup_le fun _ ↦ le_rfl)

theorem price_le_rateₙ (d : Fin n → Multiset (@ForsPrice.View p.params)) (u : Fin n) :
    (2 ^ 144 : ℝ≥0∞)⁻¹ + @ForsPrice.price p.params (d u) ≤ rateₙ p d :=
  add_le_add le_rfl (le_iSup (fun u ↦ @ForsPrice.price p.params (d u)) u)

/-! ## The global target -/

variable (j : Fin n → @Journal p.params)

/-- **The frozen global target**: the staged target of the owner. -/
noncomputable def targetsₙ (d : Fin n → Multiset (@ForsPrice.View p.params)) (z : Address) :
    Set DigestResponse :=
  (owner A z).elim ∅ fun u ↦ Staged.targets p (A u) (w u) H (j u) (d u) z

/-- **The global bank event**: a recorded or hardwired cell in its global target. -/
noncomputable abbrev eventₙ {M : Type} (d : Fin n → Multiset (@ForsPrice.View p.params)) :
    Set (RomReg Address DigestResponse M) :=
  CellTargetBad fun _ _ z ↦ targetsₙ p A w H j d z

/-- The local event of one user on the global store. -/
noncomputable abbrev localEvent {M : Type} (d : Fin n → Multiset (@ForsPrice.View p.params)) (u : Fin n) :
    Set (RomReg Address DigestResponse M) :=
  CellTargetBad fun _ _ z ↦ Staged.targets p (A u) (w u) H (j u) (d u) z

theorem localEvent_eq (d : Fin n → Multiset (@ForsPrice.View p.params)) (u : Fin n) :
    (localEvent p A w H j d u : Set (@Store p.params)) =
      Staged.event p (A u) (w u) H (j u) (d u) := rfl

variable {p A w H j}

theorem targetsₙ_of_owner (d : Fin n → Multiset (@ForsPrice.View p.params)) {z : Address}
    {u : Fin n} (h : owner A z = some u) :
    targetsₙ p A w H j d z = Staged.targets p (A u) (w u) H (j u) (d u) z := by
  rw [targetsₙ, h, Option.elim_some]

theorem targetsₙ_of_none (d : Fin n → Multiset (@ForsPrice.View p.params)) {z : Address}
    (h : owner A z = none) : targetsₙ p A w H j d z = ∅ := by
  rw [targetsₙ, h, Option.elim_none]

/-- **The global target is the union of the local targets.** -/
theorem mem_targetsₙ_iff (hA : Function.Injective A)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) {z : Address} {y : DigestResponse} :
    y ∈ targetsₙ p A w H j d z ↔ ∃ u, y ∈ Staged.targets p (A u) (w u) H (j u) (d u) z := by
  constructor
  · intro hy
    cases ho : owner A z with
    | none => rw [targetsₙ_of_none d ho] at hy; exact absurd hy (Set.notMem_empty y)
    | some u => rw [targetsₙ_of_owner d ho] at hy; exact ⟨u, hy⟩
  · rintro ⟨u, hy⟩
    rw [targetsₙ_of_owner d (owner_of_mem_targets_staged p hA u (w u) H (j u) (d u) hy)]
    exact hy

/-- **The global event is the union of the local hits.** -/
theorem eventₙ_eq_iUnion {M : Type} (hA : Function.Injective A)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) :
    (eventₙ p A w H j d : Set (RomReg Address DigestResponse M)) =
      ⋃ u, localEvent p A w H j d u := by
  ext s
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨z, y, hr, hy⟩
    obtain ⟨u, hu⟩ := (mem_targetsₙ_iff hA d).mp hy
    exact ⟨u, z, y, hr, hu⟩
  · rintro ⟨u, z, y, hr, hu⟩
    exact ⟨z, y, hr, (mem_targetsₙ_iff hA d).mpr ⟨u, hu⟩⟩

/-- **A local hit is a global hit**: a local store agreeing with the global store on the cells
owned by `u` and in the local event of `u` puts the global store in the global event. -/
theorem mem_eventₙ_of_local {M M' : Type} (hA : Function.Injective A)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) (u : Fin n)
    {sl : RomReg Address DigestResponse M'} {s : RomReg Address DigestResponse M}
    (he : ∀ z, owner A z = some u → unionH sl z = unionH s z)
    (hl : sl ∈ localEvent p A w H j d u) : s ∈ eventₙ p A w H j d := by
  obtain ⟨z, y, hr, hy⟩ := hl
  have ho := owner_of_mem_targets_staged p hA u (w u) H (j u) (d u) hy
  exact ⟨z, y, (he z ho).symm.trans hr, by
    change y ∈ targetsₙ p A w H j d z
    rw [targetsₙ_of_owner d ho]
    exact hy⟩

/-- The scalar form of `mem_eventₙ_of_local` at the staged event. -/
theorem mem_eventₙ_of_event {M : Type} (hA : Function.Injective A)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) (u : Fin n)
    {sl : @Store p.params} {s : RomReg Address DigestResponse M}
    (he : ∀ z, owner A z = some u → unionH sl z = unionH s z)
    (hl : sl ∈ Staged.event p (A u) (w u) H (j u) (d u)) : s ∈ eventₙ p A w H j d :=
  mem_eventₙ_of_local hA d u he hl

/-! ## Global exemptions -/

/-- The owner of an installed, visited or static cell is its user. -/
theorem owner_of_exempt (hA : Function.Injective A) {u : Fin n} {z : Address}
    (hz : installed p (A u) (w u) (j u) z ∨ visited p (A u) (w u) (j u) z ∨
      staticAt p (A u) (w u) z) : owner A z = some u := by
  let _ := p.params
  rcases hz with hi | ⟨r, -, x, -, rfl⟩ | ht
  · obtain ⟨t, rfl⟩ := installed_cell p (A u) (w u) (j u) hi
    exact owner_cellOf p hA u (w u) t
  · exact owner_location p hA u (tab (w u)) _ _ _
  · exact owner_trialSet p hA u (w u) ht

/-- **No target at any user's installed, visited or static cell.** -/
theorem targetsₙ_empty (hA : Function.Injective A)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) {z : Address} {u : Fin n}
    (hz : installed p (A u) (w u) (j u) z ∨ visited p (A u) (w u) (j u) z ∨
      staticAt p (A u) (w u) z) : targetsₙ p A w H j d z = ∅ := by
  rw [targetsₙ_of_owner d (owner_of_exempt hA hz)]
  exact Staged.targets_empty p (A u) (w u) H (j u) (d u) z hz

/-! ## The density -/

/-- **The fresh fraction of every address** is at most the global rate. -/
theorem card_targetsₙ_div_le (d : Fin n → Multiset (@ForsPrice.View p.params)) (z : Address)
    {inst : DecidablePred (· ∈ targetsₙ p A w H j d z)} :
    ((Finset.univ.filter fun y ↦ y ∈ targetsₙ p A w H j d z).card : ℝ≥0∞) /
        Fintype.card DigestResponse ≤ rateₙ p d := by
  let _ := p.params
  cases ho : owner A z with
  | none =>
    have h0 : (Finset.univ.filter fun y ↦ y ∈ targetsₙ p A w H j d z) = ∅ :=
      Finset.filter_false_of_mem fun y _ ↦ by rw [targetsₙ_of_none d ho]; exact Set.notMem_empty y
    rw [h0, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
    exact zero_le
  | some u =>
    have he : (Finset.univ.filter fun y ↦ y ∈ targetsₙ p A w H j d z) =
        Finset.univ.filter fun y ↦ y ∈ Staged.targets p (A u) (w u) H (j u) (d u) z := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, targetsₙ_of_owner d ho]
    rw [he]
    refine (card_tgtH_div_le _ _ _ _ _ _ _ _ _ _ _ z).trans ?_
    rw [← price_eq_coverFraction]
    exact price_le_rateₙ p d u

/-! ## Monotonicity -/

theorem mem_targets_staged_mono {u : Fin n} {D D' : Multiset (@ForsPrice.View p.params)}
    (hd : D ≤ D') {z : Address} {y : DigestResponse}
    (hy : y ∈ Staged.targets p (A u) (w u) H (j u) D z) :
    y ∈ Staged.targets p (A u) (w u) H (j u) D' z := by
  let _ := p.params
  rcases hy with ((hs | hc) | he) | hl
  · exact .inl (.inl (.inl hs))
  · exact .inl (.inl (.inr ⟨hc.1, hc.2.1, covers_increase hd hc.2.2⟩))
  · exact .inl (.inr he)
  · exact .inr hl

theorem targetsₙ_mono {d d' : Fin n → Multiset (@ForsPrice.View p.params)}
    (hd : ∀ u, d u ≤ d' u) (z : Address) :
    targetsₙ p A w H j d z ⊆ targetsₙ p A w H j d' z := by
  intro y hy
  cases ho : owner A z with
  | none => rw [targetsₙ_of_none d ho] at hy; exact absurd hy (Set.notMem_empty y)
  | some u =>
    rw [targetsₙ_of_owner d ho] at hy
    rw [targetsₙ_of_owner d' ho]
    exact mem_targets_staged_mono (hd u) hy

theorem eventₙ_mono {M : Type} {d d' : Fin n → Multiset (@ForsPrice.View p.params)}
    (hd : ∀ u, d u ≤ d' u) :
    (eventₙ p A w H j d : Set (RomReg Address DigestResponse M)) ⊆ eventₙ p A w H j d' := by
  rintro s ⟨z, y, hr, hy⟩
  exact ⟨z, y, hr, targetsₙ_mono hd z hy⟩

/-- Growing exemptions shrink a staged target. -/
theorem mem_targets_staged_antitone {u : Fin n} {J J' : @Journal p.params}
    (hv : ∀ z, visited p (A u) (w u) J z → visited p (A u) (w u) J' z)
    (hi : ∀ z, installed p (A u) (w u) J z → installed p (A u) (w u) J' z)
    {D : Multiset (@ForsPrice.View p.params)} {z : Address} {y : DigestResponse}
    (hy : y ∈ Staged.targets p (A u) (w u) H J' D z) :
    y ∈ Staged.targets p (A u) (w u) H J D z := by
  let _ := p.params
  rcases hy with ((hs | hc) | he) | hl
  · exact .inl (.inl (.inl hs))
  · exact .inl (.inl (.inr ⟨hc.1, fun h ↦ hc.2.1 (hv z h), hc.2.2⟩))
  · exact .inl (.inr he)
  · exact .inr ⟨fun h ↦ hl.1 (hi z h), hl.2⟩

/-- **Growing journals shrink the event** on stores that agree off every user's exemptions. -/
theorem eventₙ_change {M : Type} (hA : Function.Injective A) {j' : Fin n → @Journal p.params}
    (hv : ∀ u z, visited p (A u) (w u) (j u) z → visited p (A u) (w u) (j' u) z)
    (hi : ∀ u z, installed p (A u) (w u) (j u) z → installed p (A u) (w u) (j' u) z)
    {x x' : RomReg Address DigestResponse M} {d : Fin n → Multiset (@ForsPrice.View p.params)}
    (he : ∀ z, (∀ u, ¬installed p (A u) (w u) (j' u) z ∧ ¬visited p (A u) (w u) (j' u) z ∧
      ¬staticAt p (A u) (w u) z) → unionH x' z = unionH x z)
    (hb : x' ∈ eventₙ p A w H j' d) : x ∈ eventₙ p A w H j d := by
  obtain ⟨z, y, hr, hy⟩ := hb
  change y ∈ targetsₙ p A w H j' d z at hy
  have hz : ∀ u, ¬installed p (A u) (w u) (j' u) z ∧ ¬visited p (A u) (w u) (j' u) z ∧
      ¬staticAt p (A u) (w u) z := fun u ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · rw [targetsₙ_empty (j := j') hA d (u := u) (by tauto)] at hy
      exact Set.notMem_empty y hy
  obtain ⟨u, hu⟩ := (mem_targetsₙ_iff (j := j') hA d).mp hy
  exact ⟨z, y, (he z hz).symm.trans hr, (mem_targetsₙ_iff hA d).mpr
    ⟨u, mem_targets_staged_antitone (hv u) (hi u) hu⟩⟩

/-- **One page of one user**: pushing a page to the journal of `u` shrinks the global event on
stores agreeing off the page's batch and scan cells and off every static trial. Foreign journals
are unchanged. -/
theorem eventₙ_push {M : Type} (hA : Function.Injective A) (u : Fin n) (r : @Page p.params)
    {x x' : RomReg Address DigestResponse M} {d : Fin n → Multiset (@ForsPrice.View p.params)}
    (he : letI := p.params
      ∀ z, (∀ t : Act, issued r.batch t.val → z ≠ cellOf (A u) (w u) t) →
        (∀ c ∈ r.scan, z ≠ location (parameter p (A u) (w u)) (data p (A u) (w u)) r.msg c.1) →
        (∀ v, ¬staticAt p (A v) (w v) z) → unionH x' z = unionH x z)
    (hb : letI := p.params; x' ∈ eventₙ p A w H (Function.update j u ((j u).push r)) d) :
    x ∈ eventₙ p A w H j d := by
  let _ := p.params
  refine eventₙ_change hA (j' := Function.update j u ((j u).push r)) ?_ ?_ ?_ hb
  · intro v z hz
    by_cases hv : v = u
    · subst hv
      rw [Function.update_self]
      obtain ⟨s, hs, hz⟩ := hz
      exact ⟨s, List.mem_cons_of_mem _ hs, hz⟩
    · rwa [Function.update_of_ne hv]
  · intro v z hz
    by_cases hv : v = u
    · subst hv
      rw [Function.update_self]
      obtain ⟨g, hg, hz⟩ := hz
      exact ⟨g, List.mem_cons_of_mem _ hg, hz⟩
    · rwa [Function.update_of_ne hv]
  · intro z hz
    have hu := hz u
    rw [Function.update_self] at hu
    exact he z (fun t ht e ↦ hu.1 ⟨r.batch, List.mem_cons_self .., t, ht, e⟩)
      (fun c hc e ↦ hu.2.1 ⟨r, List.mem_cons_self .., c, hc, e⟩) fun v ↦ (hz v).2.2

end leanSphincs.QuantumGame.Multi.Shared

end
