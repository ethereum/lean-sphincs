module

public import Proof.Qrom.Multi.BookBase
public import Proof.Qrom.Multi.Deploy
public import Proof.Qrom.Assembly.EntryReserve

@[expose] public section

/-!
# The book of `n` users at the committed sector start

The start of a sector `H` is the global entry state (every user's setup, `entryAt`) cut to the
global trial sector (`startₙ`). From the entry support (`entryAt_supp`: empty databases, hardware
`initWₙ`) and the sector projection (which keeps the hardware and every database cell off the
trials), the start is supported on stores whose recorded cells all lie in the global trial set and
whose hardware is `initWₙ` (`startₙ_supp`). Then

* `stableₙ_start`, `valid_startₙ`: the empty journals, empty log and empty memo are valid: global
  hardware with every journal empty (`hardwareₙ_start`), no decompressed `⊥` after the setups, the
  fixed trial sector and no page yet;
* `bank_startₙ`: the bank vanishes **for every completion**, also for predicted disclosures: a
  hardwired cell is installed by its owner's setup batch and a recorded cell is a static trial of
  its owner; both have empty target (`targetsₙ_empty`). This uses the actual sector support, not
  `NoBotDb`.

Both hold at every residual capacity and for both forecasts.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Matrix Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge Qrom.Assembly Qrom.Assembly.Staged
  Qrom.Assembly.Deploy Coordinates StaticWave.Cut
open scoped ENNReal Kronecker

/-- The product instance is not found by search (each factor is). -/
noncomputable local instance gmemDecStart [Params] {n : ℕ} :
    DecidableEq (GMem n Coord Selector.Memory) :=
  let _ : DecidableEq Coord := inferInstance
  let _ : DecidableEq Selector.Memory := inferInstance
  inferInstance

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (v : @Worldₙ p.params n) (H : Address → DigestResponse)

/-- **The committed sector start**: the global entry state cut to the sector `H` of the global
trial set. -/
noncomputable def startₙ : SubState (U × BookD p n) :=
  letI := p.params
  Sector.cut (trials p A (restrict v)) H (entryAt p A v)

variable {p A v}

/-- **The start support**: every recorded cell is a trial, the hardware is `initWₙ`. -/
theorem startₙ_supp (hA : Function.Injective A) :
    letI := p.params
    Trial.Supp {s : @Storeₙ p.params n | (∀ z ∉ trials p A (restrict v), s.1.1 z = none) ∧
      s.2.1 = initWₙ p A (restrict v)} (startₙ p A v H).matrix := by
  let _ := p.params
  have hh := Cut.support_of_mass (q := Prod.snd)
    (F := {s : Storeₙ n | s.1 = emptyDb ∧ s.2.1 = initWₙ p A (restrict v)})
    (entryAt p A v).posSemidef (entryAt_supp p A v hA)
  refine Cut.support_conj (L := (1 : Matrix U U ℂ) ⊗ₖ
    Sector.secProj (GMem n Coord Selector.Memory) (trials p A (restrict v)) H) hh ?_
  intro a b hab hb
  have ho := (Sector.keepsOff_secProj (trials p A (restrict v)) H a b hab).2
  exact ⟨fun z hz ↦ (ho.1 z hz).trans (by rw [hb.1]; rfl),
    (congrArg Prod.fst ho.2.2).trans hb.2⟩

/-- **The start is stable** for the empty journals. -/
theorem stableₙ_start (hA : Function.Injective A) :
    letI := p.params
    Stableₙ p A (restrict v) H (fun _ ↦ @Journal.start p.params) (startₙ p A v H) := by
  let _ := p.params
  constructor
  · refine (startₙ_supp H hA).mono ?_
    intro s hs
    change Hardwareₙ p A (restrict v) (fun _ ↦ Journal.start) s.2.1
    rw [hs.2]
    exact hardwareₙ_start hA
  · unfold Trial.DSupp Trial.Supp Trial.dec
    rw [MatrixMap.amplifyLeft_conj]
    exact TotalDB.decNoBot_ecut (Sector.secSet _ (trials p A (restrict v)) H) (ρ := entryAt p A v)
      (TotalDB.runtimeR_run₂_post_decNoBot (emptyₙ n) (setupPrefix p A v) ()
        (ρ := (SubState.basis () : SubState U).prod (oracleₙ n).init)
        (TotalDB.decNoBot_init (emptyₙ n) (SubState.basis () : SubState U).matrix))
  · let E := Sector.secSet (GMem n Coord Selector.Memory) (trials p A (restrict v)) H
    let N := (1 : Matrix U U ℂ) ⊗ₖ diagonal (fun s : Storeₙ n ↦ if s ∈ E then (1 : ℂ) else 0)
    let C := (1 : Matrix U U ℂ) ⊗ₖ
      compressReg DigestResponse Address (GMem n Coord Selector.Memory)
    have he : (1 : Matrix U U ℂ) ⊗ₖ hwDecProj E = C * N * C := by
      unfold C N
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
      rfl
    have hc : C * C = 1 := one_kron_compressReg_mul_self
    unfold Trial.DSupp Trial.Supp Trial.dec startₙ Sector.cut
    rw [MatrixMap.amplifyLeft_conj, Sector.ecut_matrix, he, TotalDB.conj_conj,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.one_mul, ← TotalDB.conj_conj]
    refine (querySupportedOn_univ Prod.snd (MatrixMap.conj C (entryAt p A v).matrix)).conj ?_
    intro a b h _
    by_contra hn
    unfold N at h
    rw [one_kron_diagonal_snd, diagonal_apply] at h
    simp [show a.2 ∉ E from hn] at h
  · intro u r hr
    simp [Journal.start] at hr

/-- **The start is valid**: empty journals, empty log, empty memo, any residual capacity. -/
theorem valid_startₙ (hA : Function.Injective A) {Q : Type} (cap : Q → ℕ) :
    letI := p.params
    validₙ p A (restrict v) H (fun _ ↦ @Journal.start p.params) ([], fun _ ↦ none) cap
      (startₙ p A v H) :=
  let _ := p.params
  ⟨fitsₙ_start, stableₙ_start H hA⟩

/-- **No start event at any completion**: a stored cell of the start state has empty global
target, whatever the completed disclosures. -/
theorem startₙ_event (hA : Function.Injective A)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) (a : U × @Storeₙ p.params n)
    (ha : (startₙ p A v H).matrix a a ≠ 0) :
    letI := p.params
    a.2 ∉ eventₙ p A (restrict v) H (fun _ ↦ @Journal.start p.params) d := by
  let _ := p.params
  rintro ⟨z, y, hz, hy⟩
  have hh := (startₙ_supp H hA a a ha).1
  change y ∈ targetsₙ p A (restrict v) H (fun _ ↦ Journal.start) d z at hy
  have hw := (hardwareₙ_start (p := p) (A := A) (w := restrict v) hA).off z
  have hex : ∃ u, installed p (A u) (restrict v u) Journal.start z ∨
      visited p (A u) (restrict v u) Journal.start z ∨ staticAt p (A u) (restrict v u) z := by
    by_cases hi : installedₙ p A (restrict v) (fun _ ↦ Journal.start) z
    · obtain ⟨u, hu⟩ := hi
      exact ⟨u, .inl hu⟩
    · by_cases ht : z ∈ trials p A (restrict v)
      · obtain ⟨u, hu⟩ := mem_trials.mp ht
        exact ⟨u, .inr (.inr hu)⟩
      · rw [unionH_apply, hh.2, hw hi, hh.1 z ht] at hz
        cases hz
  obtain ⟨u, hu⟩ := hex
  rw [targetsₙ_empty hA d hu] at hy
  exact hy

/-- **The bank vanishes at the start**, for every forecast and every residual capacity. -/
theorem bank_startₙ (hA : Function.Injective A) {Q : Type}
    (T : Tapes n (@ForsPrice.View p.params)) (res : (Q → ℕ) → T.Res) (cap : Q → ℕ) :
    letI := p.params
    (bookOf p A (restrict v) H T res).bank (fun _ ↦ @Journal.start p.params) cap
      (startₙ p A v H) = 0 := by
  let _ := p.params
  rw [bookOf_bank]
  refine le_antisymm ?_ zero_le
  refine (Tapes.expect_mono (Ψ := fun _ ↦ 0) fun d ↦ ?_).trans_eq (Tapes.expect_const 0)
  rw [evₙ_eq]
  exact (mass_off _ _ fun a ha ↦ startₙ_event H hA d a ha).le

end leanSphincs.QuantumGame.Multi.Shared

end
