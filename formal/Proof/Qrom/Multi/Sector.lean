module

public import Proof.Qrom.Multi.Commit
public import Proof.Quantum.StaticWave.SectorPlay

@[expose] public section

/-!
# One global trial sector for all users

The decompressed basis of the empty comparison game is split by the values of the shared `H` on
the global static trials `trials p A w` (`Sector.secPartition`), once for all users.

* **Store-generic sector facts.** For any record label `S` and memory `M` of the recorded
  hardwired runtime: a port of zero `sectorCharge T` is off the sector (`off_sector`); a program of
  a cell outside `T` has zero charge (`sectorCharge_programH`). A window-clear test (`clearAt`) at
  a location map missing `T` is a sector invariant (`clearAt_secInvariant`). Every structural
  cell of any user (`cell_notMem_trials`, `cellOf_notMem_trials`) and every digest location
  (`clearAt_location_secInvariant`, `clearKey_secInvariant`) misses the global trials, so setup and issues only program
  graph cells and clear windows do not meet `T`. The single-key `Staged.clear` is the instance
  `clearAt` at the scalar store (`clear_eq_clearAt`).
* **Split at the start** (`weight_start`, `split_start`): after a setup of zero sector charge,
  each sector has weight at most `1/card (↥T → DigestResponse)`, and any functional additive over
  the sector partition (`Cut.pruned_partition` provides this for the pruned game) splits into the
  played sectors.
* **Integration** (`integrate_sectors`, `integrate_committed`): if every committed sector's root
  win is at most `e` times its root weight, the total is at most `e² + n · commitment`. The
  committed predicate is that of *all* users, and the static failure is paid once, outside the
  squared event bound. `integrate_global` states this at the global recorded store with labels
  `Fin n × Coord` and memories `Fin n → Selector.Memory`.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom Qrom.Graph Qrom.Assembly Qrom.Assembly.Coordinates
  Qrom.Assembly.Staged Security.GraphView _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly
open scoped ENNReal Classical

/-! ## Store-generic sector facts -/

section store

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]

variable (S M) in
/-- **The sector charge** of the global trials `T`: one at a program of an `h` cell in `T`. -/
noncomputable def sectorCharge (T : Finset Address) :
    (recHwSpec DigestResponse Address S M).Port → ℕ
  | .inl (.inr (.programH z _)) => if z ∈ T then 1 else 0
  | _ => 0

theorem off_sector (T : Finset Address) (i : (recHwSpec DigestResponse Address S M).Port)
    (hi : sectorCharge S M T i = 0) : Sector.OffSector (Finset S × M) T i := by
  rcases i with ((i|c)|r)
  · trivial
  · cases c <;> first | trivial | simpa [Sector.OffSector, Sector.ProgOff, sectorCharge] using hi
  · trivial

/-- A program of a cell outside the trials has zero sector charge. -/
theorem sectorCharge_programH {T : Finset Address} {z : Address} (hz : z ∉ T)
    (v : DigestResponse) :
    sectorCharge S M T (.inl (.inr (.programH z v))) = 0 := by
  simp [sectorCharge, hz]

variable (S M) in
/-- **The clear test** of a window of `L` consecutive bases of the location map `loc`, on any
recorded hardwired store: no compressed and no hardwired `h` cell in the window. -/
def clearAt (B : QReg) (loc : Base → Address) (L : ℕ) (w : Word) :
    Set (B × HwReg DigestResponse Address (Finset S × M)) :=
  {a | ∃ z ∈ window loc (base w) L, (a.2.1.1 z).isSome ∨ (a.2.2.1.1 z).isSome}ᶜ

/-- **A clear test at locations off the trials is a sector invariant.** -/
theorem clearAt_secInvariant {T : Finset Address} {loc : Base → Address} (hT : ∀ b, loc b ∉ T)
    (B : QReg) (L : ℕ) (w : Word) : Sector.SecInvariant T (clearAt S M B loc L w) := by
  intro x y h
  obtain ⟨-, hd, -, hh⟩ := h
  unfold clearAt
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hh]
  refine not_congr (exists_congr fun z ↦ and_congr_right fun hz ↦ ?_)
  obtain ⟨i, _, rfl⟩ := Diagonal.mem_window.mp hz
  rw [hd _ (hT _)]

end store

/-- The single-key clear test is the store-generic one at the scalar store. -/
theorem clear_eq_clearAt [Params] (P' : PublicParameter) (d : PublicData) (L : ℕ) (B : QReg)
    (m : Req) (w : Word) :
    clear P' d L B m w = clearAt Coord Selector.Memory B (location P' d m) L w :=
  rfl

/-! ## The global trials miss all programmed cells and windows -/

section trials

variable {p : Profile} {n : ℕ} {A : Fin n → Word} {w : Fin n → @Staged.World p.params}

/-- **No structural cell is a trial**, for any public parameter and secrets. -/
theorem cell_notMem_trials (P' : @PublicParameter p.params)
    (ots : @Layer p.params → @TreeIndex p.params → @LeafIndex p.params →
      @ChainIndex p.params → @Digest p.params)
    (fts : @ForsSecrets p.params) (sur : Fin (@maxLayerHeight p.params) → @Digest p.params)
    (s : @Qrom.Graph.Act p.params) (v : @Qrom.Graph.Act p.params → DigestResponse) :
    letI := p.params
    Qrom.Graph.cell P' ots fts sur s v ∉ trials p A w := by
  let _ := p.params
  intro ht
  have hl := trials_length ht
  change ((Qrom.Graph.input P' ots fts sur s v).length : ZMod 689) = 62 at hl
  obtain ⟨k, hk, hlen⟩ := Qrom.Graph.length_input P' ots fts sur s v
  rw [hlen] at hl
  have hv := congrArg ZMod.val hl
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_ofNat_of_lt (by norm_num)] at hv
  omega

/-- **No honest cell of any user is a trial**, whatever the value assignment. -/
theorem cellOf_notMem_trials (P : Word) (v : @Staged.World p.params) (s : @Qrom.Graph.Act p.params) :
    letI := p.params
    cellOf P v s ∉ trials p A w := by
  let _ := p.params
  rw [cellOf, tableOf_eq]
  exact cell_notMem_trials _ _ _ _ s _

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]

/-- **Every digest clear test is a global sector invariant**, for every user, root and message. -/
theorem clearAt_location_secInvariant (P' : @PublicParameter p.params)
    (d : @PublicData p.params) (m : Req) (B : QReg) (L : ℕ) (u : Word) :
    letI := p.params
    Sector.SecInvariant (trials p A w) (clearAt S M B (location P' d m) L u) :=
  clearAt_secInvariant (fun b ↦ location_notMem_trials P' d m b) B L u

/-- **The clear test of the key `(u, m)`** on a recorded store: the window of user `u`'s digest
locations at message `m`, under that user's public parameter and data. -/
noncomputable def clearKey (p : Profile) {n : ℕ} (A : Fin n → Word) (w : Fin n → @Staged.World p.params)
    (S M : Type) (L : ℕ) (B : QReg) (k : Fin n × Req) (u : Word) :
    Set (B × HwReg DigestResponse Address (Finset S × M)) :=
  letI := p.params
  clearAt S M B (location (par p (A k.1) (tab (w k.1))) (data p (A k.1) (w k.1)) k.2) L u

/-- **Every key's clear test is a global sector invariant.** -/
theorem clearKey_secInvariant (L : ℕ) (B : QReg) (k : Fin n × Req) (u : Word) :
    Sector.SecInvariant (trials p A w) (clearKey p A w S M L B k u) :=
  clearAt_location_secInvariant _ _ _ B L u

end trials

/-! ## Splitting at the start -/

section split

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) (T : Finset Address)
  (pre : QComp (recHwSpec DigestResponse Address S M) U U Unit)
  (hp : IFreeM.IsChargeBound pre (portCharge (sectorCharge S M T)) 0)

include hp in
/-- **Each global sector has weight at most `1/card (↥T → DigestResponse)`** after a setup that
programs no trial. -/
theorem weight_start (i : ↥T → DigestResponse) :
    Cut.wt (Sector.cut T (Sector.extendFn T i) (Sector.start m₀ pre)) ≤
      (Fintype.card (↥T → DigestResponse) : ℝ≥0∞)⁻¹ :=
  Sector.weight_start m₀ T (sectorCharge S M T) (off_sector T) pre hp i

include hp in
/-- **The global sector split at the start**, for any functional additive over the sector
partition. -/
theorem split_start
    (play : SubState (U × (runtimeR (X := DigestResponse) (Z := Address) m₀).D) → ℝ≥0∞)
    (hpart : ∀ ρ, play ((Sector.secPartition (Finset S × M) T).cut (A := U) none ρ) =
      ∑' i, play ((Sector.secPartition (Finset S × M) T).cut (A := U) (some i) ρ)) :
    play (Sector.start m₀ pre) =
      ∑' i, play (Sector.cut T (Sector.extendFn T i) (Sector.start m₀ pre)) := by
  exact (congrArg play
    (Sector.total_start m₀ T (sectorCharge S M T) (off_sector T) pre hp)).symm.trans (hpart _)

end split

/-! ## Integration over the sectors -/

section integrate

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  {B : Type} [Fintype B] [DecidableEq B]

/-- **Integration over the sectors of any trial set**: weighted root bounds on the good sectors
and the mean static failure `c` give `e² + c`. -/
theorem integrate_sectors (T : Finset Address)
    (play : SubState (B × HwReg DigestResponse Address (Finset S × M)) → ℝ≥0∞)
    (hle : ∀ ρ, play ρ ≤ Cut.wt ρ) (ρ₀ : SubState (B × HwReg DigestResponse Address (Finset S × M)))
    (hsplit : play ρ₀ = ∑' i, play (Sector.cut T (Sector.extendFn T i) ρ₀))
    (hw : ∀ i : ↥T → DigestResponse, Cut.wt (Sector.cut T (Sector.extendFn T i) ρ₀) ≤
      (Fintype.card (↥T → DigestResponse) : ℝ≥0∞)⁻¹)
    (good : Qrom.Digests → Prop) {c : ℝ≥0∞}
    (hc : avg (fun i : ↥T → DigestResponse ↦ flag (¬good (Sector.extendFn T i))) ≤ c) (e : ℝ≥0∞)
    (h : ∀ H, good H →
      play (Sector.cut T H ρ₀) ^ (2⁻¹ : ℝ) ≤ e * Cut.wt (Sector.cut T H ρ₀) ^ (2⁻¹ : ℝ)) :
    play ρ₀ ≤ e ^ 2 + c := by
  rw [hsplit]
  exact sum_weighted hw (fun _ ↦ hle _) (fun i hi ↦ h _ hi) hc

variable {p : Profile} {n : ℕ} {A : Fin n → Word} {w : Fin n → @Staged.World p.params}
  (m₀ : Finset S × M) (pre : QComp (recHwSpec DigestResponse Address S M) U U Unit)

/-- **All users committed, integrated at the start**: one global sector split after a setup that
programs no trial. If every sector committed for all users has root win at most `e` times its
root weight, the total win is at most `e² + n · commitment`. -/
theorem integrate_committed
    (hp : IFreeM.IsChargeBound pre (portCharge (sectorCharge S M (trials p A w))) 0)
    (play : SubState (U × (runtimeR (X := DigestResponse) (Z := Address) m₀).D) → ℝ≥0∞)
    (hle : ∀ ρ, play ρ ≤ Cut.wt ρ)
    (hpart : ∀ ρ, play ((Sector.secPartition (Finset S × M) (trials p A w)).cut (A := U) none ρ) =
      ∑' i, play ((Sector.secPartition (Finset S × M) (trials p A w)).cut (A := U) (some i) ρ))
    (e : ℝ≥0∞)
    (h : ∀ H, Committed p A w H →
      let ρ := Sector.cut (trials p A w) H (Sector.start m₀ pre)
      play ρ ^ (2⁻¹ : ℝ) ≤ e * Cut.wt ρ ^ (2⁻¹ : ℝ)) :
    play (Sector.start m₀ pre) ≤ e ^ 2 + n * Parallel.commitment p :=
  integrate_sectors (trials p A w) play hle (Sector.start m₀ pre)
    (split_start m₀ (trials p A w) pre hp play hpart) (weight_start m₀ (trials p A w) pre hp)
    (Committed p A w) (committed_mean_all _ fun f z ↦ Sector.extendFn_of_mem f z.2) e h

end integrate

section global

variable [Params]

/-- Decidable equality of the global record label set and memories. -/
noncomputable local instance globalDec (n : ℕ) :
    DecidableEq (Finset (Fin n × Coord) × (Fin n → Selector.Memory)) :=
  let _ : DecidableEq Coord := inferInstance
  let _ : DecidableEq Selector.Memory := inferInstance
  inferInstance

end global

attribute [local instance] globalDec

/-- **The global recorded store**: one record label set over tagged coordinates
`Fin n × Coord` and one selector memory per user. The sector integration applies verbatim. -/
theorem integrate_global {p : Profile} {n : ℕ} {A : Fin n → Word}
    {w : Fin n → @Staged.World p.params}
    (m₀ : letI := p.params; Finset (Fin n × Coord) × (Fin n → Selector.Memory))
    (pre : letI := p.params;
      QComp (recHwSpec DigestResponse Address (Fin n × Coord) (Fin n → Selector.Memory)) U U Unit)
    (hp : letI := p.params;
      IFreeM.IsChargeBound pre (portCharge (sectorCharge _ _ (trials p A w))) 0)
    (play : letI := p.params;
      SubState (U × (runtimeR (X := DigestResponse) (Z := Address) m₀).D) → ℝ≥0∞)
    (hle : letI := p.params; ∀ ρ, play ρ ≤ Cut.wt ρ)
    (hpart : letI := p.params; ∀ ρ, play ((Sector.secPartition _ (trials p A w)).cut (A := U) none ρ) =
      ∑' i, play ((Sector.secPartition _ (trials p A w)).cut (A := U) (some i) ρ))
    (e : ℝ≥0∞)
    (h : letI := p.params; ∀ H, Committed p A w H →
      let ρ := Sector.cut (trials p A w) H (Sector.start m₀ pre)
      play ρ ^ (2⁻¹ : ℝ) ≤ e * Cut.wt ρ ^ (2⁻¹ : ℝ)) :
    letI := p.params
    play (Sector.start m₀ pre) ≤ e ^ 2 + n * Parallel.commitment p :=
  let _ := p.params
  integrate_committed m₀ pre hp play hle hpart e h



end leanSphincs.QuantumGame.Multi.Shared

end
