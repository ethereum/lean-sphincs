module

public import Proof.Qrom.Multi.BookTrajectoryLift
public import Proof.Qrom.Multi.Stable
public import Proof.Qrom.Multi.Registry
public import Proof.Qrom.Multi.SectorCharge
public import Proof.Qrom.Assembly.TrialFinal
public import Proof.Qrom.Assembly.CommitReadPage

@[expose] public section

/-!
# The stable book through the continuation of one user's request

A request of user `u` on the page `r` extends the journal vector `j` to `j'` (`ExtensionAt`):
`u` gains `r`, every other journal keeps its pages. This covers a first request
(`extensionAt_pushAt`) and a repeat on a recorded page (`extensionAt_self`).

* `tail_freeₙ`: the lifted continuation `tailRunₙ` has zero global sector charge at every set of
  cells the installation avoids (trials of every user: `avoids_trials`; digest cells of every
  page: `avoids_cellsOfₙ`), since installed inputs have length `40 + 18 k`.
* Digest cells are never installed by any user (`installed_ne_cell`), so a global hardware
  invariant frees every page cell from the hardwired register (`wfreeM_of_hardwareₙ`) and the
  decompressed report `RepM` agrees with the database report (`dsupp_repM_iff_drepM`).
* `stable_tailₙ`: from a stable book at `j`, the post-state of the continuation on the scanned
  substate (any response) is stable at `j'`, given the hardware of `j'` there.
* `moved_hardwareₙ`, `moved_eventₙ`: a label moved by the page's stamp (`Movedₙ`) moves the
  global hardware from `j` to `j'` and keeps the event of `j'` (off the stamped cells, all of
  them installed at `j'`).
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  Qrom.Assembly Qrom.Assembly.Trial Qrom.Assembly.Coordinates Qrom.Assembly.Staged
  Qrom.Assembly.Deploy Qrom.Assembly.CommitRead
open scoped ENNReal

/-- The product instance is not found by search (each factor is). -/
noncomputable local instance gmemDecFinal [Params] {n : ℕ} :
    DecidableEq (GMem n Coord Selector.Memory) :=
  let _ : DecidableEq Coord := inferInstance
  let _ : DecidableEq Selector.Memory := inferInstance
  inferInstance

/-! ## Extensions of a journal vector -/

section extension

variable [Params] {n : ℕ}

/-- **A request of `u` on the page `r`**: `u` gains `r`, every journal keeps its pages. -/
def ExtensionAt (j j' : Fin n → Journal) (u : Fin n) (r : Page) : Prop :=
  ∀ v x, x ∈ (j' v).pages ↔ (v = u ∧ x = r) ∨ x ∈ (j v).pages

theorem extensionAt_pushAt (j : Fin n → Journal) (u : Fin n) (r : Page) :
    ExtensionAt j (pushAt j u r) u r :=
  fun _ _ ↦ mem_pushAt_pages

/-- A repeat on a recorded page keeps the journals. -/
theorem extensionAt_self {j : Fin n → Journal} {u : Fin n} {r : Page} (hr : r ∈ (j u).pages) :
    ExtensionAt j j u r := by
  intro v x
  refine ⟨.inr, ?_⟩
  rintro (⟨rfl, rfl⟩ | h)
  · exact hr
  · exact h

variable {j j' : Fin n → Journal} {u : Fin n} {r : Page}

theorem ExtensionAt.batches_self (hx : ExtensionAt j j' u r) :
    ∀ b, b ∈ (j' u).batches ↔ b = r.batch ∨ b ∈ (j u).batches := by
  intro b
  simp only [Journal.batches, List.mem_append, List.mem_map, hx u, true_and]
  constructor
  · rintro (⟨x, rfl | hx, rfl⟩ | h)
    · exact .inl rfl
    · exact .inr (.inl ⟨x, hx, rfl⟩)
    · exact .inr (.inr h)
  · rintro (rfl | ⟨x, hx, rfl⟩ | h)
    · exact .inl ⟨r, .inl rfl, rfl⟩
    · exact .inl ⟨x, .inr hx, rfl⟩
    · exact .inr h

theorem ExtensionAt.batches_ne (hx : ExtensionAt j j' u r) :
    ∀ v ≠ u, ∀ b, b ∈ (j' v).batches ↔ b ∈ (j v).batches := by
  intro v hv b
  simp only [Journal.batches, List.mem_append, List.mem_map, hx v, hv, false_and, false_or]

end extension

/-! ## Cells the installation avoids -/

section avoid

variable (p : Profile)

theorem cell_fst (P' : @PublicParameter p.params) (d' : @PublicData p.params) (m : Req) (b : Base) :
    letI := p.params
    (cell P' d' (decMessage m) b).1 = ((132 : ℕ) : ZMod 689) := by
  let _ := p.params
  change ((digestInput P' d' (decMessage m) b).val.length : ZMod 689) = _
  congr 1
  exact location_len P' d' m b

/-- **The digest cells of any page avoid the installation.** -/
theorem avoids_cellsOfₙ (P' : @PublicParameter p.params) (d' : @PublicData p.params) (m : Req)
    (tr : List (Base × HashOutput)) :
    letI := p.params
    AvoidsInstall (cellsOf P' d' (decMessage m) tr) := by
  let _ := p.params
  intro z hz k hk heq
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  rw [cell_fst] at heq
  exact ne_inst_length (n := 132) (by norm_num) hk (by omega) heq

/-- **The global trials avoid the installation.** -/
theorem avoids_trials {n : ℕ} (A : Fin n → Word) (w : Fin n → @Staged.World p.params) :
    letI := p.params
    AvoidsInstall (trials p A w) := by
  let _ := p.params
  intro z hz k hk heq
  rw [trials_length hz] at heq
  exact ne_inst_length (n := 62) (by norm_num) hk (by omega) heq

/-- **No user installs a digest cell.** -/
theorem installed_ne_digest (P : Word) (w : @Staged.World p.params) (J : @Journal p.params)
    {z : Address} (hz : installed p P w J z) (P' : @PublicParameter p.params)
    (d' : @PublicData p.params) (m : Req) (b : Base) :
    letI := p.params
    z ≠ cell P' d' (decMessage m) b := by
  let _ := p.params
  obtain ⟨t, rfl⟩ := installed_cell p P w J hz
  intro heq
  have h1 := congrArg Prod.fst heq
  rw [cell_fst] at h1
  obtain ⟨k, hk, hlen⟩ := Qrom.Graph.length_input
    (Qrom.Graph.parT (Qrom.Graph.shakeOf P (tab w)) (decSeed zeros))
    (Qrom.Graph.otsT (Qrom.Graph.shakeOf P (tab w)) (decSeed zeros))
    (Qrom.Graph.ftsT (Qrom.Graph.shakeOf P (tab w)) (decSeed zeros))
    (Qrom.Graph.surT (Qrom.Graph.shakeOf P (tab w)) (decSeed zeros)) t (rows w)
  have h2 : (cellOf P w t).1 = ((40 + 18 * k : ℕ) : ZMod 689) := by rw [← hlen]; rfl
  exact ne_inst_length (n := 132) (by norm_num) hk (by omega) (h1.symm.trans h2)

end avoid

/-! ## Pages read from the database -/

section pages

variable [Params] (P' : PublicParameter) (d' : PublicData) (msg : Message)

/-- The page of a transcript, read from the `h` database only, on any record memory. -/
def DRepM {N : Type} (tr : List (Base × HashOutput)) : Set (HwReg DigestResponse Address N) :=
  {s | DRepEvent P' d' msg tr s.1}

noncomputable instance {N : Type} (tr : List (Base × HashOutput)) :
    DecidablePred (· ∈ DRepM (N := N) P' d' msg tr) := Classical.decPred _

/-- The cells of the page are not hardwired, on any record memory. -/
def WFreeM {N : Type} (tr : List (Base × HashOutput)) : Set (HwReg DigestResponse Address N) :=
  {s | ∀ q ∈ tr, s.2.1.1 (cell P' d' msg q.1) = none}

theorem repM_inter_wfreeM {N : Type} (tr : List (Base × HashOutput)) :
    RepM (N := N) P' d' msg tr ∩ WFreeM P' d' msg tr = DRepM P' d' msg tr ∩ WFreeM P' d' msg tr := by
  ext s
  refine ⟨fun ⟨h, hw⟩ ↦ ⟨fun q hq ↦ ?_, hw⟩, fun ⟨h, hw⟩ ↦ ⟨fun q hq ↦ ?_, hw⟩⟩
  · have e := h q hq
    change Qrom.Graph.out (((s.2.1.1 _).or (s.1.1 _)).getD 0) = q.2 at e
    rwa [hw q hq, Option.none_or] at e
  · change Qrom.Graph.out (((s.2.1.1 _).or (s.1.1 _)).getD 0) = q.2
    rw [hw q hq, Option.none_or]
    exact h q hq

variable {N : Type} [Fintype N] [DecidableEq N] {B : Type} [Fintype B] [DecidableEq B]

/-- **`RepM` and `DRepM` agree on substates whose page cells are not hardwired.** -/
theorem dsupp_repM_iff_drepM (tr : List (Base × HashOutput))
    {ρ : Matrix (B × HwReg DigestResponse Address N) (B × HwReg DigestResponse Address N) ℂ}
    (hW : Supp (WFreeM P' d' msg tr) ρ) :
    DSupp (RepM P' d' msg tr) ρ ↔ DSupp (DRepM P' d' msg tr) ρ := by
  have hW' : DSupp (WFreeM P' d' msg tr) ρ :=
    (dsupp_iff_supp (fun s s' h hs q hq ↦ by rw [← h]; exact hs q hq) ρ).mpr hW
  constructor
  · intro h
    have h2 := dsupp_inter_iff.mpr ⟨h, hW'⟩
    rw [repM_inter_wfreeM] at h2
    exact (dsupp_inter_iff.mp h2).1
  · intro h
    have h2 := dsupp_inter_iff.mpr ⟨h, hW'⟩
    rw [← repM_inter_wfreeM] at h2
    exact (dsupp_inter_iff.mp h2).1

end pages

/-! ## The continuation -/

section tail

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : @Worldₙ p.params n) (u : Fin n)
  {B E : QReg} (e : B ≃ U × E)

/-- **The lifted continuation has zero sector charge on any cells the installation avoids.** -/
theorem tail_freeₙ (tr : List (Base × HashOutput)) (T : Finset Address) (hT : AvoidsInstall T) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (liftU u (tailProg p A w u e tr)))
      (portCharge (sectorCharge (Coordₙ n) (Fin n → Selector.Memory) T)) 0 := by
  let _ := p.params
  exact Multi.isChargeBound_realizeT_liftT u _ (sectorCharge_recPort T u) w
    (tail_free p (A u) (restrict w u) e tr T hT)

/-- **The continuation keeps every decompressed support on cells the installation avoids.** -/
theorem dsupp_tailRunₙ {G : Set (@Storeₙ p.params n)} [DecidablePred (· ∈ G)] {T : Finset Address}
    {F : DbReg DigestResponse Address → Prop} (hF : Sector.OnA T F) (hG : ∀ s, s ∈ G ↔ F s.1)
    (hT : AvoidsInstall T) (tr : List (Base × HashOutput)) (a : Resp)
    {ρ : SubState (B × (@oracleₙ p.params n).D)} (hρ : DSupp G ρ.matrix) :
    DSupp G ((tailRunₙ p A w u e tr).post ρ a).matrix := by
  let _ := p.params
  exact dsupp_run_charge_zero (emptyₙ n) G hF hG _ (off_sector T) _
    (tail_freeₙ p A w u e tr T hT) a hρ

/-- **No decompressed `⊥` survives the continuation.** -/
theorem total_tailRunₙ (tr : List (Base × HashOutput)) (a : Resp)
    {ρ : SubState (B × (@oracleₙ p.params n).D)}
    (hρ : letI := p.params; DSupp {s | NoBotDb s.1} ρ.matrix) :
    letI := p.params
    DSupp {s | NoBotDb s.1} ((tailRunₙ p A w u e tr).post ρ a).matrix := by
  let _ := p.params
  exact (dsupp_noBot_iff _).mpr (TotalDB.runtimeR_run₂_post_decNoBot (emptyₙ n) _ a
    ((dsupp_noBot_iff _).mp hρ))

variable {p A}

/-- **The global hardware frees every digest cell** of every page. -/
theorem wfreeM_of_hardwareₙ {w' : Fin n → @Staged.World p.params} {j : Fin n → @Journal p.params}
    (P' : @PublicParameter p.params) (d' : @PublicData p.params) (m : Req)
    (tr : List (Base × HashOutput)) {C : QReg} {ρ : SubState (C × (@oracleₙ p.params n).D)}
    (h : letI := p.params; Supp {s | Hardwareₙ p A w' j s.2.1} ρ.matrix) :
    letI := p.params
    Supp (WFreeM P' d' (decMessage m) tr) ρ.matrix := by
  let _ := p.params
  refine QuerySupportedOn.mono h fun s hs q _ ↦ ?_
  exact hs.off _ fun ⟨v, hi⟩ ↦ installed_ne_digest p (A v) (w' v) (j v) hi P' d' m q.1 rfl

variable {w u e} {H : Address → DigestResponse}

/-- **The stable book through the continuation of a request**: the post-state of `tailRunₙ` on
the scanned substate of the page `r` (any response) is stable at every extension `j'`, given the
hardware of `j'` on that post-state. -/
theorem stable_tailₙ {j j' : Fin n → @Journal p.params} (r : @Page p.params)
    (ρ : SubState (B × (@oracleₙ p.params n).D)) (a : Resp)
    (hs : letI := p.params; Stableₙ p A (restrict w) H j ρ) (hx : letI := p.params; ExtensionAt j j' u r)
    (hw : letI := p.params; Supp {s | Hardwareₙ p A (restrict w) j' s.2.1}
      ((tailRunₙ p A w u e r.scan).post (scannedₙ p A (restrict w) u r.msg r.word ρ r.scan) a).matrix) :
    letI := p.params
    Stableₙ (B := QReg.of (U × E)) p A (restrict w) H j'
      ((tailRunₙ p A w u e r.scan).post (scannedₙ p A (restrict w) u r.msg r.word ρ r.scan) a) := by
  let _ := p.params
  have hσ := stableₙ_scanned u r.msg r.word ρ hs r.scan
  refine ⟨hw, total_tailRunₙ p A w u e r.scan a hσ.total,
    dsupp_tailRunₙ p A w u e (Sector.onA_secEvent _ _) (fun _ ↦ Iff.rfl)
      (avoids_trials p A (restrict w)) r.scan a hσ.fixed, fun v x hxv ↦ ?_⟩
  have hrep := reads_scannedₙ u r ρ hs v x (mem_pushAt_pages.mpr ((hx v x).mp hxv))
  have hd := (dsupp_repM_iff_drepM _ _ _ _ (wfreeM_of_hardwareₙ _ _ x.msg x.scan hσ.hw)).mp hrep
  have hd' := dsupp_tailRunₙ p A w u e (onA_drep _ _ _ _) (fun _ ↦ Iff.rfl)
    (avoids_cellsOfₙ p _ _ x.msg x.scan) r.scan a hd
  exact (dsupp_repM_iff_drepM _ _ _ _ (wfreeM_of_hardwareₙ _ _ x.msg x.scan hw)).mpr hd'

end tail

/-! ## Moves by the page's stamp -/

section moved

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : @Worldₙ p.params n) (u : Fin n)
  (r : @Page p.params)

/-- The label moves by the stamp of the page at `u`, off the global trials. -/
def Movedₙ (s s' : @Storeₙ p.params n) : Prop :=
  letI := p.params
  eraseL (trials p A (restrict w)) (dw s') =
    pageMove p (A u) (restrict w u) r (eraseL (trials p A (restrict w)) (dw s))

variable {p A w u r}

theorem installed_mono {P : Word} {w' : @Staged.World p.params} {J J' : @Journal p.params}
    (hb : ∀ g, g ∈ (@Journal.batches p.params J) → g ∈ (@Journal.batches p.params J'))
    {z : Address} (hz : installed p P w' J z) : installed p P w' J' z := by
  obtain ⟨g, hg, hz⟩ := hz
  exact ⟨g, hb g hg, hz⟩

/-- **A moved label moves the global hardware** from `j` to the extension `j'`. -/
theorem moved_hardwareₙ (hA : Function.Injective A) {j j' : Fin n → @Journal p.params}
    (hx : letI := p.params; ExtensionAt j j' u r) {s s' : @Storeₙ p.params n}
    (hs : letI := p.params; Hardwareₙ p A (restrict w) j s.2.1) (hm : Movedₙ p A w u r s s') :
    letI := p.params
    Hardwareₙ p A (restrict w) j' s'.2.1 := by
  let _ := p.params
  have hu := hx.batches_self
  have hv := hx.batches_ne
  unfold Movedₙ pageMove at hm
  split at hm
  · rw [show s'.2.1 = _ from congrArg Prod.snd hm]
    exact hardwareₙ_stamp hA u r.batch (c := eraseL _ (dw s)) hs hu hv
  · rename_i hn
    have he : r.batch = none := Option.not_isSome_iff_eq_none.mp hn
    have hsub (v) (g) (hg : g ∈ (j' v).batches) : g ∈ (j v).batches := by
      by_cases hvu : v = u
      · subst hvu
        exact ((hu g).mp hg).elim (fun e ↦ (e.trans he).symm ▸ (j v).batch_root) id
      · exact (hv v hvu g).mp hg
    have hup (v) (g) (hg : g ∈ (j v).batches) : g ∈ (j' v).batches := by
      by_cases hvu : v = u
      · subst hvu
        exact (hu g).mpr (.inr hg)
      · exact (hv v hvu g).mpr hg
    rw [show s'.2.1 = s.2.1 from congrArg Prod.snd hm]
    exact ⟨hs.fits, fun v g hg ↦ hs.on v g (hsub v g hg),
      fun z hz ↦ hs.off z fun ⟨v, hi⟩ ↦ hz ⟨v, installed_mono (hup v) hi⟩⟩

/-- **A moved label keeps the event of the extension**: the stamped cells are installed at
`j'`, the erased cells are static. -/
theorem moved_eventₙ (hA : Function.Injective A) {j j' : Fin n → @Journal p.params}
    (hx : letI := p.params; ExtensionAt j j' u r) {H : Address → DigestResponse}
    {s s' : @Storeₙ p.params n} (hm : Movedₙ p A w u r s s')
    (d : Fin n → Multiset (@ForsPrice.View p.params))
    (hy : letI := p.params; s' ∈ eventₙ p A (restrict w) H j' d) :
    letI := p.params
    s ∈ eventₙ p A (restrict w) H j' d := by
  let _ := p.params
  refine eventₙ_change hA (fun _ _ ↦ id) (fun _ _ ↦ id) (fun z hz ↦ ?_) hy
  have hn : z ∉ cells p (A u) (restrict w u) r.batch := fun h ↦
    (hz u).1 (installed_of_mem_cells ((hx.batches_self _).mpr (.inl rfl)) h)
  have ht : z ∉ trials p A (restrict w) := fun h ↦ by
    obtain ⟨v, hv⟩ := mem_trials.mp h
    exact (hz v).2.2 hv
  let val := fun t : DbReg DigestResponse Address × Hw DigestResponse Address ↦
    (t.2.1 z).or (t.1.1 z)
  have he (x : @Storeₙ p.params n) : val (eraseL (trials p A (restrict w)) (dw x)) = unionH x z := by
    simp only [val, eraseL, ite_eq_right ht, unionH_apply]; rfl
  rw [← he, ← he, show eraseL _ (dw s') = _ from hm]
  unfold pageMove
  split
  · unfold val
    rw [stamp_db_of_notMem _ _ _ hn, stamp_hw_of_notMem _ _ _ hn]
  · rfl

end moved

end leanSphincs.QuantumGame.Multi.Shared

end
