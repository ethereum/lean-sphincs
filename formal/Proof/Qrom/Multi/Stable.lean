module

public import Proof.Qrom.Multi.ScanBank
public import Proof.Qrom.Multi.Hardware
public import Proof.Qrom.Multi.Trials
public import Proof.Quantum.Read.NoBot

@[expose] public section

/-!
# The stable book of the shared digest oracle

On one global register the book keeps (`Stableₙ`):

* `hw`: the global hardware invariant `Hardwareₙ` (compressed basis; classical);
* `total`: no decompressed `⊥` (`NoBotDb`);
* `fixed`: the one fixed global trial sector `trials p A w` at the shared `H`;
* `reads`: for **every** user and every page of that user's journal, the decompressed window
  reports the page's actual digest scan (`RepM`).

It survives

* local operations (`stableₙ_prim`) and direct sponge calls (`stableₙ_direct`), even when these
  change compressed records;
* the clear of a first request at the key `(u, m)` (`stableₙ_retain`): the clear window is
  disjoint from every prior page of **every** user (owner tags at other users, distinct messages
  at `u`), from the global trials and does not look at the hardware;
* any scan of user `u` (`stableₙ_scanned`), which also adds the report of the new page at `u`
  only (`reads_scannedₙ`): other users' pages are preserved pointwise.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  Qrom.Assembly Qrom.Assembly.Trial Qrom.Assembly.Coordinates Qrom.Assembly.Staged
open scoped ENNReal

/-! ## Pages on any memory -/

section pages

variable [Params] (A : PublicParameter) (d : PublicData) (msg : Message)

/-- The page event, with the hardwired cells and memory as a parameter. -/
def RepClsM {N : Type} (tr : List (Base × HashOutput)) (b : Hw DigestResponse Address × N)
    (D : DbReg DigestResponse Address) : Prop :=
  ∀ q ∈ tr, Qrom.Graph.out (((b.1.1 (cell A d msg q.1)).or (D.1 (cell A d msg q.1))).getD 0) = q.2

theorem onA_repClsM {N : Type} (tr : List (Base × HashOutput)) (b : Hw DigestResponse Address × N) :
    Sector.OnA (cellsOf A d msg tr) (RepClsM A d msg tr b) := fun D D' hD ↦ by
  refine forall₂_congr fun q hq ↦ ?_
  rw [hD _ (List.mem_toFinset.mpr (List.mem_map_of_mem hq))]

theorem repM_iff_repClsM {N : Type} (tr : List (Base × HashOutput))
    (s : HwReg DigestResponse Address N) :
    s ∈ RepM (N := N) A d msg tr ↔ RepClsM A d msg tr s.2 s.1 :=
  Iff.rfl

end pages

/-! ## The clear window off a set of cells -/

section clear

variable [Params] {n : ℕ} (P : Fin n → PublicParameter) (dd : Fin n → PublicData)

/-- The clear window depends only on which cells hold a value and on the classical data. -/
theorem shapeInvariant_clearₙ (L : ℕ) (C : QReg) (N : Type) [Fintype N] [DecidableEq N]
    (k : Keyed.Key n) (wd : Word) : TotalDB.ShapeInvariant (Scan.clear P dd L C N k wd) := by
  rintro ⟨c, s⟩ ⟨c', s'⟩ - hsh hW
  change s.2 = s'.2 at hW
  have h1 : ∀ z, (s.1.1 z).isSome = (s'.1.1 z).isSome := fun z ↦
    congrFun (congrArg Prod.fst hsh) z
  simp only [Scan.clear, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and]
  refine forall₂_congr fun z _ ↦ ?_
  rw [h1 z, hW]

/-- **The clear window is invariant off any set of cells it does not meet.** -/
theorem secInvariant_clearₙ (L : ℕ) (C : QReg) (N : Type) [Fintype N] [DecidableEq N]
    (k : Keyed.Key n) (wd : Word) {F : Finset Address}
    (hF : ∀ z ∈ window (Scan.loc P dd k) (base wd) L, z ∉ F) :
    Sector.SecInvariant F (Scan.clear P dd L C N k wd) := by
  rintro ⟨c, s⟩ ⟨c', s'⟩ ⟨-, hh, -, hW⟩
  simp only [Scan.clear, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and]
  refine forall₂_congr fun z hzw ↦ ?_
  rw [hh z (hF z hzw), hW]

/-- The window of `(u, m)` meets no page cell of another key, under distinct parameters. -/
theorem window_notMem_cellsOf (hP : Function.Injective P) (L : ℕ) {u v : Fin n} {m : Req}
    {msg : Req} (hk : (v, msg) ≠ (u, m)) (wd : Word) (tr : List (Base × HashOutput)) :
    ∀ z ∈ window (Scan.loc P dd (u, m)) (base wd) L,
      z ∉ cellsOf (P v) (dd v) (decMessage msg) tr := by
  intro z hz hzA
  simp only [window, List.mem_map] at hz
  obtain ⟨i, -, rfl⟩ := hz
  obtain ⟨q, -, hq⟩ := List.mem_map.mp (List.mem_toFinset.mp hzA)
  exact hk (Scan.loc_eq_key hP (k := (v, msg)) (k' := (u, m)) hq).1

end clear

/-! ## The stable book -/

section book

/-- The product instance is not found by search (each factor is). -/
noncomputable local instance gmemDecStable [Params] {n : ℕ} :
    DecidableEq (GMem n Coord Selector.Memory) :=
  let _ : DecidableEq Coord := inferInstance
  let _ : DecidableEq Selector.Memory := inferInstance
  inferInstance

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : Fin n → @Staged.World p.params)
  (H : Address → DigestResponse) (j : Fin n → @Journal p.params) {B : QReg}

/-- **The stable book** on the one global register. -/
structure Stableₙ (ρ : SubState (B × (@oracleₙ p.params n).D)) : Prop where
  hw : letI := p.params; Supp {s | Hardwareₙ p A w j s.2.1} ρ.matrix
  total : letI := p.params; DSupp {s | NoBotDb s.1} ρ.matrix
  fixed : letI := p.params; DSupp (Sector.secSet _ (trials p A w) H) ρ.matrix
  reads : letI := p.params; ∀ u, ∀ r ∈ (j u).pages,
    DSupp (RepM (parAt p A w u) (dataAt p A w u) (decMessage r.msg) r.scan) ρ.matrix

variable {p A w H j}

/-- **The hardware of a stable book, in the decompressed basis.** -/
theorem Stableₙ.hw_dsupp {ρ : SubState (B × (@oracleₙ p.params n).D)} (hρ : Stableₙ p A w H j ρ) :
    letI := p.params; DSupp {s | Hardwareₙ p A w j s.2.1} ρ.matrix := by
  let _ := p.params
  refine (dsupp_iff_supp (fun s s' h hs ↦ ?_) ρ.matrix).mpr hρ.hw
  show Hardwareₙ p A w j s'.2.1
  rw [← h]
  exact hs

/-- **A stable book survives every operation keeping all decompressed supports.** -/
theorem Stableₙ.of_dsupp {B' : QReg} {ρ : SubState (B × (@oracleₙ p.params n).D)}
    {σ : SubState (B' × (@oracleₙ p.params n).D)} (hρ : Stableₙ p A w H j ρ)
    (hd : letI := p.params; ∀ G : Set (HwReg DigestResponse Address (GMem n Coord Selector.Memory)),
      DSupp G ρ.matrix → DSupp G σ.matrix) :
    Stableₙ p A w H j σ := by
  let _ := p.params
  refine ⟨?_, hd _ hρ.total, hd _ hρ.fixed, fun u r hr ↦ hd _ (hρ.reads u r hr)⟩
  refine (dsupp_iff_supp (fun s s' h hs ↦ ?_) σ.matrix).mp (hd _ hρ.hw_dsupp)
  show Hardwareₙ p A w j s'.2.1
  rw [← h]
  exact hs

/-- **Local operations** keep a stable book. -/
theorem stableₙ_prim (o : LocalSig.instruments.{0}.Op B)
    (ρ : SubState (B × (@oracleₙ p.params n).D)) (hρ : Stableₙ p A w H j ρ)
    (b : LocalSig.instruments.Outcome o) :
    Stableₙ p A w H j (B := LocalSig.instruments.next o b)
      (((LocalSig.Interp.instruments o).frame (@oracleₙ p.params n).D).post ρ b) :=
  Stableₙ.of_dsupp hρ fun _ h ↦ dsupp_dframe _ b h

/-- **Direct calls** keep a stable book, even when they change compressed records. -/
theorem stableₙ_direct (i : SpongePort) (E : QReg)
    (e : B ≃ spongeIn (DigestResponse) Address i × E)
    (ρ : SubState (B × (@oracleₙ p.params n).D)) (hρ : Stableₙ p A w H j ρ) :
    Stableₙ p A w H j (B := QReg.of (spongeIn (DigestResponse) Address i × E))
      (((@oracleₙ p.params n).queryStep (.inl (.inl (.inl i))) E e).post ρ ()) :=
  Stableₙ.of_dsupp hρ fun G h ↦ dsupp_post_sponge (@emptyₙ p.params n) G i E e () h

/-- **The clear of a first request at `(u, m)` keeps a stable book**, whatever the other users'
pages: the window is owned by `u` and its message is new at `u`. -/
theorem stableₙ_retain (hA : Function.Injective A) (u : Fin n) (m : Req) (wd : Word)
    (hm : letI := p.params; ∀ r ∈ (j u).pages, r.msg ≠ m)
    (ρ : SubState (B × (@oracleₙ p.params n).D)) (hρ : Stableₙ p A w H j ρ) :
    Stableₙ p A w H j (letI := p.params
      @Cut.retain (B × (oracleₙ n).D) _ _ (Scan.clear (parAt p A w) (dataAt p A w) (limit p) B
        (GMem n Coord Selector.Memory) (u, m) wd) ρ) := by
  let _ := p.params
  have hP : Function.Injective (parAt p A w) := Scan.par_injective p hA fun u ↦ tab (w u)
  refine ⟨supp_retain_of _ hρ.hw, ?_, ?_, fun v r hr ↦ ?_⟩
  · exact (dsupp_noBot_iff _).mpr (TotalDB.decNoBot_retain
      (shapeInvariant_clearₙ _ _ _ _ _ _ _) ((dsupp_noBot_iff _).mp hρ.total))
  · refine dsupp_retain _ (Sector.onA_secEvent _ _) (fun _ ↦ Iff.rfl)
      (secInvariant_clearₙ _ _ _ _ _ _ _ fun z hz ↦ ?_) hρ.fixed
    simp only [window, List.mem_map] at hz
    obtain ⟨i, -, rfl⟩ := hz
    exact location_notMem_trials (A := A) (w := w) _ _ m _
  · have hk : (v, r.msg) ≠ (u, m) := fun e ↦ by
      obtain ⟨rfl, he⟩ := Prod.ext_iff.mp e
      exact hm r hr he
    exact dsupp_retain_cls (onA_repClsM _ _ _ r.scan) _ (repM_iff_repClsM _ _ _ r.scan)
      (secInvariant_clearₙ _ _ _ _ _ _ _ (window_notMem_cellsOf _ _ hP _ hk wd r.scan))
      (hρ.reads v r hr)

/-- **Any scan of user `u` keeps a stable book**, for any transcript. -/
theorem stableₙ_scanned (u : Fin n) (m : Req) (wd : Word)
    (ρ : SubState (B × (@oracleₙ p.params n).D)) (hρ : Stableₙ p A w H j ρ)
    (tr : List (Base × HashOutput)) :
    Stableₙ p A w H j (scannedₙ p A w u m wd ρ tr) := by
  let _ := p.params
  have hd : ∀ G : Set (HwReg DigestResponse Address (GMem n Coord Selector.Memory)), DbFree G →
      DSupp G ρ.matrix → DSupp G (scannedₙ p A w u m wd ρ tr).matrix := fun G hG h ↦
    (dsupp_scannedI (emptyₙ n) _ _ _ _ _ _ ρ tr hG h).mono Set.inter_subset_left
  refine ⟨?_, hd _ (fun s s' hs h1 _ ↦ by rw [Set.mem_ofPred_eq, h1]; exact hs) hρ.total,
    hd _ (fun s s' hs h1 _ z hz ↦ by rw [h1]; exact hs z hz) hρ.fixed,
    fun v r hr ↦ hd _ (dbFree_repM _ _ _ _) (hρ.reads v r hr)⟩
  refine supp_scannedI (emptyₙ n) _ _ _ _ _ _ ρ tr (C := Set.univ) ?_ (fun _ _ ↦ trivial) hρ.hw
  intro s s' hs he _ _
  change Hardwareₙ p A w j s'.2.1
  rw [he]
  exact hs

/-- **The scan of a new page at `u` reports it**, and every earlier page of every user stays
reported. -/
theorem reads_scannedₙ (u : Fin n) (r : @Page p.params)
    (ρ : SubState (B × (@oracleₙ p.params n).D)) (hρ : Stableₙ p A w H j ρ) :
    letI := p.params
    ∀ v, ∀ x ∈ (pushAt j u r v).pages, DSupp (RepM (parAt p A w v) (dataAt p A w v)
      (decMessage x.msg) x.scan) (scannedₙ p A w u r.msg r.word ρ r.scan).matrix := by
  let _ := p.params
  intro v x hx
  rcases mem_pushAt_pages.mp hx with ⟨rfl, rfl⟩ | hx
  · exact (dsupp_scannedI (emptyₙ n) _ _ _ _ _ _ ρ x.scan (G := Set.univ)
      (fun _ _ _ _ _ ↦ trivial) ((dsupp_iff_supp (fun _ _ _ _ ↦ trivial) _).mpr
        fun _ _ _ ↦ ⟨trivial, trivial⟩)).mono Set.inter_subset_right
  · exact (stableₙ_scanned u r.msg r.word ρ hρ r.scan).reads v x hx

/-- **A memo hit is forced**: on a stable book the repeated scan of a sound page of `u` returns
that page's transcript, every other transcript has the zero branch. -/
theorem scannedₙ_page_fixed {u : Fin n} {r : @Page p.params}
    (hr : letI := p.params; r ∈ (j u).pages) (hs : letI := p.params; Page.Sound (limit p) r)
    (ρ : SubState (B × (@oracleₙ p.params n).D)) (hρ : Stableₙ p A w H j ρ)
    (tr : List (Base × HashOutput)) (hne : letI := p.params; tr ≠ r.scan) :
    letI := p.params
    (scannedₙ p A w u r.msg r.word ρ tr).matrix = 0 := by
  let _ := p.params
  obtain ⟨g, hg⟩ := hs.1
  have h := hρ.reads u r hr
  rw [hg] at h hne
  exact scannedₙ_fixed p A w u r.msg r.word ρ g h tr hne

/-- **A memo hit keeps the whole weight** on the page's transcript. -/
theorem wt_scannedₙ_page {u : Fin n} {r : @Page p.params}
    (hr : letI := p.params; r ∈ (j u).pages) (hs : letI := p.params; Page.Sound (limit p) r)
    (ρ : SubState (B × (@oracleₙ p.params n).D)) (hρ : Stableₙ p A w H j ρ) :
    letI := p.params
    Cut.wt (scannedₙ p A w u r.msg r.word ρ r.scan) = Cut.wt ρ := by
  let _ := p.params
  obtain ⟨g, hg⟩ := hs.1
  have h := hρ.reads u r hr
  rw [hg] at h ⊢
  exact wt_scannedₙ_fixed p A w u r.msg r.word ρ g h

end book

end leanSphincs.QuantumGame.Multi.Shared

end
