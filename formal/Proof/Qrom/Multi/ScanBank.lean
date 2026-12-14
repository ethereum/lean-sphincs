module

public import Proof.Qrom.Multi.Scanned
public import Proof.Qrom.Multi.Journal
public import Proof.Qrom.Multi.Registry
public import Proof.Qrom.Multi.LiveCells
public import Proof.Qrom.Multi.Tapes
public import Proof.Qrom.Multi.Store

@[expose] public section

/-!
# The scanned bank of the shared digest oracle

A first request `(u, m)` at word `wd` records `u`'s disclosure and scans `u`'s window of the one
global store (`scannedₙ`, an instance of `scannedI` with only `u`'s memory updated). On the clear
window of the cut (`fresh_clearₙ`, `readyₙ_clear`) the transcript weights are the stopped
uniform trajectory (`wt_scannedₙ`), and the aggregate bank event `eventₙ` (the union of every
user's local hits) is controlled by:

* `scannedₙ_zero`: the part of the input outside the event contributes no event mass after the
  scan of a page already in the journal; only the visited cells of that page move;
* `scannedₙ_fresh`: a first request multiplies the input bank by the trajectory probability, with
  the event of the journal vector pushed at `u` only (`pushAt`);
* `scannedₙ_repeat`: a repeated scan of a page in the journal does not increase the bank;
* `expect_scannedₙ_fresh`, `expect_scannedₙ_repeat`: the same under any forecast completion
  average (`Tapes.expect`), with the same completion on both sides.

Every law holds for every completion vector, and every other user's journal and exemptions are
untouched: the event of a non-written user only shrinks off the page's cells (`eventₙ_local`,
`eventₙ_push_subset`). The generic laws (`scan_badI`, `scan_massI`, `scan_repeatI`) hold on any
record memory.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  Qrom.Assembly Qrom.Assembly.Trial Qrom.Assembly.Coordinates Qrom.Assembly.Staged
open scoped ENNReal

/-! ## Generic bank laws -/

section generic

variable [Params] {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) (upd : Input → Finset S × M → Option DigestResponse → Finset S × M)
  (T : Finset S) (A : PublicParameter) (d : PublicData) (msg : Message) (bs : List Base)
  {B : QReg} (ρ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D))

/-- Every cell of the window is fresh on the support. -/
def ReadyI : Prop := ∀ b ∈ bs, Fresh (cell A d msg b) ρ.matrix

theorem ReadyI.retain {ρ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D)}
    (h : ReadyI m₀ A d msg bs ρ) (G : Set (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D)) :
    ReadyI m₀ A d msg bs (Cut.retain G ρ) :=
  fun b hb ↦ Cut.retain_supp G (h b hb)

/-- A scanned substate weighs at most the input. -/
theorem wt_scannedI_le (tr : List (Base × HashOutput)) :
    Cut.wt (scannedI m₀ upd T A d msg bs ρ tr) ≤ Cut.wt ρ := by
  refine le_trans (le_tsum (f := fun t ↦ Cut.wt ((scanI m₀ upd A d msg B bs).post
    ((recordI (X := DigestResponse) (Z := Address) m₀ T B).post ρ ()) t)) tr) ?_
  refine (Cut.sumPost (scanI m₀ upd A d msg B bs) _).trans ?_
  have hh := Cut.sumPost (recordI (X := DigestResponse) (Z := Address) m₀ T B) ρ
  rwa [tsum_fintype, Fintype.sum_unique] at hh

/-- The event mass is a payoff. -/
theorem indicator_payoffI (E : Set (HwReg DigestResponse Address (Finset S × M))) :
    Cut.Payoff (fun σ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D) ↦
      Cut.mass E σ) := by
  have h₁ : Cut.Payoff (fun σ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D) ↦
      Cut.wt σ) := ⟨Cut.Weight.total, fun _ ↦ le_rfl⟩
  have he : (fun σ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D) ↦
      Cut.mass E σ) =
      (fun σ ↦ Cut.wt (Cut.retain {a | a.2 ∈ E} σ)) := by
    funext σ
    exact (Cut.mass_diag E σ).trans (Cut.wt_retain _ σ).symm
  rw [he]
  exact h₁.restrict _

/-- **A first scan pays the trajectory probability on the input event mass**, for a payoff that
vanishes after the scan of the part outside the event. -/
theorem scan_badI (hbs : (bs.map (cell A d msg)).Nodup) (h : ReadyI m₀ A d msg bs ρ)
    (E : Set (HwReg DigestResponse Address (Finset S × M))) (tr : List (Base × HashOutput))
    {g : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D) → ℝ≥0∞}
    (hg : Cut.Payoff g)
    (ho : g (scannedI m₀ upd T A d msg bs (Cut.retain {a | a.2 ∈ E}ᶜ ρ) tr) = 0) :
    g (scannedI m₀ upd T A d msg bs ρ tr) ≤ Cut.trajectory digestLands bs tr * Cut.mass E ρ := by
  rw [Cut.mass_diag E ρ]
  refine (weight_scannedI m₀ upd T A d msg bs tr hg.weight).from_bad _ ρ ho ?_
  exact (hg.le _).trans_eq
    (wt_scannedI m₀ upd T A d msg bs _ hbs (h.retain m₀ A d msg bs _) tr)

theorem scan_massI (hbs : (bs.map (cell A d msg)).Nodup) (h : ReadyI m₀ A d msg bs ρ)
    (E E' : Set (HwReg DigestResponse Address (Finset S × M))) (tr : List (Base × HashOutput))
    (ho : Cut.mass E' (scannedI m₀ upd T A d msg bs (Cut.retain {a | a.2 ∈ E}ᶜ ρ) tr) = 0) :
    Cut.mass E' (scannedI m₀ upd T A d msg bs ρ tr) ≤
      Cut.trajectory digestLands bs tr * Cut.mass E ρ :=
  scan_badI m₀ upd T A d msg bs ρ hbs h E tr (indicator_payoffI m₀ E') ho

/-- **A repeated scan does not increase the event mass**, whenever the scan of the part
outside the event carries none. -/
theorem scan_repeatI (E : Set (HwReg DigestResponse Address (Finset S × M)))
    (tr : List (Base × HashOutput))
    {g : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D) → ℝ≥0∞}
    (hg : Cut.Payoff g)
    (ho : g (scannedI m₀ upd T A d msg bs (Cut.retain {a | a.2 ∈ E}ᶜ ρ) tr) = 0) :
    g (scannedI m₀ upd T A d msg bs ρ tr) ≤ Cut.mass E ρ := by
  refine le_trans ((weight_scannedI m₀ upd T A d msg bs tr hg.weight).from_bad
    {a | a.2 ∈ E} ρ (c := 1) ?_ ?_) ?_
  · simpa only [Set.compl_ofPred] using ho
  · rw [one_mul]
    exact (hg.le _).trans (wt_scannedI_le m₀ upd T A d msg bs _ tr)
  · rw [one_mul]
    exact (Cut.mass_diag E ρ).symm.le

end generic

/-! ## The clear window of a key -/

section clear

variable [Params] {n : ℕ} (P : Fin n → PublicParameter) (dd : Fin n → PublicData)

/-- **The clear projection of a first request makes every window cell fresh.** -/
theorem fresh_clearₙ (L : ℕ) {B : QReg} {S : Type} [Fintype S] [DecidableEq S] {M : Type}
    [Fintype M] [DecidableEq M] (m₀ : Finset S × M) (k : Keyed.Key n) (wd : Word)
    (ρ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D)) (b : Base)
    (hb : b ∈ window id (base wd) L) :
    Fresh (cell (P k.1) (dd k.1) (decMessage k.2) b)
      (@Cut.retain (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D) _ _
        (Scan.clear P dd L B (Finset S × M) k wd) ρ).matrix := by
  refine fresh_of_retain (fun a ha ↦ ?_) ρ
  have hz : cell (P k.1) (dd k.1) (decMessage k.2) b ∈ window (Scan.loc P dd k) (base wd) L := by
    simp only [window, List.mem_map, id] at hb ⊢
    obtain ⟨i, hi, rfl⟩ := hb
    exact ⟨i, hi, rfl⟩
  simp only [Scan.clear, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_or] at ha
  obtain ⟨h₁, h₂⟩ := ha _ hz
  exact ⟨Option.not_isSome_iff_eq_none.mp h₂, Option.not_isSome_iff_eq_none.mp h₁⟩

end clear

/-! ## The scan of one user on the global store -/

section users

/-- The product instance is not found by search (each factor is). -/
noncomputable local instance gmemDec [Params] {n : ℕ} : DecidableEq (GMem n Coord Selector.Memory) :=
  let _ : DecidableEq Coord := inferInstance
  let _ : DecidableEq Selector.Memory := inferInstance
  inferInstance

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : Fin n → @Staged.World p.params)
  (H : Address → DigestResponse) {B : QReg}

/-- The public parameters of all users. -/
noncomputable abbrev parAt : Fin n → @PublicParameter p.params :=
  letI := p.params
  fun u ↦ Staged.par p (A u) (tab (w u))

/-- The public data of all users. -/
noncomputable abbrev dataAt : Fin n → @PublicData p.params :=
  letI := p.params
  fun u ↦ Staged.data p (A u) (w u)

/-- The tagged disclosure of user `u`'s request. -/
noncomputable def needₙ (u : Fin n) : Finset (Fin n × @Coord p.params) :=
  letI := p.params
  (Staged.schedule p (A u) (tab (w u))).initial.need.map (tagEmb u)

/-- **User `u`'s scanned substate** at message `m` and word `wd`: the tagged disclosure and the
scan of `u`'s window, updating only `u`'s memory. -/
noncomputable def scannedₙ (u : Fin n) (m : Req) (wd : Word)
    (ρ : SubState (B × (@oracleₙ p.params n).D)) (tr : List (Base × HashOutput)) :
    SubState (B × (@oracleₙ p.params n).D) :=
  letI := p.params
  scannedI (emptyₙ n) (tagStepU (parAt p A w u) u) (needₙ p A w u) (parAt p A w u) (dataAt p A w u)
    (decMessage m) (window id (base wd) (limit p)) ρ tr

/-- User `u`'s window is fresh. -/
def Readyₙ (u : Fin n) (m : Req) (wd : Word) (ρ : SubState (B × (@oracleₙ p.params n).D)) : Prop :=
  letI := p.params
  ∀ b ∈ window id (base wd) (limit p), Fresh (cell (parAt p A w u) (dataAt p A w u) (decMessage m) b) ρ.matrix

theorem cells_nodupₙ (u : Fin n) (m : Req) (wd : Word) :
    letI := p.params
    ((window id (base wd) (limit p)).map
      (cell (parAt p A w u) (dataAt p A w u) (decMessage m))).Nodup :=
  cells_nodup p (A u) (w u) m wd

/-- **The clear window of the cut** at the key `(u, m)` makes `u`'s window fresh. -/
theorem readyₙ_clear (u : Fin n) (m : Req) (wd : Word) (ρ : SubState (B × (@oracleₙ p.params n).D)) :
    letI := p.params
    Readyₙ p A w u m wd (@Cut.retain (B × (oracleₙ n).D) _ _ (Scan.clear (parAt p A w) (dataAt p A w) (limit p) B
      (GMem n Coord Selector.Memory) (u, m) wd) ρ) := by
  let _ := p.params
  exact fun b hb ↦ fresh_clearₙ (parAt p A w) (dataAt p A w) (limit p) (emptyₙ n) (u, m) wd ρ b hb

/-- **Exact weight of a transcript** on a fresh window: the stopped uniform trajectory. -/
theorem wt_scannedₙ (u : Fin n) (m : Req) (wd : Word) (ρ : SubState (B × (@oracleₙ p.params n).D))
    (h : Readyₙ p A w u m wd ρ) (tr : List (Base × HashOutput)) :
    letI := p.params
    Cut.wt (scannedₙ p A w u m wd ρ tr) =
      Cut.trajectory digestLands (window id (base wd) (limit p)) tr * Cut.wt ρ := by
  let _ := p.params
  exact wt_scannedI (emptyₙ n) (tagStepU (parAt p A w u) u) (needₙ p A w u) (parAt p A w u)
    (dataAt p A w u) (decMessage m) (window id (base wd) (limit p)) ρ (cells_nodupₙ p A w u m wd) h tr

/-- **Exact transcript law** on a fresh window, against any payoff. -/
theorem pay_scannedₙ (u : Fin n) (m : Req) (wd : Word) (ρ : SubState (B × (@oracleₙ p.params n).D))
    (h : Readyₙ p A w u m wd ρ) (c : List (Base × HashOutput) → ℝ≥0∞) :
    letI := p.params
    ∑' tr, Cut.wt (scannedₙ p A w u m wd ρ tr) * c tr =
      Cut.wt ρ * avg fun f : Base → HashOutput ↦
        c (grindR digestLands f (window id (base wd) (limit p))) := by
  let _ := p.params
  exact pay_scannedI (emptyₙ n) (tagStepU (parAt p A w u) u) (needₙ p A w u) (parAt p A w u)
    (dataAt p A w u) (decMessage m) (window id (base wd) (limit p)) ρ (cells_nodupₙ p A w u m wd) h c

/-- **A repeated request is forced** by the decompressed report of its page. -/
theorem scannedₙ_fixed (u : Fin n) (m : Req) (wd : Word) (ρ : SubState (B × (@oracleₙ p.params n).D))
    (g : Base → HashOutput)
    (hρ : letI := p.params
      DSupp (RepM (parAt p A w u) (dataAt p A w u) (decMessage m)
        (grindR digestLands g (window id (base wd) (limit p)))) ρ.matrix)
    (tr : List (Base × HashOutput))
    (hne : letI := p.params; tr ≠ grindR digestLands g (window id (base wd) (limit p))) :
    (scannedₙ p A w u m wd ρ tr).matrix = 0 := by
  let _ := p.params
  exact scannedI_fixed (emptyₙ n) (tagStepU (parAt p A w u) u) (needₙ p A w u) (parAt p A w u)
    (dataAt p A w u) (decMessage m) (window id (base wd) (limit p)) ρ g hρ tr hne

theorem wt_scannedₙ_fixed (u : Fin n) (m : Req) (wd : Word) (ρ : SubState (B × (@oracleₙ p.params n).D))
    (g : Base → HashOutput)
    (hρ : letI := p.params
      DSupp (RepM (parAt p A w u) (dataAt p A w u) (decMessage m)
        (grindR digestLands g (window id (base wd) (limit p)))) ρ.matrix) :
    letI := p.params
    Cut.wt (scannedₙ p A w u m wd ρ (grindR digestLands g (window id (base wd) (limit p)))) =
      Cut.wt ρ := by
  let _ := p.params
  exact wt_scannedI_fixed (emptyₙ n) (tagStepU (parAt p A w u) u) (needₙ p A w u) (parAt p A w u)
    (dataAt p A w u) (decMessage m) (window id (base wd) (limit p)) ρ g hρ

/-! ### The aggregate event -/

/-- The cells visited by any user's pages. -/
def visitedₙ (j : Fin n → @Journal p.params) (z : Address) : Prop :=
  ∃ v, visited p (A v) (w v) (j v) z

/-- **The aggregate event sees the store only off the visited cells of all users.** -/
theorem eventₙ_local (hA : Function.Injective A) (j : Fin n → @Journal p.params)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) :
    letI := p.params
    Local {z | visitedₙ p A w j z} (eventₙ p A w H j d : Set (HwReg DigestResponse Address (GMem n Coord Selector.Memory))) := by
  let _ := p.params
  intro s s' hs hW hk hh
  refine eventₙ_change hA (j' := j) (fun _ _ ↦ id) (fun _ _ ↦ id) (fun z hz ↦ ?_) hs
  rw [unionH_apply, unionH_apply, hW, hh z fun ⟨v, hv⟩ ↦ (hz v).2.1 hv]

/-- **A page at `u` only shrinks the aggregate event**: every other user's journal and the
store are untouched. -/
theorem eventₙ_push_subset (hA : Function.Injective A) (j : Fin n → @Journal p.params) (u : Fin n)
    (r : @Page p.params) (d : Fin n → Multiset (@ForsPrice.View p.params)) :
    letI := p.params
    (eventₙ p A w H (pushAt j u r) d : Set (HwReg DigestResponse Address (GMem n Coord Selector.Memory))) ⊆ eventₙ p A w H j d := by
  let _ := p.params
  intro s hs
  refine eventₙ_change hA (j' := pushAt j u r) (fun v z hv ↦ ?_) (fun v z hi ↦ ?_)
    (fun _ _ ↦ rfl) hs
  · obtain ⟨x, hx, c, hc, rfl⟩ := hv
    exact ⟨x, pages_pushAt_mono hx, c, hc, rfl⟩
  · obtain ⟨g, hg, t, ht, rfl⟩ := hi
    exact ⟨g, batches_pushAt_mono hg, t, ht, rfl⟩

/-- The cells of a page's scan are visited. -/
theorem visitedₙ_page {j : Fin n → @Journal p.params} {u : Fin n} {r : @Page p.params}
    (hr : letI := p.params; r ∈ (j u).pages) :
    letI := p.params
    ∀ q ∈ r.scan, cell (parAt p A w u) (dataAt p A w u) (decMessage r.msg) q.1 ∈
      {z | visitedₙ p A w j z} :=
  fun q hq ↦ ⟨u, r, hr, q, hq, rfl⟩

/-- **The part outside the event carries no event mass after the scan of a journal page.** -/
theorem scannedₙ_zero (hA : Function.Injective A) (j' : Fin n → @Journal p.params) {u : Fin n}
    {r : @Page p.params} (hr : letI := p.params; r ∈ (j' u).pages) (ρ : SubState (B × (@oracleₙ p.params n).D))
    (d : Fin n → Multiset (@ForsPrice.View p.params)) :
    letI := p.params
    Cut.mass (eventₙ p A w H j' d) (scannedₙ p A w u r.msg r.word
      (Cut.retain {a | a.2 ∈ eventₙ p A w H j' d}ᶜ ρ) r.scan) = 0 := by
  let _ := p.params
  have hs := supp_scannedI_retain (emptyₙ n) (tagStepU (parAt p A w u) u) (needₙ p A w u) (parAt p A w u)
    (dataAt p A w u) (decMessage r.msg) (window id (base r.word) (limit p)) ρ r.scan
    (eventₙ p A w H j' d)ᶜ (eventₙ_local p A w H hA j' d).compl (visitedₙ_page p A w hr)
  exact Cut.mass_off _ _ fun a ha ↦ (hs a a ha).1

variable (j : Fin n → @Journal p.params) (u : Fin n) (r : @Page p.params)
  (d : Fin n → Multiset (@ForsPrice.View p.params))

/-- **A first request pays the trajectory probability on the input bank**; the event after it is
that of the journal vector pushed at `u` only. -/
theorem scannedₙ_fresh (hA : Function.Injective A) (ρ : SubState (B × (@oracleₙ p.params n).D))
    (hf : letI := p.params; Readyₙ p A w u r.msg r.word ρ) :
    letI := p.params
    Cut.mass (eventₙ p A w H (pushAt j u r) d) (scannedₙ p A w u r.msg r.word ρ r.scan) ≤
      Cut.trajectory digestLands (window id (base r.word) (limit p)) r.scan *
        Cut.mass (eventₙ p A w H j d) ρ := by
  let _ := p.params
  refine (scan_massI (emptyₙ n) (tagStepU (parAt p A w u) u) (needₙ p A w u) (parAt p A w u)
    (dataAt p A w u) (decMessage r.msg) (window id (base r.word) (limit p)) ρ (cells_nodupₙ p A w u r.msg r.word) hf
    (eventₙ p A w H (pushAt j u r) d) _ r.scan
    (scannedₙ_zero p A w H hA _ (by rw [pushAt_self]; exact List.mem_cons_self) ρ d)).trans ?_
  gcongr
  exact Cut.mass_subset _ ρ (eventₙ_push_subset p A w H hA j u r d)

/-- **A repeated scan of a journal page does not increase the bank.** -/
theorem scannedₙ_repeat (hA : Function.Injective A) (hr : letI := p.params; r ∈ (j u).pages)
    (ρ : SubState (B × (@oracleₙ p.params n).D)) :
    letI := p.params
    Cut.mass (eventₙ p A w H j d) (scannedₙ p A w u r.msg r.word ρ r.scan) ≤
      Cut.mass (eventₙ p A w H j d) ρ := by
  let _ := p.params
  exact scan_repeatI (emptyₙ n) (tagStepU (parAt p A w u) u) (needₙ p A w u) (parAt p A w u)
    (dataAt p A w u) (decMessage r.msg) (window id (base r.word) (limit p)) ρ _ r.scan (indicator_payoffI _ _)
    (scannedₙ_zero p A w H hA j hr ρ d)

/-- **The completed bank after a first request**, under any forecast completion average. -/
theorem expect_scannedₙ_fresh (hA : Function.Injective A) (ρ : SubState (B × (@oracleₙ p.params n).D))
    (hf : letI := p.params; Readyₙ p A w u r.msg r.word ρ) (Tp : Tapes n (@ForsPrice.View p.params)) (k : Tp.Res)
    (e : Fin n → Multiset (@ForsPrice.View p.params)) :
    letI := p.params
    Tp.expect k e (fun d ↦ Cut.mass (eventₙ p A w H (pushAt j u r) d)
        (scannedₙ p A w u r.msg r.word ρ r.scan)) ≤
      Cut.trajectory digestLands (window id (base r.word) (limit p)) r.scan *
        Tp.expect k e (fun d ↦ Cut.mass (eventₙ p A w H j d) ρ) := by
  let _ := p.params
  rw [← Tapes.expect_mul]
  exact Tapes.expect_mono fun d ↦ scannedₙ_fresh p A w H j u r d hA ρ hf

/-- **The completed bank after a repeat**, under any forecast completion average. -/
theorem expect_scannedₙ_repeat (hA : Function.Injective A) (hr : letI := p.params; r ∈ (j u).pages)
    (ρ : SubState (B × (@oracleₙ p.params n).D)) (Tp : Tapes n (@ForsPrice.View p.params))
    (k : Tp.Res) (e : Fin n → Multiset (@ForsPrice.View p.params)) :
    letI := p.params
    Tp.expect k e (fun d ↦ Cut.mass (eventₙ p A w H j d)
        (scannedₙ p A w u r.msg r.word ρ r.scan)) ≤
      Tp.expect k e (fun d ↦ Cut.mass (eventₙ p A w H j d) ρ) := by
  let _ := p.params
  exact Tapes.expect_mono fun d ↦ scannedₙ_repeat p A w H j u r d hA hr ρ

end users

end leanSphincs.QuantumGame.Multi.Shared

end
