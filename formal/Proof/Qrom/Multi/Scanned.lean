module

public import Proof.Qrom.Assembly.KeepBook
public import Proof.Quantum.Multi.Lens

@[expose] public section

/-!
# The digest scan on an arbitrary record memory

The scalar scan lemmas (`Trial.pay_scan`, `fresh_scan`, `supp_scan`, `dsupp_scan`, `scan_fixed`)
fix the record memory `Finset Coord × Selector.Memory`. With `n` users the record runtime is the
same `runtimeR` over the tagged coordinates `Fin n × Coord` and one signer memory per user, and a
read of user `u` updates only the memory of `u` (`Multi.tagUpd`). Every law of the scan is a
property of the reads only, so it is proved here once for an arbitrary record memory and an
arbitrary per-input memory update `upd`.

* `readI`, `recordI`: one read of `h` with an arbitrary update, one record of a label set, as
  instruments of `runtimeR`.
* `scanI`: the stopped scan of a window, one `readI` per base.
* `pay_scanI`, `wt_scannedI`: exact uniform stopped-scan law on fresh windows; `fresh_scanI`,
  `supp_scanI`, `dsupp_scanI`, `scan_fixedI`, `wt_scan_fixedI`: unread cells stay fresh,
  untouched supports survive, the decompressed window reports the transcript, repeated scans are
  forced (`RepM`).
* `scannedI`: the record of the disclosure followed by the scan, at a transcript.
* `scanRun_eq_scanI`, `run_liftR_scan`: the scalar scan and the scan of user `u` lifted into the
  global memory (`Multi.liftR`) are instances.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  Qrom.Assembly Qrom.Assembly.Trial
open scoped ENNReal Kronecker

/-! ## One read and one record -/

section ports

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {α : Type}

/-- **One read** of cell `z` of `h`, with an arbitrary update of the record memory, returning
`g` of the read value. -/
noncomputable def readI (z : Z) (upd : Finset S × M → Option X → Finset S × M)
    (g : Option X → α) (B : QReg) :
    SubInstrument (B × (runtimeR (X := X) (Z := Z) m₀).D)
      (B × (runtimeR (X := X) (Z := Z) m₀).D) α :=
  ((runtimeR (X := X) (Z := Z) m₀).queryStep (readPort z upd) B (readIn z upd B)).bind fun r ↦
    ((SubInstrument.relabel (readOut z upd B)).frame _).bind fun _ ↦ SubInstrument.pure (g r.1)

/-- **One record** of the label set `T`. -/
noncomputable def recordI (T : Finset S) (B : QReg) :
    SubInstrument (B × (runtimeR (X := X) (Z := Z) m₀).D)
      (B × (runtimeR (X := X) (Z := Z) m₀).D) Unit :=
  ((runtimeR (X := X) (Z := Z) m₀).queryStep (.inr T) B (recIn (X := X) (Z := Z) (M := M) T B)).bind
    fun _ ↦ ((SubInstrument.relabel (recOut (X := X) (Z := Z) (M := M) T B)).frame _).bind fun _ ↦
      SubInstrument.pure ()

variable {B : QReg}

/-- A read of a fresh cell returns a uniform value. -/
theorem pay_readI (z : Z) (upd : Finset S × M → Option X → Finset S × M) (g : Option X → α)
    (ρ : SubState (B × (runtimeR (X := X) (Z := Z) m₀).D)) (hρ : Fresh z ρ.matrix)
    (c : α → ℝ≥0∞) :
    pay (readI m₀ z upd g B) ρ c = Cut.wt ρ * avg fun x ↦ c (g (some x)) := by
  unfold readI
  rw [pay_bind]
  simp only [pay_frame_relabel_pure]
  change ∑' r : Option X × (Finset S × M), _ = _
  rw [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [wt_read_none m₀ z _ _ _ ρ hρ, zero_mul, Finset.sum_const_zero, zero_add]
  simp_rw [← Finset.sum_mul]
  simp only [sum_wt_read m₀ z _ _ _ ρ hρ]
  rw [← Finset.mul_sum, avg]
  ring

theorem keeps_readI {z z' : Z} (hz : z' ≠ z) (upd : Finset S × M → Option X → Finset S × M)
    (g : Option X → α) : Keeps z' (readI m₀ z upd g B) :=
  Keeps.bind (fun r _ hσ ↦ fresh_read m₀ hz _ r _ hσ) fun _ ↦
    Keeps.bind (keeps_frame z' _) fun _ ↦ keeps_pure z' _

theorem keepsS_readI {C : Set Z} {G : Set (HwReg X Z (Finset S × M))} (hG : Local C G) {z : Z}
    (hz : z ∈ C) (upd : Finset S × M → Option X → Finset S × M) (g : Option X → α) :
    KeepsS G (readI m₀ z upd g B) :=
  KeepsS.bind (fun r _ hσ ↦ supp_read m₀ hG hz _ r _ hσ) fun _ ↦
    KeepsS.bind (keepsS_frame G _) fun _ ↦ keepsS_pure G _

theorem dsupp_readI {G : Set (HwReg X Z (Finset S × M))} (hG : DbFree G) (z : Z)
    (upd : Finset S × M → Option X → Finset S × M) (g : Option X → α) (y : α)
    {σ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ}
    (hσ : DSupp G σ) :
    DSupp (G ∩ {s | g (content z s) = y}) ((readI m₀ z upd g B).branch y σ) := by
  refine dsupp_bind _ _ y σ fun r ↦ dsupp_bind _ _ y _ fun _ ↦ dsupp_pure _ y fun hy ↦
    dsupp_frame _ _ ((dsupp_read m₀ hG _ _ r _ hσ).mono ?_)
  rintro s ⟨hs, hc⟩
  refine ⟨hs, ?_⟩
  change g (content z s) = y
  rw [show content z s = r.1 from hc]
  exact hy.symm

theorem lossless_readI (z : Z) (upd : Finset S × M → Option X → Finset S × M)
    (g : Option X → α) : (readI m₀ z upd g B).Lossless :=
  (lossless_read m₀ _ _ _).bind fun _ ↦
    ((SubInstrument.lossless_relabel _).frame _).bind fun _ ↦ DSubInstrument.lossless_ret _ _

theorem keeps_recordI (T : Finset S) (z : Z) : Keeps z (recordI (X := X) (Z := Z) m₀ T B) :=
  Keeps.bind (fun r _ hσ ↦ fresh_record m₀ T r _ hσ) fun _ ↦
    Keeps.bind (keeps_frame z _) fun _ ↦ keeps_pure z _

theorem keepsS_recordI (T : Finset S) {C : Set Z} {G : Set (HwReg X Z (Finset S × M))}
    (hG : Local C G) : KeepsS G (recordI (X := X) (Z := Z) m₀ T B) :=
  KeepsS.bind (fun r _ hσ ↦ supp_record m₀ hG T r _ hσ) fun _ ↦
    KeepsS.bind (keepsS_frame G _) fun _ ↦ keepsS_pure G _

theorem dsupp_recordI (T : Finset S) {G : Set (HwReg X Z (Finset S × M))} (hG : DbFree G)
    {σ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ}
    (hσ : DSupp G σ) : DSupp G ((recordI (X := X) (Z := Z) m₀ T B).branch () σ) :=
  dsupp_bind _ _ () σ fun r ↦ dsupp_bind _ _ () _ fun _ ↦ dsupp_pure _ () fun _ ↦
    dsupp_frame _ _ (dsupp_record m₀ hG T r _ hσ)

theorem lossless_recordI (T : Finset S) : (recordI (X := X) (Z := Z) m₀ T B).Lossless :=
  (lossless_record m₀ T _).bind fun _ ↦
    ((SubInstrument.lossless_relabel _).frame _).bind fun _ ↦ DSubInstrument.lossless_ret _ _

end ports

/-! ## The scan -/

section scan

variable [Params] {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) (upd : Input → Finset S × M → Option DigestResponse → Finset S × M)
  (A : PublicParameter) (d : PublicData) (msg : Message) {B : QReg}

/-- The read of the signer's input `x`, with the memory update `upd x`. -/
noncomputable def askI (B : QReg) (x : Input) :=
  readI (X := DigestResponse) (Z := Address) m₀ (address x.val) (upd x)
    (fun o ↦ Qrom.Graph.out (o.getD 0)) B

/-- **The stopped scan** of the bases `bs`, one read per base until a landed digest. -/
noncomputable def scanI (B : QReg) : List Base →
    SubInstrument (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D)
      (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D) (List (Base × HashOutput))
  | [] => SubInstrument.pure []
  | b :: bs => (askI m₀ upd B (digestInput A d msg b)).bind fun y ↦
      if digestLands y then SubInstrument.pure [(b, y)] else (scanI B bs).map ((b, y) :: ·)

theorem scanI_nil : scanI m₀ upd A d msg B [] = SubInstrument.pure [] := rfl

theorem scanI_cons (b : Base) (bs : List Base) :
    scanI m₀ upd A d msg B (b :: bs) = (askI m₀ upd B (digestInput A d msg b)).bind fun y ↦
      if digestLands y then SubInstrument.pure [(b, y)]
      else (scanI m₀ upd A d msg B bs).map ((b, y) :: ·) := rfl

/-- The decompressed window reports the transcript `tr`, on any record memory. -/
def RepM {N : Type} (tr : List (Base × HashOutput)) : Set (HwReg DigestResponse Address N) :=
  {s | ∀ q ∈ tr, Qrom.Graph.out ((content (cell A d msg q.1) s).getD 0) = q.2}

theorem dbFree_repM {N : Type} [Fintype N] [DecidableEq N] (tr : List (Base × HashOutput)) :
    DbFree (RepM (N := N) A d msg tr) :=
  fun s s' hs h1 h2 q hq ↦ by
    have e : content (cell A d msg q.1) s' = content (cell A d msg q.1) s := by
      change (s'.2.1.1 _).or (s'.1.1 _) = (s.2.1.1 _).or (s.1.1 _)
      rw [h1, h2]
    rw [e]
    exact hs q hq

/-- On the scalar record memory `RepM` is `Trial.Rep`. -/
theorem repM_eq_rep {S' : Type} (tr : List (Base × HashOutput)) :
    RepM (N := Finset S' × Qrom.Assembly.Selector.Memory) A d msg tr = Rep (S := S') A d msg tr := rfl

/-- **Exact stopped-scan law**: on a substate fresh at every (distinct) window cell, the
transcript weights are those of the stopped scan of independent uniform outputs. -/
theorem pay_scanI (bs : List Base) (hbs : (bs.map (cell A d msg)).Nodup)
    (ρ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D))
    (hρ : ∀ b ∈ bs, Fresh (cell A d msg b) ρ.matrix) (c : List (Base × HashOutput) → ℝ≥0∞) :
    pay (scanI m₀ upd A d msg B bs) ρ c = Cut.wt ρ * trLaw digestLands bs c := by
  induction bs generalizing ρ c with
  | nil => rw [scanI_nil, pay_pure]; rfl
  | cons b bs ih =>
    rw [List.map_cons, List.nodup_cons] at hbs
    have hb := hρ b List.mem_cons_self
    let G : HashOutput → ℝ≥0∞ := fun y ↦
      if digestLands y then c [(b, y)] else trLaw digestLands bs fun tr ↦ c ((b, y) :: tr)
    have hstep : ∀ y, pay (if digestLands y then SubInstrument.pure [(b, y)]
        else (scanI m₀ upd A d msg B bs).map ((b, y) :: ·))
        ((askI m₀ upd B (digestInput A d msg b)).post ρ y) c =
        Cut.wt ((askI m₀ upd B (digestInput A d msg b)).post ρ y) * G y := by
      intro y
      by_cases hy : digestLands y = true
      · rw [ite_eq_left hy, pay_pure]
        simp only [G, ite_eq_left hy]
      · rw [ite_eq_right hy, pay_map]
        simp only [G, ite_eq_right hy]
        refine ih hbs.2 _ (fun b' hb' ↦ ?_) _
        have hne : cell A d msg b' ≠ address (digestInput A d msg b).val := fun h ↦ by
          have h' : cell A d msg b = cell A d msg b' := h.symm
          exact hbs.1 (h' ▸ List.mem_map_of_mem hb')
        exact keeps_readI m₀ hne _ _ y _ (hρ b' (List.mem_cons_of_mem _ hb'))
    rw [scanI_cons, pay_bind]
    simp only [hstep]
    exact (pay_readI m₀ _ _ _ ρ hb G).trans
      (congrArg _ (avg_equiv (bitsEquiv 256).symm G))

/-- The same law against the uniform independent table. -/
theorem pay_scanI_avg (bs : List Base) (hbs : (bs.map (cell A d msg)).Nodup)
    (ρ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D))
    (hρ : ∀ b ∈ bs, Fresh (cell A d msg b) ρ.matrix) (c : List (Base × HashOutput) → ℝ≥0∞) :
    pay (scanI m₀ upd A d msg B bs) ρ c =
      Cut.wt ρ * avg fun f : Base → HashOutput ↦ c (grindR digestLands f bs) := by
  rw [pay_scanI m₀ upd A d msg bs hbs ρ hρ, avg_grindR digestLands hbs.of_map]

/-- **Unconsumed cells stay fresh.** -/
theorem fresh_scanI (bs : List Base) (tr : List (Base × HashOutput)) {z : Address}
    (hz : ∀ q ∈ tr, cell A d msg q.1 ≠ z)
    {ρ : Matrix (B × HwReg DigestResponse Address (Finset S × M))
      (B × HwReg DigestResponse Address (Finset S × M)) ℂ} (hρ : Fresh z ρ) :
    Fresh z ((scanI m₀ upd A d msg B bs).branch tr ρ) := by
  induction bs generalizing tr ρ with
  | nil =>
    rw [scanI_nil]
    exact keeps_pure z _ tr ρ hρ
  | cons b bs ih =>
    rw [scanI_cons]
    erw [DSubInstrument.branch_bind_apply]
    refine Fresh.tsum fun y ↦ ?_
    by_cases hy : digestLands y = true
    · simp only [ite_eq_left hy]
      by_cases ht : tr = [(b, y)]
      · subst ht
        erw [SubInstrument.branch_pure_self]
        exact keeps_readI m₀ (hz (b, y) List.mem_cons_self).symm _ _ y _ hρ
      · rw [SubInstrument.branch_pure_of_ne ht, LinearMap.zero_apply]
        exact fresh_zero z
    · simp only [ite_eq_right hy]
      rw [SubInstrument.branch_map_apply]
      refine Fresh.tsum fun t ↦ ?_
      have ht : (b, y) :: t.1 = tr := t.2
      rw [← ht] at hz
      exact ih t.1 (fun q hq ↦ hz q (List.mem_cons_of_mem _ hq))
        (keeps_readI m₀ (hz (b, y) List.mem_cons_self).symm _ _ y _ hρ)

/-- **Untouched cells**: a support property local off `C` survives a scan reading only `C`. -/
theorem supp_scanI (bs : List Base) (tr : List (Base × HashOutput)) {C : Set Address}
    {G : Set (HwReg DigestResponse Address (Finset S × M))} (hG : Local C G)
    (htr : ∀ q ∈ tr, cell A d msg q.1 ∈ C)
    {ρ : Matrix (B × HwReg DigestResponse Address (Finset S × M))
      (B × HwReg DigestResponse Address (Finset S × M)) ℂ} (hρ : Supp G ρ) :
    Supp G ((scanI m₀ upd A d msg B bs).branch tr ρ) := by
  induction bs generalizing tr ρ with
  | nil =>
    rw [scanI_nil]
    exact keepsS_pure G _ tr ρ hρ
  | cons b bs ih =>
    rw [scanI_cons]
    erw [DSubInstrument.branch_bind_apply]
    refine Supp.tsum fun y ↦ ?_
    by_cases hy : digestLands y = true
    · simp only [ite_eq_left hy]
      by_cases ht : tr = [(b, y)]
      · subst ht
        erw [SubInstrument.branch_pure_self]
        exact keepsS_readI m₀ hG (htr (b, y) List.mem_cons_self) _ _ y _ hρ
      · rw [SubInstrument.branch_pure_of_ne ht, LinearMap.zero_apply]
        exact supp_zero G
    · simp only [ite_eq_right hy]
      rw [SubInstrument.branch_map_apply]
      refine Supp.tsum fun t ↦ ?_
      have ht : (b, y) :: t.1 = tr := t.2
      rw [← ht] at htr
      exact ih t.1 (fun q hq ↦ htr q (List.mem_cons_of_mem _ hq))
        (keepsS_readI m₀ hG (htr (b, y) List.mem_cons_self) _ _ y _ hρ)

theorem dsupp_askI (x : Input) {G : Set (HwReg DigestResponse Address (Finset S × M))}
    (hG : DbFree G) (y : HashOutput)
    {σ : Matrix (B × HwReg DigestResponse Address (Finset S × M))
      (B × HwReg DigestResponse Address (Finset S × M)) ℂ} (hσ : DSupp G σ) :
    DSupp (G ∩ {s | Qrom.Graph.out ((content (address x.val) s).getD 0) = y})
      ((askI m₀ upd B x).branch y σ) :=
  dsupp_readI m₀ hG _ _ _ y hσ

/-- **Decompressed contents**: every property of the decompressed databases and the hardwired
cells survives, and every cell read in the returned transcript reads as reported. -/
theorem dsupp_scanI (bs : List Base) (tr : List (Base × HashOutput))
    {G : Set (HwReg DigestResponse Address (Finset S × M))} (hG : DbFree G)
    {ρ : Matrix (B × HwReg DigestResponse Address (Finset S × M))
      (B × HwReg DigestResponse Address (Finset S × M)) ℂ} (hρ : DSupp G ρ) :
    DSupp (G ∩ RepM A d msg tr) ((scanI m₀ upd A d msg B bs).branch tr ρ) := by
  induction bs generalizing tr G ρ with
  | nil =>
    rw [scanI_nil]
    refine dsupp_pure (G := G ∩ RepM A d msg tr) [] tr fun h ↦
      DSupp.mono (G' := G ∩ RepM A d msg tr) (fun s hs ↦ ⟨hs, ?_⟩) hρ
    subst h
    intro q hq
    simp at hq
  | cons b bs ih =>
    rw [scanI_cons]
    refine dsupp_bind _ _ tr ρ fun y ↦ ?_
    have hσ := dsupp_askI m₀ upd (digestInput A d msg b) hG y hρ
    by_cases hy : digestLands y = true
    · simp only [ite_eq_left hy]
      refine dsupp_pure _ tr fun ht ↦ hσ.mono ?_
      subst ht
      rintro s ⟨hs, hc⟩
      refine ⟨hs, fun q hq ↦ ?_⟩
      rw [List.mem_singleton] at hq
      subst hq
      exact hc
    · simp only [ite_eq_right hy]
      erw [SubInstrument.branch_map_apply]
      refine DSupp.tsum fun t ↦ ?_
      have ht : (b, y) :: t.1 = tr := t.2
      refine (ih t.1 (G := G ∩ {s | Qrom.Graph.out
        ((content (address (digestInput A d msg b).val) s).getD 0) = y})
        (hG.inter (dbFree_content (S := S) (address (digestInput A d msg b).val)
          (fun o ↦ Qrom.Graph.out (o.getD 0) = y))) hσ).mono ?_
      rintro s ⟨⟨hs, hc⟩, hr⟩
      refine ⟨hs, fun q hq ↦ ?_⟩
      rw [← ht] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hc
      · exact hr q hq

/-- **Repeated scans**: from a substate whose decompressed window reports the stopped transcript
`grindR digestLands g bs`, every other transcript has the zero branch. -/
theorem scan_fixedI (bs : List Base) (g : Base → HashOutput)
    {ρ : Matrix (B × HwReg DigestResponse Address (Finset S × M))
      (B × HwReg DigestResponse Address (Finset S × M)) ℂ}
    (hρ : DSupp (RepM A d msg (grindR digestLands g bs)) ρ) (tr : List (Base × HashOutput))
    (hne : tr ≠ grindR digestLands g bs) :
    (scanI m₀ upd A d msg B bs).branch tr ρ = 0 := by
  induction bs generalizing tr ρ with
  | nil =>
    rw [scanI_nil]
    exact LinearMap.congr_fun (SubInstrument.branch_pure_of_ne hne) ρ
  | cons b bs ih =>
    have hg : grindR digestLands g (b :: bs) =
        (b, g b) :: if digestLands (g b) then [] else grindR digestLands g bs := rfl
    have hfix := dsupp_askI m₀ upd (B := B) (digestInput A d msg b) (dbFree_repM A d msg _) (g b) hρ
    rw [scanI_cons]
    erw [DSubInstrument.branch_bind_apply]
    refine (tsum_congr fun y ↦ ?_).trans tsum_zero
    by_cases hyg : y = g b
    · subst hyg
      by_cases hy : digestLands (g b) = true
      · simp only [ite_eq_left hy]
        rw [hg, ite_eq_left hy] at hne
        exact LinearMap.congr_fun (SubInstrument.branch_pure_of_ne hne) _
      · simp only [ite_eq_right hy]
        rw [hg, ite_eq_right hy] at hne hρ hfix
        erw [SubInstrument.branch_map_apply]
        refine (tsum_congr fun t ↦ ?_).trans tsum_zero
        have ht : (b, g b) :: t.1 = tr := t.2
        refine ih (hfix.mono ?_) t.1 fun h ↦ hne (by rw [← ht, h])
        rintro s ⟨hs, -⟩ q hq
        exact hs q (List.mem_cons_of_mem _ hq)
    · have h0 : (askI m₀ upd B (digestInput A d msg b)).branch y ρ = 0 := by
        refine eq_zero_of_dsupp_empty ((dsupp_askI m₀ upd (digestInput A d msg b)
          (dbFree_repM A d msg _) y hρ).mono ?_)
        rintro s ⟨hs, hc⟩
        exact hyg (hc.symm.trans (hs (b, g b) (by rw [hg]; exact List.mem_cons_self)))
      rw [h0, map_zero]

/-- The scan loses no weight. -/
theorem lossless_scanI (bs : List Base) : (scanI m₀ upd A d msg B bs).Lossless := by
  induction bs with
  | nil => exact DSubInstrument.lossless_ret _ _
  | cons b bs ih =>
    rw [scanI_cons]
    refine (lossless_readI m₀ _ _ _).bind fun y ↦ ?_
    split
    · exact DSubInstrument.lossless_ret _ _
    · rw [SubInstrument.map_eq_bind_pure]
      exact ih.bind fun _ ↦ DSubInstrument.lossless_ret _ _

/-- **Repeated scans keep the whole weight on the fixed transcript.** -/
theorem wt_scan_fixedI (bs : List Base) (g : Base → HashOutput)
    (ρ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D))
    (hρ : DSupp (RepM A d msg (grindR digestLands g bs)) ρ.matrix) :
    Cut.wt ((scanI m₀ upd A d msg B bs).post ρ (grindR digestLands g bs)) = Cut.wt ρ := by
  have h := pay_one_of_lossless (lossless_scanI m₀ upd A d msg (B := B) bs) ρ
  rw [pay, tsum_eq_single (grindR digestLands g bs) fun tr htr ↦ by
    rw [Cut.wt, DSubInstrument.matrix_post, scan_fixedI m₀ upd A d msg bs g hρ tr htr,
      Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero, zero_mul]] at h
  rwa [mul_one] at h

end scan

/-! ## The scalar scan and the lifted scan are instances -/

section lens

universe uI uA uB uC uD

variable {I : Type uI} {P : IPFunctor.Endo.{uI, uA, uB} I} {Q : IPFunctor.Endo.{uI, uC, uD} I}

theorem cast_ibind {X Y : I → Type} {i j : I} (e : i = j) (t : IFreeM Q X i)
    (g : ∀ s, X s → IFreeM Q Y s) : (e ▸ t).bind g = e ▸ t.bind g := by
  cases e
  rfl

/-- A lens transport commutes with sequencing. -/
theorem mapLens_ibind (l : IPFunctor.Lens P Q) {X Y : I → Type} {s : I} (x : IFreeM P X s)
    (g : ∀ s', X s' → IFreeM P Y s') :
    (x.bind g).mapLens l = (x.mapLens l).bind fun s' y ↦ (g s' y).mapLens l := by
  induction x with
  | pure x => rfl
  | liftBind a r ih =>
    rw [IFreeM.bind_liftBind, IFreeM.mapLens_liftBind, IFreeM.mapLens_liftBind,
      IFreeM.bind_liftBind]
    congr 1
    funext d
    rw [ih, cast_ibind]

end lens

theorem liftR_bind₂ {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {n : ℕ} {S : Type} [DecidableEq S] {M : Type} (u : Fin n) {A B C : QReg} {α β : Type}
    (x : QComp (recHwSpec X Z S M) A B α) (k : α → QComp (recHwSpec X Z S M) B C β) :
    liftR u (QuantumComp₂.bind x k) = QuantumComp₂.bind (liftR u x) fun a ↦ liftR u (k a) := by
  refine (mapLens_ibind _ x _).trans ?_
  congr 1
  funext s p
  rcases p with ⟨rfl, a⟩
  rfl

section bridge

variable [Params] {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] (v : (s : S) → D s) (m₀ : Finset S × Selector.Memory)
  (A : PublicParameter) (d : PublicData) (msg : Message) {B : QReg}

/-- The scalar record update of the signer's read. -/
noncomputable def stepU (x : Input) (m : Finset S × Selector.Memory) (o : Option DigestResponse) :
    Finset S × Selector.Memory :=
  (m.1, Selector.step A x m.2 o)

/-- **The scalar scan is an instance.** -/
theorem scanRun_eq_scanI (bs : List Base) :
    scanRun v m₀ A d msg (B := B) bs = scanI m₀ (stepU A) A d msg B bs := by
  induction bs with
  | nil => exact scanRun_nil v m₀ A d msg
  | cons b bs ih =>
    rw [scanRun_cons, scanI_cons, run_ask']
    simp only [ih]
    rfl

/-- **The scalar fetch is a record.** -/
theorem fetchRun_eq_recordI (f : Fetch D Unit) :
    (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
      (realizeT v (f.next fun _ ↦ QuantumComp₂.pure () :
        Stage DigestResponse Address D Selector.Memory (fun _ ↦ True) B Unit)) =
    recordI (X := DigestResponse) (Z := Address) m₀ f.need B :=
  run_fetch v m₀ f


variable {n : ℕ} (u : Fin n) (vₙ : (c : Fin n × S) → TagVal D c)
  (mₙ : Finset (Fin n × S) × (Fin n → Selector.Memory))

/-- The record update of user `u`'s read in the global memory. -/
noncomputable def tagStepU (x : Input) :=
  tagUpd (n := n) u (stepU (S := S) A x)

/-- **User `u`'s lifted read** is a read with the tagged update. -/
theorem run_liftR_ask (x : Input) :
    (runtimeR (X := DigestResponse) (Z := Address) mₙ).run₂ .instruments
      (liftR u (realizeT (localVals vₙ u) (Staged.ask (D := D) A B x))) =
    askI mₙ (tagStepU A u) B x := by
  have hp : liftR u (realizeT (localVals vₙ u) (Staged.ask (D := D) A B x)) =
      (QuantumComp₂.query (L := LocalSig.instruments)
        (spec := recHwSpec DigestResponse Address (Fin n × S) (Fin n → Selector.Memory))
        (readPort (address x.val) (tagStepU A u x)) B
        (readIn (address x.val) (tagStepU A u x) B)).bind fun r ↦
          (QComp.act (A := QReg.of ((recHwSpec DigestResponse Address (Fin n × S)
            (Fin n → Selector.Memory)).Out (readPort (address x.val) (tagStepU A u x)) × B))
            (B := B) (SubInstrument.relabel (readOut (address x.val) (tagStepU A u x) B))).bind
              fun _ ↦ QuantumComp₂.pure (Qrom.Graph.out (r.1.getD 0)) := rfl
  rw [hp, run₂_query_bind]
  refine congrArg _ (funext fun r ↦ ?_)
  rw [run₂_act_bind]
  simp only [run₂_pure]

/-- **User `u`'s lifted scan** is the scan with the tagged update: only `u`'s memory moves. -/
theorem run_liftR_scan (bs : List Base) :
    (runtimeR (X := DigestResponse) (Z := Address) mₙ).run₂ .instruments
      (liftR u (realizeT (localVals vₙ u) (scanStage (D := D) (B := B) A d msg bs))) =
    scanI mₙ (tagStepU A u) A d msg B bs := by
  induction bs with
  | nil => exact (runtimeR (X := DigestResponse) (Z := Address) mₙ).run₂_pure .instruments _
  | cons b bs ih =>
    unfold scanStage at ih ⊢
    change (runtimeR (X := DigestResponse) (Z := Address) mₙ).run₂ .instruments
      (liftR u (realizeT (localVals vₙ u) ((Staged.ask A B (digestInput A d msg b)).bind fun y ↦
        runStage (Staged.ask A B) QuantumComp₂.pure
          (if digestLands y then .pure [(b, y)] else ((b, y) :: ·) <$> search A d msg bs)))) = _
    rw [realizeT_bind₂]
    erw [liftR_bind₂, run₂_bind]
    rw [run_liftR_ask, scanI_cons]
    refine congrArg _ (funext fun y ↦ ?_)
    split
    · exact (runtimeR (X := DigestResponse) (Z := Address) mₙ).run₂_pure .instruments _
    · rw [runStage_map, QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
      erw [liftR_bind₂, run₂_bind]
      rw [ih, SubInstrument.map_eq_bind_pure]
      exact congrArg _ (funext fun tr ↦
        (runtimeR (X := DigestResponse) (Z := Address) mₙ).run₂_pure .instruments _)

/-- **User `u`'s lifted disclosure** is the record of the tagged label set. -/
theorem run_liftR_fetch {α : Type} (f : Fetch D α) :
    (runtimeR (X := DigestResponse) (Z := Address) mₙ).run₂ .instruments
      (liftR u (realizeT (localVals vₙ u) (f.next fun _ ↦ QuantumComp₂.pure () :
        Stage DigestResponse Address D Selector.Memory (fun _ ↦ True) B Unit))) =
    recordI (X := DigestResponse) (Z := Address) mₙ (f.need.map (tagEmb u)) B := by
  have hp : liftR u (realizeT (localVals vₙ u) (f.next fun _ ↦ QuantumComp₂.pure () :
      Stage DigestResponse Address D Selector.Memory (fun _ ↦ True) B Unit)) =
      (QuantumComp₂.query (L := LocalSig.instruments)
        (spec := recHwSpec DigestResponse Address (Fin n × S) (Fin n → Selector.Memory))
        (.inr (f.need.map (tagEmb u))) B
        (recIn (X := DigestResponse) (Z := Address) (M := Fin n → Selector.Memory)
          (f.need.map (tagEmb u)) B)).bind fun _ ↦
          (QComp.act (A := QReg.of ((recHwSpec DigestResponse Address (Fin n × S)
            (Fin n → Selector.Memory)).Out (.inr (f.need.map (tagEmb u))) × B)) (B := B)
            (SubInstrument.relabel (recOut (X := DigestResponse) (Z := Address)
              (M := Fin n → Selector.Memory) (f.need.map (tagEmb u)) B))).bind fun _ ↦
              QuantumComp₂.pure () := rfl
  rw [hp, run₂_query_bind]
  refine congrArg _ (funext fun r ↦ ?_)
  rw [run₂_act_bind]
  simp only [run₂_pure]

end bridge

/-! ## Scanned substates -/

section scanned

variable [Params] {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) (upd : Input → Finset S × M → Option DigestResponse → Finset S × M)
  (T : Finset S) (A : PublicParameter) (d : PublicData) (msg : Message) (bs : List Base)
  {B : QReg}

/-- **The scanned substate**: the record of the disclosure `T`, then the scan of `bs`, at the
transcript `tr`. -/
noncomputable def scannedI (ρ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D))
    (tr : List (Base × HashOutput)) :=
  (scanI m₀ upd A d msg B bs).post ((recordI (X := DigestResponse) (Z := Address) m₀ T B).post ρ ()) tr

variable (ρ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D))

/-- **Exact transcript law on fresh support**: the transcripts of the actual scan have the law of
the stopped scan of an independent uniform table, exhaustion included. -/
theorem pay_scannedI (hbs : (bs.map (cell A d msg)).Nodup)
    (hρ : ∀ b ∈ bs, Fresh (cell A d msg b) ρ.matrix) (c : List (Base × HashOutput) → ℝ≥0∞) :
    ∑' tr, Cut.wt (scannedI m₀ upd T A d msg bs ρ tr) * c tr =
      Cut.wt ρ * avg fun f : Base → HashOutput ↦ c (grindR digestLands f bs) := by
  have h := pay_scanI_avg m₀ upd A d msg bs hbs
    ((recordI (X := DigestResponse) (Z := Address) m₀ T B).post ρ ())
    (fun b hb ↦ keeps_recordI m₀ T _ () ρ.matrix (hρ b hb)) c
  rw [wt_post_unit (lossless_recordI m₀ T) ρ] at h
  exact h

/-- **Exact weight of each transcript**: the stopped-trajectory probability times the weight. -/
theorem wt_scannedI (hbs : (bs.map (cell A d msg)).Nodup)
    (hρ : ∀ b ∈ bs, Fresh (cell A d msg b) ρ.matrix) (tr : List (Base × HashOutput)) :
    Cut.wt (scannedI m₀ upd T A d msg bs ρ tr) = Cut.trajectory digestLands bs tr * Cut.wt ρ := by
  rw [mul_comm, Cut.trajectory, ← pay_scannedI m₀ upd T A d msg bs ρ hbs hρ
    fun t ↦ if t = tr then 1 else 0,
    tsum_eq_single tr fun t ht ↦ by rw [ite_eq_right ht, mul_zero], ite_eq_left rfl, mul_one]

/-- **Unconsumed cells stay fresh** through the disclosure and the scan. -/
theorem fresh_scannedI (tr : List (Base × HashOutput)) {z : Address}
    (hz : ∀ q ∈ tr, cell A d msg q.1 ≠ z) (hρ : Fresh z ρ.matrix) :
    Fresh z (scannedI m₀ upd T A d msg bs ρ tr).matrix :=
  fresh_scanI m₀ upd A d msg bs tr hz (keeps_recordI m₀ T z () ρ.matrix hρ)

/-- **Untouched cells**: a support property local off `C` survives to any transcript in `C`. -/
theorem supp_scannedI (tr : List (Base × HashOutput)) {C : Set Address}
    {G : Set (HwReg DigestResponse Address (Finset S × M))} (hG : Local C G)
    (htr : ∀ q ∈ tr, cell A d msg q.1 ∈ C) (hρ : Supp G ρ.matrix) :
    Supp G (scannedI m₀ upd T A d msg bs ρ tr).matrix :=
  supp_scanI m₀ upd A d msg bs tr hG htr (keepsS_recordI m₀ T hG () ρ.matrix hρ)

/-- The same on the retain of `G` chosen for the transcript. -/
theorem supp_scannedI_retain (tr : List (Base × HashOutput)) {C : Set Address}
    (G : Set (HwReg DigestResponse Address (Finset S × M))) (hG : Local C G)
    (htr : ∀ q ∈ tr, cell A d msg q.1 ∈ C) :
    Supp G (scannedI m₀ upd T A d msg bs (Cut.retain {a | a.2 ∈ G} ρ) tr).matrix :=
  supp_scannedI m₀ upd T A d msg bs _ tr hG htr (supp_retain G ρ)

/-- **Decompressed contents**: the decompressed window reports the transcript. -/
theorem dsupp_scannedI (tr : List (Base × HashOutput))
    {G : Set (HwReg DigestResponse Address (Finset S × M))} (hG : DbFree G)
    (hρ : DSupp G ρ.matrix) :
    DSupp (G ∩ RepM A d msg tr) (scannedI m₀ upd T A d msg bs ρ tr).matrix :=
  dsupp_scanI m₀ upd A d msg bs tr hG (dsupp_recordI m₀ T hG hρ)

/-- **Repeated scans**: a decompressed window reporting a stopped transcript forces it. -/
theorem scannedI_fixed (g : Base → HashOutput)
    (hρ : DSupp (RepM A d msg (grindR digestLands g bs)) ρ.matrix)
    (tr : List (Base × HashOutput)) (hne : tr ≠ grindR digestLands g bs) :
    (scannedI m₀ upd T A d msg bs ρ tr).matrix = 0 :=
  scan_fixedI m₀ upd A d msg bs g (dsupp_recordI m₀ T (dbFree_repM A d msg _) hρ) tr hne

/-- **Repeated scans keep the whole weight** on the fixed transcript. -/
theorem wt_scannedI_fixed (g : Base → HashOutput)
    (hρ : DSupp (RepM A d msg (grindR digestLands g bs)) ρ.matrix) :
    Cut.wt (scannedI m₀ upd T A d msg bs ρ (grindR digestLands g bs)) = Cut.wt ρ := by
  rw [← wt_post_unit (lossless_recordI m₀ T (B := B)) ρ]
  exact wt_scan_fixedI m₀ upd A d msg bs g _ (dsupp_recordI m₀ T (dbFree_repM A d msg _) hρ)

/-- A payoff of the scanned substate is a weight in the input. -/
theorem weight_scannedI (tr : List (Base × HashOutput))
    {g : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D) → ℝ≥0∞}
    (hg : Cut.Weight _ g) :
    Cut.Weight _ (fun σ ↦ g (scannedI m₀ upd T A d msg bs σ tr)) :=
  (hg.branch (scanI m₀ upd A d msg B bs) tr).branch
    (recordI (X := DigestResponse) (Z := Address) m₀ T B) ()

end scanned

end leanSphincs.QuantumGame.Multi.Shared

end
