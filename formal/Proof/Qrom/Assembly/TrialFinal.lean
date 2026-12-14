module

public import Proof.Qrom.Assembly.TrialKeep
public import Proof.Qrom.Assembly.ReserveBook
public import Proof.Qrom.Assembly.WindowFree
public import Proof.Qrom.Assembly.Split
public import Proof.Quantum.StaticWave.TotalDB

@[expose] public section

/-!
# `Stable` through a whole first request

`stable_tail`: from a `Stable` substate at journal `j`, the post-state of the actual request
continuation `tailRun` on the scanned substate (any response) is `Stable` at any journal `j'` whose
pages are those of `j` and the new page, given the hardware of `j'` on that post-state.

* The decompressed no-bottom support survives every run (`TotalDB`).
* The fixed trial sector and the decompressed pages (`DRep`) survive the continuation because its
  installation never programs a trial cell or a digest cell (`tail_free`, from the lengths of the
  installed inputs, `42 + 20 k`, against `66` and `120`), so its runs have zero charge on them
  (`Trial.dsupp_run_charge_zero`).
* `Rep` and `DRep` agree since digest cells are never hardwired (`wfree_of_hardware`).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open IPFunctor Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Security.GraphView Concrete Completeness _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

attribute [local instance] storeDec

variable (p : Profile) (P : Word) (w : @World p.params)

/-- Lengths of installed inputs never reach `ZMod 843`. -/
theorem ne_inst_length {n : ℕ} (hn : n < 843) {k : ℕ} (hk : k ≤ 40) (h : n ≠ 42 + 20 * k) :
    (n : ZMod 843) ≠ ((42 + 20 * k : ℕ) : ZMod 843) := by
  intro heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)] at hv
  exact h hv

/-- The cells a set of zero installation charge must avoid. -/
def AvoidsInstall (T : Finset Address) : Prop :=
  ∀ z ∈ T, ∀ k ≤ 40, z.1 ≠ ((42 + 20 * k : ℕ) : ZMod 843)

theorem emit_free_of (B : QReg) (s : @Graph.Act p.params) (T : Finset Address)
    (hT : AvoidsInstall T) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (emit B (par p P (tab w)) (reader p P (tab w)) s))
      (portCharge (trialCharge T)) 0 := by
  let _ := p.params
  refine fetch_cost_get w _ _ rfl ?_
  refine Fetch.cost w _ (fun _ ↦ rfl) _ fun _ ↦ put_cost p B w _ _ _ ?_
  have he := payload_eq p P (tab w) (rows w) s
  rw [assign_rows_tab] at he
  rw [he, trialCharge, ite_eq_right]
  intro ht
  obtain ⟨k,hk,hlen⟩ := Graph.length_input (Graph.parT (Graph.shakeOf P (tab w)) (decSeed zeros))
    (Graph.otsT (Graph.shakeOf P (tab w)) (decSeed zeros))
    (Graph.ftsT (Graph.shakeOf P (tab w)) (decSeed zeros))
    (Graph.surT (Graph.shakeOf P (tab w)) (decSeed zeros)) s (rows w)
  exact hT _ ht k hk (by rw [← hlen]; rfl)

theorem install_free_of (B : QReg) (g : @Batch p.params) (T : Finset Address)
    (hT : AvoidsInstall T) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (install p P (tab w) B g)) (portCharge (trialCharge T)) 0 := by
  let _ := p.params
  exact batch_zero _ fun s _ ↦ emit_free_of p P w B s T hT

/-- **The continuation of a request has zero charge on any cells the installation avoids.** -/
theorem tail_free {A E : QReg} (e : A ≃ U × E) (tr : List (Base × HashOutput))
    (T : Finset Address) (hT : AvoidsInstall T) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w
      ((Trial.tailStage (schedule p P (tab w)) (par p P (tab w)) (Option.map encSignature)
        (fun a f ↦ install p P (tab w) A (some (a, f))) (2^19) tr).bind fun r ↦
          (QComp.act (A := A) (B := QReg.of (U × E)) (SubInstrument.relabel e)).bind fun _ ↦
            QuantumComp₂.pure r)) (portCharge (trialCharge T)) 0 := by
  let _ := p.params
  rw [realizeT_bind₂]
  refine FreeM₂.isChargeBound_bind (n₂ := 0) ?_ fun r ↦
    (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨le_rfl, fun _ ↦ IFreeM.isChargeBound_pure _ _⟩
  unfold Trial.tailStage
  split
  · exact IFreeM.isChargeBound_pure _ _
  · refine Fetch.cost w _ (fun _ ↦ rfl) _ fun d' ↦ ?_
    refine IFreeM.IsChargeBound.mono (run_cost w _ (c := 0)
      (fun x ↦ ask_charge p _ (r := 0) (fun _ ↦ le_rfl) w (par p P (tab w)) A x) (n := 0)
      (fun a ↦ ?_) _ _ (within_sequence _ (fun l ↦ within_tryWord _ d' _ l _ 0))) (by simp)
    split
    · exact IFreeM.isChargeBound_pure _ _
    · rw [realizeT_bind₂]
      exact FreeM₂.isChargeBound_bind (n₂ := 0) (install_free_of p P w A _ T hT) fun _ ↦
        Fetch.cost w _ (fun _ ↦ rfl) _ fun _ ↦ IFreeM.isChargeBound_pure _ _

theorem avoids_trialSet : letI := p.params; AvoidsInstall (trialSet p P w) := by
  let _ := p.params
  intro z hz k hk heq
  have hl := trial_length (par p P (tab w)) (trialData p P w) hz
  rw [hl] at heq
  exact ne_inst_length (n := 66) (by norm_num) hk (by omega) heq

theorem digest_cell_fst (m : Req) (b : Base) :
    letI := p.params
    (Trial.cell (parameter p P w) (data p P w) (decMessage m) b).1 = ((120 : ℕ) : ZMod 843) := by
  let _ := p.params
  change ((digestInput (parameter p P w) (data p P w) (decMessage m) b).val.length : ZMod 843) = _
  congr 1
  exact location_len (parameter p P w) (data p P w) m b

theorem avoids_cellsOf (m : Req) (tr : List (Base × HashOutput)) :
    letI := p.params
    AvoidsInstall (Trial.cellsOf (parameter p P w) (data p P w) (decMessage m) tr) := by
  let _ := p.params
  intro z hz k hk heq
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  rw [digest_cell_fst] at heq
  exact ne_inst_length (n := 120) (by norm_num) hk (by omega) heq

/-- Installed cells are never digest cells. -/
theorem installed_ne_cell (j : @Journal p.params) {z : Address} (hz : installed p P w j z)
    (m : Req) (b : Base) :
    letI := p.params
    z ≠ Trial.cell (parameter p P w) (data p P w) (decMessage m) b := by
  let _ := p.params
  obtain ⟨t, rfl⟩ := installed_cell p P w j hz
  intro heq
  have h1 := congrArg Prod.fst heq
  rw [digest_cell_fst] at h1
  obtain ⟨k,hk,hlen⟩ := Graph.length_input (Graph.parT (Graph.shakeOf P (tab w)) (decSeed zeros))
    (Graph.otsT (Graph.shakeOf P (tab w)) (decSeed zeros))
    (Graph.ftsT (Graph.shakeOf P (tab w)) (decSeed zeros))
    (Graph.surT (Graph.shakeOf P (tab w)) (decSeed zeros)) t (rows w)
  have h2 : (cellOf P w t).1 = ((42 + 20 * k : ℕ) : ZMod 843) := by rw [← hlen]; rfl
  exact ne_inst_length (n := 120) (by norm_num) hk (by omega) (h1.symm.trans h2)

/-- **Digest cells are never hardwired.** -/
theorem wfree_of_hardware (j : @Journal p.params) (m : Req)
    (tr : List (Base × HashOutput)) {A : QReg} {ρ : SubState (A × (@Trial.Rt p.params).D)}
    (h : letI := p.params; Trial.Supp {s | Hardware p P w j s.2.1} ρ.matrix) :
    letI := p.params
    Trial.Supp (Trial.WFree (parameter p P w) (data p P w) (decMessage m) tr) ρ.matrix := by
  let _ := p.params
  refine QuerySupportedOn.mono h fun s hs q _ ↦ ?_
  exact hs.off _ fun hi ↦ installed_ne_cell p P w j hi m q.1 rfl

variable (H : Digests) {j j' : @Journal p.params} {A E : QReg} (e : A ≃ U × E)

/-- **`Stable` through a request continuation.** -/
theorem stable_tail (r : @Page p.params) (ρ : SubState (A × (@Trial.Rt p.params).D))
    (a : Resp) (hs : Stable p P w H j ρ)
    (hj : letI := p.params; ∀ b, b ∈ j'.pages ↔ b = r ∨ b ∈ j.pages)
    (hw : letI := p.params; Trial.Supp {s | Hardware p P w j' s.2.1}
      ((Trial.tailRun p P w e r.scan).post (Trial.scanned p P w r.msg r.word ρ r.scan) a).matrix) :
    letI := p.params
    Stable p P w H j'
      ((Trial.tailRun p P w e r.scan).post (Trial.scanned p P w r.msg r.word ρ r.scan) a) := by
  let _ := p.params
  set σ := Trial.scanned p P w r.msg r.word ρ r.scan with hσdef
  have hfree : ∀ G, Trial.DbFree G → Trial.DSupp G ρ.matrix → Trial.DSupp G σ.matrix :=
    fun G hG h ↦ (Trial.dsupp_scanned p P w r.msg r.word ρ r.scan hG h).mono
      Set.inter_subset_left
  have hσw : Trial.Supp {s | Hardware p P w j s.2.1} σ.matrix :=
    Trial.supp_scanned p P w r.msg r.word ρ r.scan (C := Set.univ)
      (fun s s' hs hW _ _ ↦ by change Hardware p P w j s'.2.1; rw [hW]; exact hs)
      (fun _ _ ↦ Set.mem_univ _) hs.hw
  have hx := tail_free p P w e r.scan
  constructor
  · exact hw
  · have h1 := hfree {s | NoBotDb s.1} (fun s s' hs h1 _ ↦ by
      change NoBotDb s'.1; rw [h1]; exact hs) hs.total
    unfold Trial.DSupp Trial.Supp Trial.dec at h1 ⊢
    rw [MatrixMap.amplifyLeft_conj] at h1 ⊢
    exact TotalDB.runtimeR_run₂_post_decNoBot empty _ a (ρ := σ) h1
  · have h1 := hfree (Sector.secSet _ (trialSet p P w) H) (fun s s' hs h1 _ ↦ by
      change Sector.SecEvent _ _ s'.1; rw [h1]; exact hs) hs.fixed
    exact Trial.dsupp_run_charge_zero empty (Sector.secSet _ (trialSet p P w) H)
      (Sector.onA_secEvent _ _) (fun _ ↦ Iff.rfl) (trialCharge (trialSet p P w))
      (off_trials (trialSet p P w)) _ (hx _ (avoids_trialSet p P w)) a h1
  · intro b hb
    have hrep : Trial.DSupp (Trial.Rep (parameter p P w) (data p P w) (decMessage b.msg) b.scan)
        σ.matrix := by
      rcases (hj b).mp hb with rfl | hb'
      · exact (Trial.dsupp_scanned p P w b.msg b.word ρ b.scan (G := Set.univ)
          (fun _ _ _ _ _ ↦ Set.mem_univ _)
          (fun i k _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩)).mono Set.inter_subset_right
      · exact hfree _ (Trial.dbFree_rep _ _ _ _) (hs.reads b hb')
    have hd := (Trial.dsupp_rep_iff_drep _ _ _ _
      (wfree_of_hardware p P w j b.msg b.scan hσw)).mp hrep
    have hd' := Trial.dsupp_run_charge_zero empty
      (Trial.DRep (parameter p P w) (data p P w) (decMessage b.msg) b.scan)
      (Trial.onA_drep _ _ _ _) (fun _ ↦ Iff.rfl)
      (trialCharge (Trial.cellsOf (parameter p P w) (data p P w) (decMessage b.msg) b.scan))
      (off_trials _) _ (hx _ (avoids_cellsOf p P w _ _)) a hd
    exact (Trial.dsupp_rep_iff_drep _ _ _ _
      (wfree_of_hardware p P w j' b.msg b.scan hw)).mpr hd'

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
