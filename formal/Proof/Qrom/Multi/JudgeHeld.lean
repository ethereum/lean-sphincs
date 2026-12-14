module

public import Proof.Qrom.Multi.Judge
public import Proof.Qrom.Multi.TraceOwned
public import Proof.Qrom.Multi.Registry
public import Proof.Qrom.Multi.Commit
public import Proof.Qrom.Assembly.LeafJournal
public import Proof.Qrom.Multi.Scanned

@[expose] public section

/-!
# The selected user's verdict lands in the global event

At a basis witness of the global register only the **classical facts** of the selected user `u`
are projected, never the entangled state: the local store `localStore A u s` keeps the database,
restricts the hardwired cells to the addresses owned by `u` and reads `u`'s labels. The global
hardware invariant gives the local `Deploy.Installed` (`installed_localStore`); the decompressed
view of the witness `G` completes the local digest table and the local memo extension is `R`.

`trace_owned` (`owner_of_mem_trace`): every input of the typed verifier's trace, of any
(possibly malformed) forgery bytes, is an address owned by `u`. So the held reads see the global
union exactly where the local store does (`unionH_localStore`); an off-local-row read cannot meet
foreign hardware. `PageJudge.judge_event` then puts the local store in the local registry event,
and a local hit is a global hit (`mem_eventₙ_of_event`).

* `LeafBookₙ`: the decompressed witness agrees with `H` on every user's trials and reports every
  scanned digest of every user's pages (`leafBookₙ_of` from the global hardware and sectors).
* `heldₙ`: the judge is held against `eventₙ` at the journals' disclosed views
  `fun v ↦ (j v).seen`, with the global hardware invariant and `LeafBookₙ`.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Qrom.Graph TargetAssignment
  leanSphincs.Quantum.Fibers leanSphincs.Quantum.Selection Security.PrunedGraph
  Security.GraphCorrectness Security.QuantumClassification SignatureWitness
  leanSphincs.Quantum.Codec Qrom.Assembly Qrom.Assembly.Coordinates Qrom.Assembly.Staged
  Qrom.Assembly.JudgeLeaf Qrpm.Judge
open OracleComp OracleSpec

attribute [local instance] labelsDec

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : Fin n → @Staged.World p.params)
  (H : Qrom.Digests) (j : Fin n → @Journal p.params)

/-- The decompressed view of the witness agrees with `H` on `u`'s trials and reports every
scanned digest of `u`'s pages. -/
def LeafBookAt (u : Fin n) (s : @Storeₙ p.params n) : Prop :=
  letI := p.params
  let G := fromView (hwView s.2.1 s.1)
  (∀ z ∈ trialSet p (A u) (w u), G z = H z) ∧ ∀ r ∈ (j u).pages, reports p (A u) (w u) G r

/-- **The decompressed book of every user.** -/
def LeafBookₙ (s : @Storeₙ p.params n) : Prop := ∀ u, LeafBookAt p A w H j u s

variable {p A w H j}

/-- The book from the global hardware, the fixed trial sector of `u` and `u`'s page reports. -/
theorem leafBookAt_of (hA : Function.Injective A) (u : Fin n) {s : @Storeₙ p.params n}
    (hh : Hardwareₙ p A w j s.2.1) (hf : Sector.SecEvent (trialSet p (A u) (w u)) H s.1)
    (hr : letI := p.params;
      ∀ r ∈ (j u).pages, reports p (A u) (w u) (fromView (hwView s.2.1 s.1)) r) :
    LeafBookAt p A w H j u s := by
  let _ := p.params
  refine ⟨fun z hz ↦ ?_, hr⟩
  change ((s.2.1.1 z).or (s.1.1 z)).getD 0 = _
  rw [hardwareₙ_no_trial hA hh u z hz, hf z hz]
  rfl

theorem leafBookₙ_of (hA : Function.Injective A) {s : @Storeₙ p.params n}
    (hh : Hardwareₙ p A w j s.2.1) (hf : ∀ u, Sector.SecEvent (trialSet p (A u) (w u)) H s.1)
    (hr : letI := p.params;
      ∀ u, ∀ r ∈ (j u).pages, reports p (A u) (w u) (fromView (hwView s.2.1 s.1)) r) :
    LeafBookₙ p A w H j s :=
  fun u ↦ leafBookAt_of hA u hh (hf u) (hr u)

/-- The book from the global hardware, the trial sectors and the decompressed reports `RepM` of
every user's pages, on the global register. -/
theorem leafBookₙ_of_rep (hA : Function.Injective A) {s : @Storeₙ p.params n}
    (hh : Hardwareₙ p A w j s.2.1) (hf : ∀ u, Sector.SecEvent (trialSet p (A u) (w u)) H s.1)
    (hr : letI := p.params; ∀ u, ∀ r ∈ (j u).pages,
      s ∈ RepM (parameter p (A u) (w u)) (data p (A u) (w u)) (decMessage r.msg) r.scan) :
    LeafBookₙ p A w H j s :=
  leafBookₙ_of hA hh hf hr

/-- **The leaf support on the global register**: the decompressed support of no empty cell, the
global hardware invariant, every user's trial sector and every page's decompressed reports gives
the support of the terminal bound. -/
theorem leaf_supportₙ (hA : Function.Injective A) {B : Type} [Fintype B] [DecidableEq B]
    {ρ : Matrix (B × @Storeₙ p.params n) (B × @Storeₙ p.params n) ℂ}
    (hn : Trial.DSupp {s : @Storeₙ p.params n | NoBotDb s.1} ρ)
    (hh : Trial.DSupp {s : @Storeₙ p.params n | Hardwareₙ p A w j s.2.1} ρ)
    (hf : ∀ u, Trial.DSupp {s : @Storeₙ p.params n |
      Sector.SecEvent (trialSet p (A u) (w u)) H s.1} ρ)
    (hr : letI := p.params; ∀ u, ∀ r ∈ (j u).pages, Trial.DSupp
      (RepM (N := Finset (Coordₙ n) × (Fin n → Selector.Memory)) (parameter p (A u) (w u))
        (data p (A u) (w u)) (decMessage r.msg) r.scan) ρ) :
    Trial.DSupp {s | NoBotDb s.1 ∧ Hardwareₙ p A w j s.2.1 ∧ LeafBookₙ p A w H j s} ρ := by
  intro i k h
  have h1 := hn i k h
  have h2 := hh i k h
  exact ⟨⟨h1.1, h2.1, leafBookₙ_of_rep hA h2.1 (fun u ↦ (hf u i k h).1)
      (fun u r hr' ↦ (hr u r hr' i k h).1)⟩,
    ⟨h1.2, h2.2, leafBookₙ_of_rep hA h2.2 (fun u ↦ (hf u i k h).2)
      (fun u r hr' ↦ (hr u r hr' i k h).2)⟩⟩

/-- The parameter of the wired public key of `u` encodes `u`'s public field. -/
theorem bytes_pkS (u : Fin n) (G : Qrom.Digests) (R : Bases) :
    letI := p.params
    bytesLE hashBytes (pkS p (A u) (w u) G R).parameter = (A u).toList := by
  let _ := p.params
  rw [pkS, pkT_parameter p (A u) (w u) G R _ (shakeFn_eq_shakeOf p (A u) (tab (w u)))]
  exact par_bytes p (A u) (tab (w u))

/-- **The selected user's verdict is held against the global event.** On a journal of `u`
fitting `u`'s projected log, with `u`'s trials committed under `H`, a register of the global
hardware invariant whose view holds the accepting reads of a fresh forgery of `u` from a witness
of `LeafBookₙ` lies in `eventₙ` at the disclosed views of all journals. -/
theorem heldₙ (hA : Function.Injective A) (o : Multi.Output n) (t : Cut.Memo)
    (hc : CommittedAt p A w o.1.1 H)
    (hf : letI := p.params; Journal.Fits (pageValid p (A o.1.1) (w o.1.1) H)
      (pageReply p (A o.1.1) (w o.1.1)) (j o.1.1) (localLog o.1.1 o.2) t) :
    letI := p.params
    Held (T := recSpec (@Coordₙ p.params n) (Fin n → @Selector.Memory p.params))
      (LeafGoodD (eventₙ p A w H j fun v ↦ (j v).seen) (fun c ↦ Hardwareₙ p A w j c.1)
        (LeafBookₙ p A w H j) Won 829 0 0) (judgeₙ p A w o) [] := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeFn p (A o.1.1) (tab (w o.1.1))⟩
  refine judgeₙ_path p A w o _ _ _ ?_
  rintro L s₀ hI _ ⟨hacc, hlog⟩ hfr s hs hag
  obtain ⟨hG, hr⟩ := hI o.1.1
  let G := fromView (hwView s₀.2.1 s₀.1)
  let R : Bases := fun m ↦ (t m).getD (zeroBases m)
  have hR : ∀ m v, t m = some v → R m = v := fun m v h ↦ by simp only [R, h, Option.getD_some]
  rw [publicBytes_leaf p (A o.1.1) (w o.1.1) G R] at hacc hlog
  obtain ⟨hl, hv⟩ := typed_leaf p (A o.1.1) (w o.1.1) G R _ o.1.2 hacc
  have hloc : localStore A o.1.1 s ∈
      Staged.event p (A o.1.1) (w o.1.1) H (j o.1.1) (j o.1.1).seen := by
    refine judge_event p (A o.1.1) (w o.1.1) (G := G) (R := R) (localOut o) hf hc hG hr hR
      (installed_localStore hA hs o.1.1) G hl hfr hv ?_ ?_
    · intro x hx
      have ho := owner_of_mem_trace hA _ _ (bytes_pkS o.1.1 G R) _ _ hx
      rw [unionH_localStore s ho]
      rw [trace_keccakFn] at hx
      have he := verifyOC_log p G (pkS p (A o.1.1) (w o.1.1) G R) o.1.2 hl
      have hm : (⟨address x, G (address x)⟩ : (q : Address) × RSpec q) ∈
          (logRun G (verifyOC (encPublicKey (pkS p (A o.1.1) (w o.1.1) G R)) o.1.2)).2 :=
        he.symm ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
      exact hag _ (hlog _ hm)
    · intro x _ hne
      exact ((Qrom.Graph.Tg p (A o.1.1) (tab (w o.1.1))).fill_of_forall_ne
        (fun t he ↦ hne t he.symm)).symm
  exact mem_eventₙ_of_event hA _ o.1.1 (fun z ho ↦ unionH_localStore s ho) hloc

end leanSphincs.QuantumGame.Multi.Shared

end
