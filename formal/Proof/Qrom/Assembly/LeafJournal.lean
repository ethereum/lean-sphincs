module

public import Proof.Qrom.Assembly.LeafPath
public import Proof.Qrom.Assembly.PageJudge
public import Proof.Qrom.Assembly.ReservePlay

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open IPFunctor Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Graph TargetAssignment
  leanSphincs.Quantum.Fibers leanSphincs.Quantum.Selection Security.PrunedGraph
  Security.GraphCorrectness Security.QuantumClassification SignatureWitness
  leanSphincs.Quantum.Codec JudgeLeaf Qrpm.Judge
open OracleComp OracleSpec

attribute [local instance] storeDec

variable (p : Profile) (P : Word) (w : @World p.params) (H : Digests) (j : @Journal p.params)

/-- The decompressed witness fixes all static cells and every read on every issued page,
including rejected trials. The compressed witness need only carry the classical installations. -/
def LeafBook (s : @Store p.params) : Prop :=
  letI := p.params
  let G := fromView (hwView s.2.1 s.1)
  (∀ z ∈ trialSet p P w, G z = H z) ∧ ∀ r ∈ j.pages, reports p P w G r

theorem leaf_book {s : @Store p.params} (hh : Hardware p P w j s.2.1)
    (hf : Sector.SecEvent (trialSet p P w) H s.1)
    (hr : letI := p.params; ∀ r ∈ j.pages,
      s ∈ Trial.Rep (parameter p P w) (data p P w) (decMessage r.msg) r.scan) :
    LeafBook p P w H j s := by
  let _ := p.params
  refine ⟨fun z hz ↦ ?_, fun r h ↦ hr r h⟩
  change ((s.2.1.1 z).or (s.1.1 z)).getD 0 = _
  rw [hardware_no_trial p P w j (s := s) hh z hz, hf z hz]
  rfl

theorem leaf_support {A : QReg} (ρ : SubState (A × (@Trial.Rt p.params).D))
    (hs : Stable p P w H j ρ) : letI := p.params
    Trial.DSupp {s | NoBotDb s.1 ∧ Hardware p P w j s.2.1 ∧ LeafBook p P w H j s} ρ.matrix := by
  let _ := p.params
  intro i k h
  have hh := Stable.hw_dsupp p P w H j hs i k h
  have ht := hs.total i k h
  have hf := hs.fixed i k h
  exact ⟨⟨ht.1,hh.1,leaf_book p P w H j hh.1 hf.1 (fun r hr ↦ (hs.reads r hr i k h).1)⟩,
    ⟨ht.2,hh.2,leaf_book p P w H j hh.2 hf.2 (fun r hr ↦ (hs.reads r hr i k h).2)⟩⟩

theorem publicBytes_leaf (G : Digests) (R : Bases) : letI := p.params
    publicBytes p P w = encPublicKey (pkS p P w G R) := by
  let _ := p.params
  have hT := shakeFn_eq_shakeOf p P (tab w)
  rw [encPublicKey, pkS, pkT_parameter p P w G R _ hT, pkT_root p P w G R _ hT]
  unfold publicBytes
  rw [root_trialData, show bytesLE hashBytes (parameter p P w) = P.toList from par_bytes p P (tab w)]

theorem typed_of_byte (K : Hashes Id) (F : QueryImpl HashSpec Id)
    (T : HashInput → @ShakeOutput p.params) (hK : @HashesAgree p.params K F T)
    (pk : @PublicKey p.params) (f : QuantumGame.F)
    (hval : letI := p.params; (Gen.verify K (encPublicKey pk) f.1.toList f.2).run = true) :
    letI := p.params
    f.2.length = SIG ∧ evalWithAnswerFn F (Concrete.verify pk (decMessage f.1)
      (decSignature p f.2) : OracleComp HashSpec Bool) = true := by
  let _ := p.params
  have hl := (verify_lengths K _ _ _ hval).2
  have hv := verify_bridge p K F T hK pk (decMessage f.1) (decSignature p f.2)
  rw [encMessage_decMessage, encSignature_decSignature p _ hl] at hv
  have he : evalWithAnswerFn F (Concrete.verify pk (decMessage f.1) (decSignature p f.2) :
      OracleComp HashSpec Bool) = fixedVerify F pk (decMessage f.1) (decSignature p f.2) :=
    @Security.Natural.SchemeHom.map_verify _ _ _ _ _ _ (@shakeTableCall _ ⟨T⟩)
      (Rpm.idHash F) (Rpm.idShake T) (Rpm.tableEvalHom F T) pk (decMessage f.1) (decSignature p f.2)
  exact ⟨hl,he.trans ((congrArg Id.run hv.symm).trans hval)⟩

include P w in
theorem typed_leaf (G : Digests) (R : Bases) (pk : @PublicKey p.params) (f : QuantumGame.F)
    (h : letI := p.params; (logRun G (verifyOC (encPublicKey pk) f)).1 = true) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P (tab w)⟩
    f.2.length = SIG ∧ evalWithAnswerFn (keccakFn G R) (Concrete.verify pk (decMessage f.1)
      (decSignature p f.2) : OracleComp HashSpec Bool) = true := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeFn p P (tab w)⟩
  let K := hashes (withBases (publicH G) R) P zeros (tab w)
  have ha : ∀ x : Bytes, x.length ≠ 112 → publicH G x = (K.keccak256 x).run := by
    intro x hx
    change publicH G x = withBases (publicH G) R x
    rw [withBases, dite_eq_right hx]
  refine typed_of_byte p K (keccakFn G R) (shakeFn p P (tab w))
    (hashesAgree_detached p G P (tab w) R) pk f ?_
  rw [← simulateQ_verifyOC_eq G (G := K) (fun x ↦ length_withBases (publicH_length G) R x)
    ha (encPublicKey pk) f, ← logRun_fst]
  exact h

/-- Two views holding the *same log* coincide on the typed trace. There is no requirement that
interpreting the verifier on arbitrary completions reveals its queried addresses. -/
theorem held_journal (hc : letI := p.params; Commit.Committed (parameter p P w)
    (trialData p P w) (xorTable H)) (o : Output) (t : Cut.Memo)
    (hf : letI := p.params; Journal.Fits (pageValid p P w H) (pageReply p P w) j o.2 t) :
    letI := p.params
    Qrpm.Judge.Held (T := recSpec (@Coord p.params) (@Selector.Memory p.params))
      (LeafGoodD (event p P w H j j.seen) (fun c ↦ Hardware p P w j c.1)
        (LeafBook p P w H j) Won 920 0 0) (judge p P w o) [] := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeFn p P (tab w)⟩
  refine judge_path p P w o _ _ _ ?_
  rintro L s₀ ⟨hG,hr⟩ _ ⟨hacc,hlog⟩ hfr s hs hag
  let G := fromView (hwView s₀.2.1 s₀.1)
  let R : Bases := fun m ↦ (t m).getD (zeroBases m)
  have hR : ∀ m u, t m = some u → R m = u := fun m u h ↦ by simp only [R,h,Option.getD_some]
  rw [publicBytes_leaf p P w G R] at hacc hlog
  obtain ⟨hl,hv⟩ := typed_leaf p P w G R _ o.1 hacc
  refine judge_event p P w (G := G) (R := R) o hf hc hG hr hR ⟨hs.fits,hs.on⟩ G hl hfr hv ?_ ?_
  · intro x hx
    rw [trace_keccakFn] at hx
    have he := verifyOC_log p G (pkS p P w G R) o.1 hl
    have hm : (⟨address x,G (address x)⟩ : (q : Address) × RSpec q) ∈
        (logRun G (verifyOC (encPublicKey (pkS p P w G R)) o.1)).2 :=
      he.symm ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
    exact hag _ (hlog _ hm)
  · intro x _ hne
    exact ((Qrom.Graph.Tg p P (tab w)).fill_of_forall_ne (fun t he ↦ hne t he.symm)).symm

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
