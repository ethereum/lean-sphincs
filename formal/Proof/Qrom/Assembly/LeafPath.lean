module

public import Proof.Qrom.Assembly.JudgeHeldQ
public import Proof.Qrom.Assembly.AdaptiveCost
public import Proof.Qrom.Assembly.WindowCut
public import Proof.Qrom.Assembly.Split
public import Proof.Qrom.Assembly.LogReadWin
public import Proof.Qrom.Assembly.VerifyNoPrf
public import Proof.Qrpm.Assembly.JudgeNatural

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid IPFunctor OracleSpec Qrpm.Judge
  JudgeLeaf JudgeRead OracleComp
open Qrpm.Core (Prog compile Within)
open scoped ENNReal

attribute [local instance] storeDec

/-- Retain actual addresses, not merely the verdict of every completion of the view. -/
def oc {α : Type} : Prog Bytes DigestResponse α → OracleComp RSpec α
  | .pure a => pure a
  | .call q k => liftM (RSpec.query (address q)) >>= fun y ↦ oc (k y)

theorem oc_bind {α β : Type} (c : Prog Bytes DigestResponse α) (f : α → Prog Bytes DigestResponse β) :
    oc (c >>= f) = oc c >>= fun a ↦ oc (f a) := by
  induction c with
  | pure a => rfl
  | call x k ih =>
    show liftM (RSpec.query (address x)) >>= (fun y ↦ oc ((k y).bind f)) =
      (liftM (RSpec.query (address x)) >>= fun y ↦ oc (k y)) >>= _
    rw [bind_assoc]
    exact congrArg _ (funext ih)

theorem oc_natural : Qrpm.Judge.Natural (fun α (c : Prog Bytes DigestResponse α) ↦ oc c) :=
  ⟨fun _ ↦ rfl, fun c f ↦ oc_bind c f⟩

def rawHashes : Hashes (Prog Bytes DigestResponse) where
  keccak256 x := digestBytes <$> Prog.query x
  shake256 _ _ := pure []

theorem oc_verify (P : Word) (T : Table) (pk : PK) (f : QuantumGame.F) :
    oc (Gen.verify (progHashes P T zeroBases) pk f.1.toList f.2) = verifyOC pk f := by
  have hh : mapN (fun _ c ↦ oc c) rawHashes = readHashes := by
    have h (x : Bytes) : oc (digestBytes <$> Prog.query x) = readHashes.keccak256 x := by
      change (liftM (RSpec.query (address x)) >>= fun y ↦ pure (digestBytes y) : OracleComp RSpec Bytes) = _
      exact bind_pure_comp _ _
    exact congrArg (fun k ↦ Hashes.mk k (fun _ _ ↦ pure [])) (funext h)
  have hk (x : Bytes) (hx : x.length ≠ 112) : SameProg ((progHashes P T zeroBases).keccak256 x)
      (rawHashes.keccak256 x) (fun y ↦ N ≤ y.length) := by
    refine ⟨?_,(same_keccak_progHashes P T zeroBases zeroBases x hx).2⟩
    simp only [progHashes, rawHashes, ite_eq_right hx]
  rw [(same_verify _ _ hk pk f.1.toList f.2).1]
  exact (natural_verify oc_natural rawHashes _ _ _).trans (congrArg (fun H ↦ Gen.verify H pk f.1.toList f.2) hh)

def fromView (V : DbReg DigestResponse Address) : Digests := fun z ↦ (V.1 z).getD 0

def Path (L : QueryLog (spongeOSpec DigestResponse Address)) (V : DbReg DigestResponse Address)
    {α : Type} (Y : OracleComp RSpec α) (a : α) : Prop :=
  (logRun (fromView V) Y).1 = a ∧ ∀ e ∈ (logRun (fromView V) Y).2,
    (⟨SpongeQuery.h e.1,e.2⟩ : (q : SpongeQuery DigestResponse Address) ×
      spongeOSpec DigestResponse Address q) ∈ L

variable {M : Type} [Fintype M] [DecidableEq M] {S : Type} [Fintype S] [DecidableEq S]
  {D : S → Type} {good : LazyProg DigestResponse Address S D → Prop}

def PathLeaf {α : Type} (x : Prog Bytes DigestResponse α) (n : ℕ)
    (L L' : QueryLog (spongeOSpec DigestResponse Address)) (a : α) : Prop :=
  L <+: L' ∧ readCount .h L' ≤ readCount .h L + n ∧ readCount .k L' = readCount .k L ∧
    readCount .k' L' = readCount .k' L ∧ ∀ V, DbReg.Agrees L' V → Path L' V (oc x) a

theorem held_path (v : (s : S) → D s) {α : Type} (B : QReg) (x : Prog Bytes DigestResponse α) :
    ∀ (n : ℕ), Within x n → ∀ L : QueryLog (spongeOSpec DigestResponse Address),
      Held (T := recSpec S M) (PathLeaf x n L)
        (realizeT (good := good) v (readLiftQ good (compile (rcall (M := M) B address) x))) L := by
  induction x with
  | pure a =>
    intro n _ L
    exact held_realize_pure v a ⟨List.prefix_refl L, Nat.le_add_right _ _, rfl, rfl,
      fun _ _ ↦ ⟨rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩⟩
  | call q k ih =>
    intro n hn L
    cases n with
    | zero => exact hn.elim
    | succ n =>
    rw [show compile (rcall (M := M) B address) (.call q k) =
      (rcall (M := M) B address q).bind fun r ↦ compile (rcall B address) (k r) from rfl,
      readLift_bind₂, realizeT_bind₂]
    refine Held.bind ?_
    rw [rcall, QuantumComp₂.map_eq_bind_pure, readLift_bind₂, realizeT_bind₂]
    refine Held.bind (held_readCall v _ B (fun _ _ ↦ rfl) fun r w hw ↦ held_realize_pure v _ ?_)
    refine (ih _ n (hn _) _).mono fun L' a h ↦ ?_
    obtain ⟨hp, hh, hk, hk', hV⟩ := h
    have hr : r.1 = some w := hw
    have hcnt := fun port ↦ readCount_snoc port L
      (⟨SpongeQuery.h (address q), w⟩ : (q : SpongeQuery DigestResponse Address) ×
        spongeOSpec DigestResponse Address q)
    have h1 := hcnt .h
    have h2 := hcnt .k
    have h3 := hcnt .k'
    simp only [SpongeQuery.port, ite_true, reduceCtorEq, ite_false, add_zero] at h1 h2 h3
    simp only [Qrpm.Judge.query] at hh hk hk'
    refine ⟨(List.prefix_append L _).trans hp, by omega, by omega, by omega, fun V hag ↦ ?_⟩
    have hm : (⟨SpongeQuery.h (address q),w⟩ : (q : SpongeQuery DigestResponse Address) ×
        spongeOSpec DigestResponse Address q) ∈ L' :=
      hp.subset (List.mem_append_right _ (List.mem_singleton_self _))
    have he : V.1 (address q) = some w := hag _ hm
    have hq : fromView V (address q) = r.1.getD 0 := by rw [hr,fromView,he]
    have ht := hV V hag
    unfold Path
    rw [oc, logRun_query_bind, hq]
    refine ⟨ht.1,fun e hmem ↦ ?_⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [hr]; exact hm
    · exact ht.2 e hmem

variable (p : Profile) (P : Word) (w : @World p.params) (o : Output)

theorem judge_path (B : Set (@Store p.params))
    (Inv : Hw DigestResponse Address × (Finset (@Coord p.params) × @Selector.Memory p.params) →
      Prop) (I : @Store p.params → Prop)
    (hIncl : ∀ L : QueryLog (spongeOSpec DigestResponse Address), ∀ s₀ : @Store p.params,
      I s₀ → NoBotDb s₀.1 → Path L (hwView s₀.2.1 s₀.1) (verifyOC (publicBytes p P w) o.1) true →
      fresh o → ∀ s : @Store p.params, Inv s.2 → DbReg.Agrees L (hwView s.2.1 s.1) → s ∈ B) :
    letI := p.params
    Held (T := recSpec (@Coord p.params) (@Selector.Memory p.params))
      (LeafGoodD B Inv I Won 920 0 0) (judge p P w o) [] := by
  let := p.params
  unfold judge
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine Held.bind ((held_path w U (Gen.verify (progHashes P (tab w) zeroBases)
    (publicBytes p P w) o.1.1.toList o.1.2) 920
    (within_verify _ _ _ _ _ _) []).mono fun L r h ↦ ?_)
  intro hw
  obtain ⟨-, hh, hk, hk', hV⟩ := h
  simp only [readCount, List.countP_nil, zero_add] at hh hk hk'
  refine ⟨hh,hk.le,hk'.le,?_⟩
  rintro ⟨s₀,hI,hn,hag⟩
  refine hIncl L s₀ hI hn ?_ hw.2
  rw [← oc_verify P (tab w), ← hw.1]
  exact hV _ hag

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
