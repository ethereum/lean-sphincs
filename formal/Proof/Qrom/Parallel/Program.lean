module

public import Proof.Qrom.Parallel.Ranked
public import Proof.Qrom.Parallel.Template

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Parallel

open IPFunctor Assembly Assembly.Staged Private Stopped StaticWave GraphSigner Coordinates
  QuantumBridge Spec Security Security.Graph Security.GraphView Security.PrunedGraph Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Parallel _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open Qrpm.Core (isChargeBound_compile)
open leanSphincs.Quantum.Truncation (scanCutoff)

section witness

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] {D : S → Type}
  {A : QReg} {α β : Type} {good : LazyProg X Z S D → Prop} {N q : ℕ}
  {w : (s : S) → D s}

/-- Charge the old quantum ports one unit, and the batch port `d` units. At `d = 0`
the certificate excludes scalar quantum queries outside batch expansions. -/
def clock (d : ℕ) : (roundSpec X Z S M N).Port → ℕ
  | .inl i => if extCls X Z (Finset S × M) (recSpec S M) i then 0 else 1
  | .inr _ => d

abbrev scalarClock (i : (recHwSpec X Z S M).Port) : ℕ :=
  if extCls X Z (Finset S × M) (recSpec S M) i then 0 else 1

def Groups (N q : ℕ) (w : (s : S) → D s) (x : Stage X Z D M good A α) : Prop :=
  ∃ y : QComp (roundSpec X Z S M N) A A α, seqBatch y = realizeT w x ∧
    ∀ d, IFreeM.IsChargeBound y (portCharge (clock d)) (d*q)

theorem Groups.localStage {x : Stage X Z D M good A α}
    (h : IFreeM.IsChargeBound (realizeT w x) (portCharge scalarClock) 0) : Groups N 0 w x := by
  refine ⟨liftL (t := batchSpec X Z N) (realizeT w x), seqBatch_liftL _, fun d ↦ ?_⟩
  rw [Nat.mul_zero]
  exact isChargeBound_liftL _ h

theorem Groups.bind {x : Stage X Z D M good A α} {k : α → Stage X Z D M good A β}
    {r : ℕ} (hx : Groups N q w x) (hk : ∀ a, Groups N r w (k a)) :
    Groups N (q+r) w (x.bind k) := by
  obtain ⟨y,he,hc⟩ := hx
  choose ks hks using hk
  refine ⟨y.bind ks, ?_, fun d ↦ ?_⟩
  · rw [seqBatch_bind₂, he, realizeT_bind₂]
    exact congrArg _ (funext fun a ↦ (hks a).1)
  · rw [Nat.mul_add]
    exact FreeM₂.isChargeBound_bind (hc d) fun a ↦ (hks a).2 d

theorem Groups.next (f : Fetch D α) {k : α → Stage X Z D M good A β}
    (hk : ∀ a, Groups N q w (k a)) : Groups N q w (f.next k) := by
  have h : Groups N 0 w (f.next (QuantumComp₂.pure (spec := tmplSpec X Z S D M good)
      (A := A))) := Groups.localStage (Fetch.cost w _ (fun _ ↦ rfl) f
        (fun _ ↦ IFreeM.isChargeBound_pure _ _))
  exact (Nat.zero_add q) ▸ (h.bind hk)

theorem Groups.logged [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)]
    {b : QuantumGame.Parallel.Adversary N (QuantumGame.Parallel.wiresOf Z X)}
    {s : ℕ} (hb : QuantumGame.Parallel.Bounded b q s) (pk : PK)
    (sg : Answer (tmplSpec X Z S D M good))
    (hs : ∀ m B, IFreeM.IsChargeBound (realizeT w (sg m B)) (portCharge scalarClock) 0) :
    Groups N q w (templateH sg (QuantumGame.logged ((QuantumGame.Parallel.serial N (regroup b)) pk))) := by
  refine ⟨gtemplate w sg (QuantumGame.logged (b pk)), ?_, fun d ↦ ?_⟩
  · change _ = realizeT w (templateH sg (QuantumGame.logged (expandQ (regroupT (b pk)))))
    rw [logged_expandQ, logged_regroupT]
    exact seqBatch_gtemplate _ _ _
  · exact (cost_gtemplate w sg (clock d) (e := d) le_rfl hs _
      (charge_logSigns _ [] (hb pk).1) (charge_logSigns _ [] (hb pk).2)).mono (by simp)

end witness

variable (p : Profile) (a : Word) (R : Bases) {N q : ℕ}
  {b : QuantumGame.Parallel.Adversary N OnlyH}

theorem grouped_program (hb : QuantumGame.Parallel.Bounded b q p.limit) (w : @World p.params) :
    letI := p.params
    Groups N q w (programmed p a R (QuantumGame.Parallel.serial N (regroup b))) := by
  let _ := p.params
  let κ := scalarClock (X := DigestResponse) (Z := Address) (S := Coord) (M := Selector.Memory)
  have hz : ∀ T, κ (.inr T) = 0 := fun _ ↦ rfl
  have hp : ∀ T, κ (.inl (.inr T)) = 0 := fun _ ↦ rfl
  have hr : ∀ T, κ (.inl (.inl (.inr T))) ≤ 0 := fun _ ↦ le_rfl
  have hi (t : Table) (B : QReg) (g : Batch) :
      IFreeM.IsChargeBound (realizeT w (install p a t B g)) (portCharge κ) 0 :=
    batch_zero κ fun i _ ↦ emit_cost B _ _ i w κ hz hp
  refine Groups.next _ fun t ↦ ?_
  have hs (m : Req) (B : QReg) :
      IFreeM.IsChargeBound (realizeT w (publishSign p a t R m B)) (portCharge κ) 0 := by
    have h : IFreeM.IsChargeBound (realizeT w (publishSign p a t R m B)) (portCharge κ)
        (0 * (scanCutoff p + numLayers * 2^19)) :=
      publishing_cost κ _ _ _ _ _ _ _ hz (fun x ↦ ask_charge p κ hr w (par p a t) B x)
        (fun _ _ ↦ hi t B _)
    simpa using h
  suffices Groups N (0 + q) w (start p a t R (QuantumGame.Parallel.serial N (regroup b))) by
    simpa using this
  refine (Groups.localStage (hi t U none)).bind fun _ ↦ Groups.next _ fun d ↦ ?_
  refine (Groups.logged hb _ (publishSign p a t R) hs).bind (r := 0) fun o ↦ ?_
  refine Groups.localStage ?_
  erw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  exact (FreeM₂.isChargeBound_bind (n₂ := 0) (charge_readLift w κ
    (isChargeBound_compile _ _ (hcall_charge p κ hr U) _ _
      (within_verify a t R _ _ _))) fun _ ↦ IFreeM.isChargeBound_pure _ _).mono (by simp)

end leanSphincs.QuantumGame.Qrom.Parallel
