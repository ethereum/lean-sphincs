module

public import Proof.Qrom.Multi.Sector
public import Proof.Qrom.Multi.Entry
public import Proof.Qrom.Multi.Setup

@[expose] public section

/-!
# The local blocks program no trial of any user

The single-key setup, issues and verdict have zero `Staged.trialCharge T` not only for the
user's own trials but for **every** set `T` of `66`-byte addresses (`setup_free_of`,
`issue_free_of`, `judge_free_of`): they program structural graph cells only, of lengths
`42 + 20k`. In particular this holds for the global trial union `trials p A w`.

Lifted to the global machine, the local trial charge at `trials p A w` is the global
`sectorCharge` (`sectorCharge_recPort`), so the lifted blocks and the global setup prefix have
zero sector charge (`liftR_free`, `seqUnit_free`, `setupPrefix_free`).
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  Qrom.Assembly Qrom.Assembly.Coordinates Qrom.Assembly.Staged
open Qrpm.Core (isChargeBound_compile)
open scoped Classical

/-! ## Single-key blocks against any set of trial-shaped addresses -/

section scalar

variable (p : Profile) (P : Word) (w : @Staged.World p.params) (T : Finset Address)
  (hT : ∀ z ∈ T, z.1 = 66)

include hT in
theorem emit_free_of (B : QReg) (s : @Qrom.Graph.Act p.params) :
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
  have hl := hT _ ht
  obtain ⟨k,hk,hlen⟩ := Qrom.Graph.length_input (Qrom.Graph.parT (Qrom.Graph.shakeOf P (tab w)) (decSeed zeros))
    (Qrom.Graph.otsT (Qrom.Graph.shakeOf P (tab w)) (decSeed zeros))
    (Qrom.Graph.ftsT (Qrom.Graph.shakeOf P (tab w)) (decSeed zeros))
    (Qrom.Graph.surT (Qrom.Graph.shakeOf P (tab w)) (decSeed zeros)) s (rows w)
  have hne : ∀ n : ℕ, n = 42 + 20*k → (n : ZMod 843) ≠ 66 := by
    intro n hn heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_ofNat_of_lt (by norm_num)] at hv
    omega
  exact hne _ hlen hl

include hT in
theorem install_free_of (B : QReg) (g : @Batch p.params) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (install p P (tab w) B g)) (portCharge (trialCharge T)) 0 := by
  let _ := p.params
  exact batch_zero _ fun s _ ↦ emit_free_of p P w T hT B s

include hT in
theorem setup_free_of :
    letI := p.params
    IFreeM.IsChargeBound (setup p P w) (portCharge (trialCharge T)) 0 := by
  let _ := p.params
  unfold setup
  refine FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) ?_ fun _ ↦
    FreeM₂.isChargeBound_bind (n₂ := 0) (install_free_of p P w T hT U none) fun _ ↦ ?_
  all_goals exact fetch_cost_get w _ _ rfl (IFreeM.isChargeBound_pure _ _)

include hT in
/-- The signing block itself, before framing. -/
theorem issue_block_free_of (u : Word) (m : Req) (B : QReg) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (issue p P w u m B)) (portCharge (trialCharge T)) 0 := by
  let _ := p.params
  refine (publishing_cost _ _ _ _ _ _ _ _ (fun _ ↦ rfl)
    (fun x ↦ ask_charge p _ (r := 0) (fun _ ↦ le_rfl) w (par p P (tab w)) B x)
    (fun _ _ ↦ install_free_of p P w T hT B _)).mono ?_
  rw [Nat.zero_mul]

include hT in
theorem issue_free_of {B : QReg} (m : Req) (E : QReg) (e : B ≃ U × E) (u : Word) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (framed (issue p P w u) m E e))
      (portCharge (trialCharge T)) 0 := by
  let _ := p.params
  exact cost_framed (issue p P w u) w _ E e (issue_block_free_of p P w T hT u m B)

theorem judge_free_of (o : QuantumGame.Output) :
    letI := p.params
    IFreeM.IsChargeBound (judge p P w o) (portCharge (trialCharge T)) 0 := by
  let _ := p.params
  unfold judge
  dsimp only
  erw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (n₂ := 0) (charge_readLift w _
    (isChargeBound_compile _ _ (hcall_charge p _ (r := 0) (fun _ ↦ le_rfl) U) _ _
      (within_verify P (tab w) zeroBases _ _ _))) fun _ ↦ IFreeM.isChargeBound_pure _ _).mono ?_
  simp

end scalar

/-! ## Lifted to the global machine -/

section lift

variable [Params] {n : ℕ}

/-- **The local trial charge at a set `T` is the global sector charge at `T`**, through the port
lift of any user. -/
theorem sectorCharge_recPort (T : Finset Address) (u : Fin n) (i : Machine.Port) :
    sectorCharge (Coordₙ n) (Fin n → Selector.Memory) T (Multi.recPort u i) = trialCharge T i := by
  rcases i with ((i | c) | c) | T'
  · rfl
  · cases c <;> rfl
  · cases c <;> rfl
  · rfl

/-- A local realized program of zero trial charge at `T` lifts to a global one of zero sector
charge at `T`. -/
theorem liftR_free {T : Finset Address} (u : Fin n) {Ω : QReg → Type} {A : QReg}
    {y : QuantumComp LocalSig.instruments.{0} Machine Ω A}
    (h : IFreeM.IsChargeBound y (portCharge (trialCharge T)) 0) :
    IFreeM.IsChargeBound (Multi.liftR u y)
      (portCharge (sectorCharge (Coordₙ n) (Fin n → Selector.Memory) T)) 0 :=
  Multi.isChargeBound_liftR u (sectorCharge_recPort T u) h

/-- A sequence of zero-charge blocks has zero charge. -/
theorem seqUnit_free {s : QuantumOracleSpec.{0, 0}} {B : QReg} {κ : s.Port → ℕ} :
    ∀ (m : ℕ) (f : Fin m → QComp s B B Unit), (∀ i, IFreeM.IsChargeBound (f i) (portCharge κ) 0) →
      IFreeM.IsChargeBound (seqUnit m f) (portCharge κ) 0
  | 0, _, _ => IFreeM.isChargeBound_pure _ _
  | m+1, f, h => FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) (h 0) fun _ ↦
      seqUnit_free m (fun i ↦ f i.succ) fun i ↦ h i.succ

end lift

/-- **The global setup prefix programs no trial of any user.** -/
theorem setupPrefix_free (p : Profile) {n : ℕ} (A : Fin n → Word) (w : @Worldₙ p.params n) :
    letI := p.params
    IFreeM.IsChargeBound (setupPrefix p A w)
      (portCharge (sectorCharge (Coordₙ n) (Fin n → Selector.Memory)
        (trials p A (restrict w)))) 0 := by
  let _ := p.params
  exact seqUnit_free n _ fun u ↦ liftR_free u
    (setup_free_of p (A u) (restrict w u) _ fun _ hz ↦ trials_length hz)

/-- **A lifted signing block programs no trial of any user**: user `u`'s single-key issue at the
word `z`, lifted to the global machine and framed, has zero global sector charge. -/
theorem issueAt_free (p : Profile) {n : ℕ} (A : Fin n → Word) (w : @Worldₙ p.params n) (z : Word)
    (u : Fin n) {B : QReg} (m : Req) (E : QReg) (e : B ≃ U × E) :
    letI := p.params
    IFreeM.IsChargeBound
      (realizeT w (framed (fun m B ↦ liftₙ u (Staged.issue p (A u) (restrict w u) z m B)) m E e))
      (portCharge (sectorCharge (Coordₙ n) (Fin n → Selector.Memory)
        (trials p A (restrict w)))) 0 := by
  let _ := p.params
  refine cost_framed _ w _ E e (liftₙ_cost u _ w ?_)
  rw [show (fun i ↦ sectorCharge (Coordₙ n) (Fin n → Selector.Memory) (trials p A (restrict w))
      (Multi.recPort u i)) = trialCharge (trials p A (restrict w)) from
    funext (sectorCharge_recPort _ u)]
  exact issue_block_free_of p (A u) (restrict w u) _ (fun _ hz ↦ trials_length hz) z m B

/-- **A compiled read-only program has zero sector charge**: reads never program a cell. This
covers every verdict `map (o, ·) (readLiftQ (compile hcall prog))` of a bounded program. -/
theorem readProg_free [Params] {n : ℕ} (T : Finset Address) (v : Worldₙ n) {α β : Type}
    (f : α → β) (x : Qrpm.Core.Prog Bytes DigestResponse α) {d : ℕ} (hx : Qrpm.Core.Within x d) :
    IFreeM.IsChargeBound (realizeT v (QuantumComp₂.map f (readLiftQ (fun _ ↦ True)
        (Qrpm.Core.compile (hcall (M := Fin n → Selector.Memory) U) x))))
      (portCharge (sectorCharge (Coordₙ n) (Fin n → Selector.Memory) T)) 0 := by
  have h0 := isChargeBound_compile (hcall (M := Fin n → Selector.Memory) U)
    (readCharge (sectorCharge (Coordₙ n) (Fin n → Selector.Memory) T)) (n := 0)
    (fun y ↦ by
      unfold hcall
      exact charge_map _ ((isChargeBound_readCall _ _ U).mono (le_of_eq rfl))) x d hx
  rw [Nat.zero_mul] at h0
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  exact FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) (charge_readLift v _ h0)
    fun _ ↦ IFreeM.isChargeBound_pure _ _

end leanSphincs.QuantumGame.Multi.Shared

end
