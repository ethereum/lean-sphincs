module

public import Proof.Qrom.Multi.Setup

@[expose] public section

/-!
# The signing requests of all users in the joint machine

`issueₙ p A data R u` answers a request of user `u` by the local staged signer `publishSign` of
`u` on its fetched table, lifted into the joint machine (`liftₙ u`). Its reads update only `u`'s
selector memory; it programs the same physical cells as the local signer.

* `issueₙ_cost`: one ledger unit `r` per read, record and program ports free:
  `r (scanCutoff p + numLayers 2^18)` per request (`issueₙ_scalar`: no quantum call;
  `issueₙ_reads`: at most `L + 3J` reads, `issue_reads_eq`).
* `issueₙ_legal`, `framed_liftₙ`.
* `issueₙ_erases`: on the shared hardwiring, a request erases to the graph signer of the user on
  its actual table, labels and private material (`publishSign_erases_at` for any hardwiring
  holding the user's cells; `publishSign_congr` for the fetched table).
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.Graph
  Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Qrom.Assembly Qrom.Assembly.Staged
  Coordinates Security.GraphView
open leanSphincs.Quantum.Truncation (scanCutoff)
open Qrpm.Core (compile)

/-- A framed request of a lifted signer is the lifted framed request. -/
theorem framed_liftₙ [Params] {n : ℕ} (u : Fin n) (sg : Answer (Circuit Values)) (m : Req)
    {A : QReg} (E : QReg) (e : A ≃ U × E) :
    framed (fun m B ↦ liftₙ u (sg m B)) m E e = Multi.liftT u (fun _ _ ↦ trivial) (framed sg m E e) := by
  unfold framed
  rw [Multi.liftT_bind₂]
  rfl

variable (p : Profile)

theorem publishSign_congr (a : Word) (R : Bases) {T T' : Table}
    (h : T' Surrogates.slot = T Surrogates.slot) :
    publishSign p a T' R = publishSign p a T R := by
  let _ := p.params
  have hp : par p a T' = par p a T := par_congr p a T T'
  funext m B
  simp only [publishSign, hp, schedule_congr p a h, install_congr p a T _ h]

/-- **A local request erases** on any hardwiring holding the user's cells. -/
theorem publishSign_erases_at (a : Word) (T : Table) (R : Bases)
    (r : @Qrom.Graph.Act p.params → DigestResponse) {L : Hw DigestResponse Address}
    (hL : ∀ s, L.1 ((Qrom.Graph.Tg p a T).cell s r) = some (r s)) (m : Req) (B : QReg) :
    letI := p.params
    Erases L (assign r T) (publishSign p a T R m B)
      (compile (gcall B) (request p a T R (Y p a T r) m)) := by
  let _ := p.params
  exact publishing_erases _ _ _ _ _ _ _ (correct p a T r)
    (fun x ↦ (ask_faithful _ (assign r T) L B x).erase)
    (fun _ _ ↦ install_erases_at p a T B r hL _)

variable {n : ℕ}

/-- **The requests of all users**: user `u` runs its staged signer on its fetched table. -/
noncomputable def issueₙ (A : Fin n → Word) (data : Fin n → Table × @PublicData p.params)
    (R : Fin n → Bases) : Fin n → Answer (@Circuitₙ p.params n) :=
  letI := p.params
  fun u m B ↦ liftₙ u (publishSign p (A u) (data u).1 (R u) m B)

variable (A : Fin n → Word) (data : Fin n → Table × @PublicData p.params) (R : Fin n → Bases)

theorem issueₙ_legal (u : Fin n) (m : Req) (B : QReg) : Legal (issueₙ p A data R u m B) := by
  let _ := p.params
  exact liftₙ_legal u (publishSign_legal p (A u) _ (R u) m B)

/-- **The charge of a request**: `r` per read, record and program ports free. -/
theorem issueₙ_cost
    (κ : (recHwSpec DigestResponse Address (@Coordₙ p.params n)
      (Fin n → @Selector.Memory p.params)).Port → ℕ) {r : ℕ}
    (hz : ∀ T, κ (.inr T) = 0) (hp : ∀ c, κ (.inl (.inr c)) = 0)
    (hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ r) (w : @Worldₙ p.params n) (u : Fin n) (m : Req)
    (B : QReg) :
    IFreeM.IsChargeBound (realizeT w (issueₙ p A data R u m B)) (portCharge κ)
      (r * (scanCutoff p + @numLayers p.params * 2 ^ 18)) := by
  let _ := p.params
  refine liftₙ_cost u κ w ?_
  let κu := fun i ↦ κ (Multi.recPort u i)
  have hzu : ∀ T, κu (.inr T) = 0 := fun _ ↦ hz _
  have hpu : ∀ c, κu (.inl (.inr c)) = 0 := fun _ ↦ hp _
  have hru : ∀ c, κu (.inl (.inl (.inr c))) ≤ r := fun _ ↦ hr _
  exact publishing_cost κu _ _ _ _ _ _ _ hzu
    (fun x ↦ ask_charge p κu hru (restrict w u) (par p (A u) (data u).1) B x)
    (fun _ _ ↦ batch_zero κu fun i _ ↦ emit_cost B _ _ i (restrict w u) κu hzu hpu)

/-- **No quantum call in a request.** -/
theorem issueₙ_scalar (w : @Worldₙ p.params n) (u : Fin n) (m : Req) (B : QReg) :
    IFreeM.IsChargeBound (realizeT w (issueₙ p A data R u m B))
      (portCharge (QuantumGame.Qrom.Parallel.scalarClock (X := DigestResponse) (Z := Address)
        (S := @Coordₙ p.params n) (M := Fin n → @Selector.Memory p.params))) 0 := by
  simpa using issueₙ_cost p A data R _ (r := 0) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ le_rfl) w u m B

/-- **At most `scanCutoff p + numLayers 2^18` reads per request.** -/
theorem issueₙ_reads (w : @Worldₙ p.params n) (u : Fin n) (m : Req) (B : QReg) :
    IFreeM.IsChargeBound (realizeT w (issueₙ p A data R u m B))
      (portCharge fun i ↦ if QuantumGame.Qrom.Mass.readPort (X := DigestResponse) (Z := Address)
        (S := @Coordₙ p.params n) (M' := Fin n → @Selector.Memory p.params) i then 1 else 0)
      (scanCutoff p + @numLayers p.params * 2 ^ 18) := by
  simpa using issueₙ_cost p A data R _ (r := 1) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ le_rfl) w u m B

/-- The read budget of a request is `L + 3J`. -/
theorem issue_reads_eq : scanCutoff p + @numLayers p.params * 2 ^ 18 = limit p + 3 * 2 ^ 18 := by
  cases p <;> rfl

variable {A} (hA : Function.Injective A)

/-- **A request erases on the shared hardwiring** to the graph signer of its user on the actual
table, for fetched data with the actual public slot. -/
theorem issueₙ_erases (w : @Worldₙ p.params n) (u : Fin n)
    (hd : (data u).1 Surrogates.slot = (@tab p.params (@restrict p.params n w u)) Surrogates.slot)
    (m : Req) (B : QReg) :
    letI := p.params
    Erases (rowsHwₙ p hA w) w (issueₙ p A data R u m B)
      (compile (gcall B) (request p (A u) (tab (restrict w u)) (R u)
        (Y p (A u) (tab (restrict w u)) (rows (restrict w u))) m)) := by
  let _ := p.params
  refine liftₙ_erases u ?_
  rw [publishSign_congr p (A u) (R u) hd]
  have h := publishSign_erases_at p (A u) (tab (restrict w u)) (R u) (rows (restrict w u))
    (rowsHwₙ_cell p hA w u) m B
  rwa [assign_rows_tab] at h

end leanSphincs.QuantumGame.Multi.Shared
