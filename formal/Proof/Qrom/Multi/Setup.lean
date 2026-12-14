module

public import Proof.Quantum.Multi.Lift
public import Proof.Qrom.Multi.Joint
public import Proof.Qrom.Assembly.Programmed
public import Proof.Qrom.Parallel.Program

@[expose] public section

/-!
# One user's stages in the shared hardwired memory, and the joint setup

`liftₙ u` places a local stage of user `u` (memory `Selector.Memory`, coordinates `Coord`) into the
joint machine `Circuitₙ n`: a read updates only `u`'s selector memory, a program port programs the
same physical `H` cell, a reveal records the coordinates tagged by `u` (`Multi.liftT`).

* `realizeT_liftₙ`, `liftₙ_legal`, `liftₙ_cost`, `liftₙ_erases`: the lifted stage realizes, costs
  and erases as the local stage at the user's values `restrict w u`.
* `initialStage p a`: the public boundary fetch, the installation of the empty batch and the
  initial (root) fetch of one user. `setupₙ p A` runs them for all users in order and returns
  the fetched tables and public data.
* `setupₙ_cost`: free for every ledger with free record and program ports (`setupₙ_scalar`:
  no quantum call). `setupₙ_legal`.
* `setupₙ_erases`: on the shared hardwiring `rowsHwₙ p hA w` the setup erases to `pure (dataₙ p A w)`;
  `install_erases_at` is the installation erasure for any hardwiring that holds the user's cells.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.Graph
  Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Qrom.Assembly Qrom.Assembly.Staged
  Coordinates Security.GraphView

section lift

variable [Params] {n : ℕ} {B : QReg} {α : Type}

/-- **User `u`'s stage in the joint machine.** -/
noncomputable def liftₙ (u : Fin n) (x : QComp (Circuit Values) B B α) : QComp (Circuitₙ n) B B α :=
  Multi.liftT u (fun _ _ ↦ trivial) x

theorem realizeT_liftₙ (w : Worldₙ n) (u : Fin n) (x : QComp (Circuit Values) B B α) :
    realizeT w (liftₙ u x) = Multi.liftR u (realizeT (restrict w u) x) :=
  Multi.realizeT_liftT u _ w x

theorem liftₙ_legal (u : Fin n) {x : QComp (Circuit Values) B B α} (h : Legal x) :
    Legal (liftₙ u x) :=
  Multi.Legal.liftT u _ h

theorem liftₙ_bind (u : Fin n) {β : Type} (x : QComp (Circuit Values) B B α)
    (k : α → QComp (Circuit Values) B B β) :
    liftₙ u (x.bind k) = QuantumComp₂.bind (liftₙ u x) fun a ↦ liftₙ u (k a) :=
  Multi.liftT_bind₂ u _ x k

/-- **Charges of a lifted stage**: the global ledger read on the user's ports. -/
theorem liftₙ_cost (u : Fin n)
    (κ : (recHwSpec DigestResponse Address (Coordₙ n) (Fin n → Selector.Memory)).Port → ℕ)
    (w : Worldₙ n) {x : QComp (Circuit Values) B B α} {b : ℕ}
    (h : IFreeM.IsChargeBound (realizeT (restrict w u) x)
      (portCharge fun i ↦ κ (Multi.recPort u i)) b) :
    IFreeM.IsChargeBound (realizeT w (liftₙ u x)) (portCharge κ) b :=
  Multi.isChargeBound_realizeT_liftT u _ (fun _ ↦ rfl) w h

/-- **The memory/record erasure of a lifted stage** is that of the local stage. -/
theorem liftₙ_erases (u : Fin n) {L : Hw DigestResponse Address} {w : Worldₙ n}
    {x : QComp (Circuit Values) B B α} {y : QComp (hwReadSpec DigestResponse Address Unit) B B α}
    (h : Erases L (restrict w u) x y) : Erases L w (liftₙ u x) y :=
  Multi.Erases.liftT u _ h

end lift

variable (p : Profile)

/-! ## The initial stage of one user -/

/-- **The initial stage of one user**: the public boundary, the installation of the empty batch,
the root. Returns the fetched table and public data. -/
noncomputable def initialStage (a : Word) :
    QComp (@Circuit _ (@Values p.params) p.params) U U (Table × @PublicData p.params) :=
  letI := p.params
  (boundary (fun _ : Qrom.Graph.Act ↦ DigestResponse)).next fun t ↦
    (install p a t U none).bind fun _ ↦
      (schedule p a t).initial.next fun d ↦ QuantumComp₂.pure (t, d)

theorem initialStage_legal (a : Word) : Legal (initialStage p a) := by
  let _ := p.params
  exact Fetch.legal _ fun t ↦ (install_legal p a t U none).bind fun _ ↦
    Fetch.legal _ fun _ ↦ legal_pure _

theorem initialStage_cost (a : Word)
    (κ : (recHwSpec DigestResponse Address (@Coord p.params) (@Selector.Memory p.params)).Port → ℕ)
    (hz : ∀ T, κ (.inr T) = 0) (hp : ∀ c, κ (.inl (.inr c)) = 0)
    (v : (j : @Coord p.params) → @Val p.params j) :
    IFreeM.IsChargeBound (realizeT v (initialStage p a)) (portCharge κ) 0 := by
  let _ := p.params
  refine Fetch.cost v κ hz _ fun t ↦ ?_
  rw [realizeT_bind₂]
  exact (FreeM₂.isChargeBound_bind (n₂ := 0) (batch_zero κ fun i _ ↦ emit_cost U _ _ i v κ hz hp)
    fun _ ↦ Fetch.cost (k := fun d ↦ QuantumComp₂.pure (t, d)) v κ hz _ fun _ ↦ by
        exact IFreeM.isChargeBound_pure (P := QuantumComp.toIPFunctor _ _) _ _).mono
      (Nat.zero_add _).le

/-- **The installation erases on any hardwiring holding the user's cells.** -/
theorem install_erases_at (a : Word) (T : Table) (B : QReg) (r : @Qrom.Graph.Act p.params → DigestResponse)
    {L : Hw DigestResponse Address} (hL : ∀ s, L.1 ((Qrom.Graph.Tg p a T).cell s r) = some (r s))
    (g : @Batch p.params) :
    letI := p.params
    Erases L (assign r T) (install p a T B g) (QuantumComp₂.pure ()) := by
  let _ := p.params
  refine batch_erases fun s _ ↦ Fetch.erases _ (Fetch.erases _ (put_erases _ _ _ _ ?_))
  rw [payload_eq]
  exact hL s

theorem schedule_congr (a : Word) {T T' : Table} (h : T' Surrogates.slot = T Surrogates.slot) :
    schedule p a T' = schedule p a T := by
  unfold schedule
  rw [surrogate_congr p a T h]

/-- **The initial stage erases** to the fetched public slot and the root, read off the values. -/
theorem initialStage_erases (a : Word) (T : Table) (r : @Qrom.Graph.Act p.params → DigestResponse)
    {L : Hw DigestResponse Address} (hL : ∀ s, L.1 ((Qrom.Graph.Tg p a T).cell s r) = some (r s)) :
    letI := p.params
    Erases L (assign r T) (initialStage p a)
      (QuantumComp₂.pure ((boundary (fun _ : Qrom.Graph.Act ↦ DigestResponse)).get (assign r T),
        (schedule p a T).initial.get (assign r T))) := by
  let _ := p.params
  refine Fetch.erases _ ?_
  have hb := boundary_get (V := fun _ : Qrom.Graph.Act ↦ DigestResponse) T r
  rw [install_congr p a T U hb, schedule_congr p a hb]
  exact install_erases (install_erases_at p a T U r hL none) (Fetch.erases _ (Erases.pure _))

/-! ## The joint setup -/

variable {n : ℕ}

/-- **The joint setup**: the initial stages of all users, user `0` first. -/
noncomputable def setupₙ (A : Fin n → Word) :
    QComp (@Circuitₙ p.params n) U U (Fin n → Table × @PublicData p.params) :=
  letI := p.params
  Multi.seqUsers n fun u ↦ liftₙ u (initialStage p (A u))

theorem setupₙ_legal (A : Fin n → Word) : Legal (setupₙ p A) := by
  let _ := p.params
  exact Multi.seqUsers_legal fun u ↦ liftₙ_legal u (initialStage_legal p (A u))

/-- **The setup is free** for every ledger with free record and program ports. -/
theorem setupₙ_cost (A : Fin n → Word)
    (κ : (recHwSpec DigestResponse Address (@Coordₙ p.params n)
      (Fin n → @Selector.Memory p.params)).Port → ℕ)
    (hz : ∀ T, κ (.inr T) = 0) (hp : ∀ c, κ (.inl (.inr c)) = 0) (w : @Worldₙ p.params n) :
    IFreeM.IsChargeBound (realizeT w (setupₙ p A)) (portCharge κ) 0 := by
  let _ := p.params
  exact Multi.seqUsers_cost w κ fun u ↦ liftₙ_cost u κ w
    (initialStage_cost p (A u) _ (fun _ ↦ hz _) (fun _ ↦ hp _) _)

/-- **No quantum call in the setup.** -/
theorem setupₙ_scalar (A : Fin n → Word) (w : @Worldₙ p.params n) :
    IFreeM.IsChargeBound (realizeT w (setupₙ p A))
      (portCharge (QuantumGame.Qrom.Parallel.scalarClock (X := DigestResponse) (Z := Address)
        (S := @Coordₙ p.params n) (M := Fin n → @Selector.Memory p.params))) 0 :=
  setupₙ_cost p A _ (fun _ ↦ rfl) (fun _ ↦ rfl) w

variable {A : Fin n → Word} (hA : Function.Injective A)

/-- **The shared hardwiring holds every user's cells.** -/
theorem rowsHwₙ_cell (w : @Worldₙ p.params n) (u : Fin n) (s : @Qrom.Graph.Act p.params) :
    letI := p.params
    (rowsHwₙ p hA w).1 ((Qrom.Graph.Tg p (A u) (tab (restrict w u))).cell s (rows (restrict w u))) =
      some (rows (restrict w u) s) := by
  let _ := p.params
  exact (tableₙ p hA (fun u ↦ @tab p.params (restrict w u))).toLazy.tableDb_cell (rowsₙ w) (rowsₙ w) (u, s)

variable (A) in
/-- The fetched tables and public data of all users at the values `w`. -/
noncomputable def dataₙ (w : @Worldₙ p.params n) : Fin n → Table × @PublicData p.params :=
  letI := p.params
  fun u ↦ ((boundary (fun _ : Qrom.Graph.Act ↦ DigestResponse)).get (restrict w u),
    (schedule p (A u) (tab (restrict w u))).initial.get (restrict w u))

/-- The fetched table has the public slot of the user's table. -/
theorem dataₙ_slot (w : @Worldₙ p.params n) (u : Fin n) :
    letI := p.params
    (dataₙ p A w u).1 Surrogates.slot = tab (restrict w u) Surrogates.slot := by
  let _ := p.params
  have h := boundary_get (V := fun _ : Qrom.Graph.Act ↦ DigestResponse) (tab (restrict w u))
    (rows (restrict w u))
  rwa [assign_rows_tab] at h

/-- **The joint setup erases on the shared hardwiring** to the fetched data. -/
theorem setupₙ_erases (w : @Worldₙ p.params n) :
    Erases (rowsHwₙ p hA w) w (setupₙ p A) (QuantumComp₂.pure (dataₙ p A w)) := by
  let _ := p.params
  refine Multi.seqUsers_erases fun u ↦ liftₙ_erases u ?_
  have h := initialStage_erases p (A u) (tab (restrict w u)) (rows (restrict w u))
    (rowsHwₙ_cell p hA w u)
  rwa [assign_rows_tab] at h

end leanSphincs.QuantumGame.Multi.Shared
