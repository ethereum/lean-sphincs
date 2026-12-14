module

public import Proof.Qrom.Multi.Installation
public import Proof.Qrom.Multi.Entry
public import Proof.Quantum.Multi.Lift
public import Proof.Qrom.Multi.Scanned
public import Proof.Qrom.Assembly.Deploy

@[expose] public section

/-!
# The lifted setup and install stages on the global register

On the global comparison runtime `runtimeR m₀` (tagged coordinates, one selector memory per user)
at global values `v`, a local stage of user `u` lifted by `Multi.liftT u` (or its realization lifted
by `Multi.liftR u`) moves the label `(database, hardwired cells)` exactly as the local stage moves
the local label: the program ports are the same physical cells.

* `emit_runsₙ`, `install_runsₙ`, `install_runsₙ_of_slot`: the lifted `install` of a batch `g`
  moves the label by the stamp of `u`'s cells of `g` and `u`'s table.
* `install_hardwareₙ`: hence it keeps `Hardwareₙ`, `u`'s journal advanced.
* `setup_movesₙ`: the lifted local setup `liftR u (Staged.setup …)` moves it by `u`'s setup stamp.
* `seqUnit_moves`, `setupPrefix_moves`: the setups of all users in order move it by
  `stampSetups (List.finRange n)`.
* `entryAt_supp`, `entryAt_hardware`: the global entry state is supported on the empty databases
  with hardware `initWₙ` and satisfies the start invariant `Hardwareₙ` with empty journals; each
  user's projected store is the local entry register (`entryAt_local`).
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly _root_.Quantum.QuantumRuntime
  Qrom.Graph Qrom.Assembly Qrom.Assembly.Coordinates Qrom.Assembly.Staged Qrom.Assembly.Deploy
open scoped ComplexOrder

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (v : @Worldₙ p.params n)
  (m₀ : Finset (@Coordₙ p.params n) × (Fin n → @Selector.Memory p.params))

/-! ## Lifted batches -/

theorem liftT_batch {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
    {good : LazyProg X Z S D → Prop} {good' : LazyProg X Z (Fin n × S) (TagVal D) → Prop}
    (u : Fin n) (hg : ∀ q, good q → good' (tagProg u q)) {B : QReg} {ι : Type}
    (emit : ι → Install X Z D M good B) (l : List ι) :
    Multi.liftT u hg (batch emit l) = batch (fun i ↦ Multi.liftT u hg (emit i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change Multi.liftT u hg ((emit i).bind fun _ ↦ batch emit l) = _
    rw [liftT_bind₂, ih]
    rfl

/-! ## Install -/

/-- **One lifted row**: hardwires `u`'s cell of the row to its response. -/
theorem emit_runsₙ (u : Fin n) (B : QReg) (s : @Qrom.Graph.Act p.params) :
    letI := p.params
    Runs v m₀ (Multi.liftT (good' := fun _ ↦ True) u (fun _ _ ↦ trivial)
        (emit B (par p (A u) (tab (restrict v u))) (reader p (A u) (tab (restrict v u))) s))
      (putH (cellOf (A u) (restrict v u) s) (rows (restrict v u) s)) := by
  let _ := p.params
  have he := payload_eq p (A u) (tab (restrict v u)) (rows (restrict v u)) s
  rw [assign_rows_tab, ← cellOf_eq_Tg p (A u)] at he
  unfold emit put
  rw [liftT_next]
  refine runs_next v m₀ _ ?_
  rw [liftT_next]
  refine runs_next v m₀ _ ?_
  rw [liftT_progThen]
  rw [← he]
  exact runs_put v m₀ _ trivial (runs_pure v m₀ ())

/-- **The lifted install** moves the label by the stamp of `u`'s batch. -/
theorem install_runsₙ (u : Fin n) (B : QReg) (g : @Batch p.params) :
    letI := p.params
    Runs v m₀ (Multi.liftT (good' := fun _ ↦ True) u (fun _ _ ↦ trivial)
        (install p (A u) (tab (restrict v u)) B g))
      (stamp (cells p (A u) (restrict v u) g) (table p (A u) (restrict v u))) := by
  let _ := p.params
  unfold install
  rw [liftT_batch]
  have h := runs_batch v m₀ _ (fun s ↦ emit_runsₙ p A v m₀ u B s) (batchRows Subtype.val g)
  have hf : (fun c ↦ (batchRows Subtype.val g).foldl
      (fun c s ↦ putH (cellOf (A u) (restrict v u) s) (rows (restrict v u) s) c) c) =
        stamp (cells p (A u) (restrict v u) g) (table p (A u) (restrict v u)) :=
    funext fun c ↦ foldl_putH (cellOf (A u) (restrict v u)) (rows (restrict v u))
      (table p (A u) (restrict v u)) (table_cell p (A u) (restrict v u)) _ c
  rw [← hf]
  exact h

/-- The lifted install on any table with the same public slot (as in the signer). -/
theorem install_runsₙ_of_slot (u : Fin n) (B : QReg) {T : Table}
    (hT : letI := p.params; T Surrogates.slot = tab (restrict v u) Surrogates.slot)
    (g : @Batch p.params) :
    letI := p.params
    Runs v m₀ (Multi.liftT (good' := fun _ ↦ True) u (fun _ _ ↦ trivial)
        (install p (A u) T B g))
      (stamp (cells p (A u) (restrict v u) g) (table p (A u) (restrict v u))) := by
  let _ := p.params
  rw [install_congr p (A u) (tab (restrict v u)) B hT]
  exact install_runsₙ p A v m₀ u B g

/-- **The lifted install keeps the global invariant**, `u`'s journal advanced by the batch. -/
theorem install_hardwareₙ (hA : Function.Injective A) (u : Fin n) (B : QReg) {T : Table}
    (hT : letI := p.params; T Surrogates.slot = tab (restrict v u) Surrogates.slot)
    (g : @Batch p.params) {j j' : Fin n → @Journal p.params}
    (hu : ∀ b, b ∈ (@Journal.batches p.params (j' u)) ↔ b = g ∨ b ∈ (@Journal.batches p.params (j u)))
    (hv : ∀ v ≠ u, ∀ b, b ∈ (@Journal.batches p.params (j' v)) ↔ b ∈ (@Journal.batches p.params (j v)))
    (ρ : SubState (B × @Storeₙ p.params n))
    (hS : letI := p.params; diagMass (HwSupp (A := A) (w := fun u ↦ restrict v u) j)ᶜ ρ.matrix = 0) :
    letI := p.params
    diagMass (HwSupp (A := A) (w := fun u ↦ restrict v u) j')ᶜ
      (((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
        (realizeT v (Multi.liftT (good' := fun _ ↦ True) u (fun _ _ ↦ trivial)
          (install p (A u) T B g)))).branch () ρ.matrix) = 0 :=
  hardwareₙ_after_stamp m₀ _ ρ.posSemidef () hA u g (install_runsₙ_of_slot p A v m₀ u B hT g)
    hu hv hS

/-! ## Setup -/

theorem liftR_realizeT (u : Fin n) {B C : QReg} {α : Type}
    (x : letI := p.params; QComp (Circuit Val) B C α) :
    letI := p.params
    Multi.liftR u (realizeT (restrict v u) x) =
      realizeT v (Multi.liftT (good' := fun _ ↦ True) u (fun _ _ ↦ trivial) x) :=
  (realizeT_liftT u _ v x).symm

theorem tick_runsₙ (u : Fin n) {γ : Type} (f : Fetch (@Val p.params) γ) :
    letI := p.params
    Runs v m₀ (Multi.liftT (good' := fun _ ↦ True) u (fun _ _ ↦ trivial)
      (f.next fun _ ↦ QuantumComp₂.pure () : QComp (Circuit Val) U U Unit))
      id := by
  let _ := p.params
  rw [liftT_next]
  exact runs_tick v m₀ _

/-- **The lifted local setup of `u`** moves the label by `u`'s setup stamp. -/
theorem setup_movesₙ (u : Fin n) :
    letI := p.params
    MovesR (X := DigestResponse) (Z := Address) m₀
      ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
        (Multi.liftR u (Staged.setup p (A u) (restrict v u))))
      (stamp (cells p (A u) (restrict v u) none) (table p (A u) (restrict v u))) := by
  let _ := p.params
  have e : Staged.setup p (A u) (restrict v u) = QuantumComp₂.bind
      (realizeT (restrict v u) ((boundary (fun _ : Qrom.Graph.Act ↦ DigestResponse)).next
        (fun _ ↦ QuantumComp₂.pure ()) : QComp (Circuit Val) U U Unit)) fun _ ↦
      QuantumComp₂.bind (realizeT (restrict v u) (install p (A u) (tab (restrict v u)) U none))
        fun _ ↦ realizeT (restrict v u) ((schedule p (A u) (tab (restrict v u))).initial.next
          (fun _ ↦ QuantumComp₂.pure ()) : QComp (Circuit Val) U U Unit) := rfl
  rw [e]
  erw [liftR_bind₂ u]
  simp only [liftR_realizeT]
  erw [run₂_bind]
  refine Moves.bind_eq (g := id) (g' := stamp (cells p (A u) (restrict v u) none)
    (table p (A u) (restrict v u))) (tick_runsₙ p v m₀ u _) (fun _ ↦ ?_) fun _ ↦ rfl
  erw [liftR_bind₂ u]
  simp only [liftR_realizeT]
  erw [run₂_bind]
  exact Moves.bind_eq (g' := id) (install_runsₙ p A v m₀ u U none)
    (fun _ ↦ tick_runsₙ p v m₀ u _) fun _ ↦ rfl

/-! ## The setups of all users -/

theorem foldl_finRange_succ {γ : Type} {k : ℕ} (G : Fin (k + 1) → γ → γ) (c : γ) :
    (List.finRange (k + 1)).foldl (fun c i ↦ G i c) c =
      (List.finRange k).foldl (fun c i ↦ G i.succ c) (G 0 c) := by
  rw [List.finRange_succ, List.foldl_cons, List.foldl_map]

/-- **Stages in user order** move the label by the composite of their moves, user `0` first. -/
theorem seqUnit_moves {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
    (m : Finset S × M) {B : QReg} :
    ∀ {k : ℕ} (f : Fin k → QComp (recHwSpec DigestResponse Address S M) B B Unit)
      (G : Fin k → DbReg DigestResponse Address × Hw DigestResponse Address →
        DbReg DigestResponse Address × Hw DigestResponse Address),
      (∀ i, MovesR (X := DigestResponse) (Z := Address) m
        ((runtimeR (X := DigestResponse) (Z := Address) m).run₂ .instruments (f i)) (G i)) →
      MovesR (X := DigestResponse) (Z := Address) m
        ((runtimeR (X := DigestResponse) (Z := Address) m).run₂ .instruments (seqUnit k f))
        fun c ↦ (List.finRange k).foldl (fun c i ↦ G i c) c
  | 0, f, G, _ => by
    have he : (fun c : DbReg DigestResponse Address × Hw DigestResponse Address ↦
        (List.finRange 0).foldl (fun c i ↦ G i c) c) = id := funext fun c ↦ by simp
    rw [he]
    change MovesR m ((runtimeR m).run₂ .instruments (QuantumComp₂.pure ())) id
    rw [run₂_pure]
    exact moves_pure _ ()
  | k + 1, f, G, h => by
    change MovesR m ((runtimeR m).run₂ .instruments
      ((f 0).bind fun _ ↦ seqUnit k fun i ↦ f i.succ)) _
    erw [run₂_bind]
    exact Moves.bind_eq (h 0) (fun _ ↦ seqUnit_moves m (fun i ↦ f i.succ) (fun i ↦ G i.succ)
      fun i ↦ h i.succ) fun c ↦ (foldl_finRange_succ G c).symm

/-- **The setups of all users** move the label by every user's setup stamp, in user order. -/
theorem setupPrefix_moves :
    letI := p.params
    MovesR (X := DigestResponse) (Z := Address) m₀
      ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
        (seqUnit n fun u ↦ Multi.liftR u (Staged.setup p (A u) (restrict v u))))
      (stampSetups (p := p) (A := A) (w := fun u ↦ restrict v u) (List.finRange n)) := by
  let _ := p.params
  exact seqUnit_moves m₀ _ _ fun u ↦ setup_movesₙ p A v m₀ u

/-! ## The entry state -/

/-- **The global entry support**: the empty databases with hardware `initWₙ`. -/
theorem entryAt_supp (hA : Function.Injective A) :
    letI := p.params
    diagMass {x : U × @Storeₙ p.params n | x.2.1 = emptyDb ∧
        x.2.2.1 = initWₙ p A (fun u ↦ restrict v u)}ᶜ (entryAt p A v).matrix = 0 := by
  let _ := p.params
  exact entry_suppₙ (emptyₙ n) _ ((SubState.basis () : SubState U).prod (oracleₙ n).init).posSemidef
    () hA List.mem_finRange (setupPrefix_moves p A v (emptyₙ n))
    (init_supp (emptyₙ n) (SubState.basis () : SubState U))

/-- **The global entry invariant**: `Hardwareₙ` with every journal empty. -/
theorem entryAt_hardware (hA : Function.Injective A) :
    letI := p.params
    diagMass (HwSupp (A := A) (w := fun u ↦ restrict v u) (fun _ ↦ @Journal.start p.params))ᶜ
      (entryAt p A v).matrix = 0 := by
  let _ := p.params
  exact entry_hardwareₙ (emptyₙ n) _ ((SubState.basis () : SubState U).prod (oracleₙ n).init).posSemidef
    () hA List.mem_finRange (setupPrefix_moves p A v (emptyₙ n))
    (init_supp (emptyₙ n) (SubState.basis () : SubState U))

/-- **Each user's projected entry** is the local entry register: empty database, hardware
`Deploy.initW` of that user. -/
theorem entryAt_local (hA : Function.Injective A) (u : Fin n) :
    letI := p.params
    diagMass {x : U × @Storeₙ p.params n | (@localStore p.params n A u x.2).1 = emptyDb ∧
        (@localStore p.params n A u x.2).2.1 = initW p (A u) (restrict v u)}ᶜ
      (entryAt p A v).matrix = 0 := by
  let _ := p.params
  exact nonpos_iff_eq_zero.mp ((diagMass_mono
    (S := {x : U × Storeₙ n | (localStore A u x.2).1 = emptyDb ∧
      (localStore A u x.2).2.1 = initW p (A u) (restrict v u)}ᶜ)
    (T := {x : U × Storeₙ n | x.2.1 = emptyDb ∧ x.2.2.1 = initWₙ p A (fun u ↦ restrict v u)}ᶜ)
    (fun x hx hb ↦ hx (localStore_init hA u hb)) _).trans_eq (entryAt_supp p A v hA))

end leanSphincs.QuantumGame.Multi.Shared

end
