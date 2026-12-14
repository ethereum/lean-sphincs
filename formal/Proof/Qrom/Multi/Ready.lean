module

public import Proof.Qrom.Multi.SafeSeq
public import Proof.Qrom.Multi.Signer
public import Proof.Qrom.Assembly.Ready

@[expose] public section

/-!
# All users ready

The global book is ready when the view `bookAt u` of every user `u` is ready for the local
cells `cellOf (A u) (restrict w u)` (`readyAll`). The joint guard `guardedAll` is exactly the
conjunction of the local guards (`guardedAll_iff`), so `readyAll` implies `guardedAll`.

* `ready_progUpdate`: hardwiring a cell never breaks readiness. A user's stage therefore leaves
  every foreign user ready (`Safe.liftR_frame`).
* `install_safe_any`, `initialStage_safe`: an installation has no read or sponge port, so it is
  safe for every invariant. The initial stage of a user, from an empty view, leaves it ready and
  yields its public slot (`initialStage_yields`).
* `setupₙ_safe`: **the full setup yields all-ready**, from the empty book.
* `issueₙ_safe`: the signer of each user, from all-ready, keeps all-ready and guards every read
  and sponge call.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Qrom.Assembly Qrom.Assembly.Staged Coordinates StaticWave.Support Chunks
  Security.Graph Security.GraphView

section book

variable [Params] {n : ℕ} (A : Fin n → Word) (w : Worldₙ n) (hsb : shakeBytes = 20480)

/-- **Every user is ready** in its view of the global book. -/
def readyAll (d : Book DigestResponse Address (Coordₙ n)) : Prop :=
  ∀ u, ready (A u) (restrict w u) hsb (bookAt u d)

/-- **The joint guard is the conjunction of the local guards.** -/
theorem guardedAll_iff (d : Book DigestResponse Address (Coordₙ n)) :
    guardedAll A w hsb d ↔ ∀ u, guarded (A u) (restrict w u) hsb (bookAt u d) := by
  constructor
  · intro h u s hs
    refine h (u, s) fun c hc ↦ ?_
    obtain ⟨u', t⟩ := c
    obtain ⟨rfl, ht⟩ := (mem_rdₙ hsb).mp hc
    exact mem_bookAt.mp (hs ht)
  · rintro h ⟨u, s⟩ hs
    exact h u s fun t ht ↦ mem_bookAt.mpr (hs ((mem_rdₙ hsb).mpr ⟨rfl, ht⟩))

theorem readyAll_guardedAll {d : Book DigestResponse Address (Coordₙ n)}
    (h : readyAll A w hsb d) : guardedAll A w hsb d :=
  (guardedAll_iff A w hsb d).mpr fun u ↦ ready_guarded _ _ _ _ (h u)

variable {A w hsb}

theorem present_progUpdate {P : Word} {v : Staged.World} {l : Ledger} {s : Qrom.Graph.Act}
    (c : HwProg DigestResponse Address) (h : present P v l s) :
    present P v (progUpdate c l.1, l.2) s := by
  cases c with
  | programH z x =>
    change Function.update l.1.1 z (some x) (cellOf P v s) ≠ none
    by_cases hz : cellOf P v s = z
    · rw [hz, Function.update_self]
      exact Option.some_ne_none _
    · rw [Function.update_of_ne hz]
      exact h
  | programK => exact h
  | programK' => exact h

/-- **Hardwiring a cell never breaks readiness.** -/
theorem ready_progUpdate {P : Word} {v : Staged.World} {l : Ledger}
    (c : HwProg DigestResponse Address) (h : ready P v hsb l) :
    ready P v hsb (progUpdate c l.1, l.2) := by
  obtain ⟨bs, hb, hs, hr⟩ := h
  exact ⟨bs, hb, hs, fun g hg s hi ↦ present_progUpdate c (hr g hg s hi)⟩

theorem bookAt_eq_empty {S : Type} [DecidableEq S] {g : Book DigestResponse Address (Fin n × S)} (h : g.2 = ∅)
    (u : Fin n) : (bookAt u g).2 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun s hs ↦ by
    rw [mem_bookAt, h] at hs
    exact Finset.notMem_empty _ hs

end book

/-! ## One user's stages, for any invariant -/

variable (p : Profile) (P : Word) (B : QReg) (v : @Staged.World p.params)
  {I : @Ledger p.params → Prop}

theorem emit_safe_any {bs : List (@Batch p.params)} {g : @Batch p.params} (hg : g ∈ bs)
    {s : @Qrom.Graph.Act p.params} (hs : letI := p.params; s ∈ batchRows Subtype.val g)
    {d : @Ledger p.params} (hd : letI := p.params; d.2 ⊆ Seen (shakeBytes_profile p) bs) :
    letI := p.params
    Safe I (growth P v (shakeBytes_profile p) bs d [s])
      (realizeT v (emit B (par p P (tab v)) (reader p P (tab v)) s)) d := by
  let _ := p.params
  obtain ⟨hp, hr⟩ := install_needs p P (tab v) hg hs
  refine Support.fetch _ (Support.fetch _ ?_)
  have he := payload_eq p P (tab v) (rows v) s
  rw [assign_rows_tab, ← cellOf_eq_Tg p P] at he
  rw [he]
  refine ⟨trivial, fun _ _ ↦ ⟨Finset.union_subset (Finset.union_subset hd hp)
    (Finset.singleton_subset_iff.mpr hr), ?_⟩⟩
  intro c hc
  change Function.update d.1.1 (cellOf P v s) (some _) (cellOf P v c) ≠ none
  by_cases h : cellOf P v c = cellOf P v s
  · rw [h, Function.update_self]; exact Option.some_ne_none _
  · rw [Function.update_of_ne h]
    exact hc.resolve_right (fun hcs ↦ h (congrArg (cellOf P v) (List.mem_singleton.mp hcs)))

theorem batch_safe_any {bs : List (@Batch p.params)} {g : @Batch p.params} (hg : g ∈ bs)
    (ls : List (@Qrom.Graph.Act p.params))
    (hls : letI := p.params; ∀ s ∈ ls, s ∈ batchRows Subtype.val g)
    {d : @Ledger p.params} (hd : letI := p.params; d.2 ⊆ Seen (shakeBytes_profile p) bs) :
    letI := p.params
    Safe I (growth P v (shakeBytes_profile p) bs d ls)
      (realizeT v (batch (emit B (par p P (tab v)) (reader p P (tab v))) ls)) d := by
  let _ := p.params
  induction ls generalizing d with
  | nil => exact ⟨hd, fun _ h ↦ h.resolve_right (List.not_mem_nil)⟩
  | cons i ls ih =>
    refine Support.seq (emit_safe_any p P B v hg (hls i List.mem_cons_self) hd) fun _ e h ↦ ?_
    refine (ih (fun s hs ↦ hls s (List.mem_cons_of_mem _ hs)) h.1).mono fun z hz ↦ ⟨hz.1, ?_⟩
    intro s hs
    apply hz.2
    rcases hs with hs | hs
    · exact .inl (h.2 _ (.inl hs))
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact .inl (h.2 _ (.inr List.mem_cons_self))
      · exact .inr hs

/-- **An installation is safe for every invariant**: it has no read or sponge port. -/
theorem install_safe_any {bs : List (@Batch p.params)} {d : @Ledger p.params}
    (hd : letI := p.params; settled P v (shakeBytes_profile p) bs d) (g : @Batch p.params) :
    letI := p.params
    Safe I (settled P v (shakeBytes_profile p) (g :: bs)) (realizeT v (install p P (tab v) B g)) d := by
  let _ := p.params
  refine (batch_safe_any p P B v (bs := g :: bs) List.mem_cons_self _ (fun _ h ↦ h)
    (hd.1.trans (seen_cons _ _ _))).mono fun e he ↦ ⟨he.1, ?_⟩
  intro g' hg s hs
  rcases List.mem_cons.mp hg with rfl | hg
  · exact he.2 _ (.inr (mem_batchRows.mpr hs))
  · exact he.2 _ (.inl (hd.2 _ hg _ hs))

theorem boundary_get_slot :
    letI := p.params
    (boundary (fun _ : Qrom.Graph.Act ↦ DigestResponse)).get v Surrogates.slot = tab v Surrogates.slot := by
  let _ := p.params
  have ht := boundary_get (V := fun _ : Qrom.Graph.Act ↦ DigestResponse) (tab v) (rows v)
  rwa [assign_rows_tab] at ht

/-- **The initial stage of a user**, from an empty view, leaves it ready. -/
theorem initialStage_safe {d : @Ledger p.params} (hd : d.2 = ∅) :
    letI := p.params
    Safe I (ready P v (shakeBytes_profile p)) (realizeT v (initialStage p P)) d := by
  let _ := p.params
  refine Support.fetch _ ?_
  have ht := boundary_get_slot p v
  rw [install_congr p P (tab v) U ht, schedule_congr p P ht]
  refine Support.seq (install_safe_any p P U v (bs := [])
    ⟨Finset.union_subset (by rw [hd]; exact Finset.empty_subset _) (boundary_need_subset p),
      fun _ h ↦ by cases h⟩ none) fun _ e he ↦ Support.fetch _ ?_
  exact ⟨[none], List.mem_cons_self,
    Finset.union_subset he.1 (schedule_initial_need p P _ List.mem_cons_self), he.2⟩

/-- The initial stage yields the public slot of the user's table. -/
theorem initialStage_yields :
    letI := p.params
    Yields (fun r : Table × PublicData ↦ r.1 Surrogates.slot = tab v Surrogates.slot)
      (realizeT v (initialStage p P)) := by
  let _ := p.params
  refine yields_next _ ?_
  refine yields_realizeT_bind yields_unit fun _ _ ↦ ?_
  exact yields_next _ (yields_pure (boundary_get_slot p v))

/-! ## The joint setup and signers -/

variable {n : ℕ} {A : Fin n → Word}

/-- The users `< k` are ready, the others have disclosed nothing. -/
def setupInv (A : Fin n → Word) (w : @Worldₙ p.params n) (k : ℕ)
    (g : Book DigestResponse Address (@Coordₙ p.params n)) : Prop :=
  letI := p.params
  ∀ u : Fin n, (u.val < k → ready (A u) (restrict w u) (shakeBytes_profile p) (bookAt u g)) ∧
    (k ≤ u.val → (bookAt u g).2 = ∅)

theorem setupₙ_step (w : @Worldₙ p.params n) (u : Fin n)
    {g : Book DigestResponse Address (@Coordₙ p.params n)} (hg : setupInv p A w u.val g) :
    letI := p.params
    Safe (guardedAll A w (shakeBytes_profile p)) (setupInv p A w (u.val + 1))
      (realizeT w (liftₙ u (initialStage p (A u)))) g := by
  let _ := p.params
  rw [realizeT_liftₙ]
  refine Safe.liftR_frame u (I := fun _ ↦ False)
    (F := fun v l ↦ (v.val < u.val → ready (A v) (restrict w v) (shakeBytes_profile p) l) ∧
      (u.val < v.val → l.2 = ∅))
    (fun v l c h ↦ ⟨fun hv ↦ ready_progUpdate c (h.1 hv), h.2⟩)
    (fun v hv ↦ ⟨(hg v).1, fun hv' ↦ (hg v).2 hv'.le⟩) (fun _ h ↦ h.elim) ?_
    (initialStage_safe p (A u) (restrict w u) ((hg u).2 le_rfl))
  intro g' hu hf v
  by_cases hv : v = u
  · subst hv
    exact ⟨fun _ ↦ hu, fun h ↦ absurd h (by omega)⟩
  · have hv' : v.val ≠ u.val := fun h ↦ hv (Fin.ext h)
    exact ⟨fun h ↦ (hf v hv).1 (by omega), fun h ↦ (hf v hv).2 (by omega)⟩

/-- **The full setup yields all-ready**, from the empty book, and every user's public slot. -/
theorem setupₙ_safe (w : @Worldₙ p.params n) :
    letI := p.params
    Safe (guardedAll A w (shakeBytes_profile p)) (readyAll A w (shakeBytes_profile p))
      (realizeT w (setupₙ p A)) (hwEmpty _ _, ∅) := by
  let _ := p.params
  refine (safe_seqUsers (J := setupInv p A w) (fun u e he ↦ setupₙ_step p w u he)
    fun u ↦ ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun _ ↦ bookAt_eq_empty rfl u⟩).mono
    fun e he u ↦ (he u).1 u.isLt

theorem setupₙ_yields (w : @Worldₙ p.params n) :
    letI := p.params
    Yields (fun data : Fin n → Table × PublicData ↦
      ∀ u, (data u).1 Surrogates.slot = tab (restrict w u) Surrogates.slot)
      (realizeT w (setupₙ p A)) := by
  let _ := p.params
  refine yields_seqUsers (P := fun u (r : Table × PublicData) ↦ r.1 Surrogates.slot = tab (restrict w u) Surrogates.slot)
    fun u ↦ ?_
  rw [realizeT_liftₙ]
  exact (initialStage_yields p (A u) (restrict w u)).liftR u

/-- **A request of user `u`**, from all-ready on the tables the setup yields, keeps all-ready and
guards every read and sponge call: the local signer keeps `u` ready, and only hardwires cells
for the other users. -/
theorem issueₙ_safe (w : @Worldₙ p.params n) {data : Fin n → Table × @PublicData p.params}
    (hdata : letI := p.params; ∀ u, (data u).1 Surrogates.slot = tab (restrict w u) Surrogates.slot)
    (R : Fin n → Bases) (u : Fin n) (m : Req) (B : QReg)
    {g : Book DigestResponse Address (@Coordₙ p.params n)}
    (hg : letI := p.params; readyAll A w (shakeBytes_profile p) g) :
    letI := p.params
    Safe (guardedAll A w (shakeBytes_profile p)) (readyAll A w (shakeBytes_profile p))
      (realizeT w (issueₙ p A data R u m B)) g := by
  let _ := p.params
  change Safe _ _ (realizeT w (liftₙ u (publishSign p (A u) (data u).1 (R u) m B))) g
  rw [realizeT_liftₙ, publishSign_congr p (A u) (R u) (hdata u)]
  have hI : ∀ g', guarded (A u) (restrict w u) (shakeBytes_profile p) (bookAt u g') →
      (∀ v ≠ u, ready (A v) (restrict w v) (shakeBytes_profile p) (bookAt v g')) →
      guardedAll A w (shakeBytes_profile p) g' := fun g' hu hf ↦
    (guardedAll_iff A w _ g').mpr fun v ↦ by
      by_cases hv : v = u
      · subst hv
        exact hu
      · exact ready_guarded _ _ _ _ (hf v hv)
  refine Safe.liftR_frame u
    (F := fun v l ↦ ready (A v) (restrict w v) (shakeBytes_profile p) l)
    (fun v l c h ↦ ready_progUpdate c h) (fun v _ ↦ hg v) hI ?_
    (sign_safe p (A u) (R u) B (restrict w u) m (hg u))
  intro g' hu hf v
  by_cases hv : v = u
  · subst hv
    exact hu
  · exact hf v hv

end leanSphincs.QuantumGame.Multi.Shared

end
