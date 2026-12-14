module

public import Proof.Qrom.Multi.Trials
public import Proof.Qrom.Parallel.Commit

@[expose] public section

/-!
# All users committed: the `n · commitment` law

A global sector assignment of the shared `H` is **committed** (`Committed`) when every user's
static trials are committed in the sense of `Commit.Committed`, with the user's public parameter
and label-derived reference data. Committedness of all users depends only on the global trials
(`committed_congr`), and projects to each user's local record (`committed_restrictAt`,
`selection_restrictAt`).

Under the uniform law of the global sector assignment the restriction to each user is uniform,
so each user fails with the single-key rate `Parallel.commitment p` (`committed_mean_at`), and
a union bound of the failure *flags* gives `n · Parallel.commitment p` (`committed_mean_all`).
No independence between users and no bound on the global number of trials is used.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom Qrom.Graph Qrom.Assembly Qrom.Assembly.Coordinates
  Qrom.Assembly.Staged Security.GraphView _root_.Quantum.Sponge
open leanSphincs.Quantum.Selection (xorTable)
open scoped ENNReal Classical

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : Fin n → @Staged.World p.params)

/-- User `u`'s static trials are committed under the table `H`. -/
def CommittedAt (u : Fin n) (H : Qrom.Digests) : Prop :=
  letI := p.params
  Commit.Committed (par p (A u) (tab (w u))) (trialData p (A u) (w u)) (xorTable H)

/-- **Every user's static trials are committed** under the shared table `H`. -/
def Committed (H : Qrom.Digests) : Prop :=
  ∀ u, CommittedAt p A w u H

variable {p A w}

theorem committedAt_congr (u : Fin n) {H H' : Qrom.Digests}
    (h : ∀ z ∈ trialsAt p A w u, H z = H' z) :
    CommittedAt p A w u H ↔ CommittedAt p A w u H' := by
  let _ := p.params
  exact Commit.committed_congr_xor _ _ h

/-- Committedness of all users depends only on the global trials. -/
theorem committed_congr {H H' : Qrom.Digests} (h : ∀ z ∈ trials p A w, H z = H' z) :
    Committed p A w H ↔ Committed p A w H' :=
  forall_congr' fun u ↦ committedAt_congr u fun z hz ↦ h z (trialsAt_subset u hz)

/-- **Projection to the local trial record**: on a globally committed sector, each user's local
sector, the restriction of the global assignment, is committed. -/
theorem committed_restrictAt {f : ↥(trials p A w) → DigestResponse}
    (h : Committed p A w (Sector.extendFn (trials p A w) f)) (u : Fin n) :
    CommittedAt p A w u (Sector.extendFn (trialsAt p A w u) (restrictAt u f)) :=
  (committedAt_congr u fun _ hz ↦ extendFn_restrictAt u f hz).mp (h u)

/-- **Selections project to the local trial record**: on the global sector table, user `u`'s
committed selections are those of the local sector table of the restriction. -/
theorem selection_restrictAt (f : ↥(trials p A w) → DigestResponse) (u : Fin n)
    {i : @Index p.params} (hi : @Landed p.params i) (l : @Layer p.params) :
    letI := p.params
    Commit.selection (par p (A u) (tab (w u))) (trialData p (A u) (w u))
        (xorTable (Sector.extendFn (trials p A w) f)) i l =
      Commit.selection (par p (A u) (tab (w u))) (trialData p (A u) (w u))
        (xorTable (Sector.extendFn (trialsAt p A w u) (restrictAt u f))) i l := by
  let _ := p.params
  exact Commit.selection_congr_xor _ _ (fun _ hz ↦ extendFn_restrictAt u f hz) hi l

/-- **One user's static failure** under any extension of a uniform global sector assignment is
the single-key commitment rate. -/
theorem committed_mean_at (u : Fin n)
    (extend : (↥(trials p A w) → DigestResponse) → Qrom.Digests)
    (he : ∀ f (z : ↥(trials p A w)), extend f z = f z) :
    avg (fun t ↦ flag (¬CommittedAt p A w u (extend t))) ≤ Parallel.commitment p := by
  let _ := p.params
  rw [sector_bad (trials p A w) extend he (fun F ↦ ¬CommittedAt p A w u F)
      (fun _ _ h ↦ not_congr (committedAt_congr u fun z hz ↦ h z (trialsAt_subset u hz))),
    ← sector_bad (trialsAt p A w u) (Sector.extendFn (trialsAt p A w u))
      (fun f z ↦ Sector.extendFn_of_mem f z.2) (fun F ↦ ¬CommittedAt p A w u F)
      (fun _ _ h ↦ not_congr (committedAt_congr u h))]
  exact Staged.committed_mean p _ _ _ fun f z ↦ Sector.extendFn_of_mem f z.2

theorem flag_not_forall_le {ι : Type} [Fintype ι] (C : ι → Prop) :
    flag (¬∀ u, C u) ≤ ∑ u, flag (¬C u) := by
  by_cases h : ∀ u, C u
  · rw [flag_false (not_not.mpr h)]
    exact zero_le
  · obtain ⟨u, hu⟩ := not_forall.mp h
    exact (flag_mono fun _ ↦ hu).trans
      (Finset.single_le_sum (f := fun u ↦ flag (¬C u)) (fun _ _ ↦ zero_le) (Finset.mem_univ u))

/-- **The `n · commitment` law**: the static failure of some user, under any extension of a
uniform global sector assignment, costs at most `n` times the single-key commitment rate. -/
theorem committed_mean_all (extend : (↥(trials p A w) → DigestResponse) → Qrom.Digests)
    (he : ∀ f (z : ↥(trials p A w)), extend f z = f z) :
    avg (fun t ↦ flag (¬Committed p A w (extend t))) ≤ n * Parallel.commitment p := by
  calc avg (fun t ↦ flag (¬Committed p A w (extend t)))
      ≤ avg (fun t ↦ ∑ u, flag (¬CommittedAt p A w u (extend t))) :=
        avg_mono fun t ↦ flag_not_forall_le _
    _ = ∑ u, avg (fun t ↦ flag (¬CommittedAt p A w u (extend t))) := by
        simp only [avg, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ _u : Fin n, Parallel.commitment p :=
        Finset.sum_le_sum fun u _ ↦ committed_mean_at u extend he
    _ = n * Parallel.commitment p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end leanSphincs.QuantumGame.Multi.Shared

end
