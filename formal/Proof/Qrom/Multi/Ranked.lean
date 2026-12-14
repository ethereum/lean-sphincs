module

public import Proof.Qrom.Multi.Agreement

@[expose] public section

/-!
# The global ranked fill law and the private game of `n` keys

At fixed distinct public fields `A` and private tables `T`, the ranked fill law is applied
**once**, to all users' rows of `Shared.tableₙ` against a single residual digest function
(`ranked_lawₙ`): a uniform shared oracle is a uniform global assignment `v` of all retained
positions together with an independent uniform residual oracle, the cells of `v` hardwired
(`wiredₙ`).

The adversary runs on the global wired table. Every user's capped signer on it signs from the
labels of its restriction (`cappedₙ_wiredₙ`), so the flagged static game is the ranked game
exactly (`verified_eq_ranked`). The honest trial paths of every user are free cells of the global
table, so any classical choice of trials is a joint law with the assignment and the residual
oracle (`jointₙ`, `joint_userₙ`). Together with the static cutoff of all signers:

`private_le_ranked : privateWin ≤ rankedWin (forgetₙ b) + n (W + D₀)`.

The static good indicators stay in `rankedWin`; they are removed only after agreement, by
`flag ≤ 1` on the nonnegative game (`ranked_le_open`), never by conditioning a uniform oracle.
-/

namespace leanSphincs.QuantumGame.Multi.Ranked

open Spec Private StaticWave Stopped Shared QuantumBridge _root_.Quantum _root_.Quantum.Qrom
  Qrom.Graph
open scoped ENNReal

variable (p : Profile) {n : ℕ} {A : Fin n → Word} (hA : Function.Injective A)

/-- **The global ranked fill law**, once for all users' rows against one residual oracle. -/
theorem ranked_lawₙ (T : Fin n → Table) (g : Qrom.Digests → ℝ≥0∞) :
    avg g = avg fun v : Fin n × @Act p.params → DigestResponse ↦
      avg fun H : Qrom.Digests ↦ g (wiredₙ p hA T v H) := by
  let _ := p.params
  simp only [avg, ← Finset.mul_sum]
  exact (tableₙ p hA T).avg_tab_joint fun _ H ↦ g H

/-- The joint form: the global assignment is the table of the oracle. -/
theorem ranked_jointₙ (T : Fin n → Table)
    (g : (Fin n × @Act p.params → DigestResponse) → Qrom.Digests → ℝ≥0∞) :
    avg (fun H ↦ g ((tableₙ p hA T).tab H) H) =
      avg fun v : Fin n × @Act p.params → DigestResponse ↦
        avg fun H : Qrom.Digests ↦ g v (wiredₙ p hA T v H) := by
  let _ := p.params
  simp only [avg, ← Finset.mul_sum]
  exact (tableₙ p hA T).avg_tab_joint g

/-- **The honest trial paths on the global table.** Any classical choice of `H_msg` trials of
any users, read off the global assignment, is a joint law: the assignment, the trial log and the
whole remaining oracle (the trials programmed into the global wired table). -/
theorem jointₙ (T : Fin n → Table) (ds : (Fin n × @Act p.params → DigestResponse) → List Address)
    (hds : ∀ v, ∀ z ∈ ds v, ∃ u w m b, z ∈ trials p (A u) w m b) (hit : DigestResponse → Bool)
    (g : (Fin n × @Act p.params → DigestResponse) → List (Address × DigestResponse) →
      Qrom.Digests → ℝ≥0∞) :
    avg (fun H ↦ g ((tableₙ p hA T).tab H) (grindR hit H (ds ((tableₙ p hA T).tab H))) H) =
      avg fun v ↦ avg fun f ↦ avg fun u ↦
        let tr := grindR hit f (ds v)
        g v tr (program tr (wiredₙ p hA T v u)) := by
  let _ := p.params
  refine (tableₙ p hA T).avg_tab_grindR ds (fun v z hz ↦ ?_) hit g
  obtain ⟨u, w, m, b, h⟩ := hds v z hz
  exact trials_freeₙ p hA T u w m b z h

/-- One user's window at a request and starting base, from the root of its restriction. -/
theorem joint_userₙ (T : Fin n → Table) (u : Fin n) (m : Req) (b : Base)
    (hit : DigestResponse → Bool)
    (g : (Fin n × @Act p.params → DigestResponse) → List (Address × DigestResponse) →
      Qrom.Digests → ℝ≥0∞) :
    avg (fun H ↦ g ((tableₙ p hA T).tab H)
        (grindR hit H (trials p (A u) (Tagged.restrict ((tableₙ p hA T).tab H) u) m b)) H) =
      avg fun v ↦ avg fun f ↦ avg fun r ↦
        let tr := grindR hit f (trials p (A u) (Tagged.restrict v u) m b)
        g v tr (program tr (wiredₙ p hA T v r)) :=
  jointₙ p hA T (fun v ↦ trials p (A u) (Tagged.restrict v u) m b)
    (fun _ _ hz ↦ ⟨u, _, m, b, hz⟩) hit g

variable {J : Type} {Rg : J → QReg} (O : Qrom.Digests → QuantumRuntime (directSpec Rg))
  (b : TaggedAdversary n Rg)

/-- **The ranked game of `n` keys**: the adversary on the global wired table, every signer on the
labels of its restriction, the static good indicators kept. -/
noncomputable def rankedWin : ℝ≥0∞ :=
  letI := p.params
  avg fun T : Fin n → Table ↦ avg fun v : Fin n × Act → DigestResponse ↦
    avg fun H : Qrom.Digests ↦
      flag (GoodAll p (Qrom.publicH (wiredₙ p hA T v H)) A T) * avg fun R : Fin n → Bases ↦
        winOf (O (wiredₙ p hA T v H))
          (revealₙ p T (labeledₙ p A T (Qrom.publicH (wiredₙ p hA T v H)) R v)) b

/-- The ranked game with the static good indicators removed. -/
noncomputable def openWin : ℝ≥0∞ :=
  letI := p.params
  avg fun T : Fin n → Table ↦ avg fun v : Fin n × Act → DigestResponse ↦
    avg fun H : Qrom.Digests ↦ avg fun R : Fin n → Bases ↦
      winOf (O (wiredₙ p hA T v H))
        (revealₙ p T (labeledₙ p A T (Qrom.publicH (wiredₙ p hA T v H)) R v)) b

/-- **Agreement**: the flagged static game is the ranked game. -/
theorem verified_eq_ranked : verifiedWin p A O b = rankedWin p hA O b := by
  unfold verifiedWin rankedWin
  refine avg_congr fun T ↦ (ranked_lawₙ p hA T _).trans (avg_congr fun v ↦ avg_congr fun H ↦ ?_)
  simp only [cappedₙ_wiredₙ]

/-- **The private game of `n` keys is at most the ranked game plus `n (W + D₀)`.** -/
theorem private_le_ranked :
    privateWin p A O b ≤ rankedWin p hA O (forgetₙ p b) + staticLoss p n :=
  (private_le_verified p A O b).trans_eq (by rw [verified_eq_ranked p hA])

/-- The static good indicators are removed by `flag ≤ 1` after agreement. -/
theorem ranked_le_open : rankedWin p hA O b ≤ openWin p hA O b := by
  let _ := p.params
  refine avg_mono fun T ↦ avg_mono fun v ↦ avg_mono fun H ↦ mul_le_of_le_one_left zero_le ?_
  by_cases h : GoodAll p (Qrom.publicH (wiredₙ p hA T v H)) A T
  · rw [flag_true h]
  · rw [flag_false h]; exact zero_le

theorem private_le_open :
    privateWin p A O b ≤ openWin p hA O (forgetₙ p b) + staticLoss p n :=
  (private_le_ranked p hA O b).trans (add_le_add (ranked_le_open p hA O _) le_rfl)

end leanSphincs.QuantumGame.Multi.Ranked

end
