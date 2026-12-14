module

public import Proof.Qrom.Multi.Group
public import Proof.Qrom.Multi.Program

@[expose] public section

/-!
# The grouped joint program

For a multi-user parallel adversary `b` of width `N` with `q` layers (any total and per-user
signing caps), the joint programmed stage `programmedₙ p A R` of the serial expansion of the
regrouped adversary is, at every global value `w`, the scalar expansion `seqBatch y` of a grouped
program `y` with `q` batch calls and no scalar quantum call outside batch expansions
(`grouped_programₙ`). The setup, every signer of every user and the verdict make no scalar
quantum call (`setupₙ_scalar`, `issueₙ_scalar`, `verdictₙ_scalar`); the adversary's layers are
the batch calls of the grouped template (`groups_logged`).
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.Graph
  Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Qrom.Assembly Qrom.Assembly.Staged
  Coordinates Security.GraphView
open leanSphincs.QuantumGame.Qrom.Parallel (Groups)
open leanSphincs.QuantumGame.Parallel (wiresOf)

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (R : Fin n → Bases) {N q B s : ℕ}
  {b : Multi.Adversary n N (wiresOf Address DigestResponse)}

/-- **The grouped joint program**: `q` batch calls, at every global value. -/
theorem grouped_programₙ (hb : Bounded b q B s) (w : @Worldₙ p.params n) :
    letI := p.params
    Groups N q w (programmedₙ p A R (Multi.serial N (regroup b))) := by
  let _ := p.params
  have h := (Qrom.Parallel.Groups.localStage (N := N) (setupₙ_scalar p A w)).bind fun data ↦
    (groups_logged hb (keyₙ p A data) (issueₙ p A data R)
      (fun u m B ↦ issueₙ_scalar p A data R w u m B)).bind (r := 0) fun o ↦
        Qrom.Parallel.Groups.localStage (verdictₙ_scalar p A data o w)
  rw [Nat.add_zero, Nat.zero_add] at h
  exact h

end leanSphincs.QuantumGame.Multi.Shared
