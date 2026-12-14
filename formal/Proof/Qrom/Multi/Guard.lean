module

public import Proof.Qrom.Multi.Ready
public import Proof.Qrom.Multi.Program

@[expose] public section

/-!
# The joint program guards every read and sponge call

`programmedₙ_safe`: at every global value `w`, the realized joint program is safe for
`guardedAll` from the empty book, the hypothesis of `joint_mass`. The setup yields all-ready
(`setupₙ_safe`) with the users' public slots (`setupₙ_yields`); the tagged template keeps
all-ready, which guards each direct call (`templateₙ_safe`); the terminal verifier reads only
while all users are ready.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Qrom.Assembly Qrom.Assembly.Staged Coordinates StaticWave.Support Chunks
  Security.Graph Security.GraphView
open leanSphincs.QuantumGame.Qrom.Parallel (hOnly)
open leanSphincs.QuantumGame.Parallel (wiresOf)

variable (p : Profile) {n : ℕ} {A : Fin n → Word} (R : Fin n → Bases)

/-- **The tagged template keeps all-ready** and guards every direct call and every read of
the signers, on the tables the setup yields. -/
theorem templateₙ_safe (w : @Worldₙ p.params n) {data : Fin n → Table × @PublicData p.params}
    (hdata : letI := p.params; ∀ u, (data u).1 Surrogates.slot = tab (restrict w u) Surrogates.slot)
    {B : QReg} {α : Type} (y : QComp (taggedSpec n (wiresOf Address DigestResponse)) U B α)
    {g : Book DigestResponse Address (@Coordₙ p.params n)}
    (hg : letI := p.params; readyAll A w (shakeBytes_profile p) g) :
    letI := p.params
    Safe (guardedAll A w (shakeBytes_profile p)) (readyAll A w (shakeBytes_profile p))
      (realizeT w (templateH (issueₙ p A data R) y)) g := by
  let _ := p.params
  exact safe_template hOnly (fun u m E e he ↦ issueₙ_safe p w hdata R u m E he)
    (fun e he ↦ readyAll_guardedAll A w _ he) y hg

/-- **The joint program guards every read and sponge call**, at every global value, from the
empty book. -/
theorem programmedₙ_safe (a : Multi.TaggedAdversary n (wiresOf Address DigestResponse))
    (w : @Worldₙ p.params n) :
    letI := p.params
    Safe (guardedAll A w (shakeBytes_profile p)) (fun _ ↦ True)
      (realizeT w (programmedₙ p A R a)) (hwEmpty _ _, ∅) := by
  let _ := p.params
  rw [programmedₙ, realizeT_bind₂]
  refine Safe.bind_yields (setupₙ_safe p w) (setupₙ_yields p w) fun data hdata e he ↦ ?_
  refine Support.seq (templateₙ_safe p R w hdata _ he) fun o e' he' ↦ ?_
  rw [verdictₙ, QuantumComp₂.map_eq_bind_pure]
  exact Support.seq (Support.lifted _ (readyAll_guardedAll A w _ he') he') fun _ _ _ ↦ trivial

end leanSphincs.QuantumGame.Multi.Shared

end
