module

public import Proof.Qrom.Multi.Front
public import Proof.Qrom.Multi.Program

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.Graph
  Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Qrom.Assembly Coordinates Security.GraphView
open scoped ENNReal

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (w : @Worldₙ p.params n)
    (b : TaggedAdversary n Qrom.OnlyH) (R : Fin n → Bases)

theorem key_dataₙ :
    Multi.logged (b (keyₙ p A (dataₙ p A w))) = userAt p A w b := by
  let _ := p.params
  refine congrArg Multi.logged (congrArg b (funext fun u ↦ ?_))
  unfold keyₙ
  rw [nodes_congr p (tab (restrict w u)) (dataₙ_slot p (A := A) w u)]
  rfl

theorem verify_dataₙ (o : Multi.Output n) :
    letI := p.params
    Gen.verify (progHashes (A o.1.1) (dataₙ p A w o.1.1).1 zeroBases)
      (vkₙ p A (dataₙ p A w) o.1.1) o.1.2.1.toList o.1.2.2 =
    Gen.verify (progHashes (A o.1.1) (tab (restrict w o.1.1)) (R o.1.1))
      (Staged.publicBytes p (A o.1.1) (restrict w o.1.1)) o.1.2.1.toList o.1.2.2 := by
  let _ := p.params
  have eq (a : Word) (T T' : Table) (r : Bases) (pk m σ : Bytes) :
      Gen.verify (progHashes a T zeroBases) pk m σ = Gen.verify (progHashes a T' r) pk m σ :=
    (Staged.verify_no_prf a T zeroBases r pk m σ).trans (verify_eq_of_hash rfl pk m σ)
  exact eq (A o.1.1) (dataₙ p A w o.1.1).1 (tab (restrict w o.1.1)) (R o.1.1)
    (vkₙ p A (dataₙ p A w) o.1.1) o.1.2.1.toList o.1.2.2

/-- The verdict does not depend on the unopened expansion or private message bases. -/
theorem verdict_suffix (o : Multi.Output n) :
    letI := p.params
    realizeT w (verdictₙ p A (dataₙ p A w) o) = suffixAt p A w o := by
  let _ := p.params
  unfold verdictₙ
  rw [verify_dataₙ p A w (fun _ ↦ zeroBases) o]
  rfl

/-- The read-only selected verifier erases for all forgery bytes. -/
theorem verdict_erases {L : Hw DigestResponse Address} (o : Multi.Output n) :
    letI := p.params
    Erases L w (verdictₙ p A (dataₙ p A w) o)
      (QuantumComp₂.map (fun r ↦ (o, r)) (Qrpm.Core.compile (hcall U)
        (Gen.verify (progHashes (A o.1.1) (tab (restrict w o.1.1)) (R o.1.1))
          (pkₙ p A (rowsₙ w) o.1.1) o.1.2.1.toList o.1.2.2))) := by
  let _ := p.params
  have h := verdictₙ_erases p A (dataₙ p A w) o L w
  rwa [verify_dataₙ p A w R, publicBytes_eq] at h

theorem programmed_erasesₙ (hA : Function.Injective A) :
    letI := p.params
    Erases (rowsHwₙ p hA w) w (programmedₙ p A R b)
      (graphQ (M := Unit) p A (fun u ↦ tab (restrict w u)) R b (pkₙ p A (rowsₙ w))
        (Ranked.labelsₙ p A (fun u ↦ tab (restrict w u)) (rowsₙ w))) := by
  let _ := p.params
  unfold programmedₙ graphQ
  refine erases_resolved (setupₙ_erases p hA w) (setup_return p A w) ?_
  rw [key_dataₙ]
  exact (user_erases p hA w R b).bind (verdict_erases p A w R)

/-- The eager randomizer table is a function of a tagged message. The setup runs once,
before the adversary or its signing requests, and the suffix runs once, after the forgery. -/
theorem law_factorₙ :
    letI := p.params
    letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
    (oracleₙ n).evalDist₂ .instruments (realizeT w (programmedₙ p A R b)) (SubState.basis ()) Won =
      (Keyed.play hPort (oracleₙ n) w (issueAt p A w) (suffixAt p A w) (Function.uncurry R)
        (userAt p A w b)).outcomeMeasure (entryAt p A w) Won := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  have he : realizeT w (programmedₙ p A R b) =
      (setupPrefix p A w).bind fun _ ↦
        QuantumComp₂.bind (realizeT w (Keyed.template hPort
          (fun u m ↦ issueAt p A w (R u m) u m) (userAt p A w b))) (suffixAt p A w) := by
    unfold programmedₙ
    erw [realizeT_bind₂, setup_return, QuantumComp₂.bind_assoc]
    refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
    erw [QuantumComp₂.pure_bind, key_dataₙ, issueAt_eq, realizeT_bind₂]
    exact congrArg (QuantumComp₂.bind _) (funext (verdict_suffix p A w))
  rw [he]
  exact congrArg (fun μ ↦ μ Won) (Cut.with_setup (oracleₙ n) (setupPrefix p A w)
    (QuantumComp₂.bind (realizeT w (Keyed.template hPort
      (fun u m ↦ issueAt p A w (R u m) u m) (userAt p A w b))) (suffixAt p A w))
    ((SubState.basis ()).prod (oracleₙ n).init))

end leanSphincs.QuantumGame.Multi.Shared
