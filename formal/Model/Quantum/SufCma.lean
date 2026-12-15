module

public import Scheme.Spec
public import VCVio.Quantum.Oracle.Model

/-!
# Strong unforgeability against a quantum adversary

The adversary gets a public key, queries the oracle and asks for signatures. It wins if it returns
an accepted message and signature that the signer never returned together. The security bound counts
only wins within both budgets, even if the same adversary exceeds a budget on other runs.
-/

@[expose] public section

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame

open Spec _root_.Quantum

/-! ## Messages, signatures and the signing transcript -/

/-- The public key given to the adversary. -/
abbrev Encoded.PublicKey := Bytes
/-- A message of the length fixed by the scheme. -/
abbrev Encoded.Message := Vector UInt8 MSG_LEN
/-- Signature bytes, with no restriction on what the adversary can submit for verification. -/
abbrev Encoded.Signature := Bytes
/-- The signer's answer, or `none` if the signer gives up. -/
abbrev SigningAnswer := Option Encoded.Signature
/-- The message and signature submitted for verification. -/
abbrev Forgery := Encoded.Message × Encoded.Signature
/-- Every signing request and its answer, in order, including repetitions and failures. -/
abbrev SigningLog := List (Encoded.Message × SigningAnswer)
/-- The adversary's forgery together with the transcript left by the signing oracle. -/
abbrev GameOutput := Forgery × SigningLog

/-! ## The honest algorithms and the adversary -/

/-- The honest algorithms at one fixed key and oracle, shared by all calls of the run. -/
structure Honest where
  /-- The public part of the generated key pair. -/
  pk : Encoded.PublicKey
  /-- Sign with the corresponding secret key. -/
  sign : Encoded.Message → SigningAnswer
  /-- Verify the proposed forgery under `pk`. -/
  verify : Forgery → Bool

/-- A register with a single basis state, carrying no quantum information. -/
abbrev UnitRegister := QReg.of Unit
/-- The two kinds of calls the adversary can make. -/
inductive Port (I : Type) where
  /-- Query the primitive on the register of the selected port. -/
  | direct (port : I)
  /-- Ask for a signature on a classical message. -/
  | sign (message : Encoded.Message)

section
variable {I : Type} (R : I → QReg)

/-- A direct query acts on `R port` and returns no classical information. -/
@[reducible] def directSpec : QuantumOracleSpec.{0,0} where
  Port := I
  In := R
  Out := R
  Result _ := Unit

/-- Add the classical signing oracle to the direct interface. -/
@[reducible] def spec : QuantumOracleSpec.{0,0} where
  Port := Port I
  In | .direct port => R port | .sign _ => UnitRegister
  Out | .direct port => R port | .sign _ => UnitRegister
  Result | .direct _ => Unit | .sign _ => SigningAnswer

/-- Given the public key, use local quantum operations and oracle calls to produce a forgery. -/
abbrev Adversary := Encoded.PublicKey → QComp (spec R) UnitRegister UnitRegister Forgery
/-- A permutation of the basis states of each direct query register. -/
abbrev Action := ∀ port, Equiv.Perm (R port)

/-! ## What a run returns and when it wins -/

/-- The output and the two counts on the same run. -/
abbrev GameResult := GameOutput × ℕ × ℕ
/-- The forgery and the signing transcript. -/
def resultOutput (result : GameResult) : GameOutput := result.1
/-- Direct calls across all ports, counted in rounds for a parallel adversary. -/
def directCount (result : GameResult) : ℕ := result.2.1
/-- Signing requests, whether or not the signer returned a signature. -/
def signCount (result : GameResult) : ℕ := result.2.2

/-- A different signature on a previously signed message is still fresh. -/
def fresh (output : GameOutput) : Prop :=
  let message := output.1.1
  let signature := output.1.2
  let transcript := output.2
  (message, some signature) ∉ transcript

/-- The verifier accepts and the signing oracle never returned this exact forgery. -/
def wins (honest : Honest) (output : GameOutput) : Prop :=
  honest.verify output.1 = true ∧ fresh output

/-- A win after at most `q` direct calls and `maxSignings` signing requests. -/
def winsWithin (honest : Honest) (q maxSignings : ℕ) (result : GameResult) : Prop :=
  wins honest (resultOutput result) ∧ directCount result ≤ q ∧ signCount result ≤ maxSignings

/-! ## Executing a run and recording its work -/

variable {R}

/-- Pass direct calls to the oracle. Signing leaves its private register untouched. -/
noncomputable def runtimeOf (oracle : QuantumRuntime (directSpec R))
    (sign : Encoded.Message → SigningAnswer) : QuantumRuntime (spec R) where
  D := oracle.D
  init := oracle.init
  step
    | .direct port => oracle.step port
    | .sign message => (SubInstrument.pure (sign message) : SubInstrument Unit Unit SigningAnswer).frame oracle.D

/-- Only signing requests add an entry to the transcript. -/
def logAfter {A : QReg} : (cmd : QuantumComp.Cmd .instruments (spec R) A) →
    cmd.Resp → SigningLog → SigningLog
  | .query (.sign message) _ _, answer, transcript => transcript ++ [(message, answer.down)]
  | _, _, transcript => transcript

/-- Follow each command's answer without measuring the query register. Attach the log at return. -/
def logSigns {X Y : QReg → Type} (leaf : ∀ u, X u → SigningLog → Y u) :
    {A : QReg} → IFreeM (QuantumComp.toIPFunctor .instruments (spec R)) X A → SigningLog →
    IFreeM (QuantumComp.toIPFunctor .instruments (spec R)) Y A
  | _, .pure value, log => .pure (leaf _ value log)
  | _, .liftBind cmd next, log =>
      .liftBind cmd fun answer ↦ logSigns leaf (next answer) (logAfter cmd answer log)

/-- Start with an empty transcript and return it alongside the program's answer. -/
def logged {A B : QReg} {α : Type} (program : QComp (spec R) A B α) : QComp (spec R) A B (α × SigningLog) :=
  logSigns (fun _ result log ↦ ⟨result.1, (result.2, log)⟩) program []

/-- Count one for a direct call. -/
def direct : Port I → ℕ | .direct _ => 1 | .sign _ => 0
/-- Count one for a signing attempt. -/
def signing : Port I → ℕ | .direct _ => 0 | .sign _ => 1
/-- Charge a query according to its port. Local operations cost nothing. -/
def charge (cost : Port I → ℕ) (A : QReg) : QuantumComp.Cmd .instruments (spec R) A → ℕ
  | .prim _ => 0
  | .query port _ _ => cost port

section
variable {spec : QuantumOracleSpec.{0,0}}

/-- Commands of a quantum program with local operations and the given oracle interface. -/
abbrev Cmds (spec : QuantumOracleSpec.{0,0}) := QuantumComp.toIPFunctor LocalSig.instruments.{0} spec
/-- The cost of a command at the current register. -/
abbrev Charge (spec : QuantumOracleSpec.{0,0}) := (A : QReg) → (Cmds spec).A A → ℕ
/-- Add each command's two costs before continuing with its answer. -/
def countFrom (c d : Charge spec) {X Y : QReg → Type} (leaf : ∀ u, X u → ℕ × ℕ → Y u) :
    {A : QReg} → IFreeM (Cmds spec) X A → ℕ × ℕ → IFreeM (Cmds spec) Y A
  | _, .pure value, counts => .pure (leaf _ value counts)
  | _, .liftBind cmd next, counts =>
      .liftBind cmd fun answer ↦ countFrom c d leaf (next answer) (counts.1 + c _ cmd, counts.2 + d _ cmd)
/-- Keep the final register and append both counts to the classical answer. -/
abbrev countLeaf {B : QReg} {α : Type} (u : QReg) (result : QuantumComp₂.Leaf B α u) (counts : ℕ × ℕ) :
    QuantumComp₂.Leaf B (α × ℕ × ℕ) u := ⟨result.1, (result.2, counts)⟩
/-- Count both kinds of work from zero. -/
def countBy (c d : Charge spec) {A B : QReg} {α : Type} (program : QComp spec A B α) :
    QComp spec A B (α × ℕ × ℕ) := countFrom c d countLeaf program (0, 0)
end

/-- Count direct calls first and signing requests second. -/
def counted {A B : QReg} {α : Type} (program : QComp (spec R) A B α) :
    QComp (spec R) A B (α × ℕ × ℕ) := countBy (charge direct) (charge signing) program

/-- The distribution of the forgery, signing transcript and both counts at a fixed world. -/
noncomputable def countLawOf (oracle : QuantumRuntime (directSpec R)) (honest : Honest)
    (adversary : Adversary R) : @MeasureTheory.Measure GameResult ⊤ :=
  letI : MeasurableSpace GameResult := ⊤
  -- Give the public key to the adversary and record each signing answer.
  let program := logged (adversary honest.pk)
  -- Start the adversary in the unit state and count both kinds of calls on this run.
  (runtimeOf oracle honest.sign).evalDist₂ .instruments (counted program) (SubState.basis ())

/-! ## Winning probability and security -/

/-- The 32-byte seed used to generate the key pair. -/
abbrev Seed := Vector UInt8 32
/-- A probability distribution on worlds. A world fixes the primitive and the key seed. -/
abbrev Distribution (Ω : Type) := {weight : Ω → ℝ≥0∞ // ∑' world, weight world = 1}
/-- The probability of winning within both budgets, not conditioned on meeting them. -/
noncomputable def winWithin (oracle : QuantumRuntime (directSpec R)) (honest : Honest)
    (q maxSignings : ℕ) (adversary : Adversary R) : ℝ≥0∞ :=
  countLawOf oracle honest adversary {result | winsWithin honest q maxSignings result}

/-- Sample one world for the oracle and the honest algorithms throughout the run. -/
noncomputable def sampledWinWithin {Ω : Type} (μ : Distribution Ω)
    (oracle : Ω → QuantumRuntime (directSpec R)) (honest : Ω → Honest) (q maxSignings : ℕ)
    (adversary : Adversary R) : ℝ≥0∞ :=
  ∑' world, μ.val world * winWithin (oracle world) (honest world) q maxSignings adversary

/-- For every budget `q` and every adversary, the probability of winning within both limits
is at most `bound q`. A run that exceeds either limit contributes zero. -/
def Secure {Ω : Type} (μ : Distribution Ω) (oracle : Ω → QuantumRuntime (directSpec R))
    (honest : Ω → Honest) (limit : ℕ) (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (adversary : Adversary R), sampledWinWithin μ oracle honest q limit adversary ≤ bound q

/-! ## Unitary oracles and parallel layers -/

/-- Apply the selected basis permutation without measuring the input. -/
noncomputable def unitaryOracle (act : Action R) : QuantumRuntime (directSpec R) where
  D := UnitRegister
  init := SubState.basis ()
  step port := (SubInstrument.relabel (act port)).frame Unit

end

namespace Parallel

variable {I Ω : Type}

/-- One register for a layer of `P` simultaneous calls, one port per slot. -/
abbrev reg (P : ℕ) (R : I → QReg) (ports : Fin P → I) : QReg := QReg.of ((j : Fin P) → R (ports j))
/-- The slots can be entangled with each other and with the adversary's workspace. -/
abbrev Adversary (P : ℕ) (R : I → QReg) := QuantumGame.Adversary (reg P R)

variable {P : ℕ} {R : I → QReg}

/-- Apply all selected actions without an intervening adversary step. -/
def act (P : ℕ) (action : QuantumGame.Action R) : QuantumGame.Action (reg P R) :=
  fun ports => Equiv.piCongrRight fun j => action (ports j)
/-- The same unitary oracle serves every slot of every layer. -/
noncomputable def oracle (P : ℕ) (action : QuantumGame.Action R) :
    QuantumRuntime (directSpec (reg P R)) := unitaryOracle (act P action)

/-- A direct command costs one round even at width zero. Signing requests are counted separately. -/
noncomputable def sampledWinWithin (μ : Distribution Ω)
    (oracle : Ω → QuantumRuntime (directSpec (reg P R))) (honest : Ω → QuantumGame.Honest)
    (q maxSignings : ℕ) (adversary : Adversary P R) : ℝ≥0∞ :=
  QuantumGame.sampledWinWithin μ oracle honest q maxSignings adversary

/-- The same security game with a budget of rounds rather than individual calls. -/
def Secure (P : ℕ) (R : I → QReg) (μ : Distribution Ω)
    (oracle : Ω → QuantumRuntime (directSpec (reg P R))) (honest : Ω → QuantumGame.Honest)
    (limit : ℕ) (bound : ℕ → ℝ≥0∞) : Prop := QuantumGame.Secure μ oracle honest limit bound

end Parallel
end leanSphincs.QuantumGame
