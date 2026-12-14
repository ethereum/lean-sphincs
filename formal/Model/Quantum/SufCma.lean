module

public import Model.Quantum.Counting
public import Model.Quantum.Model
public import Model.Quantum.Encoding
public import Scheme.Spec

@[expose] public section

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame

open Spec _root_.Quantum _root_.Quantum.Qrom

abbrev Seed := Vector UInt8 32
abbrev PK := Bytes
abbrev Req := Vector UInt8 MSG_LEN
abbrev Resp := Option Bytes
abbrev F := Req × Bytes
abbrev Log := List (Req × Resp)
abbrev Output := F × Log
abbrev U := QReg.of Unit

inductive Port (I : Type) where
  | direct (i : I)
  | sign (m : Req)

variable {I : Type} (R : I → QReg)

/-- The direct interface, before adding the classical signing port. -/
@[reducible] def directSpec : QuantumOracleSpec.{0,0} where
  Port := I
  In := R
  Out := R
  Result _ := Unit

@[reducible] def spec : QuantumOracleSpec.{0,0} where
  Port := Port I
  In | .direct i => R i | .sign _ => U
  Out | .direct i => R i | .sign _ => U
  Result | .direct _ => Unit | .sign _ => Resp

abbrev Adversary := PK → QComp (spec R) U U F
abbrev Action := ∀ i, Equiv.Perm (R i)

variable {R}

def direct : Port I → ℕ | .direct _ => 1 | .sign _ => 0
def signing : Port I → ℕ | .direct _ => 0 | .sign _ => 1

def charge (cost : Port I → ℕ) (A : QReg) : QuantumComp.Cmd .instruments (spec R) A → ℕ
  | .prim _ => 0
  | .query i _ _ => cost i

/-- Syntactic budgets on every path of the program tree, an invariant used by reductions. The
security notion `Secure` counts the paths instead. -/
def Bounded (a : Adversary R) (q s : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (a pk) (charge direct) q ∧
    IFreeM.IsChargeBound (a pk) (charge signing) s

def logAfter {A : QReg} : (c : QuantumComp.Cmd .instruments (spec R) A) → c.Resp → Log → Log
  | .query (.sign m) _ _, b, log => log ++ [(m,b.down)]
  | _, _, log => log

def logSigns {X Y : QReg → Type} (leaf : ∀ u, X u → Log → Y u) :
    {A : QReg} → IFreeM (QuantumComp.toIPFunctor .instruments (spec R)) X A → Log →
    IFreeM (QuantumComp.toIPFunctor .instruments (spec R)) Y A
  | _, .pure x, log => .pure (leaf _ x log)
  | _, .liftBind c k, log => .liftBind c fun b ↦ logSigns leaf (k b) (logAfter c b log)

def logged {A B : QReg} {α : Type} (x : QComp (spec R) A B α) : QComp (spec R) A B (α × Log) :=
  logSigns (fun _ l log ↦ ⟨l.1, (l.2, log)⟩) x []

/-- The program that also returns its numbers of direct calls and signing requests. -/
def counted {A B : QReg} {α : Type} (x : QComp (spec R) A B α) :
    QComp (spec R) A B (α × ℕ × ℕ) :=
  countBy (charge direct) (charge signing) x

structure Honest where
  pk : PK
  sign : Req → Resp
  verify : F → Bool

def fresh (o : Output) : Prop := (o.1.1, some o.1.2) ∉ o.2

def wins (h : Honest) (o : Output) : Prop := h.verify o.1 = true ∧ fresh o

/-- The same private oracle register survives every command, including failed signatures. -/
noncomputable def runtimeOf (O : QuantumRuntime (directSpec R)) (sign : Req → Resp) :
    QuantumRuntime (spec R) where
  D := O.D
  init := O.init
  step
    | .direct i => O.step i
    | .sign m => (SubInstrument.pure (sign m) : SubInstrument Unit Unit Resp).frame O.D

noncomputable def lawOf (O : QuantumRuntime (directSpec R)) (h : Honest) (a : Adversary R) :
    @MeasureTheory.Measure Output ⊤ :=
  letI : MeasurableSpace Output := ⊤
  (runtimeOf O h.sign).evalDist₂ .instruments (logged (a h.pk)) (SubState.basis ())

noncomputable def winOf (O : QuantumRuntime (directSpec R)) (h : Honest) (a : Adversary R) : ℝ≥0∞ :=
  lawOf O h a {o | wins h o}

/-- An output with the numbers of direct calls and signing requests on its path. -/
abbrev CountedOutput := Output × ℕ × ℕ

def directCount (o : CountedOutput) : ℕ := o.2.1
def signCount (o : CountedOutput) : ℕ := o.2.2

/-- The joint law of the output and the numbers of direct calls and signing requests on its path,
from the same run as `lawOf`. -/
noncomputable def countLawOf (O : QuantumRuntime (directSpec R)) (h : Honest) (a : Adversary R) :
    @MeasureTheory.Measure CountedOutput ⊤ :=
  letI : MeasurableSpace CountedOutput := ⊤
  (runtimeOf O h.sign).evalDist₂ .instruments (counted (logged (a h.pk))) (SubState.basis ())

/-- A fresh verifying forgery after at most `q` direct calls and `s` signing requests. -/
def winsWithin (h : Honest) (q s : ℕ) (o : CountedOutput) : Prop :=
  wins h o.1 ∧ directCount o ≤ q ∧ signCount o ≤ s

/-- The unconditional mass of the paths that win within the budgets. -/
noncomputable def winWithin (O : QuantumRuntime (directSpec R)) (h : Honest) (q s : ℕ)
    (a : Adversary R) : ℝ≥0∞ :=
  countLawOf O h a {o | winsWithin h q s o}

/-- Sample once. Indexing the distribution by a latent world lets the honest algorithms
use the very same primitive without giving that index to the adversary. -/
abbrev Distribution (Ω : Type) := {w : Ω → ℝ≥0∞ // ∑' ω, w ω = 1}

noncomputable def sampledWin {Ω : Type} (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec R)) (h : Ω → Honest) (a : Adversary R) : ℝ≥0∞ :=
  ∑' ω, μ.val ω * winOf (O ω) (h ω) a

noncomputable def sampledWinWithin {Ω : Type} (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec R)) (h : Ω → Honest) (q s : ℕ) (a : Adversary R) :
    ℝ≥0∞ :=
  ∑' ω, μ.val ω * winWithin (O ω) (h ω) q s a

/-- For every budget `q` of direct calls and every adversary, the mass of its winning paths with at
most `q` direct calls and at most `limit` signing requests is at most `bound q`. -/
def Secure {Ω : Type} (μ : Distribution Ω) (O : Ω → QuantumRuntime (directSpec R))
    (h : Ω → Honest) (limit : ℕ) (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (a : Adversary R), sampledWinWithin μ O h q limit a ≤ bound q

noncomputable def unitaryOracle (act : Action R) : QuantumRuntime (directSpec R) where
  D := U
  init := SubState.basis ()
  step i := (SubInstrument.relabel (act i)).frame Unit

noncomputable def runtime (act : Action R) := runtimeOf (unitaryOracle act)
noncomputable def law (act : Action R) := lawOf (unitaryOracle act)
noncomputable def win (act : Action R) := winOf (unitaryOracle act)
noncomputable def countLaw (act : Action R) := countLawOf (unitaryOracle act)

noncomputable def avg {T : Type} [Fintype T] (f : T → ℝ≥0∞) : ℝ≥0∞ :=
  (Fintype.card T : ℝ≥0∞)⁻¹ * ∑ t, f t

abbrev pair (A B : QReg) : Bool → QReg := fun b ↦ if b then B else A
abbrev rpmReg (S : Type) [Fintype S] [DecidableEq S] : Bool → QReg :=
  pair (QReg.of (S × S)) (QReg.of (S × S))
abbrev romReg (D : Type) [Fintype D] [DecidableEq D] : Bool → QReg :=
  pair (QReg.of (D × DigestResponse)) (QReg.of (D × ExpansionResponse))

def romAct {D : Type} [Fintype D] [DecidableEq D] (H : D → DigestResponse)
    (X : D → ExpansionResponse) : Action (romReg D)
  | false => oracleEquiv H
  | true => oracleEquiv X

def rpmAct {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S] (π : Equiv.Perm S) :
    Action (rpmReg S)
  | false => oracleEquiv π
  | true => oracleEquiv π.symm

/-- Dephase the query input only. The response register is framed through the
measurement, then translated; no measurement result is sent to the caller. -/
noncomputable def measureAndAnswer {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] (f : D → Y) : SubInstrument (D × Y) (D × Y) Unit :=
  ((DSubInstrument.classical (B := fun _ ↦ D) (fun _ : D ↦ ()) id).frame Y).bind
    fun _ ↦ SubInstrument.relabel (oracleEquiv f)

noncomputable def classicalRpmOracle {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (π : Equiv.Perm S) : QuantumRuntime (directSpec (rpmReg S)) where
  D := U
  init := SubState.basis ()
  step
    | false => (measureAndAnswer π).frame Unit
    | true => (measureAndAnswer π.symm).frame Unit

noncomputable def classicalRomOracle {D : Type} [Fintype D] [DecidableEq D]
    (H : D → DigestResponse) (X : D → ExpansionResponse) :
    QuantumRuntime (directSpec (romReg D)) where
  D := U
  init := SubState.basis ()
  step
    | false => (measureAndAnswer H).frame Unit
    | true => (measureAndAnswer X).frame Unit

end leanSphincs.QuantumGame
