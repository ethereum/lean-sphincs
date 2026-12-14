module

public import Proof.Qrom.Multi.Template
public import Proof.Qrom.Parallel.Program
public import Proof.Quantum.Multi.Inline

@[expose] public section

/-!
# Grouped programs of the tagged scalar template

`Qrom.Parallel.Groups N q w x` (reused unchanged) says that the stage `x`, realized at `w`, is the
scalar expansion `seqBatch y` of a grouped program `y` of width `N` with at most `d * q` units of
`clock d` for every `d`: `q` batch calls, and no scalar quantum call outside batch expansions.
The predicate never mentions signing requests; the users are only in the stage.

* `groups_logged`: for a multi-user parallel adversary with `q` layers (any total and per-user
  signing caps) and any public-key vector, the tagged scalar template of the logged serial
  expansion of the regrouped adversary groups with `q` batch calls, whenever the realized signer
  of every user makes no scalar quantum call outside the record classes. The witness is the
  grouped template `gtemplate w sg (logged (b pk))`.
* `groups_gtemplate`: the same for any program with direct charge `q`, unlogged.
* `Groups.mono`: a grouping at `q` is one at every larger depth.
-/

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Shared

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly
open leanSphincs.QuantumGame.Stopped (Answer)
open leanSphincs.QuantumGame.Qrom.Parallel (Groups clock scalarClock)
open leanSphincs.QuantumGame.Parallel (wiresOf)

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] {D : S → Type}
  [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)]
  {good : LazyProg X Z S D → Prop} {n N q : ℕ} {w : (s : S) → D s}

/-- A grouping with `q` batch calls is one with any larger number. -/
theorem Groups.mono {A : QReg} {α : Type} {x : StaticWave.GraphSigner.Stage X Z D M good A α} {r : ℕ}
    (h : Groups N q w x) (hq : q ≤ r) : Groups N r w x := by
  obtain ⟨y, he, hc⟩ := h
  exact ⟨y, he, fun d ↦ (hc d).mono (Nat.mul_le_mul_left d hq)⟩

/-- **A program with `q` layers groups.** The tagged scalar template of the regrouped serial
expansion of a program with direct charge `q`, whose signers of every user make no scalar quantum
call outside the record classes, is the expansion of its grouped template with `q` batch
calls. -/
theorem groups_gtemplate {A : QReg} {α : Type} (sg : Fin n → Answer (tmplSpec X Z S D M good))
    (hs : ∀ u m B, IFreeM.IsChargeBound (realizeT w (sg u m B)) (portCharge scalarClock) 0)
    {x : QComp (wspec n X Z N) A A α} {s : ℕ} (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hsg : IFreeM.IsChargeBound x (charge signing) s) :
    Groups N q w (templateH sg (Multi.expand (regroupT x))) :=
  ⟨gtemplate w sg x, seqBatch_gtemplate w sg x, fun d ↦
    (cost_gtemplate w sg (clock d) (e := d) le_rfl hs x hq hsg).mono (by simp)⟩

/-- **The logged adversary groups.** For a multi-user parallel adversary with `q` layers and any
signing caps, at every public-key vector, the tagged scalar template of the logged serial
expansion of the regrouped adversary is the expansion of a grouped program with `q` batch
calls. -/
theorem groups_logged {b : Multi.Adversary n N (wiresOf Z X)} {B s : ℕ}
    (hb : Bounded b q B s) (pk : Fin n → PK) (sg : Fin n → Answer (tmplSpec X Z S D M good))
    (hs : ∀ u m B, IFreeM.IsChargeBound (realizeT w (sg u m B)) (portCharge scalarClock) 0) :
    Groups N q w (templateH sg (logged (Multi.serial N (regroup b) pk))) := by
  rw [logged_serial_regroup]
  exact groups_gtemplate sg hs (charge_logSigns _ [] (hb pk).1)
    (charge_logSigns _ [] (hb pk).2.1)

end leanSphincs.QuantumGame.Multi.Shared
