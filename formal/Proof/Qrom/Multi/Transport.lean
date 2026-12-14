module

public import Proof.Qrom.Multi.Group
public import Proof.Quantum.Multi.Lens

@[expose] public section

/-!
# Transporting a multi-user parallel adversary to its grouped scalar form

* **Budgets** (`taggedBounded_serial_regroup`): `q` layers, `B` signing requests and `s` at each
  user become at most `P * q` scalar direct calls with the same total and per-user caps for the
  serial expansion of the regrouped adversary.
* **Laws** (`lawOf_serial_regroup`, `winOf_serial_regroup`, `sampledWin_serial_regroup`): against
  the unitary oracle of any action the serial expansion of the regrouped adversary has the law of
  the multi-user parallel adversary against the pointwise action.
* **Local stages in the global memory** (`scalarClock_liftT`, `groups_liftT`): a local template
  whose realization makes no scalar quantum call outside the record classes keeps this property
  when lifted to user `u` of the global memory (`Multi.liftT`), so it groups with no batch call.
-/

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Shared

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly
open leanSphincs.QuantumGame.Qrom.Parallel (Groups scalarClock)
open leanSphincs.QuantumGame.Parallel (reg wiresOf)

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {n P : ℕ}

/-! ## Budgets and laws -/

section laws

variable (b : Multi.Adversary n P (wiresOf Z X))

theorem taggedBounded_serial_regroup {q B s : ℕ} (hb : Bounded b q B s) :
    TaggedBounded (Multi.serial P (regroup b)) (P * q) B s :=
  taggedBounded_serial (bounded_regroup b hb)

theorem lawOf_serial_regroup (A : Action (wiresOf Z X)) (h : Honest n) :
    lawOf (unitaryOracle A) h (Multi.serial P (regroup b)) = lawOf (Parallel.oracle P A) h b :=
  (lawOf_serial_unitary A h (regroup b)).trans (lawOf_regroup _ h b)

theorem winOf_serial_regroup (A : Action (wiresOf Z X)) (h : Honest n) :
    winOf (unitaryOracle A) h (Multi.serial P (regroup b)) = winOf (Parallel.oracle P A) h b := by
  rw [winOf, winOf, lawOf_serial_regroup]

/-- **Exact transport of the winning mass**: the sampled tagged scalar game of the serial
expansion of the regrouped adversary is the multi-user parallel game. -/
theorem sampledWin_serial_regroup {Ω : Type} (μ : Distribution Ω) (A : Ω → Action (wiresOf Z X))
    (h : Ω → Honest n) :
    taggedWin μ (fun w ↦ unitaryOracle (A w)) h (Multi.serial P (regroup b)) =
      sampledWin μ (fun w ↦ Parallel.oracle P (A w)) h b :=
  tsum_congr fun w ↦ congrArg (μ.val w * ·) (winOf_serial_regroup b (A w) (h w))

end laws

/-! ## Local stages in the global memory -/

section lift

variable {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} {good' : LazyProg X Z (Fin n × S) (TagVal D) → Prop}
  {Ω : QReg → Type} {A : QReg}

/-- The scalar clock of the global runtime reads every lifted port as the local scalar clock. -/
theorem scalarClock_recPort (u : Fin n) (i : (recHwSpec X Z S M).Port) :
    scalarClock (X := X) (Z := Z) (S := Fin n × S) (M := Fin n → M) (recPort u i) =
      scalarClock (X := X) (Z := Z) (S := S) (M := M) i := by
  unfold scalarClock
  rw [extCls_recPort]

/-- A local template with no scalar quantum call outside the record classes keeps this
property at user `u` of the global memory. -/
theorem scalarClock_liftT (u : Fin n) (hg : ∀ p, good p → good' (tagProg u p))
    (v : (c : Fin n × S) → TagVal D c)
    {y : QuantumComp LocalSig.instruments.{0} (tmplSpec X Z S D M good) Ω A} {c : ℕ}
    (h : IFreeM.IsChargeBound (realizeT (localVals v u) y) (portCharge scalarClock) c) :
    IFreeM.IsChargeBound (realizeT v (liftT u hg y)) (portCharge scalarClock) c :=
  isChargeBound_realizeT_liftT u hg (scalarClock_recPort u) v h

/-- A lifted local stage without scalar quantum calls groups with no batch call. -/
theorem groups_liftT {N : ℕ} (u : Fin n) (hg : ∀ p, good p → good' (tagProg u p))
    (v : (c : Fin n × S) → TagVal D c) {α : Type}
    {y : StaticWave.GraphSigner.Stage X Z D M good A α}
    (h : IFreeM.IsChargeBound (realizeT (localVals v u) y) (portCharge scalarClock) 0) :
    Groups N 0 v (liftT u hg y : StaticWave.GraphSigner.Stage X Z (TagVal D) (Fin n → M) good' A α) :=
  Qrom.Parallel.Groups.localStage (scalarClock_liftT u hg v h)

end lift

end leanSphincs.QuantumGame.Multi.Shared
