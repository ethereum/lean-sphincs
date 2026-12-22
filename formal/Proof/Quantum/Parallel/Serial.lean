module

public import Proof.Quantum.Parallel.Compiler

@[expose] public section

/-!
# One parallel layer as scalar calls

`callMacro` writes a layer `b` of direct calls of a parallel adversary as its `P` scalar calls on
the same register (`compiler P R`). It makes exactly the `P` scalar calls of the layer and no
signing request (`callMacro_charge_direct`, `callMacro_charge_signing`,
`logSigns_callMacro_bind`), and runs as the layer's block (`run₂_callMacro`).

Width `0` is included: the layer then is the empty program and costs nothing.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum _root_.Quantum.QuantumComp IPFunctor

abbrev wiresOf (Z X : Type) [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X] : Unit → QReg :=
  fun _ ↦ QReg.of (Z × X)

variable {I : Type} {P : ℕ} {R : I → QReg}

/-! ## The expansion of a program -/

/-- The scalar calls that replace the direct layer `i` on the factor `reg P R i` of `A`. -/
noncomputable def callMacro (i : Fin P → I) (E : QReg) {A : QReg} (ℓ : A ≃ reg P R i × E) :
    QComp (QuantumGame.spec R) A (QReg.of (reg P R i × E)) Unit :=
  (compiler P R).block i E ℓ

theorem callMacro_eq (i : Fin P → I) (E : QReg) {A : QReg} (ℓ : A ≃ reg P R i × E) :
    callMacro i E ℓ = embed (frameBlock (serialPrefix R i P le_rfl) E ℓ) :=
  rfl

section callMacro

variable (i : Fin P → I) (E : QReg) {A : QReg} (ℓ : A ≃ reg P R i × E)

/-- A layer makes `P` scalar direct calls. -/
theorem callMacro_charge_direct :
    IFreeM.IsChargeBound (callMacro i E ℓ) (charge direct) P :=
  isChargeBound_embed_direct (isTotalQueryBound_frameBlock ((compiler P R).cost i) E ℓ)

/-- A layer makes no signing request. -/
theorem callMacro_charge_signing :
    IFreeM.IsChargeBound (callMacro i E ℓ) (charge signing) 0 :=
  isChargeBound_embed_signing _ 0

/-- The signing log passes through a layer unchanged. -/
theorem logSigns_callMacro_bind {X Y : QReg → Type} (leaf : ∀ u, X u → Log → Y u)
    (g : ∀ u, QuantumComp₂.Leaf (QReg.of (reg P R i × E)) Unit u →
      QuantumComp LocalSig.instruments.{0} (QuantumGame.spec R) X u) (log : Log) :
    logSigns leaf (QuantumComp.bind (callMacro i E ℓ) g) log =
      QuantumComp.bind (callMacro i E ℓ) fun u z ↦ logSigns leaf (g u z) log :=
  logSigns_embed_bind leaf _ g log

/-- The channel of a layer against any scalar runtime: the serialized calls on the factor
`reg P R i`, framed by `E`, between the relabellings of a call. -/
theorem run₂_callMacro (O : QuantumRuntime (directSpec R)) (sign : Req → Resp) :
    (runtimeOf O sign).run₂ .instruments (callMacro i E ℓ) =
      (SubInstrument.relabel (QuantumRuntime.liftEquiv ℓ O.D)).bind fun _ ↦
        ((O.run₂ .instruments (serialPrefix R i P le_rfl)).frame E).bind fun r ↦
          (SubInstrument.relabel (QuantumRuntime.queryEquivOut (reg P R i) O.D E)).bind fun _ ↦
            SubInstrument.pure r :=
  (run₂_embed O sign _ _).trans (run₂_frameBlock O _ E ℓ)

end callMacro

end leanSphincs.QuantumGame.Parallel
