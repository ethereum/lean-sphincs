module

public import Proof.Quantum.Multi.Compile
public import Proof.Quantum.Parallel.Compiler

@[expose] public section

/-!
# One multi-user parallel layer as scalar calls

`callMacro` writes a direct layer of a multi-user parallel adversary as its `P` scalar calls on the
same register (`Parallel.compiler P R`, unchanged), in the tagged game `taggedSpec n R`. It makes
exactly the `P` scalar calls of the layer and no signing request (`callMacro_charge_direct`,
`callMacro_charge_of_direct`, `logSigns_callMacro_bind`), and runs as the layer's block
(`run₂_callMacro`).

Width `0` is included: the layer then is the empty program and costs nothing.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum _root_.Quantum.QuantumComp IPFunctor

variable {I Ω : Type} {n P : ℕ} {R : I → QReg}

/-! ## The expansion of a program -/

/-- The scalar calls that replace the direct layer `i` on the factor `Parallel.reg P R i` of
`A`. -/
noncomputable def callMacro (i : Fin P → I) (E : QReg) {A : QReg}
    (ℓ : A ≃ Parallel.reg P R i × E) :
    QComp (taggedSpec n R) A (QReg.of (Parallel.reg P R i × E)) Unit :=
  Compile.block (Parallel.compiler P R) i E ℓ

theorem callMacro_eq (i : Fin P → I) (E : QReg) {A : QReg} (ℓ : A ≃ Parallel.reg P R i × E) :
    callMacro (n := n) i E ℓ = embed (frameBlock (Parallel.serialPrefix R i P le_rfl) E ℓ) :=
  rfl

section callMacro

variable (i : Fin P → I) (E : QReg) {A : QReg} (ℓ : A ≃ Parallel.reg P R i × E)

/-- A layer makes `P` scalar direct calls. -/
theorem callMacro_charge_direct :
    IFreeM.IsChargeBound (callMacro (n := n) i E ℓ) (charge direct) P :=
  isChargeBound_embed_direct (isTotalQueryBound_frameBlock ((Parallel.compiler P R).cost i) E ℓ)

/-- A layer costs nothing for a charge that ignores direct calls: no total or per-user signing
request. -/
theorem callMacro_charge_of_direct (cost : TaggedPort n I → ℕ) (hc : ∀ b, cost (.direct b) = 0) :
    IFreeM.IsChargeBound (callMacro (n := n) i E ℓ) (charge cost) 0 :=
  isChargeBound_embed_of_direct cost hc _ 0

/-- The tagged signing log passes through a layer unchanged. -/
theorem logSigns_callMacro_bind {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u)
    (g : ∀ u, QuantumComp₂.Leaf (QReg.of (Parallel.reg P R i × E)) Unit u →
      QuantumComp LocalSig.instruments.{0} (taggedSpec n R) X u) (log : Log n) :
    logSigns leaf (QuantumComp.bind (callMacro i E ℓ) g) log =
      QuantumComp.bind (callMacro i E ℓ) fun u z ↦ logSigns leaf (g u z) log :=
  logSigns_embed_bind leaf _ g log

/-- The channel of a layer against any scalar runtime: the serialized calls on the factor
`Parallel.reg P R i`, framed by `E`, between the relabellings of a call. -/
theorem run₂_callMacro (O : QuantumRuntime (directSpec R)) (sign : Fin n → Req → Resp) :
    (runtimeOf O sign).run₂ .instruments (callMacro i E ℓ) =
      (SubInstrument.relabel (QuantumRuntime.liftEquiv ℓ O.D)).bind fun _ ↦
        ((O.run₂ .instruments (Parallel.serialPrefix R i P le_rfl)).frame E).bind fun r ↦
          (SubInstrument.relabel
              (QuantumRuntime.queryEquivOut (Parallel.reg P R i) O.D E)).bind fun _ ↦
            SubInstrument.pure r :=
  (run₂_embed O sign _ _).trans (run₂_frameBlock O _ E ℓ)

end callMacro

end leanSphincs.QuantumGame.Multi
