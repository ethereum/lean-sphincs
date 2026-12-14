module

public import Proof.Qrom.Assembly.CoreSign
public import Proof.Quantum.Stopped.Translate
public import Proof.Quantum.Multi.Inline

@[expose] public section

/-! # Tagged signing requests as read-port programs against fixed functions

The multi-user analogue of `Qrom/Assembly/CoreSign`. A tagged adversary on the scalar `H` wires
(`taggedSpec n OnlyH`) is translated into a program over runtime 1's ports
(`hwReadSpec DigestResponse Address M`): a direct call becomes the sponge port `h` on the same
register, a signing request `(u, m)` the read-port program `sgn u m` of user `u` framed beside the
workspace (`Stopped.framed`, `readSigns`).

Against `spongeFnReadRuntime t W₀ m₀`, if every `sgn u m` returns `sign u m` with certainty and
keeps the block (`Stopped.ReadsFrom`), the translated program runs exactly as the original against
`runtimeOf (unitaryOracle (hAct H)) sign`, `H = (overwrite W₀ t).1`, through the embedding
`blockAt W₀ m₀` of the trivial register (`intertwines_readSigns`). No assumption on the adversary;
aborting branches and failed requests included. -/

namespace leanSphincs.QuantumGame.Multi.Shared

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Qrom QuantumBridge IPFunctor Stopped
  QuantumGame.Qrom
open QuantumGame.Qrom.Assembly (Rd intertwines_step_h)

variable {n : ℕ} {M : Type} [Fintype M] [DecidableEq M]

/-- **The translated tagged adversary.** Direct calls go to the sponge port `h`, a signing request
of user `u` to the framed read-port program `sgn u`. -/
noncomputable def readSigns (sgn : Fin n → Answer (Rd M)) {α : Type} {B : QReg} :
    {A : QReg} → IFreeM (SignTree (taggedSpec n OnlyH)) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (Rd M)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun b ↦ readSigns sgn (k b)
  | _, .liftBind (.query (.direct _) E e) k =>
    .liftBind (.query (.inl .h) E e) fun b ↦ readSigns sgn (k b)
  | _, .liftBind (.query (.sign u m) E e) k =>
    QuantumComp₂.bind (framed (sgn u) m E e) fun r ↦ readSigns sgn (k (ULift.up r))

variable (t : (Address → DigestResponse) × (DigestResponse → Address) × (DigestResponse → Address))
  (W₀ : Hw DigestResponse Address) (m₀ : M)

/-- **The translated tagged adversary runs as the original against fixed functions.** If every
`sgn u m` returns `sign u m` with certainty on the block `((), W₀, m₀)` and keeps it, the
translated program against `spongeFnReadRuntime t W₀ m₀` intertwines, through `blockAt W₀ m₀`,
with the original against `runtimeOf (unitaryOracle (hAct (overwrite W₀ t).1)) sign`. -/
theorem intertwines_readSigns (sign : Fin n → Req → Resp) (sgn : Fin n → Answer (Rd M))
    (hsgn : ∀ u m B, ReadsFrom t W₀ m₀ W₀ m₀ m₀ (sgn u m B) (sign u m)) {α : Type} {A B : QReg}
    (x : QComp (taggedSpec n OnlyH) A B α) :
    DSubInstrument.Intertwines ((blockAt W₀ m₀).amplifyLeft A)
      (fun _ ↦ (blockAt W₀ m₀).amplifyLeft B)
      ((runtimeOf (unitaryOracle (hAct (overwrite W₀ t).1)) sign).run₂ .instruments x)
      ((spongeFnReadRuntime DigestResponse Address t W₀ m₀).run₂ .instruments
        (readSigns sgn x)) := by
  set O := unitaryOracle (hAct (overwrite W₀ t).1)
  set Rr := spongeFnReadRuntime DigestResponse Address t W₀ m₀
  set V := blockAt (M := M) W₀ m₀
  induction x using QuantumComp₂.inductionOn with
  | pure A a =>
    change DSubInstrument.Intertwines _ _ _ (Rr.run₂ .instruments (QuantumComp₂.pure a))
    rw [QuantumRuntime.run₂_pure, QuantumRuntime.run₂_pure]
    exact DSubInstrument.Intertwines.ret (fun _ ↦ V.amplifyLeft A) a
  | primBind A B o k ih =>
    change DSubInstrument.Intertwines _ _ _
      (Rr.run₂ .instruments (QuantumComp₂.primBind o fun b ↦ readSigns sgn (k b)))
    erw [QuantumRuntime.run₂_primBind, QuantumRuntime.run₂_primBind]
    exact (DSubInstrument.Intertwines.frame_amplifyLeft _ V).bind ih
  | queryBind A B i E ℓ k ih =>
    cases i with
    | direct i =>
      change DSubInstrument.Intertwines _ _ _ (Rr.run₂ .instruments
        (QuantumComp₂.queryBind (.inl .h) E ℓ fun b ↦ readSigns sgn (k b)))
      erw [QuantumRuntime.run₂_queryBind, QuantumRuntime.run₂_queryBind]
      have hq : DSubInstrument.Intertwines (V.amplifyLeft A)
          (fun _ ↦ V.amplifyLeft (QReg.of ((taggedSpec n OnlyH).Out (.direct i) × E)))
          ((runtimeOf O sign).queryStep (.direct i) E ℓ) (Rr.queryStep (.inl .h) E ℓ) := by
        unfold QuantumRuntime.queryStep
        exact (QuantumRuntime.intertwines_relabel_queryEquivIn V ℓ).bind fun _ ↦
          ((show DSubInstrument.Intertwines (V.amplifyLeft (Address × DigestResponse))
              (fun _ ↦ V.amplifyLeft (Address × DigestResponse))
              ((runtimeOf O sign).step (.direct i)) (Rr.step (.inl .h)) from
            fun r ↦ intertwines_step_h t W₀ m₀ r).frame E).bind fun r ↦
          (QuantumRuntime.intertwines_relabel_queryEquivOut V _ E).bind fun _ ↦
            DSubInstrument.Intertwines.ret (fun _ ↦ V.amplifyLeft _) r
      exact hq.bind ih
    | sign u m =>
      change DSubInstrument.Intertwines _ _ _ (Rr.run₂ .instruments
        (QuantumComp₂.bind (framed (sgn u) m E ℓ) fun r ↦ readSigns sgn (k r)))
      have step : (runtimeOf O sign).queryStep (.sign u m) E ℓ =
          (reply ℓ (sign u m)).frame O.D :=
        QuantumGame.sign_step O (sign u) m E ℓ
      erw [QuantumRuntime.run₂_queryBind, step, QuantumRuntime.run₂_bind]
      refine DSubInstrument.Intertwines.bind ?_ ih
      have he : (reply ℓ (sign u m)).frame O.D =
          (SubInstrument.pure (sign u m) : SubInstrument (A × Unit) (A × Unit) Resp).bind
            fun r ↦ ((SubInstrument.relabel ℓ).frame Unit).bind fun _ ↦ SubInstrument.pure r := by
        rw [SubInstrument.pure_bind, reply, SubInstrument.frame_bind, SubInstrument.frame_pure]
        rfl
      rw [he, framed, QuantumRuntime.run₂_bind]
      simp only [QuantumRuntime.run₂_act_bind, QuantumRuntime.run₂_pure]
      exact (QuantumGame.Qrom.Assembly.ReadsFrom.intertwines t W₀ m₀ (hsgn u m A)).bind fun r ↦
        (DSubInstrument.Intertwines.frame_amplifyLeft (SubInstrument.relabel ℓ) V).bind fun _ ↦
          DSubInstrument.Intertwines.ret (fun _ ↦ V.amplifyLeft _) r

end leanSphincs.QuantumGame.Multi.Shared

end
