module

public import Proof.Qrpm.Parallel.Weights
public import Proof.Qrpm.Assembly.CoreSim
public import Proof.Quantum.Parallel.Serial
public import Proof.Quantum.Stopped.TranslateCost
public import Proof.Quantum.StaticWave.StageCost

@[expose] public section

/-!
# The grouped template of a parallel permutation adversary

The scalar template of `Stopped` runs the six-call simulation (`simCompiler π`) of the serial
expansion of a parallel adversary of width `P`: each direct layer becomes the **lane-major** tree
`(simCompiler π).translate (callMacro i E ℓ)` of `6P` sponge calls. The grouped template
`gtemplate v sg blk` keeps every local operation, answers each signing request by the realized
signer on the old ports (`liftL`), and makes each direct layer the **layer-major** block
`blk i E ℓ` over `mixSpec` (six sublayers in the actual schedule).

The two templates are not rewritten into each other. They are paired (`pairs_gtemplate`) as soon
as every block is paired with its lane-major tree: by induction under local operations, signing
requests and direct layers, using `Pairs.bind`. The charges (`cost_gtemplate`) count `e` per
layer for a block of clock at most `e`, and the clock of the signer per request.
-/

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Round

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel Stopped
open leanSphincs.QuantumGame.Parallel (reg callMacro)
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler)

/-! ## Compilers and templates commute with sequencing -/

section commute

theorem compiler_translate_bind {I J : Type} {R : I → QReg} {R' : J → QReg} {n : ℕ}
    (c : Compiler R R' n) {A B B' : QReg} {α β : Type}
    (y : QComp (QuantumGame.spec R) A B α) (g : α → QComp (QuantumGame.spec R) B B' β) :
    c.translate (y.bind g) = QuantumComp₂.bind (c.translate y) fun a ↦ c.translate (g a) := by
  refine (IFreeM.substitute_bind c.subst y _).trans
    (congrArg (IFreeM.bind _) (funext fun _ ↦ funext fun p ↦ ?_))
  obtain ⟨h, a⟩ := p
  cases h
  rfl

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {good : LazyProg X Z S D → Prop} {I : Type}
  (ports : I → SpongePort) (sg : Answer (tmplSpec X Z S D M good))

/-- The scalar template commutes with sequencing. -/
theorem template_bind {A B C : QReg} {α β : Type}
    (x : QComp (QuantumGame.spec (wires ports X Z)) A B α)
    (k : α → QComp (QuantumGame.spec (wires ports X Z)) B C β) :
    template ports sg (x.bind k) = QuantumComp₂.bind (template ports sg x) fun a ↦
      template ports sg (k a) := by
  induction x using QuantumComp₂.inductionOn with
  | pure _ _ => rfl
  | primBind _ _ o k' ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down k)
  | queryBind _ _ i E e k' ih =>
    cases i with
    | direct i => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down k)
    | sign m =>
      change QuantumComp₂.bind (framed sg m E e) (fun r ↦ template ports sg ((k' r).bind k)) =
        QuantumComp₂.bind (QuantumComp₂.bind (framed sg m E e) fun r ↦ template ports sg (k' r))
          fun a ↦ template ports sg (k a)
      exact (congrArg _ (funext fun r ↦ ih r k)).trans (QuantumComp₂.bind_assoc _ _ _).symm

end commute

/-! ## The grouped template -/

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} {P : ℕ} {B : QReg} {α : Type}

/-- A block over the grouped ports for every direct layer of width `P`. -/
abbrev Blocks (X Z S M : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] (P : ℕ) :=
  ∀ (i : Fin P → Bool) (E : QReg) {A : QReg} (_ : A ≃ reg P (rpmReg (X × Z)) i × E),
    QComp (mixSpec X Z S M P) A (QReg.of (reg P (rpmReg (X × Z)) i × E)) Unit

variable (v : (s : S) → D s) (sg : Answer (tmplSpec X Z S D M good)) (blk : Blocks X Z S M P)

variable [Nonempty X] [Nonempty Z]

/-! ## Charges -/

/-- A program on the old ports, read on the grouped ports, has the charges of the old ports. -/
theorem isChargeBound_liftL' {s t : QuantumOracleSpec.{0, 0}} {Ω : QReg → Type} {A : QReg}
    (κ : (s.sum t).Port → ℕ) {y : QuantumComp LocalSig.instruments.{0} s Ω A} {n : ℕ}
    (h : IFreeM.IsChargeBound y (portCharge fun i ↦ κ (.inl i)) n) :
    IFreeM.IsChargeBound (liftL (t := t) y) (portCharge κ) n := by
  refine IFreeM.IsChargeBound.mapLens inlLens ?_
  have he : (fun A c ↦ portCharge κ A ((inlLens (L := LocalSig.instruments.{0})
      (s := s) (t := t)).toFunA A c)) = portCharge fun i ↦ κ (.inl i) := by
    funext A c
    rcases c with o | ⟨i, E, ℓ⟩ <;> rfl
  rw [he]
  exact h

/-! ## Layer blocks -/

variable (D good) in
/-- **The requirements on the layer blocks**: every block is paired, at every value and every
signer, with the simulated serial layer it replaces, and makes at most six quantum calls. -/
structure Grouping (π : Equiv.Perm (X × Z)) (m₀ : Finset S × M) (blk : Blocks X Z S M P) :
    Prop where
  pairs : ∀ (v : (s : S) → D s) (sg : Answer (tmplSpec X Z S D M good)) (i : Fin P → Bool)
    (E : QReg) {A : QReg} (ℓ : A ≃ reg P (rpmReg (X × Z)) i × E),
    Pairs P m₀ (blk i E ℓ) (realizeT v (template id sg
      ((simCompiler π).translate (callMacro i E ℓ))))
  cost : ∀ (i : Fin P → Bool) (E : QReg) {A : QReg} (ℓ : A ≃ reg P (rpmReg (X × Z)) i × E),
    IFreeM.IsChargeBound (blk i E ℓ) (portCharge (mixClock X Z S M P)) 6

/-! ## Grouped stages -/

section stages

open StaticWave.GraphSigner

variable {m₀ : Finset S × M} {w : (s : S) → D s} {A : QReg}

omit [Nonempty X] [Nonempty Z] in
/-- The scalar clock of the old ports. -/
theorem mixClock_inl :
    (fun i ↦ mixClock X Z S M P (.inl i)) =
      fun i ↦ if extCls X Z (Finset S × M) (recSpec S M) i then 0 else 1 :=
  rfl

end stages

end leanSphincs.QuantumGame.Parallel.Qrpm.Round

end
