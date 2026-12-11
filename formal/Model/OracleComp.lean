module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Oracle computations and probability distributions

A self-contained definition of oracle computations (`OracleComp`), oracle implementations
(`QueryImpl`, `simulateQ`), probabilistic computations (`ProbComp`), and their probability
distributions (`evalDist`, `prEvent`), depending only on Mathlib.
-/

@[expose] public section

open scoped ENNReal

namespace leanSphincs.Model

/-! ## Oracle interfaces -/

/-- An oracle interface: a query domain `ι` and an answer type for each query. -/
abbrev OracleSpec (ι : Type) : Type 1 := ι → Type

namespace OracleSpec

/-- The answer type for query `t` in `spec`. -/
abbrev Range {ι : Type} (spec : OracleSpec ι) (t : ι) : Type := spec t

/-- A single-type oracle: every query in `ι` is answered in `τ`. -/
abbrev single (ι τ : Type) : OracleSpec ι := fun _ ↦ τ

/-- Combine two oracle interfaces into one over the sum of their query domains. -/
abbrev add {ι₁ ι₂ : Type} (s₁ : OracleSpec ι₁) (s₂ : OracleSpec ι₂) : OracleSpec (ι₁ ⊕ ι₂) :=
  Sum.elim s₁ s₂

scoped infixr:25 " →ₒ " => OracleSpec.single
scoped infixl:65 " +ₒ " => OracleSpec.add

/-- The coin-flip oracle: query `n : ℕ` returns a uniform element of `Fin (n + 1)`. -/
abbrev unifSpec : OracleSpec ℕ := fun n ↦ Fin (n + 1)

end OracleSpec

/-! ## Oracle computations -/

/-- A computation with oracle access to `spec`, returning a value of type `α`: either a pure value
or an oracle query followed by a continuation on the oracle's answer. -/
inductive OracleComp {ι : Type} (spec : OracleSpec ι) (α : Type) : Type where
  | pure (a : α) : OracleComp spec α
  | query (t : ι) (cont : spec.Range t → OracleComp spec α) : OracleComp spec α

namespace OracleComp

variable {ι : Type} {spec : OracleSpec ι}

/-- Sequential composition of oracle computations. -/
def bind {α β : Type} : OracleComp spec α → (α → OracleComp spec β) → OracleComp spec β
  | .pure a, f => f a
  | .query t k, f => .query t fun u ↦ (k u).bind f

instance : Monad (OracleComp spec) where
  pure := .pure
  bind := OracleComp.bind

theorem bind_pure_comp' {α β : Type} (f : α → β) (x : OracleComp spec α) :
    (x.bind fun a ↦ .pure (f a)) = (f <$> x) := rfl

theorem pure_bind' {α β : Type} (a : α) (f : α → OracleComp spec β) :
    (OracleComp.pure (spec := spec) a).bind f = f a := rfl

theorem bind_pure' {α : Type} (x : OracleComp spec α) : x.bind .pure = x := by
  induction x with
  | pure a => rfl
  | query t k ih =>
    simp only [OracleComp.bind]
    congr 1
    funext u
    exact ih u

theorem bind_assoc' {α β γ : Type} (x : OracleComp spec α) (f : α → OracleComp spec β)
    (g : β → OracleComp spec γ) : (x.bind f).bind g = x.bind fun a ↦ (f a).bind g := by
  induction x with
  | pure a => rfl
  | query t k ih =>
    simp only [OracleComp.bind]
    congr 1
    funext u
    exact ih u

instance : LawfulMonad (OracleComp spec) :=
  LawfulMonad.mk' (OracleComp spec)
    (id_map := fun x ↦ bind_pure' x)
    (pure_bind := fun a f ↦ pure_bind' a f)
    (bind_assoc := fun x f g ↦ bind_assoc' x f g)

/-- Perform a single query `t` to `spec` and return its answer. -/
def doQuery (t : ι) : OracleComp spec (spec.Range t) :=
  .query t .pure

end OracleComp

/-- Perform a single query `t` to `spec`. -/
def OracleSpec.query {ι : Type} (spec : OracleSpec ι) (t : ι) : OracleComp spec (spec.Range t) :=
  OracleComp.doQuery t

/-! ## Probabilistic computations and uniform sampling -/

/-- A probabilistic computation: an oracle computation with access only to uniform coin flips. -/
abbrev ProbComp := OracleComp OracleSpec.unifSpec

/-- Lift a probabilistic computation into an oracle computation over `unifSpec +ₒ spec`. -/
def liftProb {ι : Type} {spec : OracleSpec ι} {α : Type} :
    ProbComp α → OracleComp (OracleSpec.add OracleSpec.unifSpec spec) α
  | .pure a => .pure a
  | .query n k => .query (.inl n) fun u ↦ liftProb (k u)

instance {ι : Type} {spec : OracleSpec ι} :
    MonadLift ProbComp (OracleComp (OracleSpec.add OracleSpec.unifSpec spec)) where
  monadLift := liftProb

/-- Draw uniformly from `Fin n` for `n > 0`. -/
def uniformFin : (n : ℕ) → 0 < n → ProbComp (Fin n)
  | m + 1, _ => .query m .pure

/-- Draw uniformly from any finite nonempty type `α`. -/
noncomputable def uniformFintype (α : Type) [Fintype α] [Nonempty α] : ProbComp α :=
  (Fintype.equivFin α).symm <$> uniformFin (Fintype.card α) Fintype.card_pos

/-- Array-backed `Vector α n` is equivalent to `Fin n → α`. -/
def vectorEquivFin (α : Type) (n : ℕ) : Vector α n ≃ (Fin n → α) where
  toFun v i := v[i.1]
  invFun := Vector.ofFn
  left_inv v := Vector.ofFn_getElem
  right_inv f := funext fun i ↦ by simp

/-! ## Oracle implementations and simulation -/

/-- An implementation of `spec` in a monad `m`. -/
abbrev QueryImpl {ι : Type} (spec : OracleSpec ι) (m : Type → Type) :=
  (t : ι) → m (spec.Range t)

/-- Combine two implementations of `s₁` and `s₂` into an implementation of `s₁ +ₒ s₂`. -/
def QueryImpl.add {ι₁ ι₂ : Type} {s₁ : OracleSpec ι₁} {s₂ : OracleSpec ι₂} {m : Type → Type}
    (i₁ : QueryImpl s₁ m) (i₂ : QueryImpl s₂ m) : QueryImpl (OracleSpec.add s₁ s₂) m
  | .inl t => i₁ t
  | .inr t => i₂ t

/-- The identity implementation of `spec` in `OracleComp spec`. -/
def QueryImpl.ofId {ι : Type} (spec : OracleSpec ι) : QueryImpl spec (OracleComp spec) :=
  fun t ↦ .query t .pure

/-- Run an oracle computation by answering each query using `impl`. -/
def simulateQ {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m]
    (impl : QueryImpl spec m) {α : Type} : OracleComp spec α → m α
  | .pure a => pure a
  | .query t k => impl t >>= fun u ↦ simulateQ impl (k u)

/-! ## Query transcripts and `Fin`-indexed sequencing -/

/-- A transcript of queries to `spec` paired with their answers. -/
abbrev QueryLog {ι : Type} (spec : OracleSpec ι) := List ((t : ι) × spec.Range t)

/-- Run a `Fin n`-indexed family of monadic computations in order and collect the results. -/
def mOfFn {m : Type → Type} [Monad m] {α : Type} : (n : ℕ) → (Fin n → m α) → m (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do
      let a ← f 0
      let rest ← mOfFn n fun i ↦ f i.succ
      pure (Fin.cons a rest)

/-! ## Probability semantics -/

/-- The uniform probability mass function on `Fin (n + 1)`. -/
noncomputable def uniformFinPMF (n : ℕ) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) (by
    simp [ENNReal.mul_inv_cancel])

/-- The output probability mass function of a probabilistic computation. -/
noncomputable def evalDist {α : Type} : ProbComp α → PMF α
  | .pure a => PMF.pure a
  | .query n k => (uniformFinPMF n).bind fun u ↦ evalDist (k u)

/-- Two probabilistic computations have the same output distribution. -/
def EvalDistEq {α : Type} (p q : ProbComp α) : Prop :=
  evalDist p = evalDist q

scoped infix:50 " =ᵈ " => EvalDistEq

/-- The probability that the output of `p` satisfies `P`. -/
noncomputable def prEvent {α : Type} (p : ProbComp α) (P : α → Prop) : ℝ≥0∞ :=
  ∑' a : α, open Classical in if P a then evalDist p a else 0

end leanSphincs.Model
