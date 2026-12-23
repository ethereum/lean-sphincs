module

public import Proof.Quantum.Multi.Account
public import Proof.Quantum.Multi.Memo
public import Proof.Quantum.Games.Direct
public import Proof.Quantum.Compat.MultiSufCma

@[expose] public section

/-!
# Grouped backward induction on the tagged source tree

The induction runs on the tagged adversary itself: a direct command is one whole layer, run as a
single state map `layer`, and is paid by one unit `c` of the verifier coefficient. A signing request
of user `u` for message `m` is evaluated by an arbitrary one-request operator `iss`, which chooses
the classical context (log, memo) of each continuation. The induction never inspects the valuation:
it is given by its one-step equations.

The residual signing capacity is a vector `cap : Q → ℕ` against charges `cost : Q → port → ℕ`; a
request decrements `cap j` by `cost j (.sign u m)` on every path, including failures and repeats.
`Q = Unit` with `signing` is the pooled cap `(q,b)`. The choice `Q = Fin n` with `atUser` tracks
individual capacities when they hold on all paths; a cap on the selected target alone does not
provide this hypothesis.

* `keyedIssue`: the memoized request over an arbitrary signing key `K` (for `n` users,
  `Keyed.Key n`): a hit runs the signer on the recorded word, a miss samples a fresh word and
  projects the prior state.
* `GroupedRules`: the local, layer and request laws of a book on the source tree.
* `pooledCost`, `separateCost`: the pooled and the per-user signing charges.
-/

namespace leanSphincs.QuantumGame.Multi

open IPFunctor _root_.Quantum StaticWave.Cut
open scoped ENNReal

/-! ## The memoized request over an arbitrary key -/

section keyed

variable {K : Type} [DecidableEq K] {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

/-- The memoized request at key `κ`: `req w` runs the signer with private word `w` and returns its
response, `G w` is the support retained before a fresh signer. Only a miss samples a word and
projects; the continuation receives the updated memo. -/
noncomputable def keyedIssue (req : Private.Word → DSubInstrument A Resp (fun _ ↦ B))
    (G : Private.Word → Set A) (κ : K) (t : Keyed.Memo K) (ρ : SubState A)
    (f : Keyed.Memo K → Resp → SubState B → ℝ≥0∞) : ℝ≥0∞ :=
  match t κ with
  | some w => ∑' r, f t r ((req w).post ρ r)
  | none => avg fun w ↦ ∑' r, f (Function.update t κ (some w)) r ((req w).post (retain (G w) ρ) r)

theorem keyedIssue_payoff (req : Private.Word → DSubInstrument A Resp (fun _ ↦ B))
    (G : Private.Word → Set A) (κ : K) (t : Keyed.Memo K)
    {f : Keyed.Memo K → Resp → SubState B → ℝ≥0∞} (hf : ∀ t' r, Payoff (f t' r)) :
    Payoff fun ρ ↦ keyedIssue req G κ t ρ f := by
  unfold keyedIssue
  cases t κ with
  | some w => exact Payoff.instrument (req w) _ fun r ↦ hf t r
  | none => exact Payoff.average fun w ↦
      (Payoff.instrument (req w) _ fun r ↦ hf _ r).restrict (G w)

end keyed

/-! ## The induction -/

variable {n : ℕ} {J : Type} {T : J → QReg} {X : QReg → Type} {D : QReg} {C H Q : Type}

/-- The source tree of a tagged adversary with leaves `X`. -/
abbrev SourceTree (n : ℕ) (T : J → QReg) (X : QReg → Type) (A : QReg) :=
  IFreeM (SignTree (taggedSpec n T)) X A

/-- The state map of one whole direct layer. -/
abbrev LayerMap (T : J → QReg) (D : QReg) :=
  ∀ {A : QReg} (b : J) (E : QReg), (A ≃ T b × E) → SubState (A × D) →
    SubState (QReg.of (T b × E) × D)

/-- A one-request operator: it chooses the context of each continuation. -/
abbrev IssueMap (n : ℕ) (D : QReg) (C : Type) :=
  ∀ {A : QReg}, Fin n → Req → (E : QReg) → (A ≃ U × E) → C → SubState (A × D) →
    (C → Resp → SubState (QReg.of (U × E) × D) → ℝ≥0∞) → ℝ≥0∞

/-- A local command of a tagged source tree. -/
abbrev primCmd (n : ℕ) (T : J → QReg) {A : QReg} (o : LocalSig.instruments.{0}.Op A) :
    QuantumComp.Cmd LocalSig.instruments.{0} (taggedSpec n T) A := .prim o

/-- A direct layer of a tagged source tree. -/
abbrev directCmd (n : ℕ) {T : J → QReg} {A : QReg} (b : J) (E : QReg) (e : A ≃ T b × E) :
    QuantumComp.Cmd LocalSig.instruments.{0} (taggedSpec n T) A := .query (TaggedPort.direct b) E e

/-- A signing request of a tagged source tree. -/
abbrev signCmd (T : J → QReg) {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) :
    QuantumComp.Cmd LocalSig.instruments.{0} (taggedSpec n T) A := .query (TaggedPort.sign u m) E e

/-- The capacities after a command. -/
def ReserveBook.after (cost : Q → TaggedPort n J → ℕ) (cap : Q → ℕ) (i : TaggedPort n J) : Q → ℕ :=
  fun j ↦ cap j - cost j i

section induction

variable (val : ∀ {A : QReg}, SourceTree n T X A → C → SubState (A × D) → ℝ≥0∞)
  (layer : LayerMap T D) (iss : IssueMap n D C) (book : ReserveBook D C H Q) (c : ℝ≥0∞)
  (cost : Q → TaggedPort n J → ℕ)

/-- The compositional laws of the grouped induction: terminal, local, layer and one-request. -/
structure GroupedRules : Prop where
  leaf : ∀ {A : QReg} (x : X A) h (cl : C) cap (ρ : SubState (A × D)), book.valid h cl cap ρ →
    val (.pure x) cl ρ ^ (2⁻¹ : ℝ) ≤ book.bound c h 0 cap ρ
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) h (cl : C) cap (ρ : SubState (A × D)),
    book.valid h cl cap ρ → let d := (LocalSig.Interp.instruments o).frame D
    (∀ b, book.valid (A := LocalSig.instruments.next o b) h cl cap (d.post ρ b)) ∧
    (∑' b, book.bank (A := LocalSig.instruments.next o b) h cap (d.post ρ b)) ≤ book.bank h cap ρ
  layer : ∀ {A : QReg} (b : J) (E : QReg) (e : A ≃ T b × E) h (cl : C) cap
    (ρ : SubState (A × D)), book.valid h cl cap ρ → let σ := layer b E e ρ
    book.valid h cl cap σ ∧ wt σ ≤ wt ρ ∧
      book.bank h cap σ ^ (2⁻¹ : ℝ) ≤ book.bank h cap ρ ^ (2⁻¹ : ℝ) +
        c * (book.rate h cap * wt ρ) ^ (2⁻¹ : ℝ)
  request : ∀ (k : ℕ) {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) h (cl : C) cap
    (ρ : SubState (A × D)), (∀ j, cost j (.sign u m) ≤ cap j) → book.valid h cl cap ρ →
    ∀ f : C → Resp → SubState (QReg.of (U × E) × D) → ℝ≥0∞, (∀ c' r, Payoff (f c' r)) →
      (∀ c' r h' τ, book.valid h' c' (ReserveBook.after cost cap (.sign u m)) τ →
        f c' r τ ^ (2⁻¹ : ℝ) ≤ book.bound c h' k (ReserveBook.after cost cap (.sign u m)) τ) →
      iss u m E e cl ρ f ^ (2⁻¹ : ℝ) ≤ book.bound c h k cap ρ

end induction

/-! ## The two residual capacities -/

/-- The pooled capacity `b`: every request decrements the total. -/
def pooledCost : Unit → TaggedPort n J → ℕ := fun _ ↦ signing

/-- The separate capacities `k`: a request of `u` decrements `k u` only. -/
def separateCost : Fin n → TaggedPort n J → ℕ := atUser

theorem pooledCost_direct (j : Unit) (b : J) : pooledCost (n := n) j (.direct b) = 0 := rfl

theorem separateCost_direct (j : Fin n) (b : J) : separateCost j (.direct b) = 0 := rfl

theorem pooled_after (cap : Unit → ℕ) (u : Fin n) (m : Req) :
    ReserveBook.after (pooledCost (J := J)) cap (.sign u m) = fun j ↦ cap j - 1 := rfl

theorem separate_after [DecidableEq (Fin n)] (cap : Fin n → ℕ) (u : Fin n) (m : Req) :
    ReserveBook.after (separateCost (J := J)) cap (.sign u m) =
      Function.update cap u (cap u - 1) := by
  funext v
  by_cases hv : v = u
  · subst hv; simp [ReserveBook.after, separateCost, atUser]
  · simp [ReserveBook.after, separateCost, atUser, hv, Ne.symm hv]

end leanSphincs.QuantumGame.Multi
