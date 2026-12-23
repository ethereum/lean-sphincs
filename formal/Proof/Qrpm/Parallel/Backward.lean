module

public import Proof.Qrpm.Parallel.BackwardFlow
public import Proof.Qrpm.Assembly.CoreSim

@[expose] public section

/-!
# The backward account of a compiled serial expansion

Pieces of the grouped induction for the award game and for a source layer that is first
serialized and then compiled block by block (`compiledMacro`), as the actual lane-major program of
a permutation adversary under `simCompiler π`.

Two budgets run side by side and are decoupled. With `k` source layers left:

* the account is **valid** at physical room `m * k` (`m` is the number of scalar calls of one
  compiled layer, `6 N` for the permutation simulation), and a layer consumes `m` units of it;
* the **bound** is that of the account shifted by `k * c` in its real verifier coefficient, at
  scalar argument `0` (`c = 6 √N`, not rounded to a natural); a layer pays one `c`.

Signing requests keep the room and spend one request (`IssueAt`); local instruments keep
everything.

* `IssueAt`: the request rule with validity at a fixed room and the bound at argument `0`;
  `IssueRule.issueAt_room` obtains it from a scalar rule of the reindexed account `atRoom`.
* `sim_macro_charge_direct`: a compiled layer makes `6 N` scalar calls.
-/

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M H : Type} {good : LazyProg X Z S D → Prop} {I : Type}
  {A : QReg} (ports : I → SpongePort) (R : QuantumRuntime (recHwSpec X Z S M))
  (v : (s : S) → D s) (sg : Word → Answer (tmplSpec X Z S D M good))
  (G : ∀ A : QReg, Req → Word → Set (A × R.D)) (book : Account R.D H)

/-- **The request rule at a physical room.** As `IssueRule`, but validity is at the fixed room
`q`, kept by the request, and the bound is taken at scalar argument `0`: the verifier
coefficient of `book` alone carries the remaining direct work. -/
def IssueAt (q : ℕ) : Prop :=
  ∀ {A : QReg} (m : Req) (E : QReg) (e : A ≃ U × E) (h : H) (l : Log) (t : Memo) (s : ℕ)
    (ρ : SubState (A × R.D)), 1 ≤ s → book.valid h l t q s ρ →
    ∀ k : Memo → Resp → SubState ((U × E) × R.D) → ℝ≥0∞, (∀ t' r, Payoff (k t' r)) →
      (∀ t' r h' τ, book.valid (A := QReg.of (U × E)) h' (l ++ [(m,r)]) t' q (s-1) τ →
        k t' r τ ^ (2⁻¹ : ℝ) ≤ book.bound (A := QReg.of (U × E)) h' 0 (s-1) τ) →
      issue R v sg G m E e t ρ k ^ (2⁻¹ : ℝ) ≤ book.bound h 0 s ρ

/-- The scalar request rule gives the rule at room `0`. -/
theorem IssueRule.issueAt_zero (hr : IssueRule R v sg G book) : IssueAt R v sg G book 0 :=
  fun m E e h l t s ρ hs hv k hk hc ↦ hr m E e h l t 0 s ρ hs hv k hk hc

/-- The account whose validity at argument `q` is that of `a` at room `n + q`; the bank, rate
and coefficients are unchanged. -/
def Account.atRoom {J : QReg} (a : Account J H) (n : ℕ) : Account J H :=
  { a with valid := fun h l t q s ρ ↦ a.valid h l t (n + q) s ρ }

/-- A scalar request rule of the account reindexed at room `n` is the rule at room `n`. -/
theorem IssueRule.issueAt_room {n : ℕ} (hr : IssueRule R v sg G (book.atRoom n)) :
    IssueAt R v sg G book n :=
  fun m E e h l t s ρ hs hv k hk hc ↦ hr m E e h l t 0 s ρ hs hv k hk hc

/-- The bound of a shifted account at scalar argument `0`. -/
theorem Account.shift_bound_zero {J : QReg} (a : Account J H) (x : ℝ≥0∞) (h : H) (s : ℕ)
    (ρ : SubState (A × J)) :
    (a.shift x).bound h 0 s ρ =
      reserve (a.bank h s ρ) (a.rate h s * wt ρ) (wt ρ) (a.verify + x) (a.fixed + s * a.step) := by
  change reserve _ _ _ (a.verify + x + ((0 : ℕ) : ℝ≥0∞)) _ = _
  rw [Nat.cast_zero, add_zero]
  rfl

variable (Pay : Output → SubState (U × R.D) → ℝ≥0∞)
  {I' : Type} {Rs : I' → QReg} {n : ℕ} (C : Compiler Rs (wires ports X Z) n) (N m : ℕ)
  (c : ℝ≥0∞)

variable {ports R v sg G book Pay C N m c}

/-! ## The permutation simulation -/

section sim

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z] {S : Type} {D : S → Type} {M H : Type} {good : LazyProg X Z S D → Prop}
  {R : QuantumRuntime (recHwSpec X Z S M)} {v : (s : S) → D s}
  {sg : Word → Answer (tmplSpec X Z S D M good)} {G : ∀ A : QReg, Req → Word → Set (A × R.D)}
  {book : Account R.D H} {Pay : Output → SubState (U × R.D) → ℝ≥0∞} {N : ℕ} {c : ℝ≥0∞}

/-- The compiled layer of the permutation simulation makes at most `6 N` direct calls. -/
theorem sim_macro_charge_direct (π : Equiv.Perm (X × Z)) (i : Fin N → Bool) (E : QReg)
    {A : QReg} (e : A ≃ Parallel.reg N (rpmReg (X × Z)) i × E) :
    IFreeM.IsChargeBound (compiledMacro id (Qrpm.Core.simCompiler π) i E e) (charge direct) (6 * N) :=
  compiledMacro_charge_direct id (Qrpm.Core.simCompiler π) i E e

end sim

end leanSphincs.QuantumGame.StaticWave.Cut
