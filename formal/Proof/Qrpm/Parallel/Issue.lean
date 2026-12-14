module

public import Proof.Qrpm.Parallel.Account
public import Proof.Qrpm.Parallel.Guards
public import Proof.Qrpm.Parallel.Crossing
public import Proof.Qrpm.Assembly.BookIssue
public import Proof.Qrpm.Assembly.BookTransfer

@[expose] public section

/-!
# The request rule of the parallel book

For every verifier coefficient `v` and physical room `room`, on a prepared world with sparse lines:

* `fresh_rule6`: the fresh-request rule of `account6`, from the guard misses `2^-368`
  (`Parallel.Qrpm.misses`), the crossings `2^-208` into the short event (`crossings6`) at the
  ceiling `2^139`, and per-request fees `L (5 · 2^-104 + 2 · 2^-184) ≤ 2^-60`.
* `issue_rule6`: the request rule (`Cut.IssueRule`) of `bookR6`, repeated requests included.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave GraphSigner
  QuantumBridge Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  (us : Req → Mark M) (m₀ : M) (v : ℝ≥0∞) (room : ℕ → ℕ)

/-- The reads and guards of one window cost at most `2^-60` in amplitude. -/
theorem fees6 : (limit p : ℝ≥0∞) * (5 * ((2 : ℝ≥0∞)^104)⁻¹) +
    limit p * (guardFee ^ (2⁻¹ : ℝ) + guardFee ^ (2⁻¹ : ℝ)) ≤ ((2 : ℝ≥0∞)^60)⁻¹ := by
  have hb : limit p ≤ 2^17 := by cases p <;> simp [limit]
  have hn : (limit p : ℝ≥0∞) ≤ 2^17 := by exact_mod_cast hb
  rw [guards_small]
  exact (add_le_add (mul_le_mul' hn le_rfl) (mul_le_mul' hn le_rfl)).trans (by ennreal_num)

/-- **The fresh-request rule of the parallel book**, for every verifier coefficient and room. -/
theorem fresh_rule6 (hS : SparseLines π) :
    Book.FreshRuleWith (M := M) π p P T y f t us m₀ (bad6 (M := M) π p P T y f t)
      (letI := p.params; Book.price6) v ceiling room :=
  letI := p.params
  Book.fresh_ruleWith π p P T y f t us m₀ _ _ v ceiling room (laws_bad6 π p P T y f t)
    Book.price6_mono (a := 5 * ((2 : ℝ≥0∞)^104)⁻¹)
    (fun hp _ m w ↦ misses π p P T y f t _ _ hp.thin (by norm_num) _)
    (fun hp _ m w j tr d hoff ↦
      crossings6 π p P T y f t hp hS _ (us m) m w j tr d hoff (by norm_num))
    (crossing_small witness_small) (fees6 p)

/-- **The request rule of the parallel book** on a prepared world with sparse lines, for every
verifier coefficient `v` and physical room `room`. -/
theorem issue_rule6 (hp : Prepared π p P T y f t) (hS : SparseLines π) :
    letI := p.params
    Cut.IssueRule (Pruning.oracle p m₀) (world p T y f) (Pruning.issue π p P T us)
      (FixedSplit.clearOff M π p P y f (DeployTrial.reg π p P T y t)) (bookR6 π p P T y f t v room m₀) :=
  letI := p.params
  Book.issue_ruleWith π p P T y f t us m₀ _ _ v ceiling room hp (laws_bad6 π p P T y f t)
    Book.price6_mono (fresh_rule6 π p P T y f t us m₀ v room hS)

end leanSphincs.QuantumGame.Parallel.Qrpm
