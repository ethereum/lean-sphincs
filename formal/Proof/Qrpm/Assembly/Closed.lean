module

public import Proof.Qrpm.Assembly.BookLeaf
public import Proof.Qrpm.Assembly.BookIssue
public import Proof.Qrpm.Assembly.BookTransfer
public import Proof.Qrpm.Assembly.ShadowClose
public import Proof.Qrpm.Assembly.Projection

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged

open Spec StaticWave Pruning
open scoped ENNReal

variable (p : Profile)

/-- The verified, fresh output mass of the projected experiment. Signer and judge
marks are internal witnesses, fixed here to the one-point memory. -/
theorem pruned_le (q : ℕ) (hq : q ≤ 2^65) (b : Adversary Ports) (hb : Bounded b q p.limit) :
    prunedWin p keepUs keepUv () b ^ (2⁻¹ : ℝ) ≤
      (Curves.Qrpm.budget p q).event ^ (2⁻¹ : ℝ) + 24 * q / 2^80 :=
  pruned_of_rules p b hq hb
    (fun π P T y f t h ↦ Book.leaf π p P T y f t () h.1 h.2)
    (fun π P T y f t h ↦ Book.issue_rule π p P T y f t keepUs () h.1
      (Book.fresh_rule π p P T y f t keepUs ()))

theorem verified : FrozenEstimate p :=
  frozen_of_pruned p keepUs keepUv () (pruned_le p)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
