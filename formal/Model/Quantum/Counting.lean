module

public import VCVio.Quantum.Comp.Basic

@[expose] public section

/-!
# Counting the commands of a quantum program

Two charges `c` and `d` on the commands of programs over instruments, such as the direct calls and
the signing requests of `Model/Quantum/SufCma.lean`. `countFrom` records along every path the
totals of both charges at its leaf, and `countBy` counts from `(0, 0)` on a program with a fixed
final register. Counting changes only the leaves: the commands, their registers and the responses
passed to each continuation are those of the original program.
-/

open IPFunctor

namespace leanSphincs.QuantumGame

open _root_.Quantum

variable {spec : QuantumOracleSpec.{0, 0}}

/-- The command functor of programs over instruments. -/
abbrev Cmds (spec : QuantumOracleSpec.{0, 0}) :=
  QuantumComp.toIPFunctor LocalSig.instruments.{0} spec

/-- A charge on the commands of programs over instruments. -/
abbrev Charge (spec : QuantumOracleSpec.{0, 0}) :=
  (A : QReg) → (Cmds spec).A A → ℕ

/-- Count both charges from `n` along every path, and pass the totals to the leaf. -/
def countFrom (c d : Charge spec) {X Y : QReg → Type} (leaf : ∀ u, X u → ℕ × ℕ → Y u) :
    {A : QReg} → IFreeM (Cmds spec) X A → ℕ × ℕ → IFreeM (Cmds spec) Y A
  | _, .pure x, n => .pure (leaf _ x n)
  | _, .liftBind a k, n =>
      .liftBind a fun b ↦ countFrom c d leaf (k b) (n.1 + c _ a, n.2 + d _ a)

/-- The leaf of a counted program on a fixed final register. -/
abbrev countLeaf {B : QReg} {α : Type} (u : QReg) (l : QuantumComp₂.Leaf B α u) (n : ℕ × ℕ) :
    QuantumComp₂.Leaf B (α × ℕ × ℕ) u :=
  ⟨l.1, (l.2, n)⟩

/-- A program on a fixed final register that also returns the totals of `c` and `d` on its path. -/
def countBy (c d : Charge spec) {A B : QReg} {α : Type} (x : QComp spec A B α) :
    QComp spec A B (α × ℕ × ℕ) :=
  countFrom c d countLeaf x (0, 0)

end leanSphincs.QuantumGame
