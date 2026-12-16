module

public import Proof.Evm.Execution
public import Proof.Geas.Artifact

@[expose] public section
namespace Comparison.Bridge
open leanSphincs leanSphincs.Evm Spec

def At (raw : Bytes) (pc : Nat) (bs : Bytes) : Prop :=
  ∃ tail, raw.drop pc = bs ++ tail

def Reads (m : Mem) (buf : ByteArray) : Prop :=
  ∀ i n, m i n = slice buf.data.toList i n

structure Model (α : Type) where
  hashes : Hashes Id
  rep : Input → Nat → Nat → List Wd → Mem → Nat → α → Prop
  move : α → α → Prop
  finish : α → Bytes → Prop

/-- Code and jump certificate always refer to the same deployed image. -/
inductive Program where
  | solidity
  | geas

def Program.code : Program → Bytes
  | .solidity => runtime
  | .geas => Geas.deployed

def Program.dest : Program → Nat → Prop
  | .solidity => Dest (assemble image)
  | .geas => fun pc => Geas.target pc = true

theorem Program.small (p : Program) : p.code.length < 2^32 := by
  cases p with
  | solidity => decide +kernel
  | geas => rw [Program.code, Geas.deployed, length_be]; decide

def Valid (o : Op) : Prop := o.tag < 256 ∧ o.imm < 256^o.width

def NormalAt {α : Type} (p : Program) (M : Model α) (o : Op) : Prop :=
  ∀ {c : Input} {cap pc g : Nat} {s t : State} {e : α},
    Valid o → At p.code pc o.encode → s.stk.length < 1024 →
    step M.hashes c s o = some t → t.top ≤ cap → t.cost ≤ g →
    M.rep c cap pc s.stk s.mem (g - s.cost) e →
    ∃ e', M.move e e' ∧ M.rep c cap (pc + o.encode.length) t.stk t.mem (g - t.cost) e'

def Extra {α : Type} (M : Model α) (o : Op) : Prop :=
  ∀ {c : Input} {cap pc g : Nat} {s t : State} {e : α},
    (o.tag = 88 → o.imm = pc) → At Geas.deployed pc o.encode → s.stk.length < 1024 →
    Geas.straight M.hashes c s o = some t → t.top ≤ cap → t.cost ≤ g →
    M.rep c cap pc s.stk s.mem (g - s.cost) e →
    ∃ e', M.move e e' ∧ M.rep c cap (pc + o.encode.length) t.stk t.mem (g - t.cost) e'

def JumpAt {α : Type} (p : Program) (M : Model α) : Prop :=
  ∀ {c : Input} {cap pc g : Nat} {d : Wd} {xs : List Wd} {m : Mem} {e : α},
    At p.code pc [86] → p.dest d.toNat → 8 ≤ g →
    M.rep c cap pc (d :: xs) m g e →
    ∃ e', M.move e e' ∧ M.rep c cap d.toNat xs m (g-8) e'

def BranchAt {α : Type} (p : Program) (M : Model α) : Prop :=
  ∀ {c : Input} {cap pc g : Nat} {d v : Wd} {xs : List Wd} {m : Mem} {e : α},
    At p.code pc [87] → (v ≠ 0 → p.dest d.toNat) → 10 ≤ g →
    M.rep c cap pc (d :: v :: xs) m g e →
    ∃ e', M.move e e' ∧ M.rep c cap (if v = 0 then pc+1 else d.toNat) xs m (g-10) e'

def ReturnAt {α : Type} (p : Program) (M : Model α) : Prop :=
  ∀ {c : Input} {cap pc g : Nat} {a n : Wd} {xs : List Wd} {m : Mem} {e : α},
    At p.code pc [243] → (n = 0 ∨ a.toNat + n.toNat ≤ cap) →
    M.rep c cap pc (a :: n :: xs) m g e → M.finish e (m a.toNat n.toNat)

abbrev Normal {α : Type} (M : Model α) := NormalAt .solidity M
abbrev Jump {α : Type} (M : Model α) := JumpAt .solidity M
abbrev Branch {α : Type} (M : Model α) := BranchAt .solidity M
abbrev Return {α : Type} (M : Model α) := ReturnAt .solidity M

end Comparison.Bridge
