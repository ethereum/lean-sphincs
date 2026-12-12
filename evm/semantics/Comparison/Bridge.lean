module

public import Proof.Evm.Execution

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

def Valid (o : Op) : Prop := o.tag < 256 ∧ o.imm < 256^o.width

def Normal {α : Type} (M : Model α) (o : Op) : Prop :=
  ∀ {c : Input} {cap pc g : Nat} {s t : State} {e : α},
    Valid o → At runtime pc o.encode → s.stk.length < 1024 →
    step M.hashes c s o = some t → t.top ≤ cap → t.cost ≤ g →
    M.rep c cap pc s.stk s.mem (g - s.cost) e →
    ∃ e', M.move e e' ∧ M.rep c cap (pc + o.encode.length) t.stk t.mem (g - t.cost) e'

def Jump {α : Type} (M : Model α) : Prop :=
  ∀ {c : Input} {cap pc g : Nat} {d : Wd} {xs : List Wd} {m : Mem} {e : α},
    At runtime pc [86] → Dest (assemble image) d.toNat → 8 ≤ g →
    M.rep c cap pc (d :: xs) m g e →
    ∃ e', M.move e e' ∧ M.rep c cap d.toNat xs m (g-8) e'

def Branch {α : Type} (M : Model α) : Prop :=
  ∀ {c : Input} {cap pc g : Nat} {d v : Wd} {xs : List Wd} {m : Mem} {e : α},
    At runtime pc [87] → (v ≠ 0 → Dest (assemble image) d.toNat) → 10 ≤ g →
    M.rep c cap pc (d :: v :: xs) m g e →
    ∃ e', M.move e e' ∧ M.rep c cap (if v = 0 then pc+1 else d.toNat) xs m (g-10) e'

def Return {α : Type} (M : Model α) : Prop :=
  ∀ {c : Input} {cap pc g : Nat} {a n : Wd} {xs : List Wd} {m : Mem} {e : α},
    At runtime pc [243] → (n = 0 ∨ a.toNat + n.toNat ≤ cap) →
    M.rep c cap pc (a :: n :: xs) m g e → M.finish e (m a.toNat n.toNat)

end Comparison.Bridge
