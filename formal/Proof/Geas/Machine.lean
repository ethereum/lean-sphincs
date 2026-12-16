module

public import Proof.Evm.Frame
public import Proof.Evm.Bytes
public import Proof.Evm.SmallStep

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec

/-- Straight-line instructions followed by a control instruction, or by a cut
(`exit = 0`, no instruction). `next` is the byte offset just past this piece. -/
structure Piece where
  ops : List Op
  exit : ℕ
  next : ℕ
  deriving DecidableEq

inductive Table where
  | leaf (pc : ℕ) (piece : Piece)
  | fork (cut : ℕ) (l r : Table)

def Table.get : Table → ℕ → Option Piece
  | .leaf start b, pc => if start = pc then some b else none
  | .fork cut l r, pc => if pc < cut then l.get pc else r.get pc

def store8 (m : Mem) (a : ℕ) (v : Wd) := write m a 1 [UInt8.ofNat v.toNat]

/-- PC carries its checked byte offset in the listing's annotation field. -/
def straight (H : Hashes Id) (c : Input) (s : State) (o : Op) : Option State :=
  match o.tag, s.stk with
  | 88, xs => some { s with stk := BitVec.ofNat 256 o.imm :: xs, cost := s.cost+2 }
  | 81, x :: xs => some ⟨word (s.mem x.toNat 32) :: xs, s.mem, s.cost+3, touch s x.toNat 32⟩
  | 83, x :: y :: xs => some ⟨xs, store8 s.mem x.toNat y, s.cost+3, touch s x.toNat 1⟩
  | 24, x :: y :: xs => some { s with stk := (x ^^^ y) :: xs, cost := s.cost+3 }
  | _, _ => step H c s o

/-- Includes the last chain-start MLOAD, which reads twelve bytes past the copy. -/
abbrev limit : ℕ := 1772

structure Data (c : Input) (sig : Bytes) : Prop where
  len : sig.length = 6772
  loadAt : ∀ i : ℕ, i+32 ≤ 6772 → load c.data (324+i) = load sig i
  highAt : ∀ i : ℕ, i+20 ≤ 6772 → high (load c.data (324+i)) = (sig.drop i).take 20
  copyAt : ∀ i n : ℕ, i+n ≤ 6772 → slice c.data (324+i) n = (sig.drop i).take n

end leanSphincs.Evm.Geas
