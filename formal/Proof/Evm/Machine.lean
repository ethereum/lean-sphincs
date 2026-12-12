module

public import Proof.Evm.Blocks

@[expose] public section

namespace leanSphincs.Evm
open Spec

/-- Reads of zero-initialised memory. Offsets and lengths are in bytes. -/
abbrev Mem := ℕ → ℕ → Bytes

def zero : Mem := fun _ n => List.replicate n 0

def slice (bs : Bytes) (i n : ℕ) : Bytes :=
  (bs.drop i).take n ++ List.replicate (n - (bs.length - i)) 0

def write (m : Mem) (a size : ℕ) (data : Bytes) : Mem := fun i n =>
  if i+n ≤ a || a+size ≤ i then m i n
  else
    let lo := max i a
    let hi := min (i+n) (a+size)
    (if i < lo then m i (lo-i) else []) ++
      (data.drop (lo-a)).take (hi-lo) ++ (if hi < i+n then m hi (i+n-hi) else [])

def store (m : Mem) (a : ℕ) (v : Wd) := write m a 32 (bytes v)

def flag (p : Prop) [Decidable p] : Wd := if p then 1 else 0

def byte (i w : Wd) : Wd :=
  if i.toNat < 32 then (w >>> (8*(31-i.toNat))) &&& 255 else 0

structure Input where
  data : Bytes
  value : Wd

structure State where
  stk : List Wd
  mem : Mem
  cost : ℕ := 0
  top : ℕ := 0

def touch (s : State) (a n : ℕ) := if n = 0 then s.top else max s.top (a+n)

def words (n : ℕ) := (n+31)/32

def memCost (n : ℕ) := 3 * words n + words n ^ 2 / 512

/-- Opcode byte and immediate (the latter only for PUSH). -/
structure Op where
  tag : ℕ
  imm : ℕ := 0
  deriving DecidableEq

def Op.width (o : Op) := if o.tag ≤ 127 then o.tag - 95 else 0

def Op.encode (o : Op) : Bytes := UInt8.ofNat o.tag :: be o.width o.imm

def swap (a : Wd) (n : ℕ) : List Wd → Option (List Wd)
  | xs => do
    let b ← xs[n]?
    return b :: xs.set n a

def bin (tag : ℕ) (x y : Wd) : Option Wd :=
  match tag with
  | 1 => some (x+y)
  | 2 => some (x*y)
  | 3 => some (x-y)
  | 16 => some (flag (x < y))
  | 17 => some (flag (x > y))
  | 18 => some (flag (x.toInt < y.toInt))
  | 20 => some (flag (x = y))
  | 22 => some (x &&& y)
  | 23 => some (x ||| y)
  | 26 => some (byte x y)
  | 27 => some (y <<< x.toNat)
  | 28 => some (y >>> x.toNat)
  | _ => none

/-- Straight-line opcodes in the deployed runtime. `none` cannot witness execution. -/
def step (H : Hashes Id) (c : Input) (s : State) (o : Op) : Option State := do
  let k := o.tag
  let next := fun st gas => some { s with stk := st, cost := s.cost + gas }
  if 95 ≤ k && k ≤ 127 then
    return { s with stk := BitVec.ofNat 256 (o.imm % 256^o.width) :: s.stk,
                    cost := s.cost + if k = 95 then 2 else 3 }
  if 128 ≤ k && k ≤ 143 then
    let v ← s.stk[k-128]?
    next (v :: s.stk) 3
  else if k = 91 then next s.stk 1
  else if k = 52 then next (c.value :: s.stk) 2
  else if k = 54 then next (BitVec.ofNat 256 c.data.length :: s.stk) 2
  else
    let x :: xs := s.stk | none
    if k = 80 then next xs 2
    else if 144 ≤ k && k ≤ 159 then next (← swap x (k-144) xs) 3
    else if k = 21 then next (flag (x = 0) :: xs) 3
    else if k = 53 then next (load c.data x.toNat :: xs) 3
    else
      let y :: ys := xs | none
      if k = 82 then
        return ⟨ys, store s.mem x.toNat y, s.cost+3, touch s x.toNat 32⟩
      if k = 55 then
        let n :: zs := ys | none
        return ⟨zs, write s.mem x.toNat n.toNat (slice c.data y.toNat n.toNat),
          s.cost+3+3*words n.toNat, touch s x.toNat n.toNat⟩
      if k = 32 then
        return ⟨hash H (s.mem x.toNat y.toNat) :: ys, s.mem,
          s.cost+30+6*words y.toNat, touch s x.toNat y.toNat⟩
      next ((← bin k x y) :: ys) (if k = 2 then 5 else 3)

structure Block where
  ops : List Op
  exit : ℕ

def Block.encode (b : Block) := b.ops.flatMap Op.encode ++ [UInt8.ofNat b.exit]

abbrev Program := ℕ → Option Block

structure Segment where
  block : Block
  size : ℕ
  checked : block.encode.length = size

def assemble : List Segment → Program
  | [], _ => none
  | s :: ss, pc =>
    if pc = 0 then some s.block
    else if pc < s.size then none
    else assemble ss (pc - s.size)

def Dest (code : Program) (pc : ℕ) : Prop :=
  ∃ b, code pc = some b ∧ b.ops.head? = some ⟨91,0⟩

structure Body (code : Program) (H : Hashes Id) (c : Input) (cap pc : ℕ) (st : List Wd)
    (m : Mem) (b : Block) (xs : List Wd) (u : Mem) (fee top : ℕ) : Prop where
  fetch : code pc = some b
  depth : st.length + b.ops.length ≤ 1024
  exec : b.ops.foldlM (step H c) (State.mk st m 0 0) = some ⟨xs,u,fee,top⟩
  fits : top ≤ cap

/-- Gas credit excludes expansion, which telescopes to `memCost` of the highest
byte touched. `cap` bounds that high-water mark across all blocks. Each op can
increase stack depth by at most one, so the block length suffices for stack safety. -/
inductive Runs (code : Program) (H : Hashes Id) (c : Input) (cap : ℕ) (out : Bytes) :
    ℕ → List Wd → Mem → ℕ → Prop where
  | jump {pc st m gas b xs u fee top d rest}
    (body : Body code H c cap pc st m b (d :: xs) u fee top)
    (exit : b.exit = 86) (dest : Dest code d.toNat) (paid : fee+8+rest ≤ gas)
    (cont : Runs code H c cap out d.toNat xs u rest) : Runs code H c cap out pc st m gas
  | branch {pc st m gas b xs u fee top d v rest}
    (body : Body code H c cap pc st m b (d :: v :: xs) u fee top)
    (exit : b.exit = 87) (dest : v ≠ 0 → Dest code d.toNat) (paid : fee+10+rest ≤ gas)
    (cont : Runs code H c cap out (if v = 0 then pc + b.encode.length else d.toNat)
      xs u rest) : Runs code H c cap out pc st m gas
  | ret {pc st m gas b xs u fee top a n}
    (body : Body code H c cap pc st m b (a :: n :: xs) u fee top)
    (exit : b.exit = 243) (fits : n = 0 ∨ a.toNat+n.toNat ≤ cap)
    (paid : fee ≤ gas) (result : u a.toNat n.toNat = out) : Runs code H c cap out pc st m gas

end leanSphincs.Evm
