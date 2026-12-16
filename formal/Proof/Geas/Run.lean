module

public import Proof.Geas.Image

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec SmallStep

def target (pc : ℕ) : Bool := ((lookup pc).bind (fun b => b.ops.head?)).map Op.tag == some 91

structure Body (H : Hashes Id) (c : Input) (pc : ℕ) (st : List Wd) (m : Mem)
    (next exit : ℕ) (xs : List Wd) (u : Mem) (fee : ℕ) : Prop where
  intro ::
  run : ∃ (ops : List Op) (top : ℕ), lookup pc = some ⟨ops,exit,next⟩ ∧
    st.length + ops.length ≤ 1024 ∧
    ops.foldlM (straight H c) (State.mk st m 0 0) = some ⟨xs,u,fee,top⟩ ∧ top ≤ limit

section
variable {H : Hashes Id} {c : Input} {pc fee next exit : ℕ}
  {st xs : List Wd} {m u : Mem}

theorem body {ops : List Op} {top : ℕ} (fetch : lookup pc = some ⟨ops,exit,next⟩)
    (depth : st.length + ops.length ≤ 1024)
    (exec : ops.foldlM (straight H c) (State.mk st m 0 0) = some ⟨xs,u,fee,top⟩)
    (fits : top ≤ limit) : Body H c pc st m next exit xs u fee := ⟨ops, top, fetch, depth, exec, fits⟩

end

/-- From one instruction boundary to another, charging at most the given
non-expansion gas. The expansion reserve is paid only once for the entire run. -/
inductive Steps (H : Hashes Id) (c : Input) : ℕ → List Wd → Mem → ℕ → List Wd → Mem → ℕ → Prop where
  | refl {pc st m} : Steps H c pc st m pc st m 0
  | line {pc st m q xs u fee} (b : Body H c pc st m q 0 xs u fee) : Steps H c pc st m q xs u fee
  | branch {pc st m next d x xs u fee} (b : Body H c pc st m next 87 (d :: x :: xs) u fee)
      (dst : x ≠ 0 → target d.toNat = true) :
      Steps H c pc st m (if x = 0 then next else d.toNat) xs u (fee+10)
  | jump {pc st m next d xs u fee} (b : Body H c pc st m next 86 (d :: xs) u fee) (dst : target d.toNat = true) :
      Steps H c pc st m d.toNat xs u (fee+8)
  | trans {pc st m q xs u gas r ys v g} (h : Steps H c pc st m q xs u gas) (k : Steps H c q xs u r ys v g) :
      Steps H c pc st m r ys v (gas+g)
  | more {pc st m q xs u gas g} (h : Steps H c pc st m q xs u gas) (le : gas ≤ g) : Steps H c pc st m q xs u g

inductive Done (H : Hashes Id) (c : Input) : ℕ → List Wd → Mem → Halt → ℕ → Prop where
  | ret {pc st m next a n xs u fee} (b : Body H c pc st m next 243 (a :: n :: xs) u fee) (fits : a.toNat + n.toNat ≤ limit) :
      Done H c pc st m (.ret (u a.toNat n.toNat)) fee
  | revert {pc st m next a n xs u fee} (b : Body H c pc st m next 253 (a :: n :: xs) u fee) (fits : a.toNat + n.toNat ≤ limit) :
      Done H c pc st m (.revert (u a.toNat n.toNat)) fee
  | pre {pc st m q xs u gas out g} (h : Steps H c pc st m q xs u gas) (k : Done H c q xs u out g) :
      Done H c pc st m out (gas+g)
  | more {pc st m out gas g} (h : Done H c pc st m out gas) (le : gas ≤ g) : Done H c pc st m out g

end leanSphincs.Evm.Geas
