import Evm.EY.Trans

/-!
# What the simulation needs of a program, decidably

* shapes EVMYulLean relies on: operation arities, single-valued arguments, nodup names and targets,
  slots in range, expression statements are calls, a `leave` only in functions with no calls or
  `return` (EVMYulLean runs the rest of the body on a checkpoint, which these leave unchanged);
* a bound analysis: every memory address and length is small (EVMYulLean's memory goes through
  `USize`), from per-variable bounds `B` that the analysis checks.
-/

namespace leanSphincs.EY
open leanSphincs.Evm

def arity : Op → ℕ
  | .iszero | .calldataload => 1
  | .calldatacopy => 3
  | _ => 2

def results : Op → ℕ
  | .mstore | .calldatacopy | .ret => 0
  | _ => 1

/-- Byte `j` (big-endian) of the word `L`. -/
def byteOf (L j : ℕ) : ℕ := ((Word.bytes (BitVec.ofNat 256 L)).getD j 0).toNat

/-- The largest of the bytes `0, …, min k 31` of `L`. -/
def maxByte (L k : ℕ) : ℕ := ((List.range (min k 31 + 1)).map (byteOf L)).foldr max 0

/-- The expressions the bound analysis looks into: `and`, `sub` and `byte` of literals and variables. -/
def isPv : Evm.Expr → Bool
  | .lit _ | .var _ => true
  | .op .and [a, b] | .op .sub [a, b] | .op .byte [a, b] => isPv a && isPv b
  | _ => false

/-- An upper bound of such an expression's value, from bounds `B` of the variables. -/
def bnd0 (B : List (Option ℕ)) : Evm.Expr → Option ℕ
  | .lit n => if n < 2 ^ 256 then some n else none
  | .var x => B.getD x none
  | .op .byte [i, .lit L] =>
    match bnd0 B i with
    | some k => some (maxByte L k)
    | none => some 255
  | .op .byte _ => some 255
  | .op .and [a, b] =>
    match bnd0 B a, bnd0 B b with
    | some x, some y => some (min x y)
    | some x, none => some x
    | none, some y => some y
    | none, none => none
  | .op .sub [.lit a, b] =>
    match bnd0 B b with
    | some k => if k ≤ a ∧ a < 2 ^ 256 then some a else none
    | none => none
  | _ => none

def bnd (B : List (Option ℕ)) (e : Evm.Expr) : Option ℕ := if isPv e then bnd0 B e else none

/-- `n` is small enough for EVMYulLean's memory. -/
def small (n : ℕ) : Bool := n < 2 ^ 32

mutual
/-- An expression is well formed, in a function with `n` slots and bounds `B`. -/
def wfE (P : Program) (n : ℕ) (B : List (Option ℕ)) : Evm.Expr → Bool
  | .lit k => k < 2 ^ 256
  | .var x => x < n
  | .op o args =>
    args.length == arity o && wfEs P n B args &&
    match o, args with
    | .mstore, [a, _] => (bnd B a).any (fun k ↦ small (k + 32))
    | .calldatacopy, [d, _, l] => match bnd B d, bnd B l with
      | some kd, some kl => small (kd + kl)
      | _, _ => false
    | .keccak256, [_, l] | .ret, [_, l] => (bnd B l).any small
    | _, _ => true
  | .call g args =>
    match P.fns[g]? with
    | some fn => args.length == fn.params && wfEs P n B args
    | none => false
/-- Arguments: well formed and single-valued. -/
def wfEs (P : Program) (n : ℕ) (B : List (Option ℕ)) : List Evm.Expr → Bool
  | [] => true
  | e :: es => wfE P n B e && sv P e && wfEs P n B es
/-- Single-valued. -/
def sv (P : Program) : Evm.Expr → Bool
  | .op o _ => results o == 1
  | .call g _ => (P.fns[g]?.map (·.rets.length)) == some 1
  | _ => true
end

/-- The bound `B` claims for the targets `xs` of a value with bound `k`. -/
def bndOk (B : List (Option ℕ)) (xs : List ℕ) (k : Option ℕ) : Bool :=
  xs.all fun x ↦ match B.getD x none with
    | none => true
    | some b => xs.length == 1 && k.any (· ≤ b)

mutual
def wfS (P : Program) (n : ℕ) (B : List (Option ℕ)) : Evm.Stmt → Bool
  | .block b => wfSs P n B b
  | .decl xs none => xs.Nodup && xs.all (· < n)
  | .decl xs (some e) | .assign xs e =>
    xs.Nodup && xs.all (· < n) && wfE P n B e &&
    match e with
    | .call g _ => (P.fns[g]?.map (·.rets.length)) == some xs.length && xs.all (fun x ↦ B.getD x none == none)
    | _ => sv P e && xs.length == 1 && bndOk B xs (bnd B e)
  | .cond c b => wfE P n B c && sv P c && wfSs P n B b
  | .expr e => wfE P n B e && match e with
    | .op _ _ | .call _ _ => true
    | _ => false
  | .leave => true
def wfSs (P : Program) (n : ℕ) (B : List (Option ℕ)) : List Evm.Stmt → Bool
  | [] => true
  | s :: ss => wfS P n B s && wfSs P n B ss
end

/-! ### Inferring the bounds (only checked, never trusted) -/

mutual
/-- The assignments of a statement: each target with the bound of what it gets. -/
def assignsS (B : List (Option ℕ)) : Evm.Stmt → List (ℕ × Option ℕ)
  | .block b | .cond _ b => assignsSs B b
  | .decl xs none => xs.map (·, some 0)
  | .decl xs (some e) | .assign xs e =>
    match e, xs with
    | .call _ _, _ => xs.map (·, none)
    | _, [x] => [(x, bnd B e)]
    | _, _ => xs.map (·, none)
  | _ => []
def assignsSs (B : List (Option ℕ)) : List Evm.Stmt → List (ℕ × Option ℕ)
  | [] => []
  | s :: ss => assignsS B s ++ assignsSs B ss
end

def joinB : List (Option ℕ) → Option ℕ
  | [] => some 0
  | none :: _ => none
  | some k :: r => (joinB r).map (max k)

def inferStep (n params : ℕ) (body : List Evm.Stmt) (B : List (Option ℕ)) : List (Option ℕ) :=
  let as := assignsSs B body
  (List.range n).map fun x ↦ if x < params then none else joinB ((as.filter (·.1 == x)).map (·.2))

def infer (n params : ℕ) (body : List Evm.Stmt) : List (Option ℕ) :=
  (List.range 4).foldl (fun B _ ↦ inferStep n params body B) (List.replicate n none)

/-! ### `leave` -/

mutual
def leaveS : Evm.Stmt → Bool
  | .block b | .cond _ b => leaveSs b
  | .leave => true
  | _ => false
def leaveSs : List Evm.Stmt → Bool
  | [] => false
  | s :: ss => leaveS s || leaveSs ss
end

mutual
/-- No call of a function and no `return`: what runs unchanged on a checkpoint. -/
def pureE : Evm.Expr → Bool
  | .op o args => o != .ret && pureEs args
  | .call _ _ => false
  | _ => true
def pureEs : List Evm.Expr → Bool
  | [] => true
  | e :: es => pureE e && pureEs es
end

mutual
def pureS : Evm.Stmt → Bool
  | .block b => pureSs b
  | .decl _ e => e.all pureE
  | .assign _ e | .expr e => pureE e
  | .cond c b => pureE c && pureSs b
  | .leave => true
def pureSs : List Evm.Stmt → Bool
  | [] => true
  | s :: ss => pureS s && pureSs ss
end

/-! ### The whole program -/

/-- The bounds of function `i`'s variables. -/
def fnB (P : Program) (N : Parse.Names) (i : ℕ) : List (Option ℕ) :=
  match P.fns[i]?, N.vars[i]? with
  | some f, some vs => infer vs.length f.params f.body
  | _, _ => []

/-- The bounds of the body's variables (its first six are the inputs). -/
def mainB (P : Program) (N : Parse.Names) : List (Option ℕ) := infer N.main.length 6 P.body

def wfFn (P : Program) (vs : List String) (B : List (Option ℕ)) (f : Fn) : Bool :=
  vs.Nodup && f.params ≤ vs.length && f.rets.all (· < vs.length) &&
    (List.range f.params).all (fun x ↦ B.getD x none == none) &&
    wfSs P vs.length B f.body && (!leaveSs f.body || pureSs f.body)

def wfProg (P : Program) (N : Parse.Names) : Bool :=
  N.fns.length == P.fns.length && N.vars.length == P.fns.length && N.fns.Nodup &&
    (List.range P.fns.length).all (fun i ↦ match P.fns[i]?, N.vars[i]? with
      | some f, some vs => wfFn P vs (fnB P N i) f
      | _, _ => false) &&
    N.main.Nodup && 6 ≤ N.main.length && (List.range 6).all (fun x ↦ (mainB P N).getD x none == none) &&
    wfSs P N.main.length (mainB P N) P.body && !leaveSs P.body

end leanSphincs.EY
