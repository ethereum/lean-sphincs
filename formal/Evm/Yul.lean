import Scheme.Spec

/-!
# The Yul of the verifier

The subset of Yul that `evm/src/LeanSphincs.sol` is written in: literals, variables, `let`, assignment,
blocks, `if`, `leave`, functions, and the builtins it calls. Values are 256-bit words, memory is bytes,
and `keccak256` is a parameter `k` (Keccak-256 of a byte string, 32 bytes), so the semantics holds for every
permutation under the sponge.

Evaluation follows the Yul specification: the arguments of a call are evaluated right to left, `leave`
ends the current function, `return(p, n)` ends the whole call with `n` bytes of memory.

Variables are numbered slots of their function (the parser numbers the names; Yul has no shadowing, so a
name's slot is the variable in scope), functions are numbered in the order of their definitions.
-/

namespace leanSphincs.Evm

abbrev Bytes := List UInt8
abbrev Word := BitVec 256

/-- The builtins the verifier uses. -/
inductive Op where
  | add | sub | mul | and | or | shl | shr | byte | lt | eq | iszero
  | keccak256 | calldataload | mstore | calldatacopy | ret
  deriving Repr, Inhabited, DecidableEq

inductive Expr where
  | lit (n : ℕ)
  | var (x : ℕ)
  | op (o : Op) (args : List Expr)
  | call (f : ℕ) (args : List Expr)
  deriving Repr, Inhabited

inductive Stmt where
  | block (body : List Stmt)
  /-- `let xs := e` or, without `e`, `let xs` (zero). -/
  | decl (xs : List ℕ) (e : Option Expr)
  | assign (xs : List ℕ) (e : Expr)
  | cond (c : Expr) (body : List Stmt)
  | expr (e : Expr)
  | leave
  deriving Repr, Inhabited

/-- A function: its parameters are the slots `0, …, params - 1`, it returns the slots `rets`. -/
structure Fn where
  params : ℕ
  rets : List ℕ
  body : List Stmt
  deriving Repr, Inhabited

structure Program where
  fns : List Fn
  body : List Stmt
  deriving Repr, Inhabited

/-! ### Words and bytes -/

/-- The 32 bytes of a word, big-endian (the spec's `be`). -/
def Word.bytes (v : Word) : Bytes := Spec.be 32 v.toNat

/-- The word of 32 big-endian bytes (the spec's `toNat`): what `keccak256` and `calldataload` push. -/
def ofBytes (b : Bytes) : Word := BitVec.ofNat 256 (Spec.toNat b)

/-! ### State -/

structure State where
  mem : ℕ → UInt8
  env : ℕ → Word

def State.read (s : State) (p n : ℕ) : Bytes := (List.range n).map fun i ↦ s.mem (p + i)

def State.write (s : State) (p : ℕ) (b : Bytes) : State :=
  { s with mem := fun i ↦ if p ≤ i ∧ i < p + b.length then b.getD (i - p) 0 else s.mem i }

def State.set (s : State) (x : ℕ) (v : Word) : State :=
  { s with env := fun y ↦ if y = x then v else s.env y }

/-- How a statement ends: normally or by `leave`. (`return` ends the whole call: `Except.error`.) -/
inductive Flow where
  | normal
  | leave

/-- The environment of the call: the Keccak-256 function and the calldata. -/
structure Ctx where
  keccak : Bytes → Bytes
  calldata : Bytes

def Ctx.cd (c : Ctx) (p n : ℕ) : Bytes := (List.range n).map fun i ↦ c.calldata.getD (p + i) 0

abbrev R := Except Bytes

/-- A builtin on its arguments: its values, or the bytes `return` ends the call with. -/
def builtin (c : Ctx) (s : State) (o : Op) (a : List Word) : R (List Word × State) :=
  let n (i : ℕ) : ℕ := (a.getD i 0).toNat
  let w (i : ℕ) : Word := a.getD i 0
  let bool (b : Bool) : Word := if b then 1 else 0
  match o with
  | .add => .ok ([w 0 + w 1], s)
  | .sub => .ok ([w 0 - w 1], s)
  | .mul => .ok ([w 0 * w 1], s)
  | .and => .ok ([w 0 &&& w 1], s)
  | .or => .ok ([w 0 ||| w 1], s)
  | .shl => .ok ([w 1 <<< n 0], s)
  | .shr => .ok ([w 1 >>> n 0], s)
  | .byte => .ok ([if n 0 < 32 then BitVec.ofNat 256 ((w 1).bytes.getD (n 0) 0).toNat else 0], s)
  | .lt => .ok ([bool (n 0 < n 1)], s)
  | .eq => .ok ([bool (w 0 = w 1)], s)
  | .iszero => .ok ([bool (w 0 = 0)], s)
  | .keccak256 => .ok ([ofBytes (c.keccak (s.read (n 0) (n 1)))], s)
  | .calldataload => .ok ([ofBytes (c.cd (n 0) 32)], s)
  | .mstore => .ok ([], s.write (n 0) (w 1).bytes)
  | .calldatacopy => .ok ([], s.write (n 0) (c.cd (n 1) (n 2)))
  | .ret => .error (s.read (n 0) (n 1))

/-! ### Evaluation

`fuel` bounds the depth of calls (the verifier's is 2); running out of it, or calling a function that is
not there, is `none`. -/

mutual

def evalExpr (P : Program) (c : Ctx) : ℕ → State → Expr → Option (R (List Word × State))
  | _, s, .lit k => some (.ok ([BitVec.ofNat 256 k], s))
  | _, s, .var x => some (.ok ([s.env x], s))
  | fuel, s, .op o args =>
    match evalArgs P c fuel s args with
    | some (.ok (vs, s)) => some (builtin c s o vs)
    | r => r
  | fuel, s, .call f args =>
    match evalArgs P c fuel s args with
    | some (.ok (vs, s)) => callFn P c fuel s f vs
    | r => r
  termination_by fuel _ e => (fuel, 1, sizeOf e)

/-- The arguments, evaluated right to left: the later ones first. -/
def evalArgs (P : Program) (c : Ctx) : ℕ → State → List Expr → Option (R (List Word × State))
  | _, s, [] => some (.ok ([], s))
  | fuel, s, e :: es =>
    match evalArgs P c fuel s es with
    | some (.ok (vs, s)) =>
      match evalExpr P c fuel s e with
      | some (.ok (v, s)) => some (.ok (v ++ vs, s))
      | r => r
    | r => r
  termination_by fuel _ es => (fuel, 1, sizeOf es)

def callFn (P : Program) (c : Ctx) : ℕ → State → ℕ → List Word → Option (R (List Word × State))
  | 0, _, _, _ => none
  | fuel + 1, s, f, vs =>
    match P.fns[f]? with
    | none => none
    | some fn =>
      match execStmts P c fuel ⟨s.mem, fun i ↦ vs.getD i 0⟩ fn.body with
      | some (.ok (_, s')) => some (.ok (fn.rets.map s'.env, { s with mem := s'.mem }))
      | some (.error out) => some (.error out)
      | none => none
  termination_by fuel => (fuel, 0, 0)

def execStmt (P : Program) (c : Ctx) : ℕ → State → Stmt → Option (R (Flow × State))
  | fuel, s, .block body => execStmts P c fuel s body
  | _, s, .decl xs none => some (.ok (.normal, xs.foldl (fun s x ↦ s.set x 0) s))
  | fuel, s, .decl xs (some e) | fuel, s, .assign xs e =>
    match evalExpr P c fuel s e with
    | some (.ok (vs, s)) => some (.ok (.normal, (xs.zip vs).foldl (fun s (x, v) ↦ s.set x v) s))
    | some (.error out) => some (.error out)
    | none => none
  | fuel, s, .cond e body =>
    match evalExpr P c fuel s e with
    | some (.ok (v, s)) => if v.headD 0 = 0 then some (.ok (.normal, s)) else execStmts P c fuel s body
    | some (.error out) => some (.error out)
    | none => none
  | fuel, s, .expr e =>
    match evalExpr P c fuel s e with
    | some (.ok (_, s)) => some (.ok (.normal, s))
    | some (.error out) => some (.error out)
    | none => none
  | _, s, .leave => some (.ok (.leave, s))
  termination_by fuel _ st => (fuel, 1, sizeOf st)

def execStmts (P : Program) (c : Ctx) : ℕ → State → List Stmt → Option (R (Flow × State))
  | _, s, [] => some (.ok (.normal, s))
  | fuel, s, st :: sts =>
    match execStmt P c fuel s st with
    | some (.ok (.normal, s)) => execStmts P c fuel s sts
    | r => r
  termination_by fuel _ sts => (fuel, 1, sizeOf sts)

end

/-- Run the program's body, its variables starting at `vars` (the slots `0, 1, …`): the bytes it
returns. -/
def run (P : Program) (c : Ctx) (vars : List Word) : Option Bytes :=
  match execStmts P c 8 ⟨fun _ ↦ 0, fun i ↦ vars.getD i 0⟩ P.body with
  | some (.error out) => some out
  | _ => none

end leanSphincs.Evm
