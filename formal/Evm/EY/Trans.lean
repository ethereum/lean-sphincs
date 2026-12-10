import Evm.EY.Prim
import Evm.Parse

/-!
# The contract as an EVMYulLean `YulContract`

The parsed program, with the source's names put back: slot `i` of a function is its `i`-th variable
name, function `f` is the `f`-th function name. A Yul assignment `x := e` is EVMYulLean's `Let`.
-/

namespace leanSphincs.EY
open EvmYul EvmYul.Yul EvmYul.Yul.Ast leanSphincs.Evm

mutual
def trE (fns : List String) (vs : List Identifier) : Evm.Expr → Ast.Expr
  | .lit n => .Lit (UInt256.ofNat n)
  | .var x => .Var (vs.getD x default)
  | .op o args => .Call (.inl (toPrim o)) (trEs fns vs args)
  | .call f args => .Call (.inr (fns.getD f "")) (trEs fns vs args)
def trEs (fns : List String) (vs : List Identifier) : List Evm.Expr → List Ast.Expr
  | [] => []
  | e :: es => trE fns vs e :: trEs fns vs es
end

mutual
def trS (fns : List String) (vs : List Identifier) : Evm.Stmt → Ast.Stmt
  | .block b => .Block (trSs fns vs b)
  | .decl xs e => .Let (xs.map (vs.getD · default)) (e.map (trE fns vs))
  | .assign xs e => .Let (xs.map (vs.getD · default)) (some (trE fns vs e))
  | .cond c b => .If (trE fns vs c) (trSs fns vs b)
  | .expr e => .ExprStmtCall (trE fns vs e)
  | .leave => .Leave
def trSs (fns : List String) (vs : List Identifier) : List Evm.Stmt → List Ast.Stmt
  | [] => []
  | s :: ss => trS fns vs s :: trSs fns vs ss
end

/-- A function, with its names. -/
def trFn (fns : List String) (vs : List Identifier) (f : Fn) : FunctionDefinition :=
  .Def (vs.take f.params) (f.rets.map (vs.getD · default)) (trSs fns vs f.body)

/-- The functions, by name. -/
def trFns (fns : List String) : List String → List (List Identifier) → List Fn →
    Finmap (fun (_ : YulFunctionName) ↦ FunctionDefinition)
  | n :: ns, vs :: vss, f :: fs => (trFns fns ns vss fs).insert n (trFn fns vs f)
  | _, _, _ => ∅

/-- The `YulContract` of a program and its names. -/
def trProg (P : Program) (N : Parse.Names) : YulContract where
  dispatcher := .Block (trSs N.fns N.main P.body)
  functions := trFns N.fns N.fns N.vars P.fns

end leanSphincs.EY
