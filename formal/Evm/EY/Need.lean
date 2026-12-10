import Evm.EY.Check

/-!
# How much fuel EVMYulLean needs

An upper bound of the fuel EVMYulLean's interpreter uses on a piece of the program (sums, so that it
holds whatever is run first), with our call depth `f` bounding the calls.
-/

namespace leanSphincs.EY
open leanSphincs.Evm

mutual
def needE (P : Program) : ℕ → Evm.Expr → ℕ
  | _, .lit _ | _, .var _ => 1
  | f, .op _ args => 2 + needEs P f args
  | f, .call g args => 4 + needEs P f args + needFn P f g
  termination_by f e => (f, 1, sizeOf e)
def needEs (P : Program) : ℕ → List Evm.Expr → ℕ
  | _, [] => 1
  | f, e :: es => needE P f e + 2 + needEs P f es
  termination_by f es => (f, 1, sizeOf es)
def needFn (P : Program) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, g =>
    match P.fns[g]? with
    | some fn => needSs P f fn.body + 1
    | none => 0
  termination_by f => (f, 0, 0)
def needS (P : Program) : ℕ → Evm.Stmt → ℕ
  | f, .block b => 1 + needSs P f b
  | _, .decl _ none => 1
  | f, .decl _ (some e) | f, .assign _ e => 3 + needE P f e
  | f, .cond c b => 2 + needE P f c + needSs P f b
  | f, .expr e => 3 + needE P f e
  | _, .leave => 1
  termination_by f s => (f, 1, sizeOf s)
def needSs (P : Program) : ℕ → List Evm.Stmt → ℕ
  | _, [] => 1
  | f, s :: ss => 1 + needS P f s + needSs P f ss
  termination_by f ss => (f, 1, sizeOf ss)
end

end leanSphincs.EY
