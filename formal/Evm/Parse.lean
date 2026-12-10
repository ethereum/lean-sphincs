import Evm.Yul

/-!
# Reading the contract

`yul_assembly% "file"` reads a Solidity file at elaboration time and returns, as a term, the `Program`
of its (single) `assembly { … }` block: the functions it defines and its other statements. The parser
knows exactly the Yul of the subset; anything else is an error, so nothing is skipped.
-/

namespace leanSphincs.Evm

deriving instance Lean.ToExpr for Op
deriving instance Lean.ToExpr for Expr
deriving instance Lean.ToExpr for Stmt
deriving instance Lean.ToExpr for Fn
deriving instance Lean.ToExpr for Program

namespace Parse

/-! The source, as read: names are strings. -/

inductive SExpr where
  | lit (n : ℕ)
  | var (x : String)
  | call (f : String) (args : List SExpr)
  deriving Repr, Inhabited

inductive SStmt where
  | block (body : List SStmt)
  | decl (xs : List String) (e : Option SExpr)
  | assign (xs : List String) (e : SExpr)
  | cond (c : SExpr) (body : List SStmt)
  | expr (e : SExpr)
  | leave
  deriving Repr, Inhabited

structure SFn where
  name : String
  params : List String
  rets : List String
  body : List SStmt
  deriving Repr, Inhabited

inductive Tok where
  | id (s : String)
  | num (n : ℕ)
  | sym (s : String)
  deriving BEq, Repr, Inhabited

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_' || c == '$'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$' || c == '.'

def hexVal (c : Char) : ℕ :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

partial def lex (cs : List Char) (acc : Array Tok) : Except String (Array Tok) :=
  match cs with
  | [] => .ok acc
  | '/' :: '/' :: rest => lex (rest.dropWhile (· ≠ '\n')) acc
  | '/' :: '*' :: rest =>
    let rec skip : List Char → List Char
      | '*' :: '/' :: r => r
      | _ :: r => skip r
      | [] => []
    lex (skip rest) acc
  | ':' :: '=' :: rest => lex rest (acc.push (.sym ":="))
  | '-' :: '>' :: rest => lex rest (acc.push (.sym "->"))
  | '0' :: 'x' :: rest =>
    let ds := rest.takeWhile Char.isHexDigit
    lex (rest.drop ds.length) (acc.push (.num (ds.foldl (fun n c ↦ 16 * n + hexVal c) 0)))
  | c :: rest =>
    if c.isWhitespace then lex rest acc
    else if c.isDigit then
      let ds := cs.takeWhile Char.isDigit
      lex (cs.drop ds.length) (acc.push (.num (ds.foldl (fun n c ↦ 10 * n + hexVal c) 0)))
    else if isIdStart c then
      let s := cs.takeWhile isIdChar
      lex (cs.drop s.length) (acc.push (.id (String.ofList s)))
    else if "{}(),;".contains c then lex rest (acc.push (.sym (String.singleton c)))
    else .error s!"unexpected character {c}"

abbrev P := StateT (List Tok) (Except String)

def peek : P (Option Tok) := do return (← get).head?
def peek2 : P (Option Tok) := do return (← get).drop 1 |>.head?
def next : P Tok := do
  match ← get with
  | t :: ts => set ts; return t
  | [] => throw "unexpected end"
def expect (t : Tok) : P Unit := do
  let u ← next
  if u != t then throw s!"expected {repr t}, got {repr u}"
def ident : P String := do
  match ← next with
  | .id s => return s
  | t => throw s!"expected an identifier, got {repr t}"

def keywords : List String := ["function", "let", "if", "leave", "switch", "for", "break", "continue"]

/-- `x, y, …` (at least one). -/
partial def idents : P (List String) := do
  let x ← ident
  if (← peek) == some (.sym ",") then let _ ← next; return x :: (← idents) else return [x]

mutual
partial def expr : P SExpr := do
  match ← next with
  | .num n => return .lit n
  | .id x =>
    if keywords.contains x then throw s!"keyword {x} in an expression"
    if (← peek) == some (.sym "(") then
      let _ ← next
      if (← peek) == some (.sym ")") then let _ ← next; return .call x []
      let args ← exprs
      expect (.sym ")")
      return .call x args
    else return .var x
  | t => throw s!"expected an expression, got {repr t}"

partial def exprs : P (List SExpr) := do
  let e ← expr
  if (← peek) == some (.sym ",") then let _ ← next; return e :: (← exprs) else return [e]
end

/-- A statement, or a function definition. -/
inductive Item where
  | st (s : SStmt)
  | fn (f : SFn)

mutual
partial def block : P (List Item) := do
  expect (.sym "{")
  let mut items := #[]
  while (← peek) != some (.sym "}") do
    items := items.push (← item)
  expect (.sym "}")
  return items.toList

partial def stmts : P (List SStmt) := do
  (← block).mapM fun
    | .st s => pure s
    | .fn f => throw s!"function {f.name} inside a block"

partial def item : P Item := do
  match ← peek with
  | some (.sym "{") => return .st (.block (← stmts))
  | some (.id "function") =>
    let _ ← next
    let name ← ident
    expect (.sym "(")
    let params ← if (← peek) == some (.sym ")") then pure [] else idents
    expect (.sym ")")
    let rets ← if (← peek) == some (.sym "->") then (do let _ ← next; idents) else pure []
    return .fn ⟨name, params, rets, ← stmts⟩
  | some (.id "let") =>
    let _ ← next
    let xs ← idents
    if (← peek) == some (.sym ":=") then let _ ← next; return .st (.decl xs (some (← expr)))
    return .st (.decl xs none)
  | some (.id "if") =>
    let _ ← next
    let c ← expr
    return .st (.cond c (← stmts))
  | some (.id "leave") => let _ ← next; return .st .leave
  | some (.id x) =>
    if keywords.contains x then throw s!"unsupported keyword {x}"
    match ← peek2 with
    | some (.sym ":=") | some (.sym ",") =>
      let xs ← idents
      expect (.sym ":=")
      return .st (.assign xs (← expr))
    | _ => return .st (.expr (← expr))
  | t => throw s!"unexpected {repr t}"
end

/-! ### Names to numbers -/

def ops : List (String × Op) :=
  [("add", .add), ("sub", .sub), ("mul", .mul), ("and", .and), ("or", .or), ("shl", .shl), ("shr", .shr),
   ("byte", .byte), ("lt", .lt), ("eq", .eq), ("iszero", .iszero), ("keccak256", .keccak256),
   ("calldataload", .calldataload), ("mstore", .mstore), ("calldatacopy", .calldatacopy), ("return", .ret)]

/-- The names a statement list declares, in order. -/
partial def declared : List SStmt → List String
  | [] => []
  | .block b :: r => declared b ++ declared r
  | .decl xs _ :: r => xs ++ declared r
  | .cond _ b :: r => declared b ++ declared r
  | _ :: r => declared r

def slot (vars : List String) (x : String) : Except String ℕ :=
  match vars.idxOf? x with
  | some i => .ok i
  | none => .error s!"unknown variable {x}"

partial def resolveE (fns : List String) (vars : List String) : SExpr → Except String Expr
  | .lit n => .ok (.lit n)
  | .var x => return .var (← slot vars x)
  | .call f args => do
    let args ← args.mapM (resolveE fns vars)
    match ops.lookup f with
    | some o => return .op o args
    | none =>
      match fns.idxOf? f with
      | some i => return .call i args
      | none => throw s!"unknown function {f}"

partial def resolveS (fns : List String) (vars : List String) : SStmt → Except String Stmt
  | .block b => return .block (← b.mapM (resolveS fns vars))
  | .decl xs e => return .decl (← xs.mapM (slot vars)) (← e.mapM (resolveE fns vars))
  | .assign xs e => return .assign (← xs.mapM (slot vars)) (← resolveE fns vars e)
  | .cond c b => return .cond (← resolveE fns vars c) (← b.mapM (resolveS fns vars))
  | .expr e => return .expr (← resolveE fns vars e)
  | .leave => return .leave

/-- The variables of the verifier's Solidity signature, the slots `0, …, 5` of the body. -/
def inputs : List String := ["P", "root", "m0", "m1", "sig.offset", "sig.length"]

/-- The `assembly { … }` block of a Solidity source. -/
def program (src : String) : Except String Program := do
  let parts := src.splitOn "assembly {"
  unless parts.length = 2 do throw "expected exactly one `assembly {`"
  let toks ← lex ('{' :: parts[1]!.toList) #[]
  let (items, rest) ← block.run toks.toList
  let sfns := items.filterMap fun | .fn f => some f | _ => none
  let sbody := items.filterMap fun | .st s => some s | _ => none
  -- what may follow the block: the closing braces of the function and the contract
  unless rest.all (· == .sym "}") do throw "unexpected code after the assembly block"
  let names := sfns.map (·.name)
  let fns ← sfns.mapM fun f => do
    let vars := (f.params ++ f.rets ++ declared f.body).eraseDups
    return (⟨f.params.length, ← f.rets.mapM (slot vars), ← f.body.mapM (resolveS names vars)⟩ : Fn)
  let vars := (inputs ++ declared sbody).eraseDups
  return ⟨fns, ← sbody.mapM (resolveS names vars)⟩

/-- The names of a program: its functions', each function's variables (its slots), the body's. -/
structure Names where
  fns : List String
  vars : List (List String)
  main : List String
  deriving Repr, Inhabited, Lean.ToExpr

/-- The names `program` gives slots and function numbers. -/
def names (src : String) : Except String Names := do
  let parts := src.splitOn "assembly {"
  unless parts.length = 2 do throw "expected exactly one `assembly {`"
  let toks ← lex ('{' :: parts[1]!.toList) #[]
  let (items, _) ← block.run toks.toList
  let sfns := items.filterMap fun | .fn f => some f | _ => none
  let sbody := items.filterMap fun | .st s => some s | _ => none
  return ⟨sfns.map (·.name), sfns.map (fun f => (f.params ++ f.rets ++ declared f.body).eraseDups),
    (inputs ++ declared sbody).eraseDups⟩

end Parse

open Lean Elab Term in
elab "yul_names% " path:str : term => do
  let src ← IO.FS.readFile path.getString
  match Parse.names src with
  | .ok p => return toExpr p
  | .error e => throwError "yul_names%: {e}"

open Lean Elab Term in
elab "yul_assembly% " path:str : term => do
  let src ← IO.FS.readFile path.getString
  match Parse.program src with
  | .ok p => return toExpr p
  | .error e => throwError "yul_assembly%: {e}"

end leanSphincs.Evm
