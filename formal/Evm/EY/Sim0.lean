import Evm.EY.Bd

/-!
# Pieces for the simulation

How EVMYulLean runs a call expression (to many values), how its stores change, and what a `leave`
means on our side.
-/

namespace leanSphincs.EY
open EvmYul EvmYul.Yul EvmYul.Yul.Ast leanSphincs.Evm

/-- A call expression to its values, as `eval`, `Let` and expression statements share it. -/
def mres (F : ℕ) : Ast.Expr → Yul.State → Except Yul.Exception (Yul.State × List EvmYul.Literal)
  | .Call (.inl p) args, σ =>
    match reverse' (Yul.evalArgs F args.reverse none σ) with
    | .ok (σ', as) => primCall F σ' p as
    | .error e => .error e
  | .Call (.inr g) args, σ =>
    match reverse' (Yul.evalArgs F args.reverse none σ) with
    | .ok (σ', as) => (match F with
      | 0 => .error .OutOfFuel
      | F' + 1 => call F' as (some g) none σ')
    | .error e => .error e
  | _, _ => .error .OutOfFuel

theorem eval_mres (F : ℕ) (fn : PrimOp ⊕ YulFunctionName) (args : List Ast.Expr) (σ : Yul.State) :
    Yul.eval (F + 1) (.Call fn args) none σ = head' (mres F (.Call fn args) σ) := by
  rcases fn with p | g <;> rw [Yul.eval] <;> simp only [mres] <;>
    rcases Yul.evalArgs F args.reverse none σ with e | ⟨σ', as⟩ <;> simp only [reverse', evalPrimCall]
  all_goals (cases F <;> first | (rw [evalCall] <;> rfl) | (unfold evalCall; rfl) | rfl)

theorem let_mres (F : ℕ) (vars : List Identifier) (fn : PrimOp ⊕ YulFunctionName) (args : List Ast.Expr)
    (σ : Yul.State) :
    Yul.exec (F + 1) (.Let vars (some (.Call fn args))) none σ = multifill' vars (mres F (.Call fn args) σ) := by
  rcases fn with p | g <;> rw [Yul.exec] <;> simp only [mres] <;>
    rcases Yul.evalArgs F args.reverse none σ with e | ⟨σ', as⟩ <;>
    simp only [reverse', execPrimCall, multifill']
  all_goals (cases F <;> rw [execCall] <;> rfl)

theorem stmt_mres (F : ℕ) (fn : PrimOp ⊕ YulFunctionName) (args : List Ast.Expr) (σ : Yul.State) :
    Yul.exec (F + 1) (.ExprStmtCall (.Call fn args)) none σ = multifill' [] (mres F (.Call fn args) σ) := by
  rcases fn with p | g <;> rw [Yul.exec] <;> simp only [mres] <;>
    rcases Yul.evalArgs F args.reverse none σ with e | ⟨σ', as⟩ <;>
    simp only [reverse', execPrimCall, multifill']
  all_goals (cases F <;> rw [execCall] <;> rfl)

/-! ### Stores -/

theorem getElem_ok (x : Identifier) (sh : SharedState .Yul) (st : VarStore) :
    (State.Ok sh st)[x]! = look st x := by
  have := eval_var 0 x sh st
  rw [Yul.eval] at this
  simpa using this

theorem foldr_insert_ok (v : UInt256) (sh : SharedState .Yul) (st : VarStore) :
    ∀ names : List Identifier, names.foldr (fun var s ↦ State.insert var v s) (.Ok sh st) =
      .Ok sh (names.foldr (fun var st ↦ st.insert var v) st)
  | [] => rfl
  | x :: xs => by rw [List.foldr_cons, foldr_insert_ok v sh st xs]; rfl

theorem look_foldr_v (v : UInt256) (st : VarStore) (y : Identifier) :
    ∀ names : List Identifier, look (names.foldr (fun var st ↦ st.insert var v) st) y =
      if y ∈ names then v else look st y
  | [] => by simp
  | x :: xs => by
    rw [List.foldr_cons, look_insert, look_foldr_v v st y xs]
    by_cases h : y = x <;> simp [h]

/-- Our state and EVMYulLean's store agree on the variables. -/
def EnvAg (vs : List Identifier) (st : VarStore) (env : ℕ → Word) : Prop :=
  ∀ i (h : i < vs.length), tw (look st vs[i]) = env i

theorem envag_assign {vs : List Identifier} (hv : vs.Nodup) {xs : List ℕ} (hx : ∀ x ∈ xs, x < vs.length)
    (hnd : xs.Nodup) (ws : List UInt256) {st : VarStore} {s : Evm.State} (h : EnvAg vs st s.env) :
    EnvAg vs (((xs.map (vs.getD · default)).zip ws).foldr (fun p st ↦ st.insert p.1 p.2) st)
      ((xs.zip (ws.map tw)).foldl (fun s (p : ℕ × Word) ↦ s.set p.1 p.2) s).env := by
  intro i hi
  rw [tw_assign hv xs hx ws st s.env i hi (h i hi), env_foldl_set _ _ _ hnd]

theorem mem_names {vs : List Identifier} (hv : vs.Nodup) {xs : List ℕ} (hx : ∀ x ∈ xs, x < vs.length)
    {i : ℕ} (hi : i < vs.length) : vs[i] ∈ xs.map (vs.getD · default) ↔ i ∈ xs := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, hx', e⟩
    rw [getD_names hv (hx x hx') hi] at e
    exact e ▸ hx'
  · intro h; exact ⟨i, h, by rw [getD_lt _ _ _ hi]⟩

theorem envag_zero {vs : List Identifier} (hv : vs.Nodup) {xs : List ℕ} (hx : ∀ x ∈ xs, x < vs.length)
    {st : VarStore} {s : Evm.State} (h : EnvAg vs st s.env) :
    EnvAg vs ((xs.map (vs.getD · default)).foldr (fun var st ↦ st.insert var ⟨0⟩) st)
      (xs.foldl (fun s x ↦ s.set x 0) s).env := by
  intro i hi
  rw [look_foldr_v, env_set0]
  by_cases h1 : i ∈ xs
  · rw [ite_eq_left ((mem_names hv hx hi).mpr h1), ite_eq_left h1]; exact tw_zero
  · rw [ite_eq_right (fun e ↦ h1 ((mem_names hv hx hi).mp e)), ite_eq_right h1]; exact h i hi

theorem lookup_zip_nodup {β : Type} : ∀ (l : List Identifier) (as : List β) (i : ℕ), l.Nodup →
    (h1 : i < l.length) → (h2 : i < as.length) → (l.zip as).lookup l[i] = some as[i]
  | x :: l, a :: as, 0, _, _, _ => by simp
  | x :: l, a :: as, i + 1, hl, h1, h2 => by
    have hne : (l[i]'(by simpa using h1) == x) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro e; exact (List.nodup_cons.mp hl).1 (e ▸ List.getElem_mem _)
    simp only [List.zip_cons_cons, List.lookup_cons, List.getElem_cons_succ, hne]
    exact lookup_zip_nodup l as i (List.nodup_cons.mp hl).2 _ _

theorem look_default (x : Identifier) : look default x = ⟨0⟩ := rfl

/-- A function's variables at its start: the parameters, then zeros. -/
theorem envag_init {vs : List Identifier} (hv : vs.Nodup) {p : ℕ} (hp : p ≤ vs.length) (as : List UInt256)
    (ha : as.length = p) :
    EnvAg vs (((vs.take p).zip as).foldr (fun q st ↦ st.insert q.1 q.2) default)
      (fun i ↦ (as.map tw).getD i 0) := by
  intro i hi
  by_cases hip : i < p
  · have h1 : i < (vs.take p).length := by simp; omega
    have := lookup_zip_nodup (vs.take p) as i (hv.sublist (List.take_sublist _ _)) h1 (by omega)
    rw [List.getElem_take] at this
    show tw (look _ vs[i]) = (as.map tw).getD i 0
    rw [look_foldr, this, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : i < as.length)]
    rfl
  · have : ((vs.take p).zip as).lookup vs[i] = none := by
      rw [List.lookup_eq_none_iff]
      intro q hq
      have hm := (List.of_mem_zip hq).1
      simp only [bne_iff_ne, ne_eq]
      intro e
      rw [← e, List.mem_take_iff_getElem] at hm
      obtain ⟨j, hj, hj'⟩ := hm
      have := (List.Nodup.getElem_inj_iff hv).mp hj'
      omega
    show tw (look _ vs[i]) = (as.map tw).getD i 0
    rw [look_foldr, this, Option.getD_none, look_default, tw_zero, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (by omega : as.length ≤ i)]
    rfl

/-! ### Call expressions -/

def isCall : Evm.Expr → Bool
  | .op _ _ | .call _ _ => true
  | _ => false

theorem eval_trE (fns : List String) (vs : List Identifier) (F : ℕ) (e : Evm.Expr) (he : isCall e = true)
    (σ : Yul.State) : Yul.eval (F + 1) (trE fns vs e) none σ = head' (mres F (trE fns vs e) σ) := by
  match e, he with
  | .op _ _, _ | .call _ _, _ => rw [trE]; exact eval_mres _ _ _ _

theorem let_trE (fns : List String) (vs : List Identifier) (F : ℕ) (vars : List Identifier) (e : Evm.Expr)
    (he : isCall e = true) (σ : Yul.State) :
    Yul.exec (F + 1) (.Let vars (some (trE fns vs e))) none σ = multifill' vars (mres F (trE fns vs e) σ) := by
  match e, he with
  | .op _ _, _ | .call _ _, _ => rw [trE]; exact let_mres _ _ _ _ _

theorem stmt_trE (fns : List String) (vs : List Identifier) (F : ℕ) (e : Evm.Expr) (he : isCall e = true)
    (σ : Yul.State) :
    Yul.exec (F + 1) (.ExprStmtCall (trE fns vs e)) none σ = multifill' [] (mres F (trE fns vs e) σ) := by
  match e, he with
  | .op _ _, _ | .call _ _, _ => rw [trE]; exact stmt_mres _ _ _ _

/-! ### `leave`, on our side -/

section
variable (P : Program) (c : Ctx)

mutual
theorem leave_stmt : ∀ (f : ℕ) (s : Evm.State) (x : Evm.Stmt) (s' : Evm.State),
    Evm.execStmt P c f s x = some (.ok (.leave, s')) → leaveS x = true
  | f, s, .block b, s', h => by rw [Evm.execStmt] at h; rw [leaveS]; exact leave_stmts f s b s' h
  | f, s, .decl xs none, s', h => by rw [Evm.execStmt] at h; cases h
  | f, s, .decl xs (some e), s', h | f, s, .assign xs e, s', h => by
    rw [Evm.execStmt] at h; split at h <;> cases h
  | f, s, .cond e b, s', h => by
    rw [Evm.execStmt] at h
    rw [leaveS]
    split at h
    · split at h
      · cases h
      · exact leave_stmts f _ b s' h
    · cases h
    · cases h
  | f, s, .expr e, s', h => by rw [Evm.execStmt] at h; split at h <;> cases h
  | f, s, .leave, s', h => rfl
  termination_by f s x => (f, sizeOf x)
theorem leave_stmts : ∀ (f : ℕ) (s : Evm.State) (ss : List Evm.Stmt) (s' : Evm.State),
    Evm.execStmts P c f s ss = some (.ok (.leave, s')) → leaveSs ss = true
  | f, s, [], s', h => by rw [Evm.execStmts] at h; cases h
  | f, s, x :: ss, s', h => by
    rw [Evm.execStmts] at h
    rw [leaveSs]
    split at h
    · rename_i s1 _
      simp [leave_stmts f s1 ss s' h]
    · simp [leave_stmt f s x s' h]
  termination_by f s ss => (f, sizeOf ss)
end

end

end leanSphincs.EY
