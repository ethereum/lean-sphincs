import Evm.Proof.Exec

/-!
# Partial evaluation on a known digit

`chain(d, v)` branches on `lt(d, C)` for multiples `C` of `2^252`: on the top nibble `k` of `d`. Given
`k`, `pe` resolves those branches, flattens the taken ones and cuts after `leave`; what is left is
straight-line code. `pe_sound`: it runs as the original. With `pe` computed by the kernel the code of
each digit is read off the contract, never written by hand.
-/

namespace leanSphincs.Evm

/-- A literal or a variable. -/
def Expr.isAtom : Expr → Bool
  | .lit _ | .var _ => true
  | _ => false

/-- A statement `pe` keeps and runs past: a builtin on atoms, assigned to variables other than `d`
(slot 0). -/
def Stmt.simple : Stmt → Bool
  | .expr (.op _ as) => as.all Expr.isAtom
  | .assign xs (.op _ as) => !xs.contains 0 && as.all Expr.isAtom
  | _ => false

def Stmt.isLeave : Stmt → Bool
  | .leave => true
  | _ => false

/-- The resolved comparison: `lt(d, C)` with `C` a multiple of `2^252` below `2^256`. -/
def Stmt.digitTest : Stmt → Option (ℕ × List Stmt)
  | .cond (.op .lt [.var 0, .lit C]) b =>
    if C % 2 ^ 252 = 0 ∧ C < 2 ^ 256 then some (C / 2 ^ 252, b) else none
  | _ => none

/-- `l` for a `d` with top nibble `k`. -/
def pe (k : ℕ) : ℕ → List Stmt → List Stmt
  | 0, l => l
  | _, [] => []
  | n + 1, st :: r =>
    match st.digitTest with
    | some (m, b) => if k < m then pe k n (b ++ r) else pe k n r
    | none => if st.isLeave then [.leave] else if st.simple then st :: pe k n r else st :: r

/-! ### Running it -/

def Expr.atomVal (s : State) : Expr → Word
  | .lit n => BitVec.ofNat 256 n
  | .var x => s.env x
  | _ => 0

theorem evalArgs_atoms (P : Program) (c : Ctx) (fuel : ℕ) (s : State) :
    ∀ as : List Expr, as.all Expr.isAtom →
      evalArgs P c fuel s as = some (.ok (as.map (Expr.atomVal s), s))
  | [], _ => by simp [evalArgs]
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [evalArgs, evalArgs_atoms P c fuel s as h.2]
    cases a <;> simp_all [Expr.isAtom, evalExpr, Expr.atomVal]

theorem builtin_env (c : Ctx) (s : State) (o : Op) (a : List Word) (ws : List Word) (s' : State)
    (h : builtin c s o a = .ok (ws, s')) : s'.env = s.env := by
  cases o <;> simp [builtin] at h <;> (obtain ⟨-, rfl⟩ := h; rfl)

theorem foldl_set_env (xs : List (ℕ × Word)) (s : State) (h : ∀ p ∈ xs, p.1 ≠ 0) :
    (xs.foldl (fun s (x, v) ↦ s.set x v) s).env 0 = s.env 0 := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldl_cons]
    rw [ih _ fun q hq ↦ h q (List.mem_cons_of_mem _ hq)]
    simp [State.set, Ne.symm (h p (List.mem_cons_self ..))]

/-- A simple statement ends normally, or with `return`, and keeps `d`. -/
theorem simple_run (P : Program) (c : Ctx) (fuel : ℕ) (s : State) (st : Stmt) (h : st.simple) :
    (∃ s', execStmt P c fuel s st = some (.ok (.normal, s')) ∧ s'.env 0 = s.env 0) ∨
      ∃ out, execStmt P c fuel s st = some (.error out) := by
  match st, h with
  | .expr (.op o as), h =>
    simp only [Stmt.simple] at h
    rw [execStmt, evalExpr, evalArgs_atoms P c fuel s as h]
    rcases hb : builtin c s o (as.map (Expr.atomVal s)) with out | ⟨ws, s'⟩
    · exact .inr ⟨out, by simp [hb]⟩
    · exact .inl ⟨s', by simp [hb], by rw [builtin_env c s o _ ws s' hb]⟩
  | .assign xs (.op o as), h =>
    simp only [Stmt.simple, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [execStmt, evalExpr, evalArgs_atoms P c fuel s as h.2]
    rcases hb : builtin c s o (as.map (Expr.atomVal s)) with out | ⟨ws, s'⟩
    · exact .inr ⟨out, by simp [hb]⟩
    · refine .inl ⟨(xs.zip ws).foldl (fun s (x, v) ↦ s.set x v) s', by simp [hb], ?_⟩
      rw [foldl_set_env, builtin_env c s o _ ws s' hb]
      intro p hp h0
      have := (List.of_mem_zip hp).1
      rw [h0] at this
      simp [this] at h

/-- A call keeps the caller's variables. -/
theorem callFn_env {P : Program} {c : Ctx} {fuel : ℕ} {s : State} {f : ℕ} {vs ws : List Word} {s' : State}
    (h : callFn P c fuel s f vs = some (.ok (ws, s'))) : s'.env = s.env := by
  rcases fuel with _ | fuel
  · simp [callFn] at h
  · rw [callFn] at h
    split at h
    · simp at h
    · split at h <;> simp at h
      obtain ⟨-, rfl⟩ := h; rfl

theorem execStmts_append (P : Program) (c : Ctx) (fuel : ℕ) (s : State) (l r : List Stmt) :
    execStmts P c fuel s (l ++ r) =
      match execStmts P c fuel s l with
      | some (.ok (.normal, s')) => execStmts P c fuel s' r
      | x => x := by
  induction l generalizing s with
  | nil => simp [execStmts]
  | cons st l ih =>
    rw [List.cons_append, execStmts, execStmts]
    rcases execStmt P c fuel s st with _ | _ | ⟨_ | _, _⟩ <;> simp [ih]

theorem digitTest_run (P : Program) (c : Ctx) (fuel : ℕ) (s : State) {st : Stmt} {m : ℕ} {b : List Stmt}
    (h : st.digitTest = some (m, b)) :
    execStmt P c fuel s st =
      if (s.env 0).toNat / 2 ^ 252 < m then execStmts P c fuel s b else some (.ok (.normal, s)) := by
  match st, h with
  | .cond (.op .lt [.var 0, .lit C]) b', h =>
    simp only [Stmt.digitTest] at h
    split_ifs at h with hC
    obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hC.1
    simp [execStmt, evalExpr, evalArgs, builtin]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem pe_sound (P : Program) (c : Ctx) (fuel k : ℕ) :
    ∀ (n : ℕ) (s : State) (l : List Stmt), (s.env 0).toNat / 2 ^ 252 = k →
      execStmts P c fuel s (pe k n l) = execStmts P c fuel s l
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | n + 1, s, st :: r, hk => by
    rw [pe]
    rcases ht : st.digitTest with _ | ⟨m, b⟩
    · simp only
      split_ifs with hl hs
      · cases st <;> simp [Stmt.isLeave] at hl
        simp [execStmts, execStmt]
      · rw [execStmts, execStmts]
        rcases simple_run P c fuel s _ hs with ⟨s', h1, h2⟩ | ⟨out, h1⟩
        · rw [h1]; exact pe_sound P c fuel k n s' r (h2 ▸ hk)
        · rw [h1]
      · rfl
    · simp only
      rw [execStmts, digitTest_run P c fuel s ht, hk]
      split_ifs
      · rw [pe_sound P c fuel k n s _ hk, execStmts_append]
        generalize execStmts P c fuel s b = x
        rcases x with _ | _ | ⟨_ | _, _⟩ <;> rfl
      · rw [pe_sound P c fuel k n s _ hk]

end leanSphincs.Evm
