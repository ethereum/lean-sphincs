import Evm.EY.Op

/-!
# Small facts for the simulation

EVMYulLean's variable store against our slots; our semantics' environment; argument order.
-/

namespace leanSphincs.EY
open EvmYul EvmYul.Yul EvmYul.Yul.Ast leanSphincs.Evm

/-! ### EVMYulLean's store -/

/-- A variable's value in a store, `0` when absent (what the interpreter reads). -/
def look (st : VarStore) (x : Identifier) : UInt256 := (st.lookup x).getD ⟨0⟩

theorem default_u : (default : UInt256) = ⟨0⟩ := rfl

theorem eval_var (F : ℕ) (x : Identifier) (sh : SharedState .Yul) (st : VarStore) :
    eval (F + 1) (.Var x) none (.Ok sh st) = .ok (.Ok sh st, look st x) := by
  rw [eval]
  simp only [GetElem?.getElem!, decidableGetElem?]
  split_ifs with h
  · simp [GetElem.getElem, State.lookup!, State.store, Option.get!_eq_getD, default_u, look]
  · have : st.lookup x = none := Finmap.lookup_eq_none.mpr h
    simp [this, outOfBounds, panicCore, default_u, look]

theorem eval_lit (F : ℕ) (v : UInt256) (σ : Yul.State) : eval (F + 1) (.Lit v) none σ = .ok (σ, v) := by
  rw [eval]

theorem lookup!_ok (x : Identifier) (sh : SharedState .Yul) (st : VarStore) :
    State.lookup! x (.Ok sh st) = look st x := by
  simp [State.lookup!, look, Option.get!_eq_getD, default_u]

theorem lookup!_leave (x : Identifier) (sh : SharedState .Yul) (st : VarStore) :
    State.lookup! x (.Checkpoint (.Leave sh st)) = look st x := by
  simp [State.lookup!, look, Option.get!_eq_getD, default_u]

theorem look_insert (st : VarStore) (x y : Identifier) (v : UInt256) :
    look (st.insert x v) y = if y = x then v else look st y := by
  unfold look
  split_ifs with h
  · subst h; simp
  · rw [Finmap.lookup_insert_of_ne _ h]

theorem multifill_ok (xs : List Identifier) (vals : List UInt256) (sh : SharedState .Yul) (st : VarStore) :
    State.multifill xs vals (.Ok sh st) = .Ok sh ((xs.zip vals).foldr (fun p st ↦ st.insert p.1 p.2) st) := by
  unfold State.multifill
  simp only []
  generalize xs.zip vals = l
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.foldr_cons, ih]; rfl

theorem look_foldr (l : List (Identifier × UInt256)) (st : VarStore) (y : Identifier) :
    look (l.foldr (fun p st ↦ st.insert p.1 p.2) st) y = (l.lookup y).getD (look st y) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x, v⟩ := p
    simp only [List.foldr_cons, look_insert, ih, List.lookup_cons]
    by_cases h : y = x
    · subst h; simp
    · have : (y == x) = false := by simpa using h
      simp [this, h]

/-! ### Our environment -/

theorem env_foldl_set (xs : List ℕ) (vals : List Word) (s : Evm.State) (hx : xs.Nodup) (y : ℕ) :
    ((xs.zip vals).foldl (fun s (p : ℕ × Word) ↦ s.set p.1 p.2) s).env y =
      ((xs.zip vals).lookup y).getD (s.env y) := by
  induction xs generalizing vals s with
  | nil => rfl
  | cons x xs ih =>
    cases vals with
    | nil => rfl
    | cons v vals =>
      simp only [List.zip_cons_cons, List.foldl_cons, List.lookup_cons]
      rw [ih vals _ (List.nodup_cons.mp hx).2]
      by_cases h : y = x
      · subst h
        have : (xs.zip vals).lookup y = none := by
          rw [List.lookup_eq_none_iff]
          intro p hp
          have h1 : p.1 ∈ xs := (List.of_mem_zip hp).1
          have h2 : y ∉ xs := (List.nodup_cons.mp hx).1
          have : y ≠ p.1 := fun e ↦ h2 (e ▸ h1)
          simpa using this
        simp [this, Evm.State.set]
      · have : (y == x) = false := by simpa using h
        simp [this, Evm.State.set, h]

/-! ### Names and slots -/

theorem getD_lt {α} (l : List α) (x : ℕ) (d : α) (hx : x < l.length) : l.getD x d = l[x] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]; rfl

theorem getD_names {vs : List Identifier} (hv : vs.Nodup) {x i : ℕ} (hx : x < vs.length) (hi : i < vs.length) :
    vs.getD x default = vs[i] ↔ x = i := by
  rw [getD_lt _ _ _ hx]
  exact ⟨fun h ↦ (List.Nodup.getElem_inj_iff hv).mp h, fun h ↦ h ▸ rfl⟩

/-- An assignment of names, against the assignment of their slots. -/
theorem tw_assign {vs : List Identifier} (hv : vs.Nodup) (xs : List ℕ) (hx : ∀ x ∈ xs, x < vs.length)
    (ws : List UInt256) (st : VarStore) (env : ℕ → Word) (i : ℕ) (hi : i < vs.length)
    (h : tw (look st vs[i]) = env i) :
    tw (look ((xs.map (vs.getD · default)).zip ws |>.foldr (fun p st ↦ st.insert p.1 p.2) st) vs[i]) =
      ((xs.zip (ws.map tw)).lookup i).getD (env i) := by
  rw [look_foldr]
  induction xs generalizing ws with
  | nil => simpa using h
  | cons x xs ih =>
    cases ws with
    | nil => simpa using h
    | cons w ws =>
      simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
      by_cases hxi : x = i
      · subst hxi
        rw [getD_lt _ _ _ hi]
        simp
      · have h2 : (i == x) = false := by simpa using Ne.symm hxi
        simp only [h2]
        split
        · rename_i heq
          exact absurd ((getD_names hv (hx x (by simp)) hi).mp (beq_iff_eq.mp heq).symm) hxi
        · exact ih (fun y hy ↦ hx y (by simp [hy])) ws

/-! ### Our semantics: expressions keep the variables -/

theorem builtin_env (c : Ctx) (s : Evm.State) (o : Op) (a : List Word) {v : List Word} {s' : Evm.State}
    (h : builtin c s o a = .ok (v, s')) : s'.env = s.env := by
  cases o <;> simp only [builtin, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨-, rfl⟩ := h <;> rfl

mutual
theorem env_evalExpr (P : Program) (c : Ctx) : ∀ (f : ℕ) (s : Evm.State) (e : Evm.Expr) (v s'),
    Evm.evalExpr P c f s e = some (.ok (v, s')) → s'.env = s.env
  | f, s, .lit _, v, s', h | f, s, .var _, v, s', h => by
    rw [Evm.evalExpr] at h; cases h; rfl
  | f, s, .op o args, v, s', h => by
    rw [Evm.evalExpr] at h
    split at h
    · rename_i vs s1 h1
      rw [builtin_env c _ _ _ (Option.some.inj h), env_evalArgs P c f s args vs s1 h1]
    · rename_i r hr; exact (hr _ _ h).elim
  | f, s, .call g args, v, s', h => by
    rw [Evm.evalExpr] at h
    split at h
    · rename_i vs s1 h1
      rw [env_callFn P c f s1 g vs v s' h, env_evalArgs P c f s args vs s1 h1]
    · rename_i r hr; exact (hr _ _ h).elim
  termination_by f _ e => (f, 1, sizeOf e)
theorem env_evalArgs (P : Program) (c : Ctx) : ∀ (f : ℕ) (s : Evm.State) (es : List Evm.Expr) (v s'),
    Evm.evalArgs P c f s es = some (.ok (v, s')) → s'.env = s.env
  | f, s, [], v, s', h => by rw [Evm.evalArgs] at h; cases h; rfl
  | f, s, e :: es, v, s', h => by
    rw [Evm.evalArgs] at h
    split at h
    · rename_i vs s1 h1
      split at h
      · rename_i v2 s2 h2
        cases h
        rw [env_evalExpr P c f s1 e v2 s' h2, env_evalArgs P c f s es vs s1 h1]
      · rename_i r hr; exact (hr _ _ h).elim
    · rename_i r hr; exact (hr _ _ h).elim
  termination_by f _ es => (f, 1, sizeOf es)
theorem env_callFn (P : Program) (c : Ctx) : ∀ (f : ℕ) (s : Evm.State) (g : ℕ) (vs v s'),
    Evm.callFn P c f s g vs = some (.ok (v, s')) → s'.env = s.env
  | 0, s, g, vs, v, s', h => by rw [Evm.callFn] at h; cases h
  | f + 1, s, g, vs, v, s', h => by
    rw [Evm.callFn] at h
    split at h
    · cases h
    · split at h
      · cases h; rfl
      · cases h
      · cases h
  termination_by f => (f, 0, 0)
end

/-- Our arguments, the last one first. -/
theorem evalArgs_snoc (P : Program) (c : Ctx) (f : ℕ) (x : Evm.Expr) :
    ∀ (M : List Evm.Expr) (s : Evm.State), Evm.evalArgs P c f s (M ++ [x]) =
      match Evm.evalExpr P c f s x with
      | some (.ok (v, s1)) =>
        match Evm.evalArgs P c f s1 M with
        | some (.ok (vs, s2)) => some (.ok (vs ++ v, s2))
        | r => r
      | r => r
  | [], s => by
    rw [List.nil_append, Evm.evalArgs, Evm.evalArgs]
    rcases h : Evm.evalExpr P c f s x with _ | (_ | ⟨v, s1⟩) <;> simp [Evm.evalArgs, h]
  | m :: M, s => by
    rw [List.cons_append, Evm.evalArgs, evalArgs_snoc P c f x M s]
    rcases h1 : Evm.evalExpr P c f s x with _ | (_ | ⟨v, s1⟩)
    · rfl
    · rfl
    · simp only [Evm.evalArgs]
      rcases h2 : Evm.evalArgs P c f s1 M with _ | (_ | ⟨vs, s2⟩)
      · rfl
      · rfl
      · simp only []
        rcases h3 : Evm.evalExpr P c f s2 m with _ | (_ | ⟨w, s3⟩) <;> simp

end leanSphincs.EY
