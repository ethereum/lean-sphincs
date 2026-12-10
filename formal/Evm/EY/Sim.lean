import Evm.EY.Sim1

/-!
# The simulation

EVMYulLean, run on the translated contract, does what our semantics does: expressions, arguments,
calls, statements and blocks, by one induction.
-/

namespace leanSphincs.EY
open EvmYul EvmYul.Yul EvmYul.Yul.Ast leanSphincs.Evm

set_option allowUnsafeReducibility true in
attribute [local reducible] EvmYul.Identifier

section
variable (P : Program) (N : Parse.Names) (c : Ctx)

/-- A call expression's results (any number of values). -/
def ResM (vs : List Identifier) (B : List (Option ℕ)) (st : VarStore) :
    R (List Word × Evm.State) → Except Yul.Exception (Yul.State × List EvmYul.Literal) → Prop
  | .ok (v, s'), res => ∃ sh' ws, res = .ok (.Ok sh' st, ws) ∧ v = ws.map tw ∧ Ag P N c vs B s' sh' st
  | .error out, res => Halts res out

theorem resM_head {vs B st} {r : R (List Word × Evm.State)} {X}
    (hs : ∀ v s', r = .ok (v, s') → ∃ w, v = [w]) (h : ResM P N c vs B st r X) :
    ResE P N c vs B st r (head' X) := by
  rcases r with out | ⟨v, s'⟩
  · obtain ⟨σ', x, hX, ho⟩ := h; rw [hX]; exact ⟨σ', x, rfl, ho⟩
  · obtain ⟨sh', ws, hX, hv, hA⟩ := h
    obtain ⟨w, rfl⟩ := hs _ _ rfl
    rw [hX]
    match ws, hv with
    | [w'], hv => exact ⟨sh', w', rfl, hv, hA⟩

/-- Our result of an assignment, from its expression's. -/
def assignOut (xs : List ℕ) : R (List Word × Evm.State) → R (Flow × Evm.State)
  | .ok (v, s1) => .ok (.normal, (xs.zip v).foldl (fun s (p : ℕ × Word) ↦ s.set p.1 p.2) s1)
  | .error out => .error out

/-- Our result of an expression statement. -/
def exprOut : R (List Word × Evm.State) → R (Flow × Evm.State)
  | .ok (_, s1) => .ok (.normal, s1)
  | .error out => .error out

theorem exec_assign (f : ℕ) (s : Evm.State) (xs : List ℕ) (e : Evm.Expr) :
    Evm.execStmt P c f s (.assign xs e) = (Evm.evalExpr P c f s e).map (assignOut xs) := by
  rw [Evm.execStmt]
  rcases Evm.evalExpr P c f s e with _ | (_ | ⟨_, _⟩) <;> rfl

theorem exec_expr (f : ℕ) (s : Evm.State) (e : Evm.Expr) :
    Evm.execStmt P c f s (.expr e) = (Evm.evalExpr P c f s e).map exprOut := by
  rw [Evm.execStmt]
  rcases Evm.evalExpr P c f s e with _ | (_ | ⟨_, _⟩) <;> rfl

theorem mem_foldl_set : ∀ (l : List (ℕ × Word)) (s : Evm.State),
    (l.foldl (fun s (p : ℕ × Word) ↦ s.set p.1 p.2) s).mem = s.mem
  | [], _ => rfl
  | _ :: l, s => by rw [List.foldl_cons, mem_foldl_set l]; rfl

theorem mem_foldl_set0 : ∀ (xs : List ℕ) (s : Evm.State), (xs.foldl (fun s x ↦ s.set x 0) s).mem = s.mem
  | [], _ => rfl
  | _ :: l, s => by rw [List.foldl_cons, mem_foldl_set0 l]; rfl

theorem needS_decl (f : ℕ) (xs : List ℕ) (e : Evm.Expr) :
    needS P f (.decl xs (some e)) = needS P f (.assign xs e) := by rw [needS, needS]

theorem exec_decl (f : ℕ) (s : Evm.State) (xs : List ℕ) (e : Evm.Expr) :
    Evm.execStmt P c f s (.decl xs (some e)) = Evm.execStmt P c f s (.assign xs e) := by
  rw [Evm.execStmt, Evm.execStmt]

theorem resM_assign {vs : List Identifier} (hv : vs.Nodup) {B : List (Option ℕ)} {xs : List ℕ}
    (hx : ∀ x ∈ xs, x < vs.length) (hnd : xs.Nodup) {st : VarStore} {r : R (List Word × Evm.State)} {X}
    (h : ResM P N c vs B st r X)
    (hB : ∀ v s1, r = .ok (v, s1) → Bd B ((xs.zip v).foldl (fun s (p : ℕ × Word) ↦ s.set p.1 p.2) s1)) :
    ResS P N c vs B (assignOut xs r) (multifill' (xs.map (vs.getD · default)) X) := by
  rcases r with out | ⟨v, s1⟩
  · obtain ⟨σ', x, hX, ho⟩ := h; rw [hX]; exact ⟨σ', x, rfl, ho⟩
  · obtain ⟨sh', ws, hX, rfl, hA⟩ := h
    rw [hX]
    refine ⟨sh', _, by simp [multifill', multifill_ok], hA.1, fun i ↦ by rw [mem_foldl_set]; exact hA.2.1 i,
      envag_assign hv hx hnd ws hA.2.2.1, hB _ _ rfl⟩

theorem resM_expr {vs B st} {r : R (List Word × Evm.State)} {X} (h : ResM P N c vs B st r X) :
    ResS P N c vs B (exprOut r) (multifill' [] X) := by
  rcases r with out | ⟨v, s1⟩
  · obtain ⟨σ', x, hX, ho⟩ := h; rw [hX]; exact ⟨σ', x, rfl, ho⟩
  · obtain ⟨sh', ws, hX, -, hA⟩ := h
    rw [hX]
    exact ⟨sh', st, by simp [multifill', multifill_ok], hA⟩

theorem let_lit (F : ℕ) (name : Identifier) (w : UInt256) (sh : SharedState .Yul) (st : VarStore) :
    Yul.exec (F + 1) (.Let [name] (some (.Lit w))) none (.Ok sh st) =
      multifill' [name] (.ok (.Ok sh st, [w])) := by
  rw [Yul.exec]; simp [multifill', multifill_ok]; rfl

theorem let_var (F : ℕ) (name y : Identifier) (sh : SharedState .Yul) (st : VarStore) :
    Yul.exec (F + 1) (.Let [name] (some (.Var y))) none (.Ok sh st) =
      multifill' [name] (.ok (.Ok sh st, [look st y])) := by
  rw [Yul.exec]; simp [multifill', multifill_ok, getElem_ok]; rfl

theorem ag_env {vs B s s' sh st} (h : Ag P N c vs B s sh st) (sh' : SharedState .Yul) (hg : Good P N c sh')
    (hm : ∀ i, mb sh'.memory i = s'.mem i) (he : s'.env = s.env) : Ag P N c vs B s' sh' st :=
  ⟨hg, hm, fun i hi ↦ by rw [he]; exact h.2.2.1 i hi, fun i k hk ↦ by rw [he]; exact h.2.2.2 i k hk⟩

end

/-! ### The induction -/

section
variable (P : Program) (N : Parse.Names) (c : Ctx) (hz : ZeroesSpec) (hk : KecSpec c) (hwf : wfProg P N = true)
include hz hk hwf

mutual
theorem simM : ∀ (f : ℕ) (e : Evm.Expr) (F : ℕ) (vs : List Identifier) (B : List (Option ℕ)) (s : Evm.State)
    (sh : SharedState .Yul) (st : VarStore) (r : R (List Word × Evm.State)),
    isCall e = true → vs.Nodup → wfE P vs.length B e = true → needE P f e ≤ F + 1 →
    Ag P N c vs B s sh st → Evm.evalExpr P c f s e = some r →
    ResM P N c vs B st r (mres F (trE N.fns vs e) (.Ok sh st))
  | _, .lit _, _, _, _, _, _, _, _, hc, _, _, _, _, _ | _, .var _, _, _, _, _, _, _, _, hc, _, _, _, _, _ => by
    simp [isCall] at hc
  | f, .op o args, F, vs, B, s, sh, st, r, _, hv, hw, hF, hA, h => by
    rw [needE] at hF
    have hwE := hw
    unfold wfE at hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨⟨hl, hes⟩, -⟩ := hw
    have hm := wfEs_mem hes
    have hs : ∀ e ∈ args, sv P e = true := fun e he ↦ (hm e he).2
    rw [trE, mres, trEs_eq, ← List.map_reverse]
    rw [Evm.evalExpr] at h
    have ihA := fun r ↦ simA f args.reverse F vs B s sh st r hv (fun e he ↦ hm e (List.mem_reverse.mp he))
      (by rw [needEs_reverse]; omega) hA
    simp only [List.reverse_reverse] at ihA
    split at h
    · rename_i vals s1 h1
      obtain ⟨sh1, ws, hres, hvals, hA1⟩ := ihA _ h1
      rw [hres]; simp only [reverse']
      obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by rw [needEs_eq] at hF; omega⟩
      have hvals' : vals = ws.reverse.map tw := by rw [hvals, List.map_reverse]
      have hlen : ws.reverse.length = arity o := by
        have := (evalArgs_vals P c f s args vals s1 h1 hs).1
        rw [hvals'] at this; simp at this ⊢; omega
      have ha := wf_addr P c h1 hwE hA.2.2.2 hvals'
      have hp := prim_sim P N c hz hk o s1 sh1 st ws.reverse hA1.1 hA1.2.1 hlen ha F'
      rw [hvals'] at h
      cases h
      split at hp
      · rename_i v s' heq
        rw [heq]
        obtain ⟨sh', lits, hpc, hv', hg', hm', henv⟩ := hp
        rw [hpc]
        exact ⟨sh', lits, rfl, hv', ag_env P N c hA1 sh' hg' hm' henv⟩
      · rename_i out heq
        rw [heq]; exact hp
    · rename_i hr
      rcases r with out | ⟨v, s'⟩
      · obtain ⟨σ', x, hres, ho⟩ := ihA _ h
        rw [hres]; exact ⟨σ', x, rfl, ho⟩
      · exact (hr _ _ h).elim
  | f, .call g args, F, vs, B, s, sh, st, r, _, hv, hw, hF, hA, h => by
    rw [needE] at hF
    unfold wfE at hw
    split at hw
    · rename_i fn hfn
      simp only [Bool.and_eq_true, beq_iff_eq] at hw
      obtain ⟨hl, hes⟩ := hw
      have hm := wfEs_mem hes
      have hs : ∀ e ∈ args, sv P e = true := fun e he ↦ (hm e he).2
      rw [trE, mres, trEs_eq, ← List.map_reverse]
      rw [Evm.evalExpr] at h
      have ihA := fun r ↦ simA f args.reverse F vs B s sh st r hv (fun e he ↦ hm e (List.mem_reverse.mp he))
        (by rw [needEs_reverse]; omega) hA
      simp only [List.reverse_reverse] at ihA
      split at h
      · rename_i vals s1 h1
        obtain ⟨sh1, ws, hres, hvals, hA1⟩ := ihA _ h1
        rw [hres]; simp only [reverse']
        obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by rw [needEs_eq] at hF; omega⟩
        have hvals' : vals = ws.reverse.map tw := by rw [hvals, List.map_reverse]
        have hlen : ws.reverse.length = fn.params := by
          have := (evalArgs_vals P c f s args vals s1 h1 hs).1
          rw [hvals'] at this; simp at this ⊢; omega
        rw [hvals'] at h
        have hc := simC f g fn ws.reverse F' s1 sh1 st r hfn hlen (by omega) hA1.1 hA1.2.1 h
        rcases r with out | ⟨v, s'⟩
        · exact hc
        · obtain ⟨sh', ws2, hcall, hv', hg', hm', henv⟩ := hc
          exact ⟨sh', ws2, hcall, hv', ag_env P N c hA1 sh' hg' hm' henv⟩
      · rename_i hr
        rcases r with out | ⟨v, s'⟩
        · obtain ⟨σ', x, hres, ho⟩ := ihA _ h
          rw [hres]; exact ⟨σ', x, rfl, ho⟩
        · exact (hr _ _ h).elim
    · cases hw
  termination_by f e => (f, 1, sizeOf e, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; rw [sizeOf_reverse]; omega)
theorem simE : ∀ (f : ℕ) (e : Evm.Expr) (F : ℕ) (vs : List Identifier) (B : List (Option ℕ)) (s : Evm.State)
    (sh : SharedState .Yul) (st : VarStore) (r : R (List Word × Evm.State)),
    vs.Nodup → wfE P vs.length B e = true → sv P e = true → needE P f e ≤ F →
    Ag P N c vs B s sh st → Evm.evalExpr P c f s e = some r →
    ResE P N c vs B st r (Yul.eval F (trE N.fns vs e) none (.Ok sh st))
  | f, .lit k, F, vs, B, s, sh, st, r, hv, hw, _, hF, hA, h => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by rw [needE] at hF; omega⟩
    rw [trE, eval_lit]; rw [Evm.evalExpr] at h; cases h
    exact ⟨sh, _, rfl, by rw [tw_ofNat], hA⟩
  | f, .var x, F, vs, B, s, sh, st, r, hv, hw, _, hF, hA, h => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by rw [needE] at hF; omega⟩
    have hx : x < vs.length := by unfold wfE at hw; simpa using hw
    rw [trE, eval_var]; rw [Evm.evalExpr] at h; cases h
    exact ⟨sh, _, rfl, by rw [getD_lt _ _ _ hx, hA.2.2.1 x hx], hA⟩
  | f, .op o args, F, vs, B, s, sh, st, r, hv, hw, hs, hF, hA, h
  | f, .call o args, F, vs, B, s, sh, st, r, hv, hw, hs, hF, hA, h => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by rw [needE] at hF; omega⟩
    rw [eval_trE N.fns vs F _ rfl]
    exact resM_head P N c (fun v s' hr ↦ single_evalExpr P c f s _ hs (hr ▸ h))
      (simM f _ F vs B s sh st r rfl hv hw hF hA h)
  termination_by f e => (f, 1, sizeOf e, 1)
  decreasing_by all_goals (simp_wf; apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega)
theorem simA : ∀ (f : ℕ) (L : List Evm.Expr) (F : ℕ) (vs : List Identifier) (B : List (Option ℕ))
    (s : Evm.State) (sh : SharedState .Yul) (st : VarStore) (r : R (List Word × Evm.State)),
    vs.Nodup → (∀ e ∈ L, wfE P vs.length B e = true ∧ sv P e = true) → needEs P f L ≤ F →
    Ag P N c vs B s sh st → Evm.evalArgs P c f s L.reverse = some r →
    ResA P N c vs B st r (Yul.evalArgs F (L.map (trE N.fns vs)) none (.Ok sh st))
  | f, [], F, vs, B, s, sh, st, r, hv, _, hF, hA, h => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by rw [needEs] at hF; omega⟩
    rw [List.map_nil, Yul.evalArgs]
    rw [List.reverse_nil, Evm.evalArgs] at h; cases h
    exact ⟨sh, [], rfl, rfl, hA⟩
  | f, x :: M, F, vs, B, s, sh, st, r, hv, hw, hF, hA, h => by
    rw [needEs] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [List.map_cons, Yul.evalArgs]
    rw [List.reverse_cons, evalArgs_snoc] at h
    have hx := hw x (by simp)
    have ihE := fun r ↦ simE f x F vs B s sh st r hv hx.1 hx.2 (by omega) hA
    rcases h1 : Evm.evalExpr P c f s x with _ | (out | ⟨v, s1⟩)
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
      obtain ⟨σ', y, he, ho⟩ := ihE _ h1
      rw [he, evalTail]; exact ⟨σ', y, rfl, ho⟩
    · rw [h1] at h
      simp only at h
      obtain ⟨sh1, w, he, rfl, hA1⟩ := ihE _ h1
      rw [he]
      obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
      simp only [evalTail]
      have ihA := fun r ↦ simA f M F vs B s1 sh1 st r hv (fun e he ↦ hw e (by simp [he])) (by omega) hA1
      rcases h2 : Evm.evalArgs P c f s1 M.reverse with _ | (out | ⟨vs', s2⟩)
      · rw [h2] at h; cases h
      · rw [h2] at h; cases h
        obtain ⟨σ', y, he2, ho⟩ := ihA _ h2
        rw [he2]; exact ⟨σ', y, rfl, ho⟩
      · rw [h2] at h; cases h
        obtain ⟨sh2, ws, he2, rfl, hA2⟩ := ihA _ h2
        rw [he2]
        exact ⟨sh2, w :: ws, rfl, by simp, hA2⟩
  termination_by f L => (f, 1, sizeOf L, 2)
  decreasing_by
    all_goals simp_wf
    all_goals (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)
theorem simC : ∀ (f g : ℕ) (fn : Fn) (as : List UInt256) (F : ℕ) (s : Evm.State) (sh : SharedState .Yul)
    (st : VarStore) (r : R (List Word × Evm.State)),
    P.fns[g]? = some fn → as.length = fn.params → needFn P f g ≤ F → Good P N c sh →
    (∀ i, mb sh.memory i = s.mem i) → Evm.callFn P c f s g (as.map tw) = some r →
    ResC P N c s st r (Yul.call F as (some (N.fns.getD g "")) none (.Ok sh st))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by rw [Evm.callFn] at h; cases h
  | f + 1, g, fn, as, F, s, sh, st, r, hfn, hlen, hF, hg, hm, h => by
    rw [needFn, hfn] at hF
    simp only at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    obtain ⟨hw, -⟩ := fn_info P N hwf hfn
    obtain ⟨hnd, hp, -, hpB, hwb, hlp⟩ := wfFn_parts P hw
    rw [Evm.callFn, hfn] at h
    simp only at h
    rcases hb : Evm.execStmts P c f ⟨s.mem, fun i ↦ (as.map tw).getD i 0⟩ fn.body with _ | rb
    · rw [hb] at h; cases h
    · have hr : r = callOut fn s rb := by
        rw [hb] at h; rcases rb with out | ⟨fl, s'⟩ <;> cases h <;> rfl
      subst hr
      have hbd : ∀ i k, (fnB P N g).getD i none = some k → ((as.map tw).getD i 0).toNat ≤ k := by
        intro i k hk
        by_cases hi : i < fn.params
        · rw [hpB i hi] at hk; cases hk
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
          simp
      have hAg : Ag P N c (N.vars.getD g []) (fnB P N g) ⟨s.mem, fun i ↦ (as.map tw).getD i 0⟩ sh
          ((((N.vars.getD g []).take fn.params).zip as).foldr (fun p st ↦ st.insert p.1 p.2) default) :=
        ⟨hg, hm, envag_init hnd hp as hlen, hbd⟩
      have hF' : needSs P f fn.body ≤ F := by omega
      have hrun := simSs f fn.body F (N.vars.getD g []) (fnB P N g) (leaveSs fn.body) _ sh _ rb hnd hwb hF' id hlp
        hAg hb
      exact call_step P N c hwf hfn as F sh st hg s rb hrun
  termination_by f => (f, 0, 0, 0)
  decreasing_by all_goals (simp_wf; apply Prod.Lex.left; omega)
theorem simS : ∀ (f : ℕ) (x : Evm.Stmt) (F : ℕ) (vs : List Identifier) (B : List (Option ℕ)) (pf : Bool)
    (s : Evm.State) (sh : SharedState .Yul) (st : VarStore) (r : R (Flow × Evm.State)),
    vs.Nodup → wfS P vs.length B x = true → needS P f x ≤ F → (leaveS x = true → pf = true) →
    (pf = true → pureS x = true) → Ag P N c vs B s sh st → Evm.execStmt P c f s x = some r →
    ResS P N c vs B r (Yul.exec F (trS N.fns vs x) none (.Ok sh st))
  | f, .block b, F, vs, B, pf, s, sh, st, r, hv, hw, hF, hl, hp, hA, h => by
    rw [needS] at hF; rw [wfS] at hw; rw [leaveS] at hl; rw [pureS] at hp
    rw [Evm.execStmt] at h; rw [trS]
    exact simSs f b F vs B pf s sh st r hv hw (by omega) hl hp hA h
  | f, .decl xs none, F, vs, B, pf, s, sh, st, r, hv, hw, hF, _, _, hA, h => by
    rw [needS] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hB := fun r' (h' : r = .ok r') ↦ bd_stmt P c f s _ r'.1 r'.2 hA.2.2.2 hw (h' ▸ h)
    unfold wfS at hw
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    rw [trS, Option.map_none, Yul.exec]
    rw [Evm.execStmt] at h; cases h
    simp only [foldr_insert_ok]
    exact ⟨sh, _, rfl, hA.1, fun i ↦ by rw [mem_foldl_set0]; exact hA.2.1 i, envag_zero hv hw.2 hA.2.2.1,
      hB _ rfl⟩
  | f, .decl xs (some e), F, vs, B, pf, s, sh, st, r, hv, hw, hF, hl, hp, hA, h => by
    have e1 : trS N.fns vs (.decl xs (some e)) = trS N.fns vs (.assign xs e) := by rw [trS, trS]; rfl
    rw [e1]
    refine simS f (.assign xs e) F vs B pf s sh st r hv (by unfold wfS at hw ⊢; exact hw)
      (by rw [← needS_decl]; exact hF) (by simp [leaveS]) (fun h' ↦ by have := hp h'; simp only [pureS] at this ⊢; simpa using this) hA
      (by rw [← exec_decl]; exact h)
  | f, .assign xs (.lit k), F, vs, B, pf, s, sh, st, r, hv, hw, hF, _, _, hA, h => by
    rw [needS] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hB : ∀ v s1, Evm.evalExpr P c f s (.lit k) = some (.ok (v, s1)) →
        Bd B ((xs.zip v).foldl (fun s (p : ℕ × Word) ↦ s.set p.1 p.2) s1) := fun v s1 he ↦
      bd_stmt P c f s _ .normal _ hA.2.2.2 hw (by rw [exec_assign, he]; rfl)
    unfold wfS at hw
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨hnd, hx⟩, hwe⟩, hrest⟩ := hw
    rw [exec_assign] at h
    obtain ⟨r0, he, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [trS]
    have hB' : ∀ v s1, r0 = .ok (v, s1) → Bd B ((xs.zip v).foldl (fun s (p : ℕ × Word) ↦ s.set p.1 p.2) s1) :=
      fun v s1 hr ↦ hB v s1 (hr ▸ he)
    simp only [Bool.and_eq_true, beq_iff_eq] at hrest
    obtain ⟨⟨_, hlen⟩, _⟩ := hrest
    match xs, hlen, hx, hnd, hB' with
    | [x], _, hx, hnd, hB' =>
      rw [trE, List.map_singleton, let_lit]
      rw [Evm.evalExpr] at he; cases he
      exact resM_assign P N c hv hx hnd ⟨sh, [_], rfl, by simp [tw_ofNat], hA⟩ hB'
  | f, .assign xs (.var y), F, vs, B, pf, s, sh, st, r, hv, hw, hF, _, _, hA, h => by
    rw [needS] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hB : ∀ v s1, Evm.evalExpr P c f s (.var y) = some (.ok (v, s1)) →
        Bd B ((xs.zip v).foldl (fun s (p : ℕ × Word) ↦ s.set p.1 p.2) s1) := fun v s1 he ↦
      bd_stmt P c f s _ .normal _ hA.2.2.2 hw (by rw [exec_assign, he]; rfl)
    unfold wfS at hw
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨hnd, hx⟩, hwe⟩, hrest⟩ := hw
    rw [exec_assign] at h
    obtain ⟨r0, he, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [trS]
    have hB' : ∀ v s1, r0 = .ok (v, s1) → Bd B ((xs.zip v).foldl (fun s (p : ℕ × Word) ↦ s.set p.1 p.2) s1) :=
      fun v s1 hr ↦ hB v s1 (hr ▸ he)
    simp only [Bool.and_eq_true, beq_iff_eq] at hrest
    obtain ⟨⟨_, hlen⟩, _⟩ := hrest
    have hy : y < vs.length := by unfold wfE at hwe; simpa using hwe
    match xs, hlen, hx, hnd, hB' with
    | [x], _, hx, hnd, hB' =>
      rw [trE, List.map_singleton, let_var]
      rw [Evm.evalExpr] at he; cases he
      exact resM_assign P N c hv hx hnd
        ⟨sh, [_], rfl, by rw [List.map_singleton, getD_lt _ _ _ hy, hA.2.2.1 y hy], hA⟩ hB'
  | f, .assign xs (.op o args), F, vs, B, pf, s, sh, st, r, hv, hw, hF, _, _, hA, h
  | f, .assign xs (.call o args), F, vs, B, pf, s, sh, st, r, hv, hw, hF, _, _, hA, h => by
    rw [needS] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hB : ∀ v s1, Evm.evalExpr P c f s _ = some (.ok (v, s1)) →
        Bd B ((xs.zip v).foldl (fun s (p : ℕ × Word) ↦ s.set p.1 p.2) s1) := fun v s1 he ↦
      bd_stmt P c f s _ .normal _ hA.2.2.2 hw (by rw [exec_assign, he]; rfl)
    unfold wfS at hw
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨hnd, hx⟩, hwe⟩, hrest⟩ := hw
    rw [exec_assign] at h
    obtain ⟨r0, he, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [trS]
    have hB' : ∀ v s1, r0 = .ok (v, s1) → Bd B ((xs.zip v).foldl (fun s (p : ℕ × Word) ↦ s.set p.1 p.2) s1) :=
      fun v s1 hr ↦ hB v s1 (hr ▸ he)
    rw [let_trE N.fns vs F _ _ rfl]
    exact resM_assign P N c hv hx (by simpa using hnd)
      (simM f _ F vs B s sh st r0 rfl hv hwe (by omega) hA he) hB'
  | f, .cond e b, F, vs, B, pf, s, sh, st, r, hv, hw, hF, hl, hp, hA, h => by
    rw [needS] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [wfS] at hw; rw [leaveS] at hl; rw [pureS] at hp
    simp only [Bool.and_eq_true] at hw hp
    rw [trS, Yul.exec]
    rw [Evm.execStmt] at h
    split at h
    · rename_i v s1 he
      obtain ⟨sh1, w, hres, rfl, hA1⟩ := simE f e F vs B s sh st _ hv hw.1.1 hw.1.2 (by omega) hA he
      rw [hres]
      simp only [List.headD_cons] at h
      by_cases hw0 : w = ⟨0⟩
      · subst hw0
        simp only [tw_zero, ↓reduceIte] at h; cases h
        simp only [ne_eq, not_true_eq_false, ite_false]
        exact ⟨sh1, st, rfl, hA1⟩
      · have : tw w ≠ 0 := fun e ↦ hw0 (tw_inj (e.trans tw_zero.symm))
        simp only [this, ↓reduceIte] at h
        simp only [ne_eq, hw0, not_false_eq_true, ↓reduceIte]
        exact simSs f b F vs B pf s1 sh1 st r hv hw.2 (by omega) hl (fun h' ↦ (hp h').2) hA1 h
    · rename_i out he
      cases h
      obtain ⟨σ', x, hres, ho⟩ := simE f e F vs B s sh st _ hv hw.1.1 hw.1.2 (by omega) hA he
      rw [hres]; exact ⟨σ', x, rfl, ho⟩
    · cases h
  | f, .expr e, F, vs, B, pf, s, sh, st, r, hv, hw, hF, _, _, hA, h => by
    rw [needS] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    unfold wfS at hw
    simp only [Bool.and_eq_true] at hw
    have hc : isCall e = true := by
      obtain ⟨-, h2⟩ := hw; cases e <;> simp_all [isCall]
    rw [trS, stmt_trE N.fns vs F _ hc]
    rw [exec_expr] at h
    obtain ⟨r0, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact resM_expr P N c (simM f e F vs B s sh st r0 hc hv hw.1 (by omega) hA he)
  | f, .leave, F, vs, B, pf, s, sh, st, r, hv, hw, hF, _, _, hA, h => by
    rw [needS] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [trS, Yul.exec]
    rw [Evm.execStmt] at h; cases h
    exact ⟨sh, st, rfl, hA⟩
  termination_by f x => (f, 1, sizeOf x, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)
theorem simSs : ∀ (f : ℕ) (ss : List Evm.Stmt) (F : ℕ) (vs : List Identifier) (B : List (Option ℕ)) (pf : Bool)
    (s : Evm.State) (sh : SharedState .Yul) (st : VarStore) (r : R (Flow × Evm.State)),
    vs.Nodup → wfSs P vs.length B ss = true → needSs P f ss ≤ F → (leaveSs ss = true → pf = true) →
    (pf = true → pureSs ss = true) → Ag P N c vs B s sh st → Evm.execStmts P c f s ss = some r →
    ResS P N c vs B r (Yul.exec F (.Block (trSs N.fns vs ss)) none (.Ok sh st))
  | f, [], F, vs, B, pf, s, sh, st, r, hv, _, hF, _, _, hA, h => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by rw [needSs] at hF; omega⟩
    rw [trSs, Yul.exec]
    rw [Evm.execStmts] at h; cases h
    exact ⟨sh, st, rfl, hA⟩
  | f, x :: ss, F, vs, B, pf, s, sh, st, r, hv, hw, hF, hl, hp, hA, h => by
    rw [needSs] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [wfSs] at hw; rw [leaveSs] at hl; rw [pureSs] at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hw hl hp
    rw [trSs, Yul.exec]
    rw [Evm.execStmts] at h
    have ihS := fun r ↦ simS f x F vs B pf s sh st r hv hw.1 (by omega) (fun h' ↦ hl (.inl h'))
      (fun h' ↦ (hp h').1) hA
    rcases h1 : Evm.execStmt P c f s x with _ | (out | ⟨fl, s1⟩)
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
      obtain ⟨σ', y, he, ho⟩ := ihS _ h1
      rw [he]; exact ⟨σ', y, rfl, ho⟩
    · cases fl
      · rw [h1] at h
        simp only at h
        obtain ⟨sh1, st1, he, hA1⟩ := ihS _ h1
        rw [he]
        exact simSs f ss F vs B pf s1 sh1 st1 r hv hw.2 (by omega) (fun h' ↦ hl (.inr h'))
          (fun h' ↦ (hp h').2) hA1 h
      · rw [h1] at h; cases h
        obtain ⟨sh1, st1, he, hA1⟩ := ihS _ h1
        rw [he]
        simp only
        have hpf : pf = true := hl (.inl (leave_stmt P c f s x s1 h1))
        rw [cpSs P f vs.length B N.fns vs _ ss F (hp hpf).2 hw.2 (by omega)]
        exact ⟨sh1, st1, rfl, hA1⟩
  termination_by f ss => (f, 1, sizeOf ss, 0)
  decreasing_by
    all_goals simp_wf
    all_goals (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)
end

end

end leanSphincs.EY
