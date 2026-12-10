import Evm.EY.Sim0

/-!
# Calling a function of the contract

What the well-formedness check says about each function, and one call step: from the run of its body
to the call's result.
-/

namespace leanSphincs.EY
open EvmYul EvmYul.Yul EvmYul.Yul.Ast leanSphincs.Evm

set_option allowUnsafeReducibility true in
attribute [local reducible] EvmYul.Identifier

section
variable (P : Program) (N : Parse.Names) (c : Ctx)

theorem initcall_ok (ps : List Identifier) (as : List EvmYul.Literal) (sh : SharedState .Yul) (st : VarStore) :
    State.mkOk (State.initcall ps as (.Ok sh st)) =
      .Ok sh ((ps.zip as).foldr (fun p st ↦ st.insert p.1 p.2) default) := by
  show State.mkOk (State.multifill ps as (.Ok sh default)) = _
  rw [multifill_ok]; rfl

/-- What the check says about function `g`. -/
theorem fn_info (hwf : wfProg P N = true) {g : ℕ} {fn : Fn} (hfn : P.fns[g]? = some fn) :
    wfFn P (N.vars.getD g []) (fnB P N g) fn = true ∧
      (trProg P N).functions.lookup (N.fns.getD g "") = some (trFn N.fns (N.vars.getD g []) fn) := by
  unfold wfProg at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hwf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hwf
  have hg : g < P.fns.length := by
    rcases Nat.lt_or_ge g P.fns.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hfn; cases hfn
  have hfg : P.fns[g] = fn := by rw [List.getElem?_eq_getElem hg] at hfn; exact Option.some.inj hfn
  have hvg : g < N.vars.length := by omega
  have := h4 g hg
  rw [List.getElem?_eq_getElem hg, List.getElem?_eq_getElem hvg] at this
  simp only at this
  refine ⟨?_, ?_⟩
  · rw [getD_lt _ _ _ hvg, ← hfg]; exact this
  · show (trFns N.fns N.fns N.vars P.fns).lookup (N.fns.getD g "") = _
    rw [trFns_lookup N.fns N.fns N.vars P.fns (by simpa using h3) h1 h2 g hg, hfg]

/-- The facts a call needs from `wfFn`. -/
theorem wfFn_parts {vs : List String} {B : List (Option ℕ)} {fn : Fn} (h : wfFn P vs B fn = true) :
    vs.Nodup ∧ fn.params ≤ vs.length ∧ (∀ r ∈ fn.rets, r < vs.length) ∧
      (∀ x < fn.params, B.getD x none = none) ∧ wfSs P vs.length B fn.body = true ∧
      (leaveSs fn.body = true → pureSs fn.body = true) := by
  unfold wfFn at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun hl ↦ ?_⟩
  rcases h6 with h6 | h6
  · rw [hl] at h6; cases h6
  · exact h6

/-- Our call's result, from its body's. -/
def callOut (fn : Fn) (s : Evm.State) : R (Flow × Evm.State) → R (List Word × Evm.State)
  | .ok (_, s') => .ok (fn.rets.map s'.env, { s with mem := s'.mem })
  | .error out => .error out

/-- One call: the body ran (with `ResS`), so the call returns accordingly. -/
theorem call_step (hwf : wfProg P N = true) {g : ℕ} {fn : Fn} (hfn : P.fns[g]? = some fn)
    (as : List UInt256) (F : ℕ) (sh : SharedState .Yul) (st : VarStore) (hg : Good P N c sh) (s : Evm.State)
    (rb : R (Flow × Evm.State))
    (hb : ResS P N c (N.vars.getD g []) (fnB P N g) rb
      (Yul.exec F (.Block (trSs N.fns (N.vars.getD g []) fn.body)) none
        (.Ok sh ((((N.vars.getD g []).take fn.params).zip as).foldr (fun p st ↦ st.insert p.1 p.2) default)))) :
    ResC P N c s st (callOut fn s rb) (Yul.call (F + 1) as (some (N.fns.getD g "")) none (.Ok sh st)) := by
  obtain ⟨hw, hl⟩ := fn_info P N hwf hfn
  obtain ⟨-, -, hrets, -⟩ := wfFn_parts P hw
  obtain ⟨⟨acc, hacc, hcode⟩, hcd⟩ := hg
  rw [Yul.call]
  have e1 : (State.Ok sh st).executionEnv = sh.executionEnv := rfl
  have e2 : (State.Ok sh st).sharedState = sh := rfl
  simp only [e1, e2, hacc]
  simp only [Option.getD_none, hcode, hl, trFn, initcall_ok, FunctionDefinition.body, FunctionDefinition.params,
    FunctionDefinition.rets]
  rcases rb with out | ⟨fl, s'⟩
  · obtain ⟨σ', x, he, ho⟩ := hb
    split
    · rename_i e heq
      have := he.symm.trans heq; cases this
      exact ⟨σ', x, rfl, ho⟩
    · rename_i s₂ heq
      have := he.symm.trans heq; cases this
  · have key : ∀ st' : VarStore, EnvAg (N.vars.getD g []) st' s'.env →
        List.map tw (List.map (fun x ↦ look st' x) (fn.rets.map ((N.vars.getD g []).getD · default))) =
          fn.rets.map s'.env := by
      intro st' hA
      have : ∀ rs : List ℕ, (∀ r ∈ rs, r < (N.vars.getD g []).length) →
          List.map tw (List.map (fun x ↦ look st' x) (rs.map ((N.vars.getD g []).getD · default))) =
            rs.map s'.env := by
        intro rs
        induction rs with
        | nil => intro _; rfl
        | cons r rs ih =>
          intro hr
          simp only [List.map_cons]
          rw [ih (fun x hx ↦ hr x (by simp [hx])), getD_lt _ _ _ (hr r (by simp))]
          congr 1
          exact hA r (hr r (by simp))
      exact this fn.rets hrets
    cases fl
    · obtain ⟨sh', st', he, hA⟩ := hb
      split
      · rename_i e heq; have := he.symm.trans heq; cases this
      · rename_i s₂ heq
        have := he.symm.trans heq; cases this
        refine ⟨sh', _, rfl, ?_, ⟨hA.1.1, hA.1.2⟩, hA.2.1, rfl⟩
        simp only [lookup!_ok]
        exact (key st' hA.2.2.1).symm
    · obtain ⟨sh', st', he, hA⟩ := hb
      split
      · rename_i e heq; have := he.symm.trans heq; cases this
      · rename_i s₂ heq
        have := he.symm.trans heq; cases this
        refine ⟨sh', _, rfl, ?_, ⟨hA.1.1, hA.1.2⟩, hA.2.1, rfl⟩
        simp only [lookup!_leave]
        exact (key st' hA.2.2.1).symm

end

end leanSphincs.EY
