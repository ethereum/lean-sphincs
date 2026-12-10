import Evm.EY.Rel

/-!
# Helpers for the simulation
-/

namespace leanSphincs.EY
open EvmYul EvmYul.Yul EvmYul.Yul.Ast leanSphincs.Evm

section
variable (P : Program) (N : Parse.Names) (c : Ctx)

theorem good_of {sh sh' : SharedState .Yul} (h : Good P N c sh) (he : sh'.executionEnv = sh.executionEnv)
    (ha : sh'.accountMap = sh.accountMap) : Good P N c sh' := by
  unfold Good at *; rw [he, ha]; exact h

/-- One primitive call on arguments that agree. -/
theorem prim_sim (hz : ZeroesSpec) (hk : KecSpec c) (o : Op) (s : Evm.State) (sh : SharedState .Yul)
    (st : VarStore) (ws : List UInt256) (hg : Good P N c sh) (hm : ∀ i, mb sh.memory i = s.mem i)
    (hl : ws.length = arity o) (ha : addrOk o ws) (F : ℕ) :
    match builtin c s o (ws.map tw) with
    | .ok (v, s') => ∃ sh' lits, primCall (F + 1) (.Ok sh st) (toPrim o) ws = .ok (.Ok sh' st, lits) ∧
        v = lits.map tw ∧ Good P N c sh' ∧ (∀ i, mb sh'.memory i = s'.mem i) ∧ s'.env = s.env
    | .error out => Halts (primCall (F + 1) (.Ok sh st) (toPrim o) ws) out := by
  have h := op_sim hz c hk o sh st s ws hm hg.2 hl ha
  rw [primCall_eq]
  split at h
  · rename_i v s' heq
    rw [heq]
    obtain ⟨sh', lit, hs, hv, hm', he, ha', henv⟩ := h
    rw [hs]
    exact ⟨sh', lit.toList, rfl, hv, good_of P N c hg he ha', hm', henv⟩
  · rename_i out heq
    rw [heq]
    obtain ⟨σ', x, hs, ho⟩ := h
    rw [hs]
    exact ⟨σ', x, rfl, ho⟩

/-! ### Single values -/

theorem builtin_single (s : Evm.State) (o : Op) (a : List Word) (ho : results o = 1) {v s'}
    (h : builtin c s o a = .ok (v, s')) : ∃ w, v = [w] := by
  cases o <;> simp [results] at ho <;> simp only [builtin, Except.ok.injEq, Prod.mk.injEq] at h <;>
    exact ⟨_, h.1.symm⟩

theorem single_evalExpr (f : ℕ) (s : Evm.State) (e : Evm.Expr) (hs : sv P e = true) {v s'}
    (h : Evm.evalExpr P c f s e = some (.ok (v, s'))) : ∃ w, v = [w] := by
  match e, hs, h with
  | .lit _, _, h | .var _, _, h => rw [Evm.evalExpr] at h; cases h; exact ⟨_, rfl⟩
  | .op o args, hs, h =>
    rw [Evm.evalExpr] at h
    split at h
    · exact builtin_single c _ o _ (by simpa [sv] using hs) (Option.some.inj h)
    · rename_i hr; exact (hr _ _ h).elim
  | .call g args, hs, h =>
    rw [Evm.evalExpr] at h
    split at h
    · rename_i vs s1 _
      cases f with
      | zero => rw [Evm.callFn] at h; cases h
      | succ f =>
        rw [Evm.callFn] at h
        simp only [sv] at hs
        split at h
        · cases h
        · rename_i fn hfn
          rw [hfn] at hs
          split at h
          · cases h
            simp only [Option.map_some, Option.some.injEq, beq_iff_eq] at hs
            match fn.rets, hs with
            | [r], _ => exact ⟨_, rfl⟩
          · cases h
          · cases h
    · rename_i hr; exact (hr _ _ h).elim

/-! ### Argument values -/

theorem evalArgs_vals (f : ℕ) (s : Evm.State) : ∀ (args : List Evm.Expr) (vals : List Word) (s' : Evm.State),
    Evm.evalArgs P c f s args = some (.ok (vals, s')) → (∀ e ∈ args, sv P e = true) →
      vals.length = args.length ∧ ∀ i (hi : i < args.length), isPv args[i] = true → vals[i]? = some (pv s.env args[i])
  | [], vals, s', h, _ => by rw [Evm.evalArgs] at h; cases h; simp
  | e :: es, vals, s', h, hs => by
    rw [Evm.evalArgs] at h
    split at h
    · rename_i vs s1 h1
      split at h
      · rename_i v s2 h2
        cases h
        obtain ⟨w, rfl⟩ := single_evalExpr P c f s1 e (hs e (by simp)) h2
        obtain ⟨hl, hp⟩ := evalArgs_vals f s es vs s1 h1 (fun x hx ↦ hs x (by simp [hx]))
        refine ⟨by simp [hl], ?_⟩
        have henv := env_evalArgs P c f s es vs s1 h1
        intro i hi hpi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hpi ⊢
          rw [eval_pv P c f s1 e hpi] at h2
          simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq, List.cons.injEq] at h2
          rw [← h2.1.1, henv]; rfl
        | succ i =>
          simp only [List.getElem_cons_succ] at hpi ⊢
          exact hp i (by simpa using hi) hpi
      · rename_i hr; exact (hr _ _ h).elim
    · rename_i hr; exact (hr _ _ h).elim

/-- The bound of an argument bounds its value. -/
theorem arg_bound {f : ℕ} {s : Evm.State} {args : List Evm.Expr} {vals : List Word} {s' : Evm.State}
    (h : Evm.evalArgs P c f s args = some (.ok (vals, s'))) (hs : ∀ e ∈ args, sv P e = true)
    {B : List (Option ℕ)} (hB : ∀ i k, B.getD i none = some k → (s.env i).toNat ≤ k)
    {ws : List UInt256} (hw : vals = ws.map tw) (i : ℕ) (hi : i < args.length) {k : ℕ}
    (hk : bnd B args[i] = some k) : ∃ hi' : i < ws.length, ws[i].toNat ≤ k := by
  obtain ⟨hl, hp⟩ := evalArgs_vals P c f s args vals s' h hs
  obtain ⟨hpv, hle⟩ := bnd_sound B s.env hB _ k hk
  have := hp i hi hpv
  have hi' : i < ws.length := by rw [hw] at hl; simp at hl; omega
  refine ⟨hi', ?_⟩
  rw [hw, List.getElem?_map, List.getElem?_eq_getElem hi'] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [← tw_toNat, this]; exact hle

end

end leanSphincs.EY
