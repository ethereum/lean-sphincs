import Evm.EY.Help

/-!
# Bounds and addresses, on our side

The bounds the check inferred hold in every state, and they make every memory address small.
-/

namespace leanSphincs.EY
open EvmYul leanSphincs.Evm

section
variable (P : Program) (c : Ctx)

/-- The variables keep their bounds. -/
def Bd (B : List (Option ℕ)) (s : Evm.State) : Prop := ∀ i k, B.getD i none = some k → (s.env i).toNat ≤ k

theorem any_some {o : Option ℕ} {p : ℕ → Bool} (h : o.any p = true) : ∃ k, o = some k ∧ p k = true := by
  cases o with
  | none => simp at h
  | some k => exact ⟨k, rfl, h⟩

/-- A well-formed operation's addresses are small. -/
theorem wf_addr {n : ℕ} {B : List (Option ℕ)} {f : ℕ} {s : Evm.State} {o : Op} {args : List Evm.Expr}
    {vals : List Word} {s' : Evm.State} {ws : List UInt256}
    (h : Evm.evalArgs P c f s args = some (.ok (vals, s'))) (hw : wfE P n B (.op o args) = true)
    (hB : Bd B s) (hv : vals = ws.map tw) : addrOk o ws := by
  unfold wfE at hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨hl, hes⟩, ha⟩ := hw
  have hs : ∀ e ∈ args, sv P e = true := fun e he ↦ (wfEs_mem hes e he).2
  have hlen : ws.length = args.length := by
    have := (evalArgs_vals P c f s args vals s' h hs).1
    rw [hv, List.length_map] at this; exact this
  have bd := arg_bound P c h hs hB hv
  cases o <;> try exact trivial
  · -- keccak256
    match args, ws, hl, hlen, ha, bd with
    | [_, l], [_, w], _, _, ha, bd =>
      obtain ⟨k, hk, hsm⟩ := any_some ha
      obtain ⟨_, hle⟩ := bd 1 (by simp) hk
      simp only [small, decide_eq_true_eq] at hsm
      show w.toNat < 2 ^ 32
      simp at hle; omega
  · -- mstore
    match args, ws, hl, hlen, ha, bd with
    | [a, _], [w, _], _, _, ha, bd =>
      obtain ⟨k, hk, hsm⟩ := any_some ha
      obtain ⟨_, hle⟩ := bd 0 (by simp) hk
      simp only [small, decide_eq_true_eq] at hsm
      show w.toNat + 32 < 2 ^ 32
      simp at hle; omega
  · -- calldatacopy
    match args, ws, hl, hlen, ha, bd with
    | [d, _, l], [wd, _, wl], _, _, ha, bd =>
      simp only at ha
      split at ha
      · rename_i kd kl hd hl'
        obtain ⟨_, h1⟩ := bd 0 (by simp) hd
        obtain ⟨_, h2⟩ := bd 2 (by simp) hl'
        simp only [small, decide_eq_true_eq] at ha
        show wd.toNat + wl.toNat < 2 ^ 32
        simp at h1 h2; omega
      · simp at ha
  · -- ret
    match args, ws, hl, hlen, ha, bd with
    | [_, l], [_, w], _, _, ha, bd =>
      obtain ⟨k, hk, hsm⟩ := any_some ha
      obtain ⟨_, hle⟩ := bd 1 (by simp) hk
      simp only [small, decide_eq_true_eq] at hsm
      show w.toNat < 2 ^ 32
      simp at hle; omega

/-! ### The bounds stay -/

theorem env_set0 (i : ℕ) : ∀ (xs : List ℕ) (s : Evm.State),
    (xs.foldl (fun s x ↦ s.set x 0) s).env i = if i ∈ xs then 0 else s.env i
  | [], s => by simp
  | x :: xs, s => by
    rw [List.foldl_cons, env_set0 i xs]
    by_cases h : i ∈ xs
    · simp [h]
    · by_cases hx : i = x <;> simp [h, hx, Evm.State.set]

theorem mem_of_lookup {i : ℕ} {v : Word} : ∀ {xs : List ℕ} {vs : List Word},
    (xs.zip vs).lookup i = some v → i ∈ xs
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, w :: vs, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · rename_i hb; simp [beq_iff_eq.mp hb]
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem bd_assign {n : ℕ} {B : List (Option ℕ)} {f : ℕ} {s : Evm.State} {xs : List ℕ} {e : Evm.Expr}
    {vs : List Word} {s1 : Evm.State} (hB : Bd B s) (hw : wfS P n B (.assign xs e) = true)
    (he : Evm.evalExpr P c f s e = some (.ok (vs, s1))) :
    Bd B ((xs.zip vs).foldl (fun s (p : ℕ × Word) ↦ s.set p.1 p.2) s1) := by
  unfold wfS at hw
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨⟨hnd, _⟩, _⟩, hrest⟩ := hw
  intro i k hk
  rw [env_foldl_set xs vs s1 (of_decide_eq_true hnd) i, env_evalExpr P c f s e vs s1 he]
  rcases hl : (xs.zip vs).lookup i with _ | v
  · exact hB i k hk
  · have hi := mem_of_lookup hl
    simp only [Option.getD_some]
    match e, hrest, he with
    | .call g args, hrest, _ =>
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hrest
      rw [hrest.2 i hi] at hk; cases hk
    | .lit _, hrest, he | .var _, hrest, he | .op _ _, hrest, he =>
      simp only [Bool.and_eq_true, beq_iff_eq, bndOk, List.all_eq_true] at hrest
      obtain ⟨⟨_, hlen⟩, hok⟩ := hrest
      have := hok i hi
      rw [hk] at this
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      obtain ⟨k', hk', hle⟩ := any_some this.2
      obtain ⟨hpv, hpk⟩ := bnd_sound B s.env hB _ k' hk'
      rw [eval_pv P c f s _ hpv] at he
      simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      match xs, hlen with
      | [x], _ =>
        simp only [List.zip_cons_cons, List.zip_nil_right, List.lookup_cons, List.lookup_nil] at hl
        split at hl
        · cases hl; simp only [decide_eq_true_eq] at hle; omega
        · cases hl

mutual
theorem bd_stmt {n : ℕ} {B : List (Option ℕ)} : ∀ (f : ℕ) (s : Evm.State) (st : Evm.Stmt) (fl s'),
    Bd B s → wfS P n B st = true → Evm.execStmt P c f s st = some (.ok (fl, s')) → Bd B s'
  | f, s, .block b, fl, s', hB, hw, h => by
    rw [Evm.execStmt] at h; rw [wfS] at hw; exact bd_stmts f s b fl s' hB hw h
  | f, s, .decl xs none, fl, s', hB, _, h => by
    rw [Evm.execStmt] at h; cases h
    intro i k hk; rw [env_set0]; split
    · simp
    · exact hB i k hk
  | f, s, .decl xs (some e), fl, s', hB, hw, h | f, s, .assign xs e, fl, s', hB, hw, h => by
    rw [Evm.execStmt] at h
    split at h
    · rename_i vs s1 he
      cases h
      exact bd_assign P c hB (by unfold wfS at hw ⊢; exact hw) he
    · cases h
    · cases h
  | f, s, .cond e b, fl, s', hB, hw, h => by
    rw [Evm.execStmt] at h
    rw [wfS] at hw; simp only [Bool.and_eq_true] at hw
    split at h
    · rename_i v s1 he
      have henv := env_evalExpr P c f s e v s1 he
      have hB1 : Bd B s1 := fun i k hk ↦ henv ▸ hB i k hk
      split at h
      · cases h; exact hB1
      · exact bd_stmts f s1 b fl s' hB1 hw.2 h
    · cases h
    · cases h
  | f, s, .expr e, fl, s', hB, _, h => by
    rw [Evm.execStmt] at h
    split at h
    · rename_i v s1 he
      cases h
      have henv := env_evalExpr P c f s e v s' he
      exact fun i k hk ↦ henv ▸ hB i k hk
    · cases h
    · cases h
  | f, s, .leave, fl, s', hB, _, h => by
    rw [Evm.execStmt] at h; cases h; exact hB
  termination_by f s st => (f, sizeOf st)
theorem bd_stmts {n : ℕ} {B : List (Option ℕ)} : ∀ (f : ℕ) (s : Evm.State) (ss : List Evm.Stmt) (fl s'),
    Bd B s → wfSs P n B ss = true → Evm.execStmts P c f s ss = some (.ok (fl, s')) → Bd B s'
  | f, s, [], fl, s', hB, _, h => by rw [Evm.execStmts] at h; cases h; exact hB
  | f, s, st :: ss, fl, s', hB, hw, h => by
    rw [Evm.execStmts] at h
    rw [wfSs] at hw; simp only [Bool.and_eq_true] at hw
    split at h
    · rename_i s1 h1
      exact bd_stmts f s1 ss fl s' (bd_stmt f s st _ s1 hB hw.1 h1) hw.2 h
    · exact bd_stmt f s st fl s' hB hw.1 h
  termination_by f s ss => (f, sizeOf ss)
end

end

end leanSphincs.EY
