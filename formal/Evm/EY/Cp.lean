import Evm.EY.Base

/-!
# After a `leave`

EVMYulLean runs the rest of a function's body on the checkpoint a `leave` made. Code with no call of
a function and no `return` leaves that checkpoint as it is (given the fuel it needs).
-/

namespace leanSphincs.EY
open EvmYul EvmYul.Yul EvmYul.Yul.Ast leanSphincs.Evm

theorem step_cp (o : Op) (ho : o ≠ .ret) (j : Jump) (args : List UInt256) (h : args.length = arity o) :
    ∃ lit, step (toPrim o) .none (.Checkpoint j) args = .ok (.Checkpoint j, lit) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩ <;> cases o <;> simp [arity] at h ho <;>
    exact ⟨_, rfl⟩

theorem primCall_cp (F : ℕ) (o : Op) (ho : o ≠ .ret) (j : Jump) (args : List UInt256)
    (h : args.length = arity o) :
    ∃ lits, primCall (F + 1) (.Checkpoint j) (toPrim o) args = .ok (.Checkpoint j, lits) := by
  obtain ⟨lit, hl⟩ := step_cp o ho j args h
  rw [primCall_eq, hl]
  exact ⟨_, rfl⟩

/-! ### Lists -/

theorem sizeOf_append {α} [SizeOf α] (l₁ l₂ : List α) : sizeOf (l₁ ++ l₂) + 1 = sizeOf l₁ + sizeOf l₂ := by
  induction l₁ with
  | nil => simp; omega
  | cons a l ih => simp only [List.cons_append, List.cons.sizeOf_spec]; omega

theorem sizeOf_reverse {α} [SizeOf α] (l : List α) : sizeOf l.reverse = sizeOf l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := sizeOf_append l.reverse [a]
    simp only [List.reverse_cons, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at this ⊢
    omega

theorem trEs_eq (fns : List String) (vs : List Identifier) :
    ∀ L, trEs fns vs L = L.map (trE fns vs)
  | [] => by rw [trEs]; rfl
  | e :: L => by rw [trEs, trEs_eq fns vs L]; rfl

theorem trSs_eq (fns : List String) (vs : List Identifier) :
    ∀ L, trSs fns vs L = L.map (trS fns vs)
  | [] => by rw [trSs]; rfl
  | e :: L => by rw [trSs, trSs_eq fns vs L]; rfl

theorem needEs_eq (P : Program) (f : ℕ) :
    ∀ L, needEs P f L = (L.map (fun e ↦ needE P f e + 2)).sum + 1
  | [] => by rw [needEs]; rfl
  | e :: L => by rw [needEs, needEs_eq P f L]; simp; omega

theorem needEs_reverse (P : Program) (f : ℕ) (L : List Evm.Expr) : needEs P f L.reverse = needEs P f L := by
  rw [needEs_eq, needEs_eq, List.map_reverse, List.sum_reverse]

theorem wfEs_mem {P : Program} {n : ℕ} {B : List (Option ℕ)} :
    ∀ {L : List Evm.Expr}, wfEs P n B L = true → ∀ e ∈ L, wfE P n B e = true ∧ sv P e = true
  | [], _, e, he => by simp at he
  | x :: L, h, e, he => by
    rw [wfEs] at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨h.1.1, h.1.2⟩
    · exact wfEs_mem h.2 e he

theorem pureEs_mem : ∀ {L : List Evm.Expr}, pureEs L = true → ∀ e ∈ L, pureE e = true
  | [], _, e, he => by simp at he
  | x :: L, h, e, he => by
    rw [pureEs] at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact pureEs_mem h.2 e he

/-! ### The checkpoint stays -/

section
variable (P : Program) (f n : ℕ) (B : List (Option ℕ)) (fns : List String) (vs : List Identifier) (j : Jump)

mutual
theorem cpE : ∀ (e : Evm.Expr) (F : ℕ), pureE e = true → wfE P n B e = true → needE P f e ≤ F →
    ∃ v, Yul.eval F (trE fns vs e) none (.Checkpoint j) = .ok (.Checkpoint j, v)
  | .lit k, F, _, _, hF => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by rw [needE] at hF; omega⟩
    rw [trE, eval_lit]; exact ⟨_, rfl⟩
  | .var x, F, _, _, hF => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by rw [needE] at hF; omega⟩
    rw [trE, Yul.eval]; exact ⟨_, rfl⟩
  | .call g args, F, hp, _, _ => by simp [pureE] at hp
  | .op o args, F, hp, hw, hF => by
    rw [needE] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [pureE] at hp
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
    unfold wfE at hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    have hl := hw.1.1
    have hm := wfEs_mem hw.1.2
    have hpm := pureEs_mem hp.2
    obtain ⟨ws, hws, hwl⟩ := cpEs args.reverse F (fun e he ↦ hpm e (List.mem_reverse.mp he))
      (fun e he ↦ (hm e (List.mem_reverse.mp he)).1) (by rw [needEs_reverse]; omega)
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by rw [needEs_eq] at hF; omega⟩
    obtain ⟨lits, hlits⟩ := primCall_cp F o hp.1 j ws.reverse (by simp [hwl, hl])
    rw [trE, Yul.eval, trEs_eq, ← List.map_reverse, hws]
    simp only [reverse', evalPrimCall, hlits, head']
    exact ⟨_, rfl⟩
  termination_by e => sizeOf e
  decreasing_by simp_wf; rw [sizeOf_reverse]; omega
theorem cpEs : ∀ (L : List Evm.Expr) (F : ℕ), (∀ e ∈ L, pureE e = true) → (∀ e ∈ L, wfE P n B e = true) →
    needEs P f L ≤ F →
    ∃ ws, Yul.evalArgs F (L.map (trE fns vs)) none (.Checkpoint j) = .ok (.Checkpoint j, ws) ∧
      ws.length = L.length
  | [], F, _, _, hF => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by rw [needEs] at hF; omega⟩
    rw [List.map_nil, Yul.evalArgs]; exact ⟨[], rfl, rfl⟩
  | e :: L, F, hp, hw, hF => by
    rw [needEs] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    obtain ⟨v, hv⟩ := cpE e F (hp e (by simp)) (hw e (by simp)) (by omega)
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    obtain ⟨ws, hws, hwl⟩ := cpEs L F (fun x hx ↦ hp x (by simp [hx])) (fun x hx ↦ hw x (by simp [hx]))
      (by omega)
    rw [List.map_cons, Yul.evalArgs, hv, evalTail, hws]
    exact ⟨v :: ws, rfl, by simp [hwl]⟩
  termination_by L => sizeOf L
end

theorem foldr_insert_cp (xs : List Identifier) (v : UInt256) :
    xs.foldr (fun var s ↦ State.insert var v s) (.Checkpoint j) = .Checkpoint j := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, ih]; rfl

/-- A pure operation call, as EVMYulLean runs it on a checkpoint (arguments, then the primitive). -/
theorem cpPrim (o : Op) (args : List Evm.Expr) (F : ℕ) (hp : pureE (.op o args) = true)
    (hw : wfE P n B (.op o args) = true) (hF : needE P f (.op o args) ≤ F + 1) (xs : List Identifier) :
    execPrimCall F (toPrim o) xs
      (reverse' (Yul.evalArgs F (trEs fns vs args).reverse none (.Checkpoint j))) = .ok (.Checkpoint j) := by
  rw [needE] at hF
  rw [pureE] at hp
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  unfold wfE at hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  have hm := wfEs_mem hw.1.2
  have hpm := pureEs_mem hp.2
  obtain ⟨ws, hws, hwl⟩ := cpEs P f n B fns vs j args.reverse F (fun e he ↦ hpm e (List.mem_reverse.mp he))
    (fun e he ↦ (hm e (List.mem_reverse.mp he)).1) (by rw [needEs_reverse]; omega)
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by rw [needEs_eq] at hF; omega⟩
  obtain ⟨lits, hlits⟩ := primCall_cp F o hp.1 j ws.reverse (by simp [hwl, hw.1.1])
  rw [trEs_eq, ← List.map_reverse, hws]
  simp only [reverse', execPrimCall, hlits, multifill']
  rfl

mutual
theorem cpS : ∀ (s : Evm.Stmt) (F : ℕ), pureS s = true → wfS P n B s = true → needS P f s ≤ F →
    Yul.exec F (trS fns vs s) none (.Checkpoint j) = .ok (.Checkpoint j)
  | .block b, F, hp, hw, hF => by
    rw [needS] at hF; rw [pureS] at hp; rw [wfS] at hw
    rw [trS]; exact cpSs b F hp hw (by omega)
  | .decl xs none, F, _, _, hF => by
    rw [needS] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [trS, Option.map_none, Yul.exec]
    exact congrArg Except.ok (foldr_insert_cp j _ _)
  | .decl xs (some e), F, hp, hw, hF | .assign xs e, F, hp, hw, hF => by
    rw [needS] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    simp only [pureS, Option.all_some] at hp
    unfold wfS at hw
    simp only [Bool.and_eq_true] at hw
    rw [trS]
    try simp only [Option.map_some]
    match e, hp, hw.1.2, hF with
    | .lit k, _, _, _ => rw [trE, Yul.exec]; rfl
    | .var x, _, _, _ => rw [trE, Yul.exec]; rfl
    | .op o args, hp, hwe, hF => rw [trE, Yul.exec]; exact cpPrim P f n B fns vs j o args F hp hwe (by omega) _
    | .call g args, hp, _, _ => simp [pureE] at hp
  | .cond c b, F, hp, hw, hF => by
    rw [needS] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [pureS] at hp; rw [wfS] at hw
    simp only [Bool.and_eq_true] at hp hw
    obtain ⟨v, hv⟩ := cpE P f n B fns vs j c F hp.1 hw.1.1 (by omega)
    rw [trS, Yul.exec, hv]
    simp only []
    split_ifs
    · exact cpSs b F hp.2 hw.2 (by omega)
    · rfl
  | .expr e, F, hp, hw, hF => by
    rw [needS] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [pureS] at hp
    unfold wfS at hw
    simp only [Bool.and_eq_true] at hw
    rw [trS]
    match e, hp, hw, hF with
    | .op o args, hp, hw, hF =>
      rw [trE, Yul.exec]; exact cpPrim P f n B fns vs j o args F hp hw.1 (by omega) _
    | .call g args, hp, _, _ => simp [pureE] at hp
    | .lit _, _, hw, _ | .var _, _, hw, _ => simp at hw
  | .leave, F, _, _, hF => by
    rw [needS] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [trS, Yul.exec]; rfl
  termination_by s => sizeOf s
theorem cpSs : ∀ (ss : List Evm.Stmt) (F : ℕ), pureSs ss = true → wfSs P n B ss = true → needSs P f ss ≤ F →
    Yul.exec F (.Block (trSs fns vs ss)) none (.Checkpoint j) = .ok (.Checkpoint j)
  | [], F, _, _, hF => by
    rw [needSs] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [trSs, Yul.exec]
  | s :: ss, F, hp, hw, hF => by
    rw [needSs] at hF
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [pureSs] at hp; rw [wfSs] at hw
    simp only [Bool.and_eq_true] at hp hw
    rw [trSs, Yul.exec, cpS s F hp.1 hw.1 (by omega)]
    exact cpSs ss F hp.2 hw.2 (by omega)
  termination_by ss => sizeOf ss
end

end

end leanSphincs.EY
