import Evm.EY.Cp

/-!
# How our states and EVMYulLean's correspond
-/

namespace leanSphincs.EY
open EvmYul EvmYul.Yul EvmYul.Yul.Ast leanSphincs.Evm

section
variable (P : Program) (N : Parse.Names) (c : Ctx)

/-- EVMYulLean's shared state runs the contract, with our calldata. -/
def Good (sh : SharedState .Yul) : Prop :=
  (∃ acc, sh.accountMap.get? sh.executionEnv.codeOwner = some acc ∧ acc.code = trProg P N) ∧
    sh.executionEnv.calldata.data.toList = c.calldata

/-- Our state and EVMYulLean's agree, in a function with variable names `vs` and bounds `B`. -/
def Ag (vs : List Identifier) (B : List (Option ℕ)) (s : Evm.State) (sh : SharedState .Yul) (st : VarStore) :
    Prop :=
  Good P N c sh ∧ (∀ i, mb sh.memory i = s.mem i) ∧ (∀ i (h : i < vs.length), tw (look st vs[i]) = s.env i) ∧
    (∀ i k, B.getD i none = some k → (s.env i).toNat ≤ k)

/-- Halting with our returned bytes. -/
def Halts {α} (res : Except Exception α) (out : Bytes) : Prop :=
  ∃ σ' x, res = .error (.YulHalt σ' x) ∧ σ'.toMachineState.H_return.data.toList = out

/-- An expression's result. -/
def ResE (vs : List Identifier) (B : List (Option ℕ)) (st : VarStore) : R (List Word × Evm.State) → Except Exception (Yul.State × UInt256) → Prop
  | .ok (v, s'), res => ∃ sh' w, res = .ok (.Ok sh' st, w) ∧ v = [tw w] ∧ Ag P N c vs B s' sh' st
  | .error out, res => Halts res out

/-- Arguments' results (EVMYulLean's list is ours reversed). -/
def ResA (vs : List Identifier) (B : List (Option ℕ)) (st : VarStore) :
    R (List Word × Evm.State) → Except Exception (Yul.State × List UInt256) → Prop
  | .ok (v, s'), res => ∃ sh' ws, res = .ok (.Ok sh' st, ws) ∧ v = (ws.map tw).reverse ∧ Ag P N c vs B s' sh' st
  | .error out, res => Halts res out

/-- A call's result, for a caller in state `s` with store `st`. -/
def ResC (s : Evm.State) (st : VarStore) :
    R (List Word × Evm.State) → Except Exception (Yul.State × List UInt256) → Prop
  | .ok (v, s'), res => ∃ sh' ws, res = .ok (.Ok sh' st, ws) ∧ v = ws.map tw ∧ Good P N c sh' ∧
      (∀ i, mb sh'.memory i = s'.mem i) ∧ s'.env = s.env
  | .error out, res => Halts res out

/-- A statement's result. -/
def ResS (vs : List Identifier) (B : List (Option ℕ)) : R (Flow × Evm.State) → Except Exception Yul.State → Prop
  | .ok (.normal, s'), res => ∃ sh' st', res = .ok (.Ok sh' st') ∧ Ag P N c vs B s' sh' st'
  | .ok (.leave, s'), res => ∃ sh' st', res = .ok (.Checkpoint (.Leave sh' st')) ∧ Ag P N c vs B s' sh' st'
  | .error out, res => Halts res out

end

/-! ### The function table -/

theorem trFns_lookup (fns : List String) :
    ∀ (names : List String) (vss : List (List Identifier)) (Ps : List Fn), names.Nodup →
      names.length = Ps.length → vss.length = Ps.length → ∀ g (hg : g < Ps.length),
      (trFns fns names vss Ps).lookup (names.getD g "") = some (trFn fns (vss.getD g []) Ps[g])
  | n :: names, vs :: vss, f :: Ps, hn, h1, h2, 0, _ => by
    show Finmap.lookup n (Finmap.insert n _ _) = _
    rw [Finmap.lookup_insert]; rfl
  | n :: names, vs :: vss, f :: Ps, hn, h1, h2, g + 1, hg => by
    have hg2 : g < Ps.length := by simpa using hg
    show Finmap.lookup (names.getD g "") (Finmap.insert n (trFn fns vs f) (trFns fns names vss Ps)) =
      some (trFn fns (vss.getD g []) Ps[g])
    have hne : names.getD g "" ≠ n := by
      intro e
      have hg' : g < names.length := by simp at h1 hg; omega
      rw [getD_lt _ _ _ hg'] at e
      exact (List.nodup_cons.mp hn).1 (e ▸ List.getElem_mem hg')
    rw [Finmap.lookup_insert_of_ne _ hne]
    exact trFns_lookup fns names vss Ps (List.nodup_cons.mp hn).2 (by simpa using h1) (by simpa using h2) g
      (by simpa using hg)
  | [], _, _, _, h1, h2, g, hg | _ :: _, [], _, _, h1, h2, g, hg | _ :: _, _ :: _, [], _, h1, h2, g, hg => by
    simp at h1 h2 hg <;> omega

end leanSphincs.EY
