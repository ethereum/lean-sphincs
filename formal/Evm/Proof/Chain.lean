import Evm.Contract
import Evm.Proof.Pe

/-!
# `chain(d, v)`

For the top nibble `k` of `d`, `chain` hashes `v` at the chain steps `k, …, 14`: the code of each `k`
is computed from the contract by `pe`.
-/

namespace leanSphincs.Evm

/-- One chain step: the step `j` into the last address byte, the value after the address, hash. -/
def stepCode (j x : ℕ) : List Stmt :=
  [.expr (.op .mstore [.lit 0x27, .lit (j * 2 ^ 248)]), .expr (.op .mstore [.lit 0x28, .var 1]),
   .assign [x] (.op .keccak256 [.lit 0, .lit 0x3a])]

/-- What `chain` runs for the top nibble `k`. -/
def chainCode (k : ℕ) : List Stmt :=
  if k < 15 then (List.range' k (14 - k)).flatMap (stepCode · 1) ++ stepCode 14 2 ++ [.leave]
  else [.assign [2] (.var 1)]

set_option maxRecDepth 100000 in
theorem chain_fn : contract.fns[1]? = some ⟨2, [2], (contract.fns[1]!).body⟩ := rfl

set_option maxRecDepth 100000 in
theorem chain_pe (k : ℕ) (hk : k < 16) : pe k 200 (contract.fns[1]!).body = chainCode k := by
  interval_cases k <;> rfl

/-- The top byte of `j·2^248` is `j`. -/
theorem bytes_top (j : ℕ) (hj : j < 256) :
    (Word.bytes (BitVec.ofNat 256 (j * 2 ^ 248))).take 1 = [j.toUInt8] := by
  have h1 : j * 2 ^ 248 < 2 ^ 256 := by omega
  simp [Word.bytes, Spec.be, List.range_succ]
  congr 1; omega

/-- The state after a chain step. -/
def State.step (c : Ctx) (s : State) (j x : ℕ) : State :=
  ((s.write 0x27 (Word.bytes (BitVec.ofNat 256 (j * 2 ^ 248)))).write 0x28 (s.env 1).bytes).set x
    (ofBytes (c.keccak (s.read 0 0x27 ++ [j.toUInt8] ++ (s.env 1).bytes.take 18)))

theorem step_run (P : Program) (c : Ctx) (fuel : ℕ) (s : State) (j x : ℕ) (hj : j < 256)
    (rest : List Stmt) :
    execStmts P c fuel s (stepCode j x ++ rest) = execStmts P c fuel (s.step c j x) rest := by
  have ht := bytes_top j hj
  simp only [Nat.reducePow] at ht
  simp [stepCode, execStmts, execStmt, evalExpr, evalArgs, builtin, State.read_write, State.step, ht]

/-- The steps `a, …, a + n - 1` on `v`. -/
def State.steps (c : Ctx) (s : State) (a n : ℕ) : State :=
  (List.range' a n).foldl (fun s j ↦ s.step c j 1) s

theorem steps_run (P : Program) (c : Ctx) (fuel : ℕ) (rest : List Stmt) :
    ∀ (n a : ℕ) (s : State), a + n ≤ 256 →
      execStmts P c fuel s ((List.range' a n).flatMap (stepCode · 1) ++ rest) =
        execStmts P c fuel (s.steps c a n) rest
  | 0, _, _, _ => rfl
  | n + 1, a, s, h => by
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc, step_run P c fuel s a 1 (by omega),
      steps_run P c fuel rest n (a + 1) _ (by omega)]
    rfl

/-- A step changes memory only at `[0x27, 0x48)`. -/
theorem step_mem (c : Ctx) (s : State) (j x i : ℕ) (hi : i < 0x27 ∨ 0x48 ≤ i) :
    (s.step c j x).mem i = s.mem i := by
  simp only [State.step, State.set_mem, State.write, Word.bytes_length]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem steps_mem (c : Ctx) (i : ℕ) (hi : i < 0x27 ∨ 0x48 ≤ i) :
    ∀ (n a : ℕ) (s : State), (s.steps c a n).mem i = s.mem i
  | 0, _, _ => rfl
  | n + 1, a, s => by
    rw [State.steps, List.range'_succ, List.foldl_cons, ← State.steps, steps_mem c i hi n,
      step_mem c s a 1 i hi]

theorem read_frame {s s' : State} (h : ∀ i, i < 0x27 → s'.mem i = s.mem i) :
    s'.read 0 0x27 = s.read 0 0x27 := by
  simp only [State.read]
  apply List.map_congr_left; intro i hi; simp at hi; exact h _ (by omega)

/-- The value of a chain from step `k`: hash at the steps `k, …, 14`, 18 bytes each. -/
def chainVal (kec : Bytes → Bytes) (pre x : Bytes) (k : ℕ) : Bytes :=
  (List.range' k (15 - k)).foldl (fun x j ↦ (kec (pre ++ [j.toUInt8] ++ x)).take 18) x

theorem steps_val (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) :
    ∀ (n a : ℕ) (s : State),
      ((s.steps c a n).env 1).bytes.take 18 =
        (List.range' a n).foldl (fun x j ↦ (c.keccak (s.read 0 0x27 ++ [j.toUInt8] ++ x)).take 18)
          ((s.env 1).bytes.take 18)
  | 0, _, _ => rfl
  | n + 1, a, s => by
    rw [State.steps, List.range'_succ, List.foldl_cons, ← State.steps, steps_val c h32 n,
      List.foldl_cons, read_frame (s := s) fun i hi ↦ step_mem c s a 1 i (.inl hi)]
    simp [State.step, ofBytes_bytes _ (h32 _)]

/-- `chain(d, v)`: `v` hashed at the steps from the top nibble of `d` to 14, with the address bytes
before it in memory; memory changes only at `[0x27, 0x48)`. -/
theorem chain_call (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (fuel : ℕ) (s : State) (d v : Word) :
    ∃ w s', callFn contract c (fuel + 1) s 1 [d, v] = some (.ok ([w], s')) ∧
      w.bytes.take 18 = chainVal c.keccak (s.read 0 0x27) (v.bytes.take 18) (d.toNat / 2 ^ 252) ∧
      ∀ i, i < 0x27 ∨ 0x48 ≤ i → s'.mem i = s.mem i := by
  set k := d.toNat / 2 ^ 252 with hk
  have hk16 : k < 16 := by have := d.isLt; omega
  let s0 : State := ⟨s.mem, fun i ↦ [d, v].getD i 0⟩
  rw [callFn, chain_fn]
  simp only [Option.getD]
  rw [← pe_sound contract c fuel k 200 s0 _ rfl, chain_pe k hk16, chainCode]
  split_ifs with h15
  · rw [List.append_assoc, steps_run contract c fuel _ _ _ _ (by omega), step_run _ _ _ _ _ _ (by omega)]
    simp only [execStmts, execStmt]
    refine ⟨_, _, rfl, ?_, fun i hi ↦ ?_⟩
    · have e : List.range' k (15 - k) = List.range' k (14 - k) ++ [14] := by
        rw [show 15 - k = (14 - k) + 1 by omega, List.range'_concat, show k + 1 * (14 - k) = 14 by omega]
      simp only [State.step, State.set_env_self, ofBytes_bytes _ (h32 _), chainVal, e,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [read_frame (s := s0) fun i hi ↦ steps_mem c i (.inl hi) (14 - k) k s0,
        steps_val c h32 (14 - k) k s0]
      rfl
    · simp only [step_mem c _ 14 2 i hi, steps_mem c i hi]; rfl
  · simp only [execStmts, execStmt, evalExpr]
    refine ⟨_, _, rfl, ?_, fun i _ ↦ rfl⟩
    simp [State.set, chainVal, show 15 - k = 0 by omega, s0]

end leanSphincs.Evm
