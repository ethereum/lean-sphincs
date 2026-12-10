import Evm.Contract
import Evm.Proof.Pe

/-!
# Climbing a tree: `fors`, `path5`, `path18`

Each level of a climb is the same block: put the value on its side of the pair at `0x28`, the sibling
from the calldata on the other, halve the index, write the address of the parent. `levelCode` is that
block; the bodies of the three functions are lists of them, checked against the contract by `rfl`.
-/

namespace leanSphincs.Evm

/-- The selector `0x283a00…`: byte 0 is `0x28`, byte 1 is `0x3a`. -/
def SEL : ℕ := 0x283a * 2 ^ 240

def kec (n : ℕ) : Expr := .op .keccak256 [.lit 0, .lit n]

/-- Level `z` of a climb: the index in slot `e`, the path at slot `p`, the address at slot `base`, `b`
the side; the value is `x`, the sibling at `p + 18·(z + o)`. -/
def levelCode (e p base b o : ℕ) (x : Expr) (z : ℕ) : Stmt :=
  .block [.decl [b] (some (.op .byte [.op .and [.var e, .lit 1], .lit SEL])),
    .expr (.op .mstore [.var b, x]),
    .expr (.op .calldatacopy [.op .sub [.lit 98, .var b], .op .add [.var p, .lit (18 * (z + o))], .lit 18]),
    .assign [e] (.op .shr [.lit 1, .var e]),
    .expr (.op .mstore [.lit 8, .op .or [.op .or [.var base, .lit ((z + 1) * 2 ^ 32)], .var e]])]

/-- `path5` and `path18`: `(h0, e, p, base) -> h`. -/
def pathBody (n : ℕ) : List Stmt :=
  (List.range n).map (fun z ↦ levelCode 1 2 3 5 0 (if z = 0 then .var 0 else kec 76) z) ++
    [.assign [4] (kec 76)]

/-- `fors`: `(t, base, p) -> h`; the leaf from the secret at `p`, then 10 levels. -/
def forsBody : List Stmt :=
  [.expr (.op .mstore [.lit 40, .op .calldataload [.var 2]]),
   .expr (.op .mstore [.lit 8, .op .or [.var 1, .var 0]])] ++
  (List.range 10).map (fun z ↦ levelCode 0 2 1 4 1 (if z = 0 then kec 58 else kec 76) z) ++
    [.assign [3] (kec 76)]

set_option maxRecDepth 100000 in
theorem fors_fn : contract.fns[0]? = some ⟨3, [3], forsBody⟩ := rfl

set_option maxRecDepth 100000 in
theorem path5_fn : contract.fns[3]? = some ⟨4, [4], pathBody 5⟩ := rfl

set_option maxRecDepth 100000 in
theorem path18_fn : contract.fns[4]? = some ⟨4, [4], pathBody 18⟩ := rfl

/-! ### One level -/

/-- The side of the value: `0x28` (left) for an even index, `0x3a` (right) for an odd one. -/
def side (i : Word) : ℕ := if i.toNat % 2 = 0 then 0x28 else 0x3a

/-- The state after level `z`, the value `X`. -/
def State.level (c : Ctx) (s : State) (e p base b o z : ℕ) (X : Word) : State :=
  let bs := side (s.env e)
  ((((s.set b (BitVec.ofNat 256 bs)).write bs X.bytes).write (98 - bs)
      (c.cd ((s.env p + BitVec.ofNat 256 (18 * (z + o))).toNat) 18)).set e (s.env e >>> 1)).write 8
    ((s.env base ||| BitVec.ofNat 256 ((z + 1) * 2 ^ 32)) ||| (s.env e >>> 1)).bytes

theorem side_toNat (i : Word) : (BitVec.ofNat 256 (side i)).toNat = side i := by
  unfold side; split <;> rfl

theorem sub_side (i : Word) : (98#256 - BitVec.ofNat 256 (side i)).toNat = 98 - side i := by
  unfold side; split <;> rfl

theorem sel_byte (k : ℕ) (hk : k < 2) :
    BitVec.ofNat 256 ((Word.bytes (BitVec.ofNat 256 SEL)).getD k 0).toNat =
      BitVec.ofNat 256 (if k = 0 then 0x28 else 0x3a) := by
  interval_cases k <;> rfl

theorem level_run (P : Program) (c : Ctx) (fuel : ℕ) (s : State) {e p base b o : ℕ} (x : Expr)
    (z : ℕ) (X : Word) (heb : e ≠ b) (hpb : p ≠ b) (hbb : base ≠ b) (hbe : base ≠ e)
    (hx : evalExpr P c fuel (s.set b (BitVec.ofNat 256 (side (s.env e)))) x =
      some (.ok ([X], s.set b (BitVec.ofNat 256 (side (s.env e)))))) :
    execStmt P c fuel s (levelCode e p base b o x z) = some (.ok (.normal, s.level c e p base b o z X)) := by
  have hm : (s.env e &&& 1#256).toNat < 2 := by
    rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by simp)
  have h1 : (s.env e &&& 1#256).toNat = (s.env e).toNat % 2 := by
    rw [BitVec.toNat_and]; simp [Nat.and_one_is_mod]
  have hdecl : (if (s.env e &&& 1#256).toNat < 32 then
      BitVec.ofNat 256 ((Word.bytes (BitVec.ofNat 256 SEL)).getD (s.env e &&& 1#256).toNat 0).toNat
      else 0) = BitVec.ofNat 256 (side (s.env e)) := by
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), sel_byte _ hm, h1]; rfl
  simp only [levelCode, execStmt, execStmts, evalExpr, evalArgs, builtin, State.level,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, List.zip_cons_cons,
    List.zip_nil_right, List.foldl_cons, List.foldl_nil, List.append_nil, hdecl, hx]
  simp [State.set_env_ne, heb, hpb, hbb, hbe]
  unfold side; split <;> rfl

/-- The address word of level `z`. -/
def State.addr (s : State) (e base z : ℕ) : Word :=
  (s.env base ||| BitVec.ofNat 256 ((z + 1) * 2 ^ 32)) ||| (s.env e >>> 1)

/-- The sibling of level `z`. -/
def State.sib (c : Ctx) (s : State) (p o z : ℕ) : Bytes :=
  c.cd ((s.env p + BitVec.ofNat 256 (18 * (z + o))).toNat) 18

/-- The pair at `0x28` in its order: the value on its side. -/
def pair (i : Word) (v sib : Bytes) : Bytes := if i.toNat % 2 = 0 then v ++ sib else sib ++ v

/-- After a level, the hash input at `[0, 0x4c)`: the 8 bytes before the address, the address, the
pair. -/
theorem level_read (c : Ctx) (s : State) (e p base b o z : ℕ) (X : Word) :
    (s.level c e p base b o z X).read 0 0x4c =
      s.read 0 8 ++ (s.addr e base z).bytes ++ pair (s.env e) (X.bytes.take 18) (s.sib c p o z) := by
  simp only [State.level, State.addr, State.sib, pair, side]
  split <;> simp [State.read_write]

theorem level_mem (c : Ctx) (s : State) (e p base b o z : ℕ) (X : Word) (i : ℕ) (hi : i < 8 ∨ 0x5a ≤ i) :
    (s.level c e p base b o z X).mem i = s.mem i := by
  unfold State.level side
  by_cases h : (s.env e).toNat % 2 = 0 <;>
    simp only [h, State.write, State.set_mem, Word.bytes_length, Ctx.cd_length, ite_true, ite_false] <;>
    split_ifs <;> first | rfl | (exfalso; omega)

/-! ### Many levels -/

/-- The hash of the node at `[0, 0x4c)`, 18 bytes. -/
def State.val (c : Ctx) (s : State) : Bytes := (c.keccak (s.read 0 0x4c)).take 18

/-- Levels `a, …, a + k - 1`, each hashing the node the previous one left. -/
def State.levels (c : Ctx) (s : State) (e p base b o a k : ℕ) : State :=
  (List.range' a k).foldl (fun s z ↦ s.level c e p base b o z (ofBytes (c.keccak (s.read 0 0x4c)))) s

theorem levels_run (P : Program) (c : Ctx) (fuel : ℕ) {e p base b o : ℕ} (heb : e ≠ b) (hpb : p ≠ b)
    (hbb : base ≠ b) (hbe : base ≠ e) (rest : List Stmt) :
    ∀ (k a : ℕ) (s : State),
      execStmts P c fuel s ((List.range' a k).map (levelCode e p base b o (kec 0x4c)) ++ rest) =
        execStmts P c fuel (s.levels c e p base b o a k) rest
  | 0, _, _ => rfl
  | k + 1, a, s => by
    rw [List.range'_succ, List.map_cons, List.cons_append, execStmts,
      level_run P c fuel s _ a (ofBytes (c.keccak (s.read 0 0x4c))) heb hpb hbb hbe
        (by simp [kec, evalExpr, evalArgs, builtin])]
    exact levels_run P c fuel heb hpb hbb hbe rest k (a + 1) _

theorem level_env (c : Ctx) (s : State) (e p base b o z : ℕ) (X : Word) (y : ℕ) (hy : y ≠ e) (hyb : y ≠ b) :
    (s.level c e p base b o z X).env y = s.env y := by
  simp [State.level, hy, hyb]

theorem level_env_e (c : Ctx) (s : State) (e p base b o z : ℕ) (X : Word) :
    (s.level c e p base b o z X).env e = s.env e >>> 1 := by
  simp [State.level]

theorem shr_shr (x : Word) (z : ℕ) : x >>> z >>> 1 = x >>> (z + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_add]

/-- One step of a climb: the parent of the node `v` at level `z` of the index `i`. -/
def climbStep (c : Ctx) (P8 : Bytes) (i base pw : Word) (o : ℕ) (v : Bytes) (z : ℕ) : Bytes :=
  (c.keccak (P8 ++ ((base ||| BitVec.ofNat 256 ((z + 1) * 2 ^ 32)) ||| (i >>> (z + 1))).bytes ++
    pair (i >>> z) v (c.cd ((pw + BitVec.ofNat 256 (18 * (z + o))).toNat) 18))).take 18

theorem levels_val (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) {e p base b o : ℕ} (heb : e ≠ b)
    (hpb : p ≠ b) (hbb : base ≠ b) (hpe : p ≠ e) (hbe : base ≠ e) (i : Word) :
    ∀ (k a : ℕ) (s : State), s.env e = i >>> a →
      (s.levels c e p base b o a k).val c =
        (List.range' a k).foldl (climbStep c (s.read 0 8) i (s.env base) (s.env p) o) (s.val c) ∧
      (s.levels c e p base b o a k).read 0 8 = s.read 0 8 ∧
      (s.levels c e p base b o a k).env e = i >>> (a + k) ∧
      (∀ y, y ≠ e → y ≠ b → (s.levels c e p base b o a k).env y = s.env y)
  | 0, a, s, hs => ⟨rfl, rfl, hs, fun _ _ _ ↦ rfl⟩
  | k + 1, a, s, hs => by
    set s' := s.level c e p base b o a (ofBytes (c.keccak (s.read 0 0x4c)))
    have hs' : s'.env e = i >>> (a + 1) := by rw [level_env_e, hs, shr_shr]
    have h8 : s'.read 0 8 = s.read 0 8 := by
      simp only [State.read]; apply List.map_congr_left; intro j hj
      simp at hj; simpa using level_mem c s e p base b o a _ j (.inl hj)
    have hy : ∀ y, y ≠ e → y ≠ b → s'.env y = s.env y := fun y h1 h2 ↦ level_env c s e p base b o a _ y h1 h2
    obtain ⟨ih1, ih2, ih3, ih4⟩ := levels_val c h32 heb hpb hbb hpe hbe i k (a + 1) s' hs'
    have hv : s'.val c = climbStep c (s.read 0 8) i (s.env base) (s.env p) o (s.val c) a := by
      rw [State.val, level_read, State.addr, State.sib, ofBytes_bytes _ (h32 _), hs, shr_shr]
      rfl
    refine ⟨?_, ?_, ?_, fun y h1 h2 ↦ ?_⟩
    · rw [State.levels, List.range'_succ, List.foldl_cons, ← State.levels, ih1, h8, hy _ hbe hbb,
        hy _ hpe hpb, hv, List.foldl_cons]
    · rw [State.levels, List.range'_succ, List.foldl_cons, ← State.levels, ih2, h8]
    · rw [State.levels, List.range'_succ, List.foldl_cons, ← State.levels, ih3]; congr 1; omega
    · rw [State.levels, List.range'_succ, List.foldl_cons, ← State.levels, ih4 y h1 h2, hy y h1 h2]

/-- A climb of `n ≥ 1` levels from the value `X0` (of the expression `x0`), the index `i` in slot `e`:
the node it leaves is the fold of `climbStep`; the 8 bytes before the address, and every slot but `e`
and `b`, are kept. -/
theorem climb_run (P : Program) (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (fuel : ℕ)
    {e p base b o : ℕ} (heb : e ≠ b) (hpb : p ≠ b) (hbb : base ≠ b) (hpe : p ≠ e) (hbe : base ≠ e)
    (x0 : Expr) (X0 : Word) (rest : List Stmt) (n : ℕ) (hn : 1 ≤ n) (s : State)
    (hx : evalExpr P c fuel (s.set b (BitVec.ofNat 256 (side (s.env e)))) x0 =
      some (.ok ([X0], s.set b (BitVec.ofNat 256 (side (s.env e)))))) :
    ∃ s', execStmts P c fuel s
        ((List.range n).map (fun z ↦ levelCode e p base b o (if z = 0 then x0 else kec 0x4c) z) ++ rest) =
          execStmts P c fuel s' rest ∧
      s'.val c = (List.range n).foldl (climbStep c (s.read 0 8) (s.env e) (s.env base) (s.env p) o)
        (X0.bytes.take 18) ∧
      s'.read 0 8 = s.read 0 8 ∧ (∀ y, y ≠ e → y ≠ b → s'.env y = s.env y) ∧
      ∀ j, j < 8 ∨ 0x5a ≤ j → s'.mem j = s.mem j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set s1 := s.level c e p base b o 0 X0
  have hmap : (List.range (m + 1)).map (fun z ↦ levelCode e p base b o (if z = 0 then x0 else kec 0x4c) z) =
      levelCode e p base b o x0 0 :: (List.range' 1 m).map (levelCode e p base b o (kec 0x4c)) := by
    rw [List.range_eq_range', List.range'_succ, List.map_cons, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    congr 1
    apply List.map_congr_left; intro z hz; simp [List.mem_range'] at hz; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have hs1 : s1.env e = s.env e >>> (0 + 1) := level_env_e ..
  obtain ⟨v1, v2, -, v4⟩ := levels_val c h32 heb hpb hbb hpe hbe (s.env e) m 1 s1 hs1
  have h8 : s1.read 0 8 = s.read 0 8 := by
    simp only [State.read]; apply List.map_congr_left; intro j hj
    simp at hj; simpa using level_mem c s e p base b o 0 X0 j (.inl hj)
  have hy : ∀ y, y ≠ e → y ≠ b → s1.env y = s.env y := fun y h1 h2 ↦ level_env c s e p base b o 0 X0 y h1 h2
  refine ⟨s1.levels c e p base b o 1 m, ?_, ?_, by rw [v2, h8], fun y h1 h2 ↦ by rw [v4 y h1 h2, hy y h1 h2], ?_⟩
  · rw [hmap, List.cons_append, execStmts, level_run P c fuel s x0 0 X0 heb hpb hbb hbe hx]
    exact levels_run P c fuel heb hpb hbb hbe rest m 1 s1
  · rw [v1, h8, hy _ hbe hbb, hy _ hpe hpb, List.range_eq_range', List.range'_succ, List.foldl_cons]
    congr 1
    rw [State.val, level_read, State.addr, State.sib]
    simp [climbStep, BitVec.ushiftRight_zero]
  · intro j hj
    have : ∀ k a (t : State), (t.levels c e p base b o a k).mem j = t.mem j := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro a t
        rw [State.levels, List.range'_succ, List.foldl_cons, ← State.levels, ih, level_mem _ _ _ _ _ _ _ _ _ _ hj]
    rw [this, level_mem _ _ _ _ _ _ _ _ _ _ hj]

/-- `path5` (`f = 3`, `n = 5`) and `path18` (`f = 4`, `n = 18`): the root above the node `h0` of
index `i`, the path at `pw`, the address `bw`. -/
theorem path_call (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (fuel : ℕ) (f n : ℕ)
    (hf : contract.fns[f]? = some ⟨4, [4], pathBody n⟩) (hn : 1 ≤ n) (s : State) (h0 i pw bw : Word) :
    ∃ w s', callFn contract c (fuel + 1) s f [h0, i, pw, bw] = some (.ok ([w], s')) ∧
      w.bytes.take 18 = (List.range n).foldl (climbStep c (s.read 0 8) i bw pw 0) (h0.bytes.take 18) ∧
      ∀ j, j < 8 ∨ 0x5a ≤ j → s'.mem j = s.mem j := by
  let s0 : State := ⟨s.mem, fun j ↦ [h0, i, pw, bw].getD j 0⟩
  obtain ⟨s', hrun, hval, -, -, hmem⟩ := climb_run contract c h32 fuel (e := 1) (p := 2) (base := 3)
    (b := 5) (o := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (.var 0) h0
    [.assign [4] (kec 0x4c)] n hn s0 (by simp [evalExpr, s0])
  rw [callFn, hf]
  simp only [pathBody]
  rw [hrun]
  simp only [execStmts, execStmt, kec, evalExpr, evalArgs, builtin]
  refine ⟨_, _, rfl, ?_, fun j hj ↦ hmem j hj⟩
  simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
    List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, State.set_env_self]
  rw [ofBytes_bytes _ (h32 _)]
  exact hval

/-- `fors(t, base, p)`: the root of a FORS tree, its leaf the secret at `p`, the path after it. -/
theorem fors_call (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (fuel : ℕ) (s : State) (t bw pw : Word) :
    ∃ w s', callFn contract c (fuel + 1) s 0 [t, bw, pw] = some (.ok ([w], s')) ∧
      w.bytes.take 18 = (List.range 10).foldl (climbStep c (s.read 0 8) t bw pw 1)
        ((c.keccak (s.read 0 8 ++ (bw ||| t).bytes ++ c.cd pw.toNat 18)).take 18) ∧
      ∀ j, j < 8 ∨ 0x5a ≤ j → s'.mem j = s.mem j := by
  let s0 : State := ⟨s.mem, fun j ↦ [t, bw, pw].getD j 0⟩
  let s1 : State := (s0.write 40 (ofBytes (c.cd pw.toNat 32)).bytes).write 8 (bw ||| t).bytes
  have hr : s1.read 0 0x3a = s.read 0 8 ++ (bw ||| t).bytes ++ c.cd pw.toNat 18 := by
    simp only [s1, State.read_write]
    simp [s0, ofBytes_bytes _ (Ctx.cd_length _ _ _), Ctx.cd_take_le _ _ (show 18 ≤ 32 by omega)]
    rfl
  obtain ⟨s', hrun, hval, h8, -, hmem⟩ := climb_run contract c h32 fuel (e := 0) (p := 2) (base := 1)
    (b := 4) (o := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (kec 0x3a)
    (ofBytes (c.keccak (s1.read 0 0x3a))) [.assign [3] (kec 0x4c)] 10 (by decide) s1
    (by simp [kec, evalExpr, evalArgs, builtin])
  have hpre : execStmts contract c fuel s0 forsBody = execStmts contract c fuel s1
      ((List.range 10).map (fun z ↦ levelCode 0 2 1 4 1 (if z = 0 then kec 0x3a else kec 0x4c) z) ++
        [.assign [3] (kec 0x4c)]) := by
    simp only [forsBody, List.append_assoc, List.cons_append, List.nil_append]
    simp only [execStmts, execStmt, evalExpr, evalArgs, builtin, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ]
    rfl
  rw [callFn, fors_fn]
  simp only []
  rw [hpre, hrun]
  simp only [execStmts, execStmt, kec, evalExpr, evalArgs, builtin]
  simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
    List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, State.set_env_self,
    List.map_cons, List.map_nil, State.set_mem]
  refine ⟨_, _, rfl, ?_, fun j hj ↦ ?_⟩
  · have hv : (c.keccak (s'.read 0 0x4c)).take 18 = _ := hval
    simp only [BitVec.toNat_ofNat]
    rw [ofBytes_bytes _ (h32 _), hv, ofBytes_bytes _ (h32 _), hr]
    have h18 : s1.read 0 8 = s.read 0 8 := by simp [s1, s0, State.read_write]; rfl
    rw [h18]; simp [s1, s0, List.append_assoc]
  · rw [hmem j hj]
    simp only [s1, State.write, Word.bytes_length]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

end leanSphincs.Evm
