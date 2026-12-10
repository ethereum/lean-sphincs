import Evm.Proof.Chain

/-!
# `wots(M, p, base) -> h, ok`

The digits of `M`, whether they sum to 340, the 36 chains to their ends, the hash of the ends.
-/

namespace leanSphincs.Evm

/-- The nibble masks and the multiplier of the digit sum. -/
def M4 : ℕ := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def M8 : ℕ := 0xff00ff00ff00ff00ff00ff00ff00ff00ff
def ONES : ℕ := 0x100010001000100010001000100010001

/-- The digit-sum block: `ok` is whether the 36 nibbles above bit 112 of `digits` sum to 340. -/
def sumCode : Stmt :=
  .block [.decl [6] (some (.op .shr [.lit 112, .var 5])),
    .assign [6] (.op .add [.op .and [.var 6, .lit M4], .op .and [.op .shr [.lit 4, .var 6], .lit M4]]),
    .assign [6] (.op .add [.op .and [.var 6, .lit M8], .op .and [.op .shr [.lit 8, .var 6], .lit M8]]),
    .assign [4] (.op .eq [.op .and [.op .shr [.lit 128, .op .mul [.var 6, .lit ONES]], .lit 0xffff],
      .lit 340])]

/-- Chain `i`: its index into the address, its end after the ends before it. -/
def chainBlock (i : ℕ) : Stmt :=
  .block [.expr (.op .mstore [.lit 0x23, .lit (i * 2 ^ 248)]),
    .expr (.op .mstore [.lit (0x88 + 18 * i),
      .call 1 [if i = 0 then .var 5 else .op .shl [.lit (4 * i), .var 5],
        .op .calldataload [.op .add [.var 1, .lit (4 + 18 * i)]]]])]

def wotsHead : List Stmt :=
  [.expr (.op .mstore [.lit 8, .op .or [.var 2, .lit (7 * 2 ^ 96)]]),
   .expr (.op .mstore [.lit 0x28, .var 0]),
   .expr (.op .calldatacopy [.lit 0x3a, .var 1, .lit 4]),
   .decl [5] (some (.op .keccak256 [.lit 0, .lit 0x3e])),
   .expr (.op .mstore [.lit 0x68, .op .or [.var 2, .lit (1 * 2 ^ 96)]]),
   .expr (.op .mstore [.lit 8, .var 2]),
   sumCode]

def wotsBody : List Stmt :=
  wotsHead ++ ((List.range 36).map chainBlock ++ [.assign [3] (.op .keccak256 [.lit 0x60, .lit 688])])

set_option maxRecDepth 100000 in
theorem wots_fn : contract.fns[2]? = some ⟨3, [3, 4], wotsBody⟩ := rfl

/-! ### One chain -/

/-- Digit `i` of a word, 4 bits from the top. -/
theorem digit_shl (D : Word) (i : ℕ) (hi : i < 64) :
    (if i = 0 then D else D <<< (4 * i)).toNat / 2 ^ 252 = D.toNat / 2 ^ (252 - 4 * i) % 16 := by
  split_ifs with h
  · subst h; have := D.isLt; simp only [Nat.mul_zero, Nat.sub_zero]; omega
  · rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have e1 : 2 ^ 256 = 2 ^ (256 - 4 * i) * 2 ^ (4 * i) := by rw [← pow_add]; congr 1; omega
    have e2 : 2 ^ 252 = 2 ^ (252 - 4 * i) * 2 ^ (4 * i) := by rw [← pow_add]; congr 1; omega
    have e3 : 2 ^ (256 - 4 * i) = 2 ^ (252 - 4 * i) * 16 := by
      rw [show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_add]; congr 1; omega
    rw [e1, Nat.mul_mod_mul_right, e2, Nat.mul_div_mul_right _ _ (by positivity), e3,
      Nat.mod_mul_right_div_self]

/-- The end of chain `i`: from its digit to 14, the 35 bytes before the chain index in memory. -/
def endVal (c : Ctx) (P35 : Bytes) (pw D : Word) (i : ℕ) : Bytes :=
  chainVal c.keccak (P35 ++ [i.toUInt8, 0, 0, 0])
    (c.cd ((pw + BitVec.ofNat 256 (4 + 18 * i)).toNat) 18) (D.toNat / 2 ^ (252 - 4 * i) % 16)

theorem top_bytes (i : ℕ) (hi : i < 256) :
    (Word.bytes (BitVec.ofNat 256 (i * 2 ^ 248))).take 4 = [i.toUInt8, 0, 0, 0] := by
  have h1 : i * 2 ^ 248 < 2 ^ 256 := by omega
  simp [Word.bytes, Spec.be, List.range_succ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply UInt8.toNat_inj.1; simp; omega)

theorem chainBlock_run (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (fuel : ℕ) (s : State) (i : ℕ)
    (hi : i < 36) :
    ∃ s', execStmt contract c (fuel + 1) s (chainBlock i) = some (.ok (.normal, s')) ∧ s'.env = s.env ∧
      (∀ j, j < 0x23 ∨ (0x48 ≤ j ∧ j < 0x88 + 18 * i) ∨ 0x88 + 18 * i + 32 ≤ j → s'.mem j = s.mem j) ∧
      s'.read (0x88 + 18 * i) 18 = endVal c (s.read 0 35) (s.env 1) (s.env 5) i := by
  set s1 := s.write 0x23 (Word.bytes (BitVec.ofNat 256 (i * 2 ^ 248)))
  obtain ⟨w, s2, hcall, hw, hmem⟩ := chain_call c h32 fuel s1 (if i = 0 then s.env 5 else s.env 5 <<< (4 * i))
    (ofBytes (c.cd ((s.env 1 + BitVec.ofNat 256 (4 + 18 * i)).toNat) 32))
  have henv : s2.env = s.env := (callFn_env hcall).trans rfl
  have harg : ∀ s' : State, s'.env = s.env →
      evalExpr contract c (fuel + 1) s' (if i = 0 then .var 5 else .op .shl [.lit (4 * i), .var 5]) =
        some (.ok ([if i = 0 then s.env 5 else s.env 5 <<< (4 * i)], s')) := by
    intro s' hs
    split_ifs <;> simp [evalExpr, evalArgs, builtin, hs]
    congr 1; omega
  refine ⟨s2.write (0x88 + 18 * i) w.bytes, ?_, by simp [henv], ?_, ?_⟩
  · have h35 : (35#256).toNat = 35 := rfl
    simp only [chainBlock, execStmt, execStmts, evalExpr, evalArgs, builtin, h35, List.cons_append,
      List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
    rw [harg (s.write 35 (Word.bytes (BitVec.ofNat 256 (i * 2 ^ 248)))) rfl]
    simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, State.write_env]
    rw [hcall]
    simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
      List.append_nil, BitVec.toNat_ofNat]
    congr 4; omega
  · intro j hj
    simp only [State.write, Word.bytes_length]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hmem j (by omega)]
    simp only [s1, State.write, Word.bytes_length]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · rw [State.read_write_inside _ _ (by omega) (by simp), Nat.sub_self, List.drop_zero, hw]
    have hpre : s1.read 0 39 = s.read 0 35 ++ [i.toUInt8, 0, 0, 0] := by
      rw [show (39 : ℕ) = 35 + 4 by rfl, State.read_add]
      have ht := top_bytes i (by omega)
      simp only [Nat.reducePow] at ht
      simp only [s1, State.read_write]
      simp [ht]
    rw [hpre, ofBytes_bytes _ (Ctx.cd_length _ _ _), Ctx.cd_take_le _ _ (by omega : 18 ≤ 32),
      digit_shl _ _ (by omega)]
    rfl

theorem chainBlocks_run (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (fuel : ℕ) (rest : List Stmt) :
    ∀ (k a : ℕ) (s : State), a + k ≤ 36 →
      ∃ s', execStmts contract c (fuel + 1) s ((List.range' a k).map chainBlock ++ rest) =
          execStmts contract c (fuel + 1) s' rest ∧ s'.env = s.env ∧
        (∀ j, j < 0x23 ∨ (0x48 ≤ j ∧ j < 0x88 + 18 * a) ∨ 0x88 + 18 * (a + k) + 14 ≤ j →
          s'.mem j = s.mem j) ∧
        s'.read (0x88 + 18 * a) (18 * k) =
          (List.range' a k).flatMap (endVal c (s.read 0 35) (s.env 1) (s.env 5))
  | 0, a, s, _ => ⟨s, rfl, rfl, fun _ _ ↦ rfl, rfl⟩
  | k + 1, a, s, h => by
    obtain ⟨s1, e1, v1, m1, r1⟩ := chainBlock_run c h32 fuel s a (by omega)
    obtain ⟨s', e2, v2, m2, r2⟩ := chainBlocks_run c h32 fuel rest k (a + 1) s1 (by omega)
    have h35 : s1.read 0 35 = s.read 0 35 := State.read_congr fun j _ hj ↦ m1 j (.inl (by omega))
    refine ⟨s', ?_, v2.trans v1, fun j hj ↦ ?_, ?_⟩
    · rw [List.range'_succ, List.map_cons, List.cons_append, execStmts, e1]; exact e2
    · rw [m2 j (by omega), m1 j (by omega)]
    · rw [show 18 * (k + 1) = 18 + 18 * k by ring, State.read_add, List.range'_succ, List.flatMap_cons,
        show 0x88 + 18 * a + 18 = 0x88 + 18 * (a + 1) by ring, r2, h35, v1,
        State.read_congr (s := s1) fun j h1 h2 ↦ m2 j (.inr (.inl ⟨by omega, by omega⟩)), r1]

/-- What the digit-sum block computes from the digits word. -/
def sumWord (D : Word) : Word :=
  let d0 := D >>> 112
  let d1 := (d0 &&& BitVec.ofNat 256 M4) + ((d0 >>> 4) &&& BitVec.ofNat 256 M4)
  let d2 := (d1 &&& BitVec.ofNat 256 M8) + ((d1 >>> 8) &&& BitVec.ofNat 256 M8)
  if ((d2 * BitVec.ofNat 256 ONES) >>> 128 &&& 0xffff#256) = 340#256 then 1 else 0

theorem wots_head (c : Ctx) (fuel : ℕ) (s : State) (M pw bw : Word) :
    ∃ s7, execStmts contract c fuel ⟨s.mem, fun j ↦ [M, pw, bw].getD j 0⟩ wotsHead =
        some (.ok (.normal, s7)) ∧
      s7.env 1 = pw ∧
      s7.env 5 = ofBytes (c.keccak (s.read 0 8 ++ (bw ||| BitVec.ofNat 256 (7 * 2 ^ 96)).bytes ++
        M.bytes.take 18 ++ c.cd pw.toNat 4)) ∧
      s7.env 4 = sumWord (s7.env 5) ∧
      s7.mem = (((((⟨s.mem, fun _ ↦ 0⟩ : State).write 8 (bw ||| BitVec.ofNat 256 (7 * 2 ^ 96)).bytes).write
        0x28 M.bytes).write 0x3a (c.cd pw.toNat 4)).write 0x68 (bw ||| BitVec.ofNat 256 (1 * 2 ^ 96)).bytes
        |>.write 8 bw.bytes).mem := by
  simp only [wotsHead, sumCode, execStmts, execStmt, evalExpr, evalArgs, builtin, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ, List.zip_cons_cons, List.zip_nil_right,
    List.foldl_cons, List.foldl_nil, List.append_nil]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · simp [State.set]
  · simp [State.set, State.read_write]; rfl
  · simp [State.set, sumWord, M4, M8, ONES]
  · rfl

theorem State.read_of_mem {s t : State} (h : s.mem = t.mem) (p n : ℕ) : s.read p n = t.read p n := by
  simp [State.read, h]

/-- The digits word of `wots`. -/
def wotsDigits (c : Ctx) (P8 : Bytes) (M pw bw : Word) : Word :=
  ofBytes (c.keccak (P8 ++ (bw ||| BitVec.ofNat 256 (7 * 2 ^ 96)).bytes ++ M.bytes.take 18 ++ c.cd pw.toNat 4))

/-- `wots(M, p, base)`: the hash of the 36 chain ends after the key address, and the digit-sum
check. -/
theorem wots_call (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (fuel : ℕ) (s : State) (M pw bw : Word) :
    ∃ h ok s', callFn contract c (fuel + 2) s 2 [M, pw, bw] = some (.ok ([h, ok], s')) ∧
      h.bytes = c.keccak (s.read 0x60 8 ++ (bw ||| BitVec.ofNat 256 (1 * 2 ^ 96)).bytes ++
        (List.range 36).flatMap (endVal c (s.read 0 8 ++ bw.bytes.take 27) pw
          (wotsDigits c (s.read 0 8) M pw bw))) ∧
      ok = sumWord (wotsDigits c (s.read 0 8) M pw bw) ∧
      ∀ j, j < 8 ∨ (0x48 ≤ j ∧ j < 0x68) ∨ 0x88 + 18 * 36 + 14 ≤ j → s'.mem j = s.mem j := by
  obtain ⟨s7, e7, h1, h5, h4, hm⟩ := wots_head c (fuel + 1) s M pw bw
  obtain ⟨s', e', v', m', r'⟩ := chainBlocks_run c h32 fuel [.assign [3] (.op .keccak256 [.lit 0x60, .lit 688])]
    36 0 s7 (by omega)
  have r35 : s7.read 0 35 = s.read 0 8 ++ bw.bytes.take 27 := by
    rw [State.read_of_mem hm]; simp [State.read_write]; rfl
  have r60 : s'.read 0x60 40 = s.read 0x60 8 ++ (bw ||| BitVec.ofNat 256 (1 * 2 ^ 96)).bytes := by
    rw [State.read_congr fun j h1 h2 ↦ m' j (.inr (.inl ⟨by omega, by omega⟩)), State.read_of_mem hm]
    simp [State.read_write]; rfl
  rw [callFn, wots_fn]
  simp only [wotsBody]
  rw [execStmts_append, e7]
  simp only [List.range_eq_range']
  rw [e']
  simp only [execStmts, execStmt, evalExpr, evalArgs, builtin, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons,
    List.foldl_nil, List.map_cons, List.map_nil, State.set_env_self, BitVec.toNat_ofNat, State.set_mem]
  refine ⟨_, _, _, rfl, ?_, ?_, fun j hj ↦ ?_⟩
  · rw [ofBytes_bytes _ (h32 _), show (688 : ℕ) = 40 + 18 * 36 by rfl,
      show (96 % 2 ^ 256 : ℕ) = 96 by norm_num, show ((40 + 18 * 36) % 2 ^ 256 : ℕ) = 40 + 18 * 36 by norm_num,
      State.read_add, r60,
      show 0x60 + 40 = 0x88 + 18 * 0 by rfl, r', r35, h1, h5]
    rfl
  · rw [State.set_env_ne _ _ (by decide), v', h4, h5]; rfl
  · rw [m' j (by omega), hm]
    simp only [State.write, Word.bytes_length, Ctx.cd_length]
    split_ifs <;> first | rfl | (exfalso; omega)

end leanSphincs.Evm
