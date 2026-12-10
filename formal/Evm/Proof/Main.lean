import Evm.Proof.Swar
import Evm.Proof.Climb
import Evm.Proof.Bytes

/-!
# The body of `verify`

The length check, the digest, the 16 FORS trees, the three layers, the comparison with the root.
-/

namespace leanSphincs.Evm

/-- `if iszero(e) { mstore(0, 0) return(0, 32) }` -/
def rejectUnless (e : Expr) : Stmt :=
  .cond (.op .iszero [e]) [.expr (.op .mstore [.lit 0, .lit 0]), .expr (.op .ret [.lit 0, .lit 32])]

/-- The two words of `0x00 ‖ 40 ‖ context` after `root`. -/
def FRAME1 : ℕ := 0x286c65616e535048494e43533a6e31383a68352e352e31383a6b3136613130
def FRAME2 : ℕ := 0x4e43533a6e31383a68352e352e31383a6b313661313077313676333654333430

/-- FORS tree `i`: its root at `0x88 + 18 i`. -/
def forsStmt (i : ℕ) : Stmt :=
  .expr (.op .mstore [.lit (0x88 + 18 * i), .call 0
    [.op .or [.lit (0x400 * i), .op .and [.op .shr [.lit (246 - 10 * i), .var 7], .lit 1023]],
     .var 12, .op .add [.var 6, .lit (18 + 198 * i)]]])

/-- A layer: the one-time key of the leaf `leaf` signs `h`, then the climb to its tree's root. -/
def layerStmts (w ok offW offP f : ℕ) : List Stmt :=
  [.decl [w, ok] (some (.call 2 [.var 13, .op .add [.var 6, .lit offW],
     .op .or [.var 11, .op .shl [.lit 64, .var 9]]])),
   rejectUnless (.var ok),
   .assign [13] (.call f [.var w, .var 9, .op .add [.var 6, .lit offP], .op .or [.var 11, .lit (2 * 2 ^ 96)]])]

/-- To the next layer: the leaf and tree from `tree`, the layer address. -/
def nextLayer (mask k L : ℕ) : List Stmt :=
  [.assign [9] (.op .and [.var 8, .lit mask]), .assign [8] (.op .shr [.lit k, .var 8]),
   .assign [11] (.op .or [.op .or [.var 10, .lit (L * 2 ^ 168)], .op .shl [.lit 104, .var 8]])]

def MASK18 : ℕ := (2 ^ 144 - 1) * 2 ^ 112

def headStmts : List Stmt :=
  [rejectUnless (.op .eq [.var 5, .lit 5646]),
   .decl [6] (some (.var 4)),
   .expr (.op .mstore [.lit 0, .op .calldataload [.var 6]]),
   .expr (.op .mstore [.lit 18, .var 0]),
   .expr (.op .mstore [.lit 36, .var 1]),
   .expr (.op .mstore [.lit 54, .lit FRAME1]),
   .expr (.op .mstore [.lit 64, .lit FRAME2]),
   .expr (.op .mstore [.lit 96, .var 2]),
   .expr (.op .mstore [.lit 128, .var 3]),
   .decl [7] (some (.op .keccak256 [.lit 0, .lit 132])),
   .expr (.op .mstore [.lit 0, .var 0]),
   .decl [8] (some (.op .and [.op .shr [.lit 72, .var 7], .lit 0x7fffff])),
   .decl [9] (some (.op .and [.op .shr [.lit 64, .var 7], .lit 31])),
   .decl [10] (some (.op .shl [.lit 176, .op .shr [.lit 112, .var 0]])),
   .decl [11] (some (.op .or [.var 10, .op .shl [.lit 104, .var 8]])),
   .expr (.op .mstore [.lit 96, .var 0]),
   .expr (.op .mstore [.lit 104, .op .or [.var 11, .op .or [.lit (4 * 2 ^ 96), .op .shl [.lit 64, .var 9]]]]),
   .decl [12] (some (.op .or [.var 11, .op .or [.lit (3 * 2 ^ 96), .op .shl [.lit 64, .var 9]]]))]

def mainBody : List Stmt :=
  headStmts ++ (List.range 16).map forsStmt ++
  [.decl [13] (some (.op .keccak256 [.lit 96, .lit 328]))] ++
  layerStmts 14 15 3186 3838 3 ++ nextLayer 31 5 1 ++
  layerStmts 16 17 3928 4580 3 ++ nextLayer 0x3ffff 18 2 ++
  layerStmts 18 19 4670 5322 4 ++
  [.expr (.op .mstore [.lit 0, .op .and [.op .eq [.op .and [.var 13, .lit MASK18], .var 1],
     .op .iszero [.op .or [.op .shl [.lit 144, .var 0], .op .shl [.lit 32, .var 3]]]]]),
   .expr (.op .ret [.lit 0, .lit 32])]

set_option maxRecDepth 100000 in
theorem main_body : contract.body = mainBody := rfl

/-! ### The header -/

/-- The variables of the body at the start. -/
def initState (P root m0 m1 off len : Word) : State :=
  ⟨fun _ ↦ 0, fun j ↦ [P, root, m0, m1, off, len].getD j 0⟩

theorem reject_run (P : Program) (c : Ctx) (fuel : ℕ) (s : State) (e : Expr) (v : Word)
    (he : evalExpr P c fuel s e = some (.ok ([v], s))) (rest : List Stmt) :
    execStmts P c fuel s (rejectUnless e :: rest) =
      if v = 0 then some (.error (Word.bytes 0)) else execStmts P c fuel s rest := by
  simp only [rejectUnless, execStmts, execStmt, evalExpr, evalArgs, he, builtin]
  by_cases hv : v = 0
  · simp [hv, State.read_write]
  · simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.headD_cons, hv,
      decide_false, Bool.false_eq_true, ite_false]
    rfl

/-- The digest input: `R ‖ P ‖ root ‖ FRAME ‖ m`. -/
def digestInput (c : Ctx) (P root m0 m1 : Word) (off : ℕ) : Bytes :=
  c.cd off 18 ++ P.bytes.take 18 ++ root.bytes.take 18 ++ (Word.bytes (BitVec.ofNat 256 FRAME1)).take 10 ++
    Word.bytes (BitVec.ofNat 256 FRAME2) ++ m0.bytes ++ m1.bytes.take 4

theorem head_run (c : Ctx) (fuel : ℕ) (P root m0 m1 off : Word) :
    ∃ s, execStmts contract c fuel (initState P root m0 m1 off (BitVec.ofNat 256 5646)) headStmts =
        some (.ok (.normal, s)) ∧
      s.env 0 = P ∧ s.env 1 = root ∧ s.env 3 = m1 ∧ s.env 6 = off ∧
      s.env 7 = ofBytes (c.keccak (digestInput c P root m0 m1 off.toNat)) ∧
      s.env 8 = (s.env 7 >>> 72) &&& 0x7fffff#256 ∧ s.env 9 = (s.env 7 >>> 64) &&& 31#256 ∧
      s.env 10 = (P >>> 112) <<< 176 ∧ s.env 11 = s.env 10 ||| (s.env 8 <<< 104) ∧
      s.env 12 = s.env 11 ||| (BitVec.ofNat 256 (3 * 2 ^ 96) ||| (s.env 9 <<< 64)) ∧
      s.read 0 8 = P.bytes.take 8 ∧
      s.read 0x60 40 = P.bytes.take 8 ++
        (s.env 11 ||| (BitVec.ofNat 256 (4 * 2 ^ 96) ||| (s.env 9 <<< 64))).bytes := by
  rw [headStmts, reject_run _ _ _ _ _ 1 (by simp [evalExpr, evalArgs, builtin, initState])]
  rw [ite_eq_right (by decide)]
  simp only [execStmts, execStmt, evalExpr, evalArgs, builtin, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons,
    List.foldl_nil, List.append_nil]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp [State.set, initState]; done)
  all_goals try (simp [State.set, initState, State.read_write, digestInput,
    ofBytes_bytes _ (Ctx.cd_length _ _ _), Ctx.cd_take_le _ _ (show 18 ≤ 32 by omega)]; done)
  all_goals simp [State.read_write, initState]

/-! ### The FORS trees -/

/-- The index of FORS tree `i`, with the tree number above it. -/
def forsIndex (d0 : Word) (i : ℕ) : Word :=
  BitVec.ofNat 256 (0x400 * i) ||| ((d0 >>> (246 - 10 * i)) &&& 1023#256)

/-- The root of FORS tree `i`, 18 bytes. -/
def forsRoot (c : Ctx) (P8 : Bytes) (d0 base pw : Word) (i : ℕ) : Bytes :=
  let t := forsIndex d0 i
  let q := pw + BitVec.ofNat 256 (18 + 198 * i)
  (List.range 10).foldl (climbStep c P8 t base q 1)
    ((c.keccak (P8 ++ (base ||| t).bytes ++ c.cd q.toNat 18)).take 18)

theorem forsStmt_run (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (fuel : ℕ) (s : State) (i : ℕ)
    (hi : i < 16) :
    ∃ s', execStmt contract c (fuel + 1) s (forsStmt i) = some (.ok (.normal, s')) ∧ s'.env = s.env ∧
      (∀ j, j < 8 ∨ (0x5a ≤ j ∧ j < 0x88 + 18 * i) ∨ 0x88 + 18 * i + 32 ≤ j → s'.mem j = s.mem j) ∧
      s'.read (0x88 + 18 * i) 18 = forsRoot c (s.read 0 8) (s.env 7) (s.env 12) (s.env 6) i := by
  obtain ⟨w, s2, hcall, hw, hmem⟩ := fors_call c h32 fuel s (forsIndex (s.env 7) i) (s.env 12)
    (s.env 6 + BitVec.ofNat 256 (18 + 198 * i))
  have henv : s2.env = s.env := callFn_env hcall
  refine ⟨s2.write (0x88 + 18 * i) w.bytes, ?_, by simp [henv], fun j hj ↦ ?_, ?_⟩
  · simp only [forsStmt, execStmt, evalExpr, evalArgs, builtin, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ, List.append_nil]
    have hidx : BitVec.ofNat 256 (1024 * i) ||| s.env 7 >>> (BitVec.ofNat 256 (246 - 10 * i)).toNat &&&
        1023#256 = forsIndex (s.env 7) i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    rw [hidx, hcall]
    simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.toNat_ofNat]
    congr 4; omega
  · simp only [State.write, Word.bytes_length]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hmem j (by omega)]
  · rw [State.read_write_inside _ _ (by omega) (by simp), Nat.sub_self, List.drop_zero, hw]
    rfl

theorem forsStmts_run (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (fuel : ℕ) (rest : List Stmt) :
    ∀ (k a : ℕ) (s : State), a + k ≤ 16 →
      ∃ s', execStmts contract c (fuel + 1) s ((List.range' a k).map forsStmt ++ rest) =
          execStmts contract c (fuel + 1) s' rest ∧ s'.env = s.env ∧
        (∀ j, j < 8 ∨ (0x5a ≤ j ∧ j < 0x88 + 18 * a) ∨ 0x88 + 18 * (a + k) + 14 ≤ j → s'.mem j = s.mem j) ∧
        s'.read (0x88 + 18 * a) (18 * k) =
          (List.range' a k).flatMap (forsRoot c (s.read 0 8) (s.env 7) (s.env 12) (s.env 6))
  | 0, a, s, _ => ⟨s, rfl, rfl, fun _ _ ↦ rfl, rfl⟩
  | k + 1, a, s, h => by
    obtain ⟨s1, e1, v1, m1, r1⟩ := forsStmt_run c h32 fuel s a (by omega)
    obtain ⟨s', e2, v2, m2, r2⟩ := forsStmts_run c h32 fuel rest k (a + 1) s1 (by omega)
    have h8 : s1.read 0 8 = s.read 0 8 := State.read_congr fun j _ hj ↦ m1 j (.inl (by omega))
    refine ⟨s', ?_, v2.trans v1, fun j hj ↦ ?_, ?_⟩
    · rw [List.range'_succ, List.map_cons, List.cons_append, execStmts, e1]; exact e2
    · rw [m2 j (by omega), m1 j (by omega)]
    · rw [show 18 * (k + 1) = 18 + 18 * k by ring, State.read_add, List.range'_succ, List.flatMap_cons,
        show 0x88 + 18 * a + 18 = 0x88 + 18 * (a + 1) by ring, r2, h8, v1,
        State.read_congr (s := s1) fun j h1 h2 ↦ m2 j (.inr (.inl ⟨by omega, by omega⟩)), r1]

/-! ### A layer -/

theorem sumWord_ne (D : Word) : sumWord D = 0 ↔ digitSum D ≠ 340 := by
  rw [sumWord_eq]; split_ifs with h <;> simp [h]

theorem layer_run (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (fuel : ℕ) (s : State)
    (w ok offW offP f n : ℕ) (hf : contract.fns[f]? = some ⟨4, [4], pathBody n⟩) (hn : 1 ≤ n)
    (hw : w ≠ ok) (hw13 : 13 < w) (hok13 : 13 < ok) (h60 : s.read 0x60 8 = s.read 0 8) (rest : List Stmt) :
    let pwW := s.env 6 + BitVec.ofNat 256 offW
    let bw := s.env 11 ||| s.env 9 <<< 64
    let D := wotsDigits c (s.read 0 8) (s.env 13) pwW bw
    ∃ s', (digitSum D ≠ 340 →
        execStmts contract c (fuel + 2) s (layerStmts w ok offW offP f ++ rest) = some (.error (Word.bytes 0))) ∧
      (digitSum D = 340 →
        execStmts contract c (fuel + 2) s (layerStmts w ok offW offP f ++ rest) =
          execStmts contract c (fuel + 2) s' rest) ∧
      (s'.env 13).bytes.take 18 = (List.range n).foldl
        (climbStep c (s.read 0 8) (s.env 9) (s.env 11 ||| BitVec.ofNat 256 (2 * 2 ^ 96))
          (s.env 6 + BitVec.ofNat 256 offP) 0)
        ((c.keccak (s.read 0 8 ++ (bw ||| BitVec.ofNat 256 (1 * 2 ^ 96)).bytes ++
          (List.range 36).flatMap (endVal c (s.read 0 8 ++ bw.bytes.take 27) pwW D))).take 18) ∧
      (∀ y, y ≠ w → y ≠ ok → y ≠ 13 → s'.env y = s.env y) ∧
      (∀ j, j < 8 ∨ (0x5a ≤ j ∧ j < 0x68) ∨ 0x31e ≤ j → s'.mem j = s.mem j) := by
  intro pwW bw D
  obtain ⟨h, okv, s1, hc1, hh, hok, hm1⟩ := wots_call c h32 fuel s (s.env 13) pwW bw
  have he1 := callFn_env hc1
  let s2 := (s1.set w h).set ok okv
  have e2 : ∀ y, y ≠ w → y ≠ ok → s2.env y = s.env y := by
    intro y hy1 hy2; simp [s2, State.set, hy1, hy2, he1]
  obtain ⟨w', s3, hc3, hv3, hm3⟩ := path_call c h32 (fuel + 1) f n hf hn s2 h (s2.env 9)
    (s2.env 6 + BitVec.ofNat 256 offP) (s2.env 11 ||| BitVec.ofNat 256 (2 * 2 ^ 96))
  have he3 := callFn_env hc3
  have hstep1 : execStmt contract c (fuel + 2) s (.decl [w, ok] (some (.call 2 [.var 13,
      .op .add [.var 6, .lit offW], .op .or [.var 11, .op .shl [.lit 64, .var 9]]]))) =
      some (.ok (.normal, s2)) := by
    simp only [execStmt, evalExpr, evalArgs, builtin, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append, List.append_nil]
    rw [show (64#256).toNat = 64 from rfl]
    exact hc1 ▸ rfl
  have hstep2 : execStmt contract c (fuel + 2) s2 (.assign [13] (.call f [.var w, .var 9,
      .op .add [.var 6, .lit offP], .op .or [.var 11, .lit (2 * 2 ^ 96)]])) =
      some (.ok (.normal, s3.set 13 w')) := by
    simp only [execStmt, evalExpr, evalArgs, builtin, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append, List.append_nil]
    have hw2 : s2.env w = h := by simp [s2, State.set, hw]
    rw [hw2]
    exact hc3 ▸ rfl
  have hok2 : s2.env ok = okv := by simp [s2, State.set]
  have hrun : execStmts contract c (fuel + 2) s (layerStmts w ok offW offP f ++ rest) =
      if okv = 0 then some (.error (Word.bytes 0))
      else execStmts contract c (fuel + 2) (s3.set 13 w') rest := by
    rw [layerStmts, List.cons_append, execStmts, hstep1]
    simp only [List.cons_append, List.nil_append]
    rw [reject_run _ _ _ _ _ okv (by simp [evalExpr, hok2])]
    split_ifs
    · rfl
    · rw [execStmts, hstep2]
  have hz : okv = 0 ↔ digitSum D ≠ 340 := by rw [hok]; exact sumWord_ne D
  refine ⟨s3.set 13 w', fun hD ↦ ?_, fun hD ↦ ?_, ?_, fun y h1 h2 h3 ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hrun, ite_eq_left (hz.2 hD)]
  · rw [hrun, ite_eq_right (fun h0 ↦ hz.1 h0 hD)]
  · have h8 : s2.read 0 8 = s.read 0 8 :=
      State.read_congr fun j _ hj ↦ by simp only [s2, State.set]; exact hm1 j (.inl (by omega))
    simp only [State.set, ite_eq_left]
    rw [hv3, h8, e2 9 (by omega) (by omega), e2 11 (by omega) (by omega), e2 6 (by omega) (by omega), hh, h60]
  · simp [State.set, h3, he3, e2 y h1 h2]
  · simp only [State.set]
    rw [hm3 j (by omega)]
    simp only [s2, State.set]
    exact hm1 j (by omega)

/-! ### Between layers -/

theorem nextLayer_run (P : Program) (c : Ctx) (fuel : ℕ) (s : State) (mask k L : ℕ) (hk : k < 256)
    (rest : List Stmt) :
    execStmts P c fuel s (nextLayer mask k L ++ rest) = execStmts P c fuel
      (((s.set 9 (s.env 8 &&& BitVec.ofNat 256 mask)).set 8 (s.env 8 >>> k)).set 11
        ((s.env 10 ||| BitVec.ofNat 256 (L * 2 ^ 168)) ||| (s.env 8 >>> k) <<< 104)) rest := by
  have hk' : (BitVec.ofNat 256 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [nextLayer, List.cons_append, List.nil_append, execStmts, execStmt, evalExpr, evalArgs, builtin,
    List.getD_cons_zero, List.getD_cons_succ, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons,
    List.foldl_nil, List.append_nil, hk', show (BitVec.ofNat 256 104).toNat = 104 from rfl]
  simp [State.set]

/-! ### What the body computes -/

/-- The digits a one-time key signs: the hash of the 18-byte message `m`. -/
def digitsOf (c : Ctx) (P8 m : Bytes) (pw bw : Word) : Word :=
  ofBytes (c.keccak (P8 ++ (bw ||| BitVec.ofNat 256 (7 * 2 ^ 96)).bytes ++ m ++ c.cd pw.toNat 4))

theorem wotsDigits_eq (c : Ctx) (P8 : Bytes) (M pw bw : Word) :
    wotsDigits c P8 M pw bw = digitsOf c P8 (M.bytes.take 18) pw bw := rfl

/-- Whether the one-time signature of a layer is well formed (its digits sum to 340). -/
def layerOk (c : Ctx) (P8 : Bytes) (off : Word) (m : Bytes) (leaf lay : Word) (offW : ℕ) : Prop :=
  digitSum (digitsOf c P8 m (off + BitVec.ofNat 256 offW) (lay ||| leaf <<< 64)) = 340

/-- The root a layer reaches: the one-time public key of `m`, then the climb of height `n`. -/
def layerVal (c : Ctx) (P8 : Bytes) (off : Word) (m : Bytes) (leaf lay : Word) (offW offP n : ℕ) : Bytes :=
  let pwW := off + BitVec.ofNat 256 offW
  let bw := lay ||| leaf <<< 64
  let D := digitsOf c P8 m pwW bw
  (List.range n).foldl (climbStep c P8 leaf (lay ||| BitVec.ofNat 256 (2 * 2 ^ 96)) (off + BitVec.ofNat 256 offP) 0)
    ((c.keccak (P8 ++ (bw ||| BitVec.ofNat 256 (1 * 2 ^ 96)).bytes ++
      (List.range 36).flatMap (endVal c (P8 ++ bw.bytes.take 27) pwW D))).take 18)

/-- The verifier, as a function: what `verify` computes when the length is right. -/
structure Trace where
  d0 : Word
  tree0 : Word
  leaf0 : Word
  tail : Word
  lay0 : Word

def trace (c : Ctx) (P root m0 m1 off : Word) : Trace :=
  let d0 := ofBytes (c.keccak (digestInput c P root m0 m1 off.toNat))
  let tree0 := (d0 >>> 72) &&& 0x7fffff#256
  let tail := (P >>> 112) <<< 176
  ⟨d0, tree0, (d0 >>> 64) &&& 31#256, tail, tail ||| (tree0 <<< 104)⟩

/-- The three layers and the final comparison, from the FORS public key `h0` on. -/
def layers (c : Ctx) (P8 : Bytes) (off root P m1 : Word) (h0 : Bytes) (leaf0 lay0 tree0 tail : Word) : Prop :=
  let h1 := layerVal c P8 off h0 leaf0 lay0 3186 3838 5
  let leaf1 := tree0 &&& BitVec.ofNat 256 31
  let tree1 := tree0 >>> 5
  let lay1 := (tail ||| BitVec.ofNat 256 (1 * 2 ^ 168)) ||| tree1 <<< 104
  let h2 := layerVal c P8 off h1 leaf1 lay1 3928 4580 5
  let leaf2 := tree1 &&& BitVec.ofNat 256 262143
  let tree2 := tree1 >>> 18
  let lay2 := (tail ||| BitVec.ofNat 256 (2 * 2 ^ 168)) ||| tree2 <<< 104
  let h3 := layerVal c P8 off h2 leaf2 lay2 4670 5322 18
  layerOk c P8 off h0 leaf0 lay0 3186 ∧ layerOk c P8 off h1 leaf1 lay1 3928 ∧
    layerOk c P8 off h2 leaf2 lay2 4670 ∧
    ofBytes (h3 ++ List.replicate 14 0) = root ∧ (P <<< 144 ||| m1 <<< 32) = 0

/-- The verifier, as a function: what `verify` computes when the length is right. -/
def cverify (c : Ctx) (P root m0 m1 off : Word) : Prop :=
  let T := trace c P root m0 m1 off
  let P8 := P.bytes.take 8
  let base := T.lay0 ||| (BitVec.ofNat 256 (3 * 2 ^ 96) ||| T.leaf0 <<< 64)
  let h0 := (c.keccak (P8 ++ (T.lay0 ||| (BitVec.ofNat 256 (4 * 2 ^ 96) ||| T.leaf0 <<< 64)).bytes ++
    (List.range 16).flatMap (forsRoot c P8 T.d0 base off))).take 18
  layers c P8 off root P m1 h0 T.leaf0 T.lay0 T.tree0 T.tail

/-- What stays fixed across the layers. -/
def Fixed (s r : State) : Prop :=
  (∀ y, y ∈ [0, 1, 3, 6, 10] → s.env y = r.env y) ∧ s.read 0 8 = r.read 0 8 ∧ s.read 0x60 8 = r.read 0 8

theorem layer_next (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (fuel : ℕ) (r s : State)
    (w ok offW offP f n mask k L : ℕ) (hf : contract.fns[f]? = some ⟨4, [4], pathBody n⟩) (hn : 1 ≤ n)
    (hw : w ≠ ok) (hw13 : 13 < w) (hok13 : 13 < ok) (hk : k < 256) (hs : Fixed s r) (rest : List Stmt) :
    let m := (s.env 13).bytes.take 18
    (¬ layerOk c (r.read 0 8) (r.env 6) m (s.env 9) (s.env 11) offW →
      execStmts contract c (fuel + 2) s (layerStmts w ok offW offP f ++ (nextLayer mask k L ++ rest)) =
        some (.error (Word.bytes 0))) ∧
    (layerOk c (r.read 0 8) (r.env 6) m (s.env 9) (s.env 11) offW →
      ∃ s', execStmts contract c (fuel + 2) s (layerStmts w ok offW offP f ++ (nextLayer mask k L ++ rest)) =
          execStmts contract c (fuel + 2) s' rest ∧ Fixed s' r ∧
        (s'.env 13).bytes.take 18 = layerVal c (r.read 0 8) (r.env 6) m (s.env 9) (s.env 11) offW offP n ∧
        s'.env 9 = s.env 8 &&& BitVec.ofNat 256 mask ∧ s'.env 8 = s.env 8 >>> k ∧
        s'.env 11 = (r.env 10 ||| BitVec.ofNat 256 (L * 2 ^ 168)) ||| (s.env 8 >>> k) <<< 104) := by
  intro m
  obtain ⟨hfe, h0, h60⟩ := hs
  obtain ⟨s2, rej, acc, val, env, mem⟩ := layer_run c h32 fuel s w ok offW offP f n hf hn hw hw13 hok13
    (h60.trans h0.symm) (nextLayer mask k L ++ rest)
  have hD : wotsDigits c (s.read 0 8) (s.env 13) (s.env 6 + BitVec.ofNat 256 offW) (s.env 11 ||| s.env 9 <<< 64) =
      digitsOf c (r.read 0 8) m (r.env 6 + BitVec.ofNat 256 offW) (s.env 11 ||| s.env 9 <<< 64) := by
    rw [wotsDigits_eq, h0, hfe 6 (by simp)]
  rw [hD] at rej acc val
  refine ⟨fun hn' ↦ rej hn', fun hy ↦ ?_⟩
  have e2 : ∀ y, y < 13 → s2.env y = s.env y := fun y hy ↦ env y (by omega) (by omega) (by omega)
  refine ⟨_, (acc hy).trans (nextLayer_run _ _ _ _ _ _ _ hk rest), ⟨fun y hy ↦ ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [← hfe y (by simp [hy])]
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp [State.set, e2]
  · simp only [State.read_set]; rw [← h0]; exact State.read_congr fun j _ hj ↦ mem j (.inl (by omega))
  · simp only [State.read_set]; rw [← h60]
    exact State.read_congr fun j h1 h2 ↦ mem j (.inr (.inl ⟨by omega, by omega⟩))
  · simp only [State.set, ite_eq_right (show (13 : ℕ) ≠ 11 by omega), ite_eq_right (show (13 : ℕ) ≠ 8 by omega),
      ite_eq_right (show (13 : ℕ) ≠ 9 by omega)]
    rw [val, layerVal, h0, hfe 6 (by simp)]
  · simp [State.set, e2]
  · simp [State.set, e2]
  · simp [State.set, e2, hfe 10 (by simp)]

def finalStmts : List Stmt :=
  [.expr (.op .mstore [.lit 0, .op .and [.op .eq [.op .and [.var 13, .lit MASK18], .var 1],
     .op .iszero [.op .or [.op .shl [.lit 144, .var 0], .op .shl [.lit 32, .var 3]]]]]),
   .expr (.op .ret [.lit 0, .lit 32])]

theorem bool_and (A B : Prop) [Decidable A] [Decidable B] :
    ((if A then 1 else 0 : Word) &&& if B then 1 else 0) = if A ∧ B then 1 else 0 := by
  by_cases a : A <;> by_cases b : B <;> simp [a, b]

theorem final_run (P : Program) (c : Ctx) (fuel : ℕ) (s : State) :
    execStmts P c fuel s finalStmts = some (.error (Word.bytes (open Classical in
      if ofBytes ((s.env 13).bytes.take 18 ++ List.replicate 14 0) = s.env 1 ∧
        (s.env 0 <<< 144 ||| s.env 3 <<< 32) = 0 then 1 else 0))) := by
  simp only [finalStmts, execStmts, execStmt, evalExpr, evalArgs, builtin, List.getD_cons_zero,
    List.getD_cons_succ, List.cons_append, List.nil_append, List.append_nil]
  rw [show (BitVec.ofNat 256 144).toNat = 144 from rfl, show (BitVec.ofNat 256 32).toNat = 32 from rfl,
    show (BitVec.ofNat 256 0).toNat = 0 from rfl, MASK18, and_top18]
  simp only [decide_eq_true_eq]
  rw [bool_and, State.read_write_inside _ _ (le_refl 0) (by simp), Nat.sub_self, List.drop_zero,
    List.take_of_length_le (by simp)]

theorem layers_run (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (r s : State) (hs : Fixed s r) :
    execStmts contract c 8 s (layerStmts 14 15 3186 3838 3 ++ (nextLayer 31 5 1 ++
      (layerStmts 16 17 3928 4580 3 ++ (nextLayer 262143 18 2 ++ (layerStmts 18 19 4670 5322 4 ++
        finalStmts))))) =
      some (.error (Word.bytes (open Classical in
        if layers c (r.read 0 8) (r.env 6) (r.env 1) (r.env 0) (r.env 3) ((s.env 13).bytes.take 18)
          (s.env 9) (s.env 11) (s.env 8) (r.env 10) then 1 else 0))) := by
  show execStmts contract c (6 + 2) s _ = _
  obtain ⟨rej1, acc1⟩ := layer_next c h32 6 r s 14 15 3186 3838 3 5 31 5 1 path5_fn (by omega) (by omega)
    (by omega) (by omega) (by omega) hs _
  by_cases k1 : layerOk c (r.read 0 8) (r.env 6) ((s.env 13).bytes.take 18) (s.env 9) (s.env 11) 3186
  swap
  · rw [rej1 k1, ite_eq_right (fun h ↦ k1 h.1)]
  obtain ⟨sB, eB, fixB, valB, e9B, e8B, e11B⟩ := acc1 k1
  rw [eB]
  obtain ⟨rej2, acc2⟩ := layer_next c h32 6 r sB 16 17 3928 4580 3 5 262143 18 2 path5_fn (by omega)
    (by omega) (by omega) (by omega) (by omega) fixB _
  rw [valB, e9B, e11B] at rej2 acc2
  by_cases k2 : layerOk c (r.read 0 8) (r.env 6)
      (layerVal c (r.read 0 8) (r.env 6) ((s.env 13).bytes.take 18) (s.env 9) (s.env 11) 3186 3838 5)
      (s.env 8 &&& BitVec.ofNat 256 31)
      ((r.env 10 ||| BitVec.ofNat 256 (1 * 2 ^ 168)) ||| (s.env 8 >>> 5) <<< 104) 3928
  swap
  · rw [rej2 k2, ite_eq_right (fun h ↦ k2 h.2.1)]
  obtain ⟨sC, eC, fixC, valC, e9C, e8C, e11C⟩ := acc2 k2
  rw [eC]
  obtain ⟨hfe, h0, h60⟩ := fixC
  obtain ⟨sD, rej3, acc3, val3, env3, mem3⟩ := layer_run c h32 6 sC 18 19 4670 5322 4 18 path18_fn (by omega)
    (by omega) (by omega) (by omega) (h60.trans h0.symm) finalStmts
  rw [wotsDigits_eq, h0, hfe 6 (by simp), e9C, e11C, e8B] at rej3 acc3
  rw [h0, hfe 6 (by simp), e9C, e11C, e8B, wotsDigits_eq, valC] at val3
  by_cases k3 : layerOk c (r.read 0 8) (r.env 6) (List.take 18 (sC.env 13).bytes)
      ((s.env 8 >>> 5) &&& BitVec.ofNat 256 262143)
      ((r.env 10 ||| BitVec.ofNat 256 (2 * 2 ^ 168)) ||| (s.env 8 >>> 5 >>> 18) <<< 104) 4670
  swap
  · rw [rej3 k3, ite_eq_right (fun h ↦ k3 (by rw [valC]; exact h.2.2.1))]
  rw [acc3 k3, final_run]
  have q : ∀ y, y ∈ [0, 1, 3] → sD.env y = r.env y := fun y hy ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [env3 y (by omega) (by omega) (by omega), hfe y (by simp; omega)]
  rw [q 0 (by simp), q 1 (by simp), q 3 (by simp), val3]
  rw [valC] at k3
  simp only [layers, k1, k2, k3, true_and]
  rfl

/-! ### The whole body -/

theorem body_run (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (P root m0 m1 off : Word) :
    execStmts contract c 8 (initState P root m0 m1 off (BitVec.ofNat 256 5646)) mainBody =
      some (.error (Word.bytes (open Classical in if cverify c P root m0 m1 off then 1 else 0))) := by
  obtain ⟨s0, e0, hP, hroot, hm1, hoff, hd, h8, h9, h10, h11, h12, hr0, hr60⟩ := head_run c 8 P root m0 m1 off
  simp only [mainBody, List.append_assoc, List.cons_append, List.nil_append]
  rw [execStmts_append, e0]
  dsimp only
  obtain ⟨s1, e1, v1, m1', r1⟩ := forsStmts_run c h32 7 _ 16 0 s0 (by omega)
  rw [List.range_eq_range', e1, execStmts]
  simp only [execStmt, evalExpr, evalArgs, builtin, List.getD_cons_zero, List.getD_cons_succ,
    List.cons_append, List.nil_append, List.append_nil, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons,
    List.foldl_nil]
  rw [show (96#256).toNat = 96 from rfl, show (328#256).toNat = 328 from rfl]
  set sA := s1.set 13 (ofBytes (c.keccak (s1.read 96 328))) with hsA
  have hAenv : ∀ y, y < 13 → sA.env y = s0.env y := fun y hy ↦ by
    simp [sA, State.set, v1, show y ≠ 13 by omega]
  have hs1_60 : s1.read 96 40 = s0.read 96 40 :=
    State.read_congr fun j h1 h2 ↦ m1' j (.inr (.inl ⟨by omega, by omega⟩))
  have hs0_60 : s0.read 96 8 = s0.read 0 8 := by
    have := congrArg (List.take 8) hr60
    rw [show 40 = 8 + 32 from rfl, State.read_add, List.take_left' (by simp [State.read])] at this
    rw [this, hr0, List.take_left' (by simp)]
  have hfixA : Fixed sA s0 := by
    refine ⟨fun y hy ↦ hAenv y (by simp at hy; omega), ?_, ?_⟩
    · simp only [sA, State.read_set]; exact State.read_congr fun j _ hj ↦ m1' j (.inl (by omega))
    · simp only [sA, State.read_set]; rw [← hs0_60]
      exact State.read_congr fun j h1 h2 ↦ m1' j (.inr (.inl ⟨by omega, by omega⟩))
  have hA13 : (sA.env 13).bytes = c.keccak (s0.read 96 40 ++
      (List.range' 0 16).flatMap (forsRoot c (s0.read 0 8) (s0.env 7) (s0.env 12) (s0.env 6))) := by
    simp only [sA, State.set, ite_eq_left]
    rw [ofBytes_bytes _ (h32 _), show 328 = 40 + 288 from rfl, State.read_add, hs1_60]
    rw [show 96 + 40 = 0x88 + 18 * 0 from rfl, show 288 = 18 * 16 from rfl, r1]
  have eT : trace c P root m0 m1 off = ⟨s0.env 7, s0.env 8, s0.env 9, s0.env 10, s0.env 11⟩ := by
    rw [h11, h10, h9, h8, hd]; simp only [trace]
  have hbase : s0.env 11 ||| (BitVec.ofNat 256 (3 * 2 ^ 96) ||| s0.env 9 <<< 64) = s0.env 12 := h12.symm
  have hcv : cverify c P root m0 m1 off = layers c (s0.read 0 8) (s0.env 6) root P m1
      ((sA.env 13).bytes.take 18) (s0.env 9) (s0.env 11) (s0.env 8) (s0.env 10) := by
    simp only [cverify]
    rw [eT]
    dsimp only
    rw [← hr60, ← hr0, ← hoff, hbase, List.range_eq_range', ← hA13]
  rw [hcv, ← hroot, ← hP, ← hm1, ← hAenv 9 (by omega), ← hAenv 11 (by omega), ← hAenv 8 (by omega)]
  exact layers_run c h32 s0 sA hfixA

end leanSphincs.Evm

namespace leanSphincs.Evm

/-- **The contract computes `cverify`.** Whatever Keccak is (as long as it outputs 32 bytes), `verify`
returns the word 1 exactly when the signature has the right length and `cverify` holds, and 0 otherwise. -/
theorem run_eq (c : Ctx) (h32 : ∀ d, (c.keccak d).length = 32) (P root m0 m1 off len : Word) :
    run contract c [P, root, m0, m1, off, len] =
      some (Word.bytes (open Classical in
        if len = BitVec.ofNat 256 5646 ∧ cverify c P root m0 m1 off then 1 else 0)) := by
  by_cases hl : len = BitVec.ofNat 256 5646
  · subst hl
    have := body_run c h32 P root m0 m1 off
    rw [run, main_body, show (⟨fun _ ↦ 0, fun i ↦ [P, root, m0, m1, off, BitVec.ofNat 256 5646].getD i 0⟩ : State) =
      initState P root m0 m1 off (BitVec.ofNat 256 5646) from rfl, this]
    by_cases hc : cverify c P root m0 m1 off <;> simp [hc]
  · have hr := reject_run contract c 8 ⟨fun _ ↦ 0, fun i ↦ [P, root, m0, m1, off, len].getD i 0⟩
      (.op .eq [.var 5, .lit 5646]) 0 (by simp [evalExpr, evalArgs, builtin, hl])
    rw [run, main_body, mainBody, headStmts]
    simp only [List.cons_append]
    rw [hr]
    simp [hl]

end leanSphincs.Evm
