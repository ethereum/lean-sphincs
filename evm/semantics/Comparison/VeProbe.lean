import Comparison.ProbeBlock
import Comparison.ProbeTrace
import VerifierVerity.Push

namespace Comparison.Ve.Probe
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256 MachineState)
open EvmYul.EVM (C' δ α memoryExpansionCost parseInstr argOnNBytesOfInstr)
open EvmYul.EVM.Proof

def load (e : Frame) (i : Nat) : Wd :=
  (e.toMachineState.lookupMemory (.ofNat i)).toBitVec

/-- The ordinary probe instructions change only these four fields. -/
def post (e : Frame) (n left : Nat) (ys : List Wd) : Frame :=
  { e with
    pc := .ofNat (e.pc.toNat + n), gasAvailable := .ofNat left
    stack := ys.map liftW, execLength := e.execLength + n }

private theorem roundtrip (x : UInt256) : UInt256.ofNat x.toNat = x := by
  simp only [UInt256.ofNat, UInt256.toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable {e : Frame} {xs ys : List Wd} {byte : UInt8} {x y : Wd} {jumps : Array UInt256}
  {k fee ins outs : Nat} {op : Opcode}

private theorem decode (fetch : e.executionEnv.code[e.pc.toNat]? = some byte)
    (dec : parseInstr byte = some op) (width : argOnNBytesOfInstr op = 0) :
    decodeAt e = (op, none) := by
  obtain ⟨lt, h⟩ := getElem?_eq_some_iff.mp fetch
  have found : e.executionEnv.code.get? e.pc.toNat = some byte := by
    rw [ByteArray.get?, dite_eq_left lt]
    exact congrArg some h
  simp only [decodeAt, EvmYul.EVM.decode, found, dec, Option.bind_eq_bind, Option.bind_some,
    width, beq_self_eq_true, ite_true, Option.getD_some]

private theorem checks (stack : e.stack = xs.map liftW) (cost : C' e op = fee)
    (mem : memoryExpansionCost e op = 0) (di : δ op = some ins) (ao : α op = some outs)
    (safe : Safe op) (depth : ins ≤ xs.length) (fit : xs.length - ins + outs ≤ 1024)
    (paid : fee ≤ e.gasAvailable.toNat) : Z jumps op e = .ok (e, fee) := by
  have z : e.gasAvailable - UInt256.ofNat 0 = e.gasAvailable := by
    apply UInt256.ext
    exact BitVec.sub_zero _
  have len : e.stack.length = xs.length := by rw [stack, List.length_map]
  obtain ⟨nj, nb, nr, ns, nc, -, -, nw, ncall⟩ := safe
  have static : EvmYul.EVM.Proof.W op e.stack = false := by
    simp only [writes] at nw
    simp [EvmYul.EVM.Proof.W, nw, ncall]
  simp only [Z, mem, Nat.not_lt_zero, z, cost, not_lt.mpr paid, di, ao, Option.getD_some,
    len, not_lt.mpr depth, not_lt.mpr fit, nj, nb, nr, ns, nc, static, reduceCtorEq,
    and_false, false_and, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure]

private theorem stepped (paid : fee ≤ e.gasAvailable.toNat) :
    (stepPre fee e).replaceStackAndIncrPC (ys.map liftW) =
      post e 1 (e.gasAvailable.toNat - fee) ys := by
  have pos : UInt256.ofNat (e.pc.toNat + 1) = e.pc + UInt256.ofNat 1 := by
    apply UInt256.ext
    apply BitVec.eq_of_toNat_eq
    rfl
  unfold post
  rw [pos, ← debit_nat paid, roundtrip]
  rfl

private theorem execute (fetch : e.executionEnv.code[e.pc.toNat]? = some byte)
    (stack : e.stack = xs.map liftW) (dec : parseInstr byte = some op)
    (width : argOnNBytesOfInstr op = 0) (cost : C' e op = fee) (mem : memoryExpansionCost e op = 0)
    (di : δ op = some ins) (ao : α op = some outs) (safe : Safe op)
    (depth : ins ≤ xs.length) (fit : xs.length - ins + outs ≤ 1024) (paid : fee ≤ e.gasAvailable.toNat)
    (st : StepOk (k+1) fee (op, none) e ((stepPre fee e).replaceStackAndIncrPC (ys.map liftW))) :
    XStep jumps (k+1) e (post e 1 (e.gasAvailable.toNat - fee) ys) := by
  refine ⟨fee, ?_⟩
  unfold XStepAt
  rw [decode fetch dec width, ← stepped paid]
  refine ⟨e, checks stack cost mem di ao safe depth fit paid, st, ?_⟩
  simp only [H, ite_eq_right safe.2.2.2.2.2.1, ite_eq_right safe.2.2.2.2.2.2.1]

private theorem binary (fetch : e.executionEnv.code[e.pc.toNat]? = some byte)
    (stack : e.stack = (x :: y :: xs).map liftW) (height : (x :: y :: xs).length ≤ 1024)
    (paid : 3 ≤ e.gasAvailable.toNat) {F : UInt256 → UInt256 → UInt256} {z : Wd}
    (dec : parseInstr byte = some op) (width : argOnNBytesOfInstr op = 0) (cost : C' e op = 3)
    (mem : memoryExpansionCost e op = 0) (di : δ op = some 2) (ao : α op = some 1) (safe : Safe op)
    (hop : ∀ s : Frame, EvmYul.EVM.step (k+1) 3 (some (op, none)) s =
      EvmYul.EVM.execBinOp F (stepPre 3 s)) (result : F (liftW x) (liftW y) = liftW z) :
    XStep jumps (k+1) e (post e 1 (e.gasAvailable.toNat - 3) (z :: xs)) := by
  simp only [List.length_cons] at height
  refine execute fetch stack dec width cost mem di ao safe (by simp)
    (by simp only [List.length_cons]; omega) paid ?_
  rw [List.map_cons, ← result]
  exact step_binOp hop stack

private theorem mload (fetch : e.executionEnv.code[e.pc.toNat]? = some 0x51)
    (stack : e.stack = (x :: xs).map liftW) (height : (x :: xs).length ≤ 1024)
    (paid : 3 ≤ e.gasAvailable.toNat) (fits : x.toNat + 32 ≤ 32 * e.activeWords.toNat) :
    XStep jumps (k+1) e (post e 1 (e.gasAvailable.toNat - 3) (load e x.toNat :: xs)) := by
  have active : UInt256.ofNat (MachineState.M e.activeWords.toNat x.toNat 32) = e.activeWords := by
    change UInt256.ofNat (max e.activeWords.toNat ((x.toNat + 32 + 31) / 32)) = _
    rw [max_eq_left (by omega), roundtrip]
  have mem : memoryExpansionCost e .MLOAD = 0 := by
    simp [memoryExpansionCost, memoryExpansionCost.μᵢ', stack, active]
  refine execute (ins := 1) (outs := 1) fetch stack rfl rfl rfl mem rfl rfl (by decide) (by simp)
    (by simpa using height) paid ?_
  have raw : StepOk (k+1) 3 (.MLOAD, none) e
      ({ stepPre 3 e with activeWords := .ofNat (MachineState.M e.activeWords.toNat x.toNat 32) }
        |>.replaceStackAndIncrPC (e.toMachineState.lookupMemory (liftW x) :: xs.map liftW)) := by
    unfold StepOk Step
    conv_lhs => rw [show e = { e with stack := (x :: xs).map liftW } by rw [← stack]]
    rfl
  rw [active] at raw
  have addr : UInt256.ofNat x.toNat = liftW x := roundtrip (liftW x)
  rw [List.map_cons, load, addr]
  exact raw

private theorem one (fetch : e.executionEnv.code[e.pc.toNat]? = some byte)
    (stack : e.stack = xs.map liftW) (height : xs.length ≤ 1024) {left : Nat}
    (run : Window.One (load e) e.activeWords.toNat byte e.gasAvailable.toNat xs left ys) :
    XStep jumps (k+1) e (post e 1 left ys) := by
  cases run with
  | gas paid space =>
    refine execute (op := .GAS) (ins := 0) (outs := 1) fetch stack rfl rfl rfl
      (by simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self])
      rfl rfl (by decide) (Nat.zero_le _) space paid ?_
    have g : liftW (BitVec.ofNat 256 (e.gasAvailable.toNat - 2)) = (stepPre 2 e).gasAvailable := by
      rw [← debit_nat paid]
      exact roundtrip (debit e 2).gasAvailable
    rw [List.map_cons, g, ← stack]
    rfl
  | push0 paid space =>
    obtain ⟨dec, width, p, sem⟩ := push0_op
    refine execute fetch stack dec width (p.cost e) (p.mem e) p.di p.ao p.safe
      (Nat.zero_le _) space paid ?_
    unfold StepOk Step
    rw [p.step, sem, List.map_cons, ← stack]
    rfl
  | @dup _ xs x n paid space get =>
    obtain ⟨op, dec, width, p, sem⟩ := dup_op n
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp get
    refine execute fetch stack dec width (p.cost e) (p.mem e) p.di p.ao p.safe lt (by omega) paid ?_
    obtain ⟨len, last⟩ := dup_list (l := xs.map liftW) (k := n.val) (by rw [List.length_map]; exact lt)
    unfold StepOk Step
    rw [p.step, sem]
    simp only [EvmYul.dup, stepPre, stack, len, ↓reduceIte, last, List.getElem_map, eq, List.map_cons]
  | @swap _ xs x y n paid get =>
    obtain ⟨op, dec, width, p, sem⟩ := swap_op n
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp get
    simp only [List.length_cons] at height
    refine execute fetch stack dec width (p.cost e) (p.mem e) p.di p.ao p.safe
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) paid ?_
    obtain ⟨len, last⟩ := swap_list (l := xs.map liftW) (k := n.val) (x := liftW x)
      (by rw [List.length_map]; exact lt)
    unfold StepOk Step
    rw [p.step, sem]
    simp only [EvmYul.swap, stepPre, stack, List.map_cons, len, ↓reduceIte, last, List.getElem_map,
      eq, List.map_set]
  | mload paid fits => exact mload fetch stack height paid fits
  | add paid =>
    exact binary (op := .ADD) (F := UInt256.add) fetch stack height paid rfl rfl rfl
      (by simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self])
      rfl rfl (by decide) (fun _ => rfl) (lift_add _ _)
  | and paid =>
    exact binary (op := .AND) (F := UInt256.land) fetch stack height paid rfl rfl rfl
      (by simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self])
      rfl rfl (by decide) (fun _ => rfl) (lift_and _ _)
  | sub paid =>
    exact binary (op := .SUB) (F := UInt256.sub) fetch stack height paid rfl rfl rfl
      (by simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self])
      rfl rfl (by decide) (fun _ => rfl) (lift_sub _ _)

private theorem bounds {read : Nat → Wd} {words g left : Nat}
    (run : Window.One read words byte g xs left ys) (height : xs.length ≤ 1024) :
    left ≤ g ∧ ys.length ≤ 1024 := by
  cases run <;> simp only [List.length_cons, List.length_set] at * <;> omega

private theorem nat_of_lt {n : Nat} (lt : n < 2^256) : (UInt256.ofNat n).toNat = n :=
  Nat.mod_eq_of_lt lt

private theorem post_cons {n g left : Nat} (lt : e.pc.toNat + 1 < 2^256) :
    post (post e 1 g xs) n left ys = post e (n+1) left ys := by
  simp only [post, nat_of_lt lt, Nat.add_assoc, Nat.add_comm 1]

/-- Native nonhalting execution, using one unit of iterator fuel per byte. The jump
set is arbitrary because no instruction in an ordinary block consults it. -/
theorem block {e : Frame} {bs : Bytes} {xs ys : List Wd} {left rem : Nat}
    (jumps : Array UInt256) (fuel : 1 ≤ rem)
    (code : Eth.Harness.Probe.Region e.executionEnv.code e.pc.toNat bs)
    (fit : e.pc.toNat + bs.length < 2^256) (stack : e.stack = xs.map liftW) (height : xs.length ≤ 1024)
    (run : Window.Block (load e) e.activeWords.toNat bs e.gasAvailable.toNat xs left ys) :
    ∃ trace, XRuns jumps (rem + bs.length) e trace rem (post e bs.length left ys) ∧
      (post e bs.length left ys).pc.toNat = e.pc.toNat + bs.length ∧
      (post e bs.length left ys).gasAvailable.toNat = left := by
  induction bs generalizing e xs with
  | nil =>
    cases run
    refine ⟨[], ?_, nat_of_lt fit, nat_of_lt e.gasAvailable.val.isLt⟩
    simp only [List.length_nil, post, Nat.add_zero, roundtrip, ← stack]
    exact .refl _ _
  | cons byte bs ih =>
    cases run with
    | @cons _ _ _ _ g' zs _ _ head tail =>
      obtain ⟨le, depth⟩ := bounds head height
      let f := post e 1 g' zs
      have small : e.pc.toNat + 1 < 2^256 := by simp only [List.length_cons] at fit; omega
      have pc : f.pc.toNat = e.pc.toNat + 1 := nat_of_lt small
      have gas : f.gasAvailable.toNat = g' := nat_of_lt (le.trans_lt e.gasAvailable.val.isLt)
      have step : XStep jumps (rem + bs.length) e f := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ rem + bs.length by omega)
        rw [hk]
        exact one code.head stack height head
      obtain ⟨cost, h⟩ := step
      obtain ⟨trace, tr, _, finalGas⟩ := ih (e := f) (xs := zs) (by rw [pc]; exact code.tail)
        (by rw [pc]; simp only [List.length_cons] at fit; omega) rfl depth (by rw [gas]; exact tail)
      rw [show post f bs.length left ys = post e (byte :: bs).length left ys from post_cons small]
        at tr finalGas
      exact ⟨_, .cons h tr, nat_of_lt fit, finalGas⟩

end Comparison.Ve.Probe
