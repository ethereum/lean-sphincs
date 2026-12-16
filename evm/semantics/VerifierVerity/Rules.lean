import VerifierVerity.Model

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256)
open EvmYul.EVM (Cₘ X C' δ α memoryExpansionCost)
open EvmYul.EVM.Proof

variable {prog : Bridge.Program}

theorem at_bound {pc : Nat} {bs : List UInt8} (h : At prog.code pc bs) (hne : bs ≠ []) :
    pc + bs.length < 2^256 := by
  obtain ⟨tail, he⟩ := h
  have len := congrArg List.length he
  rw [List.length_drop, List.length_append] at len
  have := prog.small
  have := List.length_pos_of_ne_nil hne
  omega

theorem pc_add {c cap pc xs m g e} (r : Rep prog c cap pc xs m g e) {delta : Nat}
    (h : pc + delta < 2^256) : (e.pc + UInt256.ofNat delta).toNat = pc + delta := by
  change (e.pc.toNat + delta % 2^256) % 2^256 = _
  rw [r.pos, Nat.mod_eq_of_lt (show delta < 2^256 by omega), Nat.mod_eq_of_lt h]

theorem Rep.decode {c cap pc xs m g e} (r : Rep prog c cap pc xs m g e) {tag : UInt8}
    {tail : List UInt8} {op : Opcode} (atpc : At prog.code pc (tag :: tail))
    (dec : EvmYul.EVM.parseInstr tag = some op) (width : EvmYul.EVM.argOnNBytesOfInstr op = 0) :
    decodeAt e = (op, none) := by
  obtain ⟨lt, byte⟩ := read_tag r.code atpc
  simp only [decodeAt, EvmYul.EVM.decode, r.pos, ByteArray.get?, dite_eq_left lt]
  change (do let instr ← EvmYul.EVM.parseInstr (e.executionEnv.code[pc]);
             let w := EvmYul.EVM.argOnNBytesOfInstr instr
             some (instr, if w == 0 then none else some (EvmYul.uInt256OfByteArray
               (e.executionEnv.code.extract' pc.succ (pc.succ+w)), w))).getD _ = _
  rw [byte, dec]
  simp [width]

theorem Rep.credit {c cap pc xs m g e} (r : Rep prog c cap pc xs m g e) : g ≤ e.gasAvailable.toNat := by
  have b := r.bound
  have q := Nat.div_le_div_right (c := 512) (Nat.mul_le_mul b b)
  have p := r.paid
  simp only [memCost, sq, Cₘ, GasConstants.Gmemory, Cₘ.QuadraticCeofficient] at p
  omega

theorem debit_nat {e : Frame} {fee : Nat} (h : fee ≤ e.gasAvailable.toNat) :
    (debit e fee).gasAvailable.toNat = e.gasAvailable.toNat - fee := by
  have lt : fee < 2^256 := h.trans_lt e.gasAvailable.val.isLt
  change (e.gasAvailable.toBitVec - BitVec.ofNat 256 fee).toNat = _
  rw [BitVec.toNat_sub_of_not_usubOverflow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  · rfl
  · simp only [BitVec.usubOverflow, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, not_lt]
    exact h

theorem gas_two {e : Frame} {exp fee : Nat} (h : exp + fee ≤ e.gasAvailable.toNat) :
    (debit (debit e exp) fee).gasAvailable.toNat = e.gasAvailable.toNat - exp - fee := by
  rw [debit_nat (by rw [debit_nat (by omega)]; omega), debit_nat (by omega)]

theorem gas_le {e : Frame} {exp fee : Nat} (h : exp + fee ≤ e.gasAvailable.toNat) :
    (debit (debit e exp) fee).gasAvailable.toNat ≤ e.gasAvailable.toNat := by
  rw [gas_two h]
  omega

/-- The instructions that YP (159) forbids in a static frame, apart from CALL. -/
def writes : List Opcode :=
  [.CREATE, .CREATE2, .SSTORE, .SELFDESTRUCT, .LOG0, .LOG1, .LOG2, .LOG3, .LOG4, .TSTORE]

/-- The last two conjuncts make the static-mode check of `Z` pass whatever `perm` is. -/
def Checks (prog : Bridge.Program) (e : Frame) (op : Opcode) : Prop :=
  (op = .JUMP → X.notIn e.stack[0]? (jumps prog) = false) ∧
  (op = .JUMPI → e.stack[1]? ≠ some ⟨0⟩ → X.notIn e.stack[0]? (jumps prog) = false) ∧
  op ≠ .RETURNDATACOPY ∧ op ≠ .SSTORE ∧ op.isCreate = false ∧ op ∉ writes ∧ op ≠ .CALL

def Safe (op : Opcode) : Prop :=
  op ≠ .JUMP ∧ op ≠ .JUMPI ∧ op ≠ .RETURNDATACOPY ∧ op ≠ .SSTORE ∧ op.isCreate = false ∧
  op ∉ [.RETURN, .REVERT] ∧ op ∉ [.STOP, .SELFDESTRUCT] ∧ op ∉ writes ∧ op ≠ .CALL

instance (op : Opcode) : Decidable (Safe op) := by unfold Safe writes; infer_instance

theorem checks_of_safe (e : Frame) {op : Opcode} (h : Safe op) : Checks prog e op :=
  ⟨fun eq => (h.1 eq).elim, fun eq => (h.2.1 eq).elim, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

theorem checks_return (e : Frame) : Checks prog e .RETURN := by
  simp [Checks, writes, EvmYul.Operation.isCreate]

theorem checks_jump {e : Frame} (h : X.notIn e.stack[0]? (jumps prog) = false) : Checks prog e .JUMP := by
  simp [Checks, writes, EvmYul.Operation.isCreate, h]

theorem checks_branch {e : Frame} (h : e.stack[1]? ≠ some ⟨0⟩ → X.notIn e.stack[0]? (jumps prog) = false) :
    Checks prog e .JUMPI := by
  exact ⟨by simp, fun _ => h, by decide, by decide, rfl, by decide, by decide⟩

theorem Checks.static {e : Frame} {op : Opcode} (h : Checks prog e op) (s : EvmYul.Stack UInt256) :
    EvmYul.EVM.Proof.W op s = false := by
  obtain ⟨_, _, _, _, _, nw, ncall⟩ := h
  simp only [writes] at nw
  simp [EvmYul.EVM.Proof.W, nw, ncall]

theorem accept {c cap pc xs m g e} (r : Rep prog c cap pc xs m g e)
    {op : Opcode} {fee exp ins outs : Nat}
    (cost : C' (debit e exp) op = fee) (mem : memoryExpansionCost e op = exp)
    (di : δ op = some ins) (ao : α op = some outs)
    (safe : Checks prog e op) (depth : ins ≤ xs.length) (fit : xs.length - ins + outs ≤ 1024)
    (paid : exp + fee ≤ e.gasAvailable.toNat) : Z (jumps prog) op e = .ok (debit e exp, fee) := by
  have pay₁ : exp ≤ e.gasAvailable.toNat := by omega
  have pay₂ : fee ≤ (debit e exp).gasAvailable.toNat := by rw [debit_nat pay₁]; omega
  have hj : ¬ (op = .JUMP ∧ X.notIn e.stack[0]? (jumps prog)) := fun h => by
    have := safe.1 h.1
    exact Bool.false_ne_true (this.symm.trans h.2)
  have hb : ¬ (op = .JUMPI ∧ e.stack[1]? ≠ some ⟨0⟩ ∧ X.notIn e.stack[0]? (jumps prog)) := fun h => by
    have := safe.2.1 h.1 h.2.1
    exact Bool.false_ne_true (this.symm.trans h.2.2)
  have len : e.stack.length = xs.length := by rw [r.stack, List.length_map]
  have nw := safe.static e.stack
  obtain ⟨_, _, nr, ns, nc, -, -⟩ := safe
  unfold debit at cost pay₂ ⊢
  simp only [Z, mem, not_lt.mpr pay₁, cost, not_lt.mpr pay₂, di, ao, Option.getD_some, len,
    not_lt.mpr depth, hj, hb, nr, ns, nc, not_lt.mpr fit, nw, reduceCtorEq,
    and_false, false_and, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure]

theorem plain {c cap pc xs m g e} (r : Rep prog c cap pc xs m g e)
    {op : Opcode} {arg : Option (UInt256 × Nat)} {fee delta ins outs : Nat} {ys : List Wd}
    (dec : decodeAt e = (op, arg)) (cost : ∀ s : Frame, C' s op = fee)
    (mem : ∀ s : Frame, memoryExpansionCost s op = 0)
    (di : δ op = some ins) (ao : α op = some outs)
    (safe : Safe op) (depth : ins ≤ xs.length) (fit : xs.length - ins + outs ≤ 1024)
    (depth' : ys.length ≤ 1024) (paid : fee ≤ g) (pos : pc + delta < 2^256)
    (st : ∀ (f : Frame) (k : Nat), f.stack = xs.map liftW → f.executionEnv = e.executionEnv → f.pc = e.pc →
      StepOk (k+1) fee (op, arg) f ((stepPre fee f).replaceStackAndIncrPC (ys.map liftW) delta)) :
    ∃ e', Move prog e e' ∧ Rep prog c cap (pc + delta) ys m (g-fee) e' := by
  have h := paid.trans r.credit
  have hz := accept r (cost (debit e 0)) (mem e) di ao (checks_of_safe e safe) depth fit (by omega)
  refine ⟨_, ⟨fun k => X_succ_of_continue dec hz (st (debit e 0) k r.stack rfl rfl) ?_,
    rfl, gas_le (e := e) (exp := 0) (fee := fee) (by omega)⟩,
    r.code, r.data, r.value, pc_add r pos, rfl, r.reads, r.active, r.bound, ?_, depth', r.small⟩
  · simp only [H, ite_eq_right safe.2.2.2.2.2.1, ite_eq_right safe.2.2.2.2.2.2.1]
  · change g - fee + memCost cap ≤ (debit (debit e 0) fee).gasAvailable.toNat + Cₘ e.activeWords
    have z := debit_nat (e := e) (Nat.zero_le _)
    rw [debit_nat (by omega), z]
    have := r.paid
    omega

end Comparison.Ve
