module

public import Comparison.EthHelpers
public import Comparison.EthBytes

/-! PUSH0 to PUSH32, DUP1 to DUP16 and SWAP1 to SWAP16 of the local machine are steps of EthLib
at Cancun. -/

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm (EvmError instruction STACK_LIMIT)

variable {pr : Bridge.Program}

/-- A step that pays `k` of the credit, sets the stack to `ys` and moves the program counter by `n`
keeps the representation. -/
private theorem RepFor.next {c : Input} {cap pc : Nat} {xs : List Wd} {m : Mem} {g : Nat} {e : Frame}
    (h : RepFor pr c cap pc xs m g e) {k g' : Nat} (hg : g' + k ≤ g) (n : Nat) (ys : List Wd)
    (hy : ys.length ≤ STACK_LIMIT) {zs : List Wd} (hz : ys = zs) :
    RepFor pr c cap (pc + n) zs m g' { e with gas := e.gas - k, stack := ⟨ys, hy⟩, pc := e.pc + n } := by
  have cr := h.credit
  have p := h.paid
  exact { running := h.running, error := h.error, code := h.code, flags := h.flags,
          data := h.data, value := h.value, pos := by simp [h.pos], stack := hz,
          reads := h.reads, aligned := h.aligned, bound := h.bound, paid := by simp only; omega }

private theorem byte_toNat {k : Nat} (h : k < 256) : (UInt8.ofNat k).toNat = k := by
  simp; omega

/-- A charge within the gas left. -/
private theorem chargeGas_ok {e : Frame} {k : Nat} (h : k ≤ e.gas) :
    EthLib.Execution.Evm.chargeGas e k = .ok { e with gas := e.gas - k } := by
  unfold EthLib.Execution.Evm.chargeGas
  show (if e.gas < k then Except.error EvmError.outOfGas else Except.ok (e.gas - k)) >>= _ = _
  simp only [show ¬ e.gas < k by omega, ↓reduceIte]
  rfl

/-- A push onto a stack below the limit. -/
private theorem pushWord_ok {e : Frame} {x : Wd} (h : e.stack.val.length < STACK_LIMIT) :
    EthLib.Execution.Evm.pushWord e x =
      .ok { e with stack := ⟨x :: e.stack.val, Nat.succ_le_of_lt h⟩ } := by
  unfold EthLib.Execution.Evm.pushWord EthLib.Execution.Evm.Stack.push
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  rfl

/-! ## PUSH -/

private theorem pushN_ok {e : Frame} {n : Fin 33} {k : Nat}
    (hk : (if n.val = 0 then EthLib.Execution.Evm.GasCosts.OPCODE_PUSH0
      else EthLib.Execution.Evm.GasCosts.OPCODE_PUSH) = k)
    (hg : k ≤ e.gas) (hs : e.stack.val.length < STACK_LIMIT) :
    EthLib.Execution.Evm.pushN n e =
      .ok { e with gas := e.gas - k,
                   stack := ⟨EthLib.Execution.Evm.pushData e.code e.pc n :: e.stack.val,
                     Nat.succ_le_of_lt hs⟩,
                   pc := e.pc + (1 + n) } := by
  unfold EthLib.Execution.Evm.pushN
  have hs' : ({ e with gas := e.gas - k } : Frame).stack.val.length < STACK_LIMIT := hs
  rw [hk, chargeGas_ok hg, show ∀ x : Frame, (Except.ok x : Except EvmError Frame) = pure x from fun _ => rfl,
    pure_bind, pushWord_ok hs']
  rfl

private theorem push_decode {k : Nat} (lo : 95 ≤ k) (hi : k ≤ 127) :
    EthLib.Execution.Evm.Op.ofByte fork (UInt8.ofNat k) =
      some (.push ⟨k - 95, by omega⟩) := by
  have hb := byte_toNat (k := k) (by omega)
  have d : EthLib.Execution.Evm.Op.decode (UInt8.ofNat k) = some (.push ⟨k - 95, by omega⟩) := by
    unfold EthLib.Execution.Evm.Op.decode
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true (by rw [hb]; omega))]
    congr 3
    rw [hb]
  unfold EthLib.Execution.Evm.Op.ofByte
  rw [d, Option.filter_some, ite_eq_left_of_eq_true _ _ (eq_true ?_)]
  simp only [EthLib.Execution.Evm.Op.since]
  split <;> decide

/-- The immediate of PUSH, read from the code past the opcode at `pc`. -/
private theorem slice_at {pc : Nat} {t : UInt8} {code bs tail : Bytes}
    (h : code.drop pc = (t :: bs) ++ tail) : slice code (pc + 1) bs.length = bs := by
  have h1 : code.drop (pc + 1) = bs ++ tail := by
    rw [← List.drop_drop, h]; rfl
  have hl := congrArg List.length h1
  simp only [List.length_drop, List.length_append] at hl
  simp [slice, h1, show bs.length - (code.length - (pc + 1)) = 0 by omega]

private theorem push_normal_push {o : Op} (lo : 95 ≤ o.tag) (hi : o.tag ≤ 127) : NormalAt pr (modelFor pr) o := by
  intro c cap pc g s t e _ atpc depth hstep _ hcost rep
  have ht := push_step lo hi hstep
  subst ht
  dsimp only at hcost
  have hw : o.width = o.tag - 95 := by simp [Op.width, hi]
  have len : o.encode.length = 1 + (o.tag - 95) := by
    simp [Op.encode, length_be, hw]; omega
  have cr := rep.credit
  have k2 : 2 ≤ (if o.tag = 95 then 2 else 3) := by split <;> omega
  obtain ⟨tail, hat⟩ := atpc
  have imm : slice pr.code (pc + 1) (o.tag - 95) = be o.width o.imm := by
    have := slice_at hat
    rw [length_be, hw] at this; rwa [hw]
  have hd : EthLib.Execution.Evm.pushData e.code e.pc (⟨o.tag - 95, by omega⟩ : Fin 33) =
      BitVec.ofNat 256 (o.imm % 256 ^ o.width) := by
    rw [rep.code, rep.pos]
    unfold EthLib.Execution.Evm.pushData EthLib.Execution.Evm.bufferRead
    rw [rawFor, buffer_eq]
    show BitVec.ofNat 256 (EthLib.Base.ByteOrder.ofBE (slice pr.code (pc + 1) (o.tag - 95))) = _
    rw [imm, ofBE_eq, toNat_be]
  have hk : (if (⟨o.tag - 95, by omega⟩ : Fin 33).val = 0 then
      EthLib.Execution.Evm.GasCosts.OPCODE_PUSH0 else EthLib.Execution.Evm.GasCosts.OPCODE_PUSH) =
      if o.tag = 95 then 2 else 3 := by
    have e95 : (o.tag - 95 = 0) = (o.tag = 95) := propext (by omega)
    simp only [e95]
    split <;> rfl
  have hs : e.stack.val.length < STACK_LIMIT := by rw [rep.stack]; exact depth
  refine ⟨_, ⟨rep.running, dispatch (tag := UInt8.ofNat o.tag) (tail := be o.width o.imm)
    rep.code rep.pos ⟨tail, hat⟩ (push_decode lo hi) rfl
    (pushN_ok (k := if o.tag = 95 then 2 else 3) hk (by omega) hs), ⟨rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  rw [len]
  exact rep.next (k := if o.tag = 95 then 2 else 3) (by dsimp only; omega) (1 + (o.tag - 95)) _ _
    (by rw [hd, rep.stack])

/-! ## DUP -/

set_option maxRecDepth 8192 in
private theorem dup_decode {k : Nat} (lo : 128 ≤ k) (hi : k ≤ 143) :
    EthLib.Execution.Evm.Op.ofByte fork (UInt8.ofNat k) =
      some (.dup ⟨k - 128, by omega⟩) := by
  have hb := byte_toNat (k := k) (by omega)
  have d : EthLib.Execution.Evm.Op.decode (UInt8.ofNat k) = some (.dup ⟨k - 128, by omega⟩) := by
    unfold EthLib.Execution.Evm.Op.decode
    dsimp only
    rw [dite_eq_right_of_eq_false (eq_false (by rw [hb]; omega)),
      dite_eq_left_of_eq_true (eq_true (by rw [hb]; omega))]
    congr 3
    rw [hb]
  unfold EthLib.Execution.Evm.Op.ofByte
  rw [d, Option.filter_some, ite_eq_left_of_eq_true _ _ (eq_true ?_)]
  rfl

private theorem dupN_ok {e : Frame} {n : Fin 16} {v : Wd} (hg : 3 ≤ e.gas)
    (hv : e.stack.val[n.val]? = some v) (hs : e.stack.val.length < STACK_LIMIT) :
    EthLib.Execution.Evm.dupN n e =
      .ok { e with gas := e.gas - 3, stack := ⟨v :: e.stack.val, Nat.succ_le_of_lt hs⟩,
                   pc := e.pc + 1 } := by
  unfold EthLib.Execution.Evm.dupN
  have hs' : ({ e with gas := e.gas - 3 } : Frame).stack.val.length < STACK_LIMIT := hs
  have hv' : ({ e with gas := e.gas - 3 } : Frame).stack.val[n.val]? = some v := hv
  rw [chargeGas_ok (k := EthLib.Execution.Evm.GasCosts.OPCODE_DUP) hg,
    show ∀ x : Frame, (Except.ok x : Except EvmError Frame) = pure x from fun _ => rfl, pure_bind]
  simp only [EthLib.Execution.Evm.GasCosts.OPCODE_DUP, EthLib.Execution.Evm.GasCosts.VERY_LOW, hv']
  rw [pushWord_ok hs']
  rfl

private theorem push_normal_dup {o : Op} (lo : 128 ≤ o.tag) (hi : o.tag ≤ 143) : NormalAt pr (modelFor pr) o := by
  intro c cap pc g s t e _ atpc depth hstep _ hcost rep
  obtain ⟨v, hv, ht⟩ := dup_step lo hi hstep
  subst ht
  dsimp only at hcost
  have hw : o.width = 0 := by simp [Op.width, show ¬ o.tag ≤ 127 by omega]
  have len : o.encode.length = 1 := by simp [Op.encode, length_be, hw]
  have cr := rep.credit
  have hs : e.stack.val.length < STACK_LIMIT := by rw [rep.stack]; exact depth
  have hv' : e.stack.val[(⟨o.tag - 128, by omega⟩ : Fin 16).val]? = some v := by rw [rep.stack]; exact hv
  obtain ⟨tail, hat⟩ := atpc
  refine ⟨_, ⟨rep.running, dispatch (tag := UInt8.ofNat o.tag) (tail := be o.width o.imm)
    rep.code rep.pos ⟨tail, hat⟩ (dup_decode lo hi) rfl (dupN_ok (by omega) hv' hs),
    ⟨rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  rw [len]
  exact rep.next (k := 3) (by dsimp only; omega) 1 _ _ (by rw [rep.stack])

/-! ## SWAP -/

set_option maxRecDepth 8192 in
private theorem swap_decode {k : Nat} (lo : 144 ≤ k) (hi : k ≤ 159) :
    EthLib.Execution.Evm.Op.ofByte fork (UInt8.ofNat k) =
      some (.swap ⟨k - 144, by omega⟩) := by
  have hb := byte_toNat (k := k) (by omega)
  have d : EthLib.Execution.Evm.Op.decode (UInt8.ofNat k) = some (.swap ⟨k - 144, by omega⟩) := by
    unfold EthLib.Execution.Evm.Op.decode
    dsimp only
    rw [dite_eq_right_of_eq_false (eq_false (by rw [hb]; omega)),
      dite_eq_right_of_eq_false (eq_false (by rw [hb]; omega)),
      dite_eq_left_of_eq_true (eq_true (by rw [hb]; omega))]
    congr 3
    rw [hb]
  unfold EthLib.Execution.Evm.Op.ofByte
  rw [d, Option.filter_some, ite_eq_left_of_eq_true _ _ (eq_true ?_)]
  rfl

private theorem swapN_ok {e : Frame} {n : Fin 16} {top x : Wd} {rest : List Wd} (hg : 3 ≤ e.gas)
    (hst : e.stack.val = top :: rest) (hv : rest[n.val]? = some x) :
    ∃ hy, EthLib.Execution.Evm.swapN n e =
      .ok { e with gas := e.gas - 3, stack := ⟨x :: rest.set n.val top, hy⟩, pc := e.pc + 1 } := by
  unfold EthLib.Execution.Evm.swapN
  rw [chargeGas_ok (k := EthLib.Execution.Evm.GasCosts.OPCODE_SWAP) hg,
    show ∀ x : Frame, (Except.ok x : Except EvmError Frame) = pure x from fun _ => rfl, pure_bind]
  obtain ⟨pc, ⟨st, hl⟩, memory, code, flags, gas, running, message, output, returnData, state,
    substate, error⟩ := e
  dsimp only at hst
  subst hst
  refine ⟨by simpa using hl, ?_⟩
  simp only [hv]
  rfl

private theorem push_normal_swap {o : Op} (lo : 144 ≤ o.tag) (hi : o.tag ≤ 159) : NormalAt pr (modelFor pr) o := by
  intro c cap pc g s t e _ atpc depth hstep _ hcost rep
  obtain ⟨x, xs, y, hs, hy, ht⟩ := swap_step lo hi hstep
  subst ht
  dsimp only at hcost
  have hw : o.width = 0 := by simp [Op.width, show ¬ o.tag ≤ 127 by omega]
  have len : o.encode.length = 1 := by simp [Op.encode, length_be, hw]
  have cr := rep.credit
  have hst : e.stack.val = x :: xs := by rw [rep.stack, hs]
  obtain ⟨hl, run⟩ := swapN_ok (n := ⟨o.tag - 144, by omega⟩) (by omega) hst hy
  obtain ⟨tail, hat⟩ := atpc
  refine ⟨_, ⟨rep.running, dispatch (tag := UInt8.ofNat o.tag) (tail := be o.width o.imm)
    rep.code rep.pos ⟨tail, hat⟩ (swap_decode lo hi) rfl run, ⟨rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  rw [len]
  exact rep.next (k := 3) (by dsimp only; omega) 1 _ _ rfl

/-- PUSH0 to PUSH32, DUP1 to DUP16 and SWAP1 to SWAP16 are steps of EthLib at Cancun. -/
theorem push_normal {o : Op} (h : 95 ≤ o.tag ∧ o.tag ≤ 159) : NormalAt pr (modelFor pr) o := by
  obtain ⟨lo, hi⟩ := h
  by_cases h1 : o.tag ≤ 127
  · exact push_normal_push lo h1
  by_cases h2 : o.tag ≤ 143
  · exact push_normal_dup (by omega) h2
  · exact push_normal_swap (by omega) hi

end Comparison.Eth
