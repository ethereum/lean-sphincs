module

public import Comparison.EthHelpers

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm (EvmError instruction binaryOp unaryOp popStep jumpdestStep readFrame
  popWord pushWord chargeGas advance)

/-- `f` is `e` one byte on, with stack `ys` and `cost` less gas, all else alike. -/
structure Tick (e f : Frame) (ys : List Wd) (cost : Nat) : Prop extends Isolated e f where
  running : f.running = e.running
  error : f.error = e.error
  flags : f.validJumpDestinations = e.validJumpDestinations
  pos : f.pc = e.pc + 1
  stack : f.stack.val = ys
  memory : f.memory = e.memory
  gas : f.gas = e.gas - cost

variable {pr : Bridge.Program}

theorem Tick.rep {c cap pc xs m credit e f ys cost} (r : RepFor pr c cap pc xs m credit e)
    (t : Tick e f ys cost) (le : cost ≤ credit) : RepFor pr c cap (pc + 1) ys m (credit - cost) f := by
  have cr := r.credit
  have p := r.paid
  exact {
    running := t.running.trans r.running
    error := t.error.trans r.error
    code := t.code.trans r.code
    flags := t.flags.trans r.flags
    data := by rw [t.message]; exact r.data
    value := by rw [t.message]; exact r.value
    pos := by rw [t.pos, r.pos]
    stack := t.stack
    reads := t.memory ▸ r.reads
    aligned := t.memory ▸ r.aligned
    bound := t.memory ▸ r.bound
    paid := by rw [t.gas, t.memory]; omega }

theorem binaryOp_tick {e : Frame} {cost : Nat} {F : Wd → Wd → Wd} {x y : Wd} {ys : List Wd}
    (hs : e.stack.val = x :: y :: ys) (h : cost ≤ e.gas) :
    ∃ f, binaryOp cost F e = .ok f ∧ Tick e f (F x y :: ys) cost := by
  have hst : e.stack = ⟨x :: y :: ys, hs ▸ e.stack.property⟩ := Subtype.ext hs
  have hl : ys.length ≠ EthLib.Execution.Evm.STACK_LIMIT := by
    have := e.stack.property; rw [hs] at this; simp at this; omega
  simp [binaryOp, popWord, hst, EthLib.Execution.Evm.Stack.pop, bind, Except.bind, chargeGas,
    EthLib.Execution.Evm.GasMeter.charge, Nat.not_lt.2 h, pushWord,
    EthLib.Execution.Evm.Stack.push, hl, advance, pure, Except.pure]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unaryOp_tick {e : Frame} {cost : Nat} {F : Wd → Wd} {x : Wd} {ys : List Wd}
    (hs : e.stack.val = x :: ys) (h : cost ≤ e.gas) :
    ∃ f, unaryOp cost F e = .ok f ∧ Tick e f (F x :: ys) cost := by
  have hst : e.stack = ⟨x :: ys, hs ▸ e.stack.property⟩ := Subtype.ext hs
  have hl : ys.length ≠ EthLib.Execution.Evm.STACK_LIMIT := by
    have := e.stack.property; rw [hs] at this; simp at this; omega
  simp [unaryOp, popWord, hst, EthLib.Execution.Evm.Stack.pop, bind, Except.bind, chargeGas,
    EthLib.Execution.Evm.GasMeter.charge, Nat.not_lt.2 h, pushWord,
    EthLib.Execution.Evm.Stack.push, hl, advance, pure, Except.pure]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem popStep_tick {e : Frame} {x : Wd} {ys : List Wd}
    (hs : e.stack.val = x :: ys) (h : 2 ≤ e.gas) :
    ∃ f, popStep e = .ok f ∧ Tick e f ys 2 := by
  have hst : e.stack = ⟨x :: ys, hs ▸ e.stack.property⟩ := Subtype.ext hs
  simp [popStep, popWord, hst, EthLib.Execution.Evm.Stack.pop, bind, Except.bind, chargeGas,
    EthLib.Execution.Evm.GasMeter.charge, EthLib.Execution.Evm.GasCosts.OPCODE_POP,
    EthLib.Execution.Evm.GasCosts.BASE, Nat.not_lt.2 h, advance, pure, Except.pure]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem jumpdestStep_tick {e : Frame} (h : 1 ≤ e.gas) :
    ∃ f, jumpdestStep e = .ok f ∧ Tick e f e.stack.val 1 := by
  simp [jumpdestStep, bind, Except.bind, chargeGas,
    EthLib.Execution.Evm.GasMeter.charge, EthLib.Execution.Evm.GasCosts.OPCODE_JUMPDEST,
    Nat.not_lt.2 h, advance, pure, Except.pure]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem readFrame_tick {e : Frame} {cost : Nat} {V : Frame → Wd}
    (hl : e.stack.val.length < 1024) (h : cost ≤ e.gas) :
    ∃ f, readFrame cost V e = .ok f ∧
      Tick e f (V { e with gas := e.gas - cost } :: e.stack.val) cost := by
  have hl' : e.stack.val.length ≠ EthLib.Execution.Evm.STACK_LIMIT := by
    simp only [EthLib.Execution.Evm.STACK_LIMIT]; omega
  simp [readFrame, bind, Except.bind, chargeGas,
    EthLib.Execution.Evm.GasMeter.charge, Nat.not_lt.2 h, pushWord,
    EthLib.Execution.Evm.Stack.push, hl', advance, pure, Except.pure]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tick_normal {o : Op} {k : UInt8} {op : EthLib.Execution.Evm.Op}
    {run : Frame → Except EvmError Frame} (cost : Nat)
    (enc : o.encode = [k]) (decode : EthLib.Execution.Evm.Op.ofByte fork k = some op)
    (instr : instruction (Meter := Nat) fork op = some run)
    (costs : ∀ {c : Input} {s t : State}, step hashes c s o = some t →
      t.mem = s.mem ∧ t.cost = s.cost + cost)
    (sem : ∀ {c : Input} {s t : State} {e : Frame}, step hashes c s o = some t →
      s.stk.length < 1024 → e.stack.val = s.stk → e.message.value = c.value →
      e.message.data = ⟨c.data.toArray⟩ → cost ≤ e.gas →
      ∃ f, run e = .ok f ∧ Tick e f t.stk cost) :
    NormalAt pr (modelFor pr) o := by
  intro c cap pc g s t e _ atpc depth hstep _ hcost rep
  have cr := rep.credit
  obtain ⟨hm, hc⟩ := costs hstep
  obtain ⟨f, hrun, tick⟩ := sem hstep depth rep.stack rep.value rep.data (by omega)
  refine ⟨f, ⟨rep.running, dispatch rep.code rep.pos (enc ▸ atpc) decode instr hrun,
    tick.toIsolated⟩, ?_⟩
  have r := tick.rep rep (show cost ≤ g - s.cost by omega)
  rw [enc, hm, show g - t.cost = g - s.cost - cost by omega]
  exact r

private theorem bin_normal {o : Op} {k : Nat} {op : EthLib.Execution.Evm.Op} {F : Wd → Wd → Wd}
    (cost : Nat) (h : o.tag = k) (hk : k ∈ [1, 2, 3, 16, 17, 18, 20, 22, 23, 26, 27, 28])
    (decode : EthLib.Execution.Evm.Op.ofByte fork (UInt8.ofNat k) = some op)
    (instr : instruction (Meter := Nat) fork op = some (binaryOp cost F))
    (hF : ∀ x y, bin k x y = some (F x y)) (hc : cost = if k = 2 then 5 else 3) :
    NormalAt pr (modelFor pr) o := by
  obtain ⟨tag, imm⟩ := o
  simp only at h
  subst h
  have le : tag ≤ 95 := by simp at hk; omega
  refine (@tick_normal pr _ _ _ _ cost (enc_of (o := ⟨tag, imm⟩) le) decode instr (fun hs => ?_)
    (fun hs _ he _ _ hg => ?_) :)
  · obtain ⟨_, _, _, _, _, _, _, hm, hcs⟩ := step_bin hk hs
    exact ⟨hm, hc ▸ hcs⟩
  · obtain ⟨x, y, ys, v, hxs, hb, ht, _, _⟩ := step_bin hk hs
    rw [hF] at hb
    cases hb
    rw [ht]
    exact binaryOp_tick (he.trans hxs) hg

private theorem bin_add (x y : Wd) : bin 1 x y = some (EthLib.Execution.Evm.add x y) := rfl
private theorem bin_mul (x y : Wd) : bin 2 x y = some (EthLib.Execution.Evm.mul x y) := rfl
private theorem bin_sub (x y : Wd) : bin 3 x y = some (EthLib.Execution.Evm.sub x y) := rfl
private theorem bin_and (x y : Wd) : bin 22 x y = some (EthLib.Execution.Evm.bitwiseAnd x y) := rfl
private theorem bin_or (x y : Wd) : bin 23 x y = some (EthLib.Execution.Evm.bitwiseOr x y) := rfl

private theorem bin_lt (x y : Wd) : bin 16 x y = some (EthLib.Execution.Evm.lessThan x y) := by
  simp [bin, flag, EthLib.Execution.Evm.lessThan, BitVec.lt_def]

private theorem bin_gt (x y : Wd) : bin 17 x y = some (EthLib.Execution.Evm.greaterThan x y) := by
  simp [bin, flag, EthLib.Execution.Evm.greaterThan, BitVec.lt_def]

private theorem bin_slt (x y : Wd) : bin 18 x y = some (EthLib.Execution.Evm.signedLessThan x y) := by
  have hs : ∀ w : Wd, w.toInt = EthLib.Base.U256.toSigned w := by
    intro w
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [EthLib.Base.U256.toSigned]
    split <;> split <;> omega
  simp [bin, flag, EthLib.Execution.Evm.signedLessThan, hs]

private theorem bin_eq (x y : Wd) : bin 20 x y = some (EthLib.Execution.Evm.equal x y) := by
  simp [bin, flag, EthLib.Execution.Evm.equal]

private theorem bin_byte (x y : Wd) : bin 26 x y = some (EthLib.Execution.Evm.getByte x y) := by
  simp only [bin, byte, EthLib.Execution.Evm.getByte, Option.some.injEq]
  split <;> split <;> first | rfl | omega | rw [Nat.mul_comm]

private theorem bin_shl (x y : Wd) : bin 27 x y = some (EthLib.Execution.Evm.bitwiseShl x y) := by
  simp only [bin, EthLib.Execution.Evm.bitwiseShl, Option.some.injEq]
  split
  · rfl
  · exact BitVec.shiftLeft_eq_zero (by omega)

private theorem bin_shr (x y : Wd) : bin 28 x y = some (EthLib.Execution.Evm.bitwiseShr x y) := by
  simp only [bin, EthLib.Execution.Evm.bitwiseShr, Option.some.injEq]
  split
  · rfl
  · exact BitVec.ushiftRight_eq_zero (by omega)

theorem iszero_normal {o : Op} (h : o.tag = 21) : NormalAt pr (modelFor pr) o := by
  obtain ⟨tag, imm⟩ := o
  simp only at h
  subst h
  refine (@tick_normal pr _ _ .iszero _ 3 (enc_of (o := ⟨21, imm⟩) (by simp)) rfl rfl (fun hs => ?_)
    (fun hs _ he _ _ hg => ?_) :)
  · obtain ⟨_, _, _, _, hm, hc⟩ := step_iszero hs
    exact ⟨hm, hc⟩
  · obtain ⟨x, ys, hxs, ht, _, _⟩ := step_iszero hs
    rw [ht, show flag (x = 0) = EthLib.Execution.Evm.isZero x by
      simp [flag, EthLib.Execution.Evm.isZero]]
    exact unaryOp_tick (he.trans hxs) hg

theorem pop_normal {o : Op} (h : o.tag = 80) : NormalAt pr (modelFor pr) o := by
  obtain ⟨tag, imm⟩ := o
  simp only at h
  subst h
  refine (@tick_normal pr _ _ .pop _ 2 (enc_of (o := ⟨80, imm⟩) (by simp)) rfl rfl (fun hs => ?_)
    (fun hs _ he _ _ hg => ?_) :)
  · obtain ⟨_, _, _, _, hm, hc⟩ := step_pop hs
    exact ⟨hm, hc⟩
  · obtain ⟨x, ys, hxs, ht, _, _⟩ := step_pop hs
    rw [ht]
    exact popStep_tick (he.trans hxs) hg

theorem jumpdest_normal {o : Op} (h : o.tag = 91) : NormalAt pr (modelFor pr) o := by
  obtain ⟨tag, imm⟩ := o
  simp only at h
  subst h
  refine (@tick_normal pr _ _ .jumpdest _ 1 (enc_of (o := ⟨91, imm⟩) (by simp)) rfl rfl
    (fun hs => (step_push (v := 0) (.inl rfl)
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ rfl hs).2)
    (fun hs _ he _ _ hg => ?_) :)
  rw [(step_push (v := 0) (.inl rfl)
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ rfl hs).1]
  simp only [↓reduceIte]
  rw [← he]
  exact jumpdestStep_tick hg

theorem callvalue_normal {o : Op} (h : o.tag = 52) : NormalAt pr (modelFor pr) o := by
  obtain ⟨tag, imm⟩ := o
  simp only at h
  subst h
  refine (@tick_normal pr _ _ .callvalue _ 2 (enc_of (o := ⟨52, imm⟩) (by simp)) rfl rfl
    (@fun c _ _ hs => (step_push (v := c.value) (.inr (.inl rfl))
      ⟨fun _ => rfl, fun h => absurd h (by decide)⟩ rfl hs).2)
    (@fun c _ _ _ hs hd he hv _ hg => ?_) :)
  rw [(step_push (v := c.value) (.inr (.inl rfl))
    ⟨fun _ => rfl, fun h => absurd h (by decide)⟩ rfl hs).1]
  simp only [eq_false (show (52 : Nat) ≠ 91 by decide), ↓reduceIte]
  rw [← he, ← hv]
  exact readFrame_tick (he ▸ hd) hg

theorem calldatasize_normal {o : Op} (h : o.tag = 54) : NormalAt pr (modelFor pr) o := by
  obtain ⟨tag, imm⟩ := o
  simp only at h
  subst h
  refine (@tick_normal pr _ _ .calldatasize _ 2 (enc_of (o := ⟨54, imm⟩) (by simp)) rfl rfl
    (@fun c _ _ hs => (step_push (v := BitVec.ofNat 256 c.data.length) (.inr (.inr rfl))
      ⟨fun h => absurd h (by decide), fun _ => rfl⟩ rfl hs).2)
    (@fun c _ _ e hs hd he _ hdata hg => ?_) :)
  rw [(step_push (v := BitVec.ofNat 256 c.data.length) (.inr (.inr rfl))
    ⟨fun h => absurd h (by decide), fun _ => rfl⟩ rfl hs).1]
  simp only [eq_false (show (54 : Nat) ≠ 91 by decide), ↓reduceIte]
  rw [← he]
  have hsz : BitVec.ofNat 256 c.data.length = BitVec.ofNat 256 e.message.data.size := by
    rw [hdata]
    rfl
  rw [hsz]
  exact readFrame_tick (he ▸ hd) hg

theorem stack_normal {o : Op} (h : o.tag ∈ [1, 2, 3, 16, 17, 18, 20, 21, 22, 23, 26, 27, 28, 52, 54,
    80, 91]) : NormalAt pr (modelFor pr) o := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact @bin_normal pr _ _ .add _ 3 h (by simp) rfl rfl bin_add rfl
  · exact @bin_normal pr _ _ .mul _ 5 h (by simp) rfl rfl bin_mul rfl
  · exact @bin_normal pr _ _ .sub _ 3 h (by simp) rfl rfl bin_sub rfl
  · exact @bin_normal pr _ _ .lt _ 3 h (by simp) rfl rfl bin_lt rfl
  · exact @bin_normal pr _ _ .gt _ 3 h (by simp) rfl rfl bin_gt rfl
  · exact @bin_normal pr _ _ .slt _ 3 h (by simp) rfl rfl bin_slt rfl
  · exact @bin_normal pr _ _ .eq _ 3 h (by simp) rfl rfl bin_eq rfl
  · exact @iszero_normal pr _ h
  · exact @bin_normal pr _ _ .and _ 3 h (by simp) rfl rfl bin_and rfl
  · exact @bin_normal pr _ _ .or _ 3 h (by simp) rfl rfl bin_or rfl
  · exact @bin_normal pr _ _ .byte _ 3 h (by simp) rfl rfl bin_byte rfl
  · exact @bin_normal pr _ _ .shl _ 3 h (by simp) rfl rfl bin_shl rfl
  · exact @bin_normal pr _ _ .shr _ 3 h (by simp) rfl rfl bin_shr rfl
  · exact @callvalue_normal pr _ h
  · exact @calldatasize_normal pr _ h
  · exact @pop_normal pr _ h
  · exact @jumpdest_normal pr _ h

end Comparison.Eth
