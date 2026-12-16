import VerifierVerity.Rules

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256)
open EvmYul.EVM (C' δ α memoryExpansionCost parseInstr argOnNBytesOfInstr)
open EvmYul.EVM.Proof

variable {prog : Bridge.Program}

/-! ## Words: EvmYul's operations on lifted words -/

theorem lift_flag (p : Prop) [Decidable p] : liftW (flag p) = Bool.toUInt256 (decide p) := by
  unfold flag Bool.toUInt256
  by_cases h : p <;> simp [h] <;> rfl

theorem lift_lt_iff (x y : Wd) : liftW x < liftW y ↔ x.toNat < y.toNat := Iff.rfl

theorem lift_ge_256 (x : Wd) : (liftW x).val ≥ 256 ↔ 256 ≤ x.toNat := Iff.rfl

theorem lift_add (x y : Wd) : UInt256.add (liftW x) (liftW y) = liftW (x + y) := rfl

theorem lift_mul (x y : Wd) : UInt256.mul (liftW x) (liftW y) = liftW (x * y) := rfl

theorem lift_sub (x y : Wd) : UInt256.sub (liftW x) (liftW y) = liftW (x - y) := rfl

theorem lift_lt (x y : Wd) : UInt256.lt (liftW x) (liftW y) = liftW (flag (x < y)) := by
  rw [lift_flag]
  unfold UInt256.lt
  congr 1

theorem lift_gt (x y : Wd) : UInt256.gt (liftW x) (liftW y) = liftW (flag (x > y)) := by
  rw [lift_flag]
  unfold UInt256.gt
  congr 1

theorem lift_slt (x y : Wd) :
    UInt256.slt (liftW x) (liftW y) = liftW (flag (x.toInt < y.toInt)) := by
  rw [lift_flag]
  unfold UInt256.slt
  congr 1
  simp only [UInt256.sltBool, lift_nat, lift_lt_iff, BitVec.toInt_eq_toNat_cond]
  split <;> split <;> simp <;> omega

theorem lift_eq (x y : Wd) : UInt256.eq (liftW x) (liftW y) = liftW (flag (x = y)) := by
  rw [lift_flag]
  unfold UInt256.eq
  congr 1
  exact decide_eq_decide.2 ⟨congrArg UInt256.toBitVec, congrArg liftW⟩

theorem lift_isZero (x : Wd) : UInt256.isZero (liftW x) = liftW (flag (x = 0)) := by
  rw [lift_flag]
  unfold UInt256.isZero UInt256.eq0
  congr 1

theorem lift_and (x y : Wd) : UInt256.land (liftW x) (liftW y) = liftW (x &&& y) := by
  apply congrArg UInt256.mk
  apply BitVec.eq_of_toNat_eq
  simp [Fin.land, liftW, Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ y.isLt)]

theorem lift_or (x y : Wd) : UInt256.lor (liftW x) (liftW y) = liftW (x ||| y) := by
  apply congrArg UInt256.mk
  apply BitVec.eq_of_toNat_eq
  simp [Fin.lor, liftW, Nat.mod_eq_of_lt (Nat.or_lt_two_pow x.isLt y.isLt)]

theorem lift_shl (x y : Wd) :
    UInt256.shiftLeft (liftW y) (liftW x) = liftW (y <<< x.toNat) := by
  unfold UInt256.shiftLeft
  split <;> rename_i h <;> rw [lift_ge_256] at h
  · rw [BitVec.shiftLeft_eq_zero h]; rfl
  · apply congrArg UInt256.mk
    apply BitVec.eq_of_toNat_eq
    simp [liftW]

theorem lift_shr (x y : Wd) :
    UInt256.shiftRight (liftW y) (liftW x) = liftW (y >>> x.toNat) := by
  unfold UInt256.shiftRight
  split <;> rename_i h <;> rw [lift_ge_256] at h
  · rw [BitVec.ushiftRight_eq_zero h]; rfl
  · apply congrArg UInt256.mk
    apply BitVec.eq_of_toNat_eq
    simp [liftW]

theorem lift_byte (x y : Wd) : UInt256.byteAt (liftW x) (liftW y) = liftW (byte x y) := by
  unfold UInt256.byteAt byte
  have hg : liftW x > ⟨31⟩ ↔ 31 < x.toNat := Iff.rfl
  split <;> rename_i h1 <;> rw [hg] at h1 <;> split <;> rename_i h2
  · omega
  · rfl
  · change UInt256.land (UInt256.shiftRight (liftW y)
      (liftW (BitVec.ofNat 256 ((31 - x.toNat) * 8)))) (liftW 255) = _
    rw [lift_shr, lift_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  · omega

/-! ## Steps of EvmYul on stacks of the right depth -/

theorem step_binOp {op : Opcode} {F : UInt256 → UInt256 → UInt256} {n fee : Nat}
    {arg : Option (UInt256 × Nat)} {f : Frame} {a b : UInt256} {rest : List UInt256}
    (hop : ∀ s : Frame, EvmYul.EVM.step (n+1) fee (some (op, arg)) s =
      EvmYul.EVM.execBinOp F (stepPre fee s))
    (h : f.stack = a :: b :: rest) :
    StepOk (n+1) fee (op, arg) f ((stepPre fee f).replaceStackAndIncrPC (F a b :: rest)) := by
  unfold StepOk Step
  rw [hop]
  unfold EvmYul.EVM.execBinOp
  rw [show (stepPre fee f).stack = a :: b :: rest from h]
  rfl

theorem step_ISZERO {n fee : Nat} {arg : Option (UInt256 × Nat)} {f : Frame} {a : UInt256}
    {rest : List UInt256} (h : f.stack = a :: rest) :
    StepOk (n+1) fee (.ISZERO, arg) f
      ((stepPre fee f).replaceStackAndIncrPC (UInt256.isZero a :: rest)) := by
  unfold StepOk Step
  conv_lhs => rw [show f = { f with stack := a :: rest } by rw [← h]]
  rfl

theorem step_POP {n fee : Nat} {arg : Option (UInt256 × Nat)} {f : Frame} {a : UInt256}
    {rest : List UInt256} (h : f.stack = a :: rest) :
    StepOk (n+1) fee (.POP, arg) f ((stepPre fee f).replaceStackAndIncrPC rest) := by
  unfold StepOk Step
  conv_lhs => rw [show f = { f with stack := a :: rest } by rw [← h]]
  rfl

theorem step_JUMPDEST' {n fee : Nat} {arg : Option (UInt256 × Nat)} {f : Frame} :
    StepOk (n+1) fee (.JUMPDEST, arg) f ((stepPre fee f).replaceStackAndIncrPC f.stack) :=
  rfl

theorem step_CALLVALUE {n fee : Nat} {arg : Option (UInt256 × Nat)} {f : Frame} :
    StepOk (n+1) fee (.CALLVALUE, arg) f
      ((stepPre fee f).replaceStackAndIncrPC (f.executionEnv.weiValue :: f.stack)) :=
  rfl

theorem step_CALLDATASIZE {n fee : Nat} {arg : Option (UInt256 × Nat)} {f : Frame} :
    StepOk (n+1) fee (.CALLDATASIZE, arg) f
      ((stepPre fee f).replaceStackAndIncrPC
        (.ofNat f.executionEnv.calldata.size :: f.stack)) :=
  rfl

/-! ## One opcode of the specification is one iteration of `X` -/

theorem normal_of {k imm : Nat} {op : Opcode} {fee ins outs : Nat}
    (le : k ≤ 95) (dec : parseInstr (UInt8.ofNat k) = some op)
    (width : argOnNBytesOfInstr op = 0)
    (cost : ∀ s : Frame, C' s op = fee) (mem : ∀ s : Frame, memoryExpansionCost s op = 0)
    (di : δ op = some ins) (ao : α op = some outs) (one : outs ≤ 1) (safe : Safe op)
    (sem : ∀ {c : Input} {s t : State}, step hashes c s ⟨k, imm⟩ = some t →
      t.mem = s.mem ∧ t.cost = s.cost + fee ∧ ins ≤ s.stk.length ∧
      t.stk.length = s.stk.length - ins + outs ∧
      ∀ (f : Frame) (n : Nat), f.stack = s.stk.map liftW →
        f.executionEnv.weiValue = liftW c.value →
        f.executionEnv.calldata = ⟨c.data.toArray⟩ →
        StepOk (n+1) fee (op, none) f
          ((stepPre fee f).replaceStackAndIncrPC (t.stk.map liftW) 1)) :
    NormalAt prog (modelFor prog) ⟨k, imm⟩ := by
  intro c cap pc g s t e _ atpc depth hstep _ hcost rep
  obtain ⟨hm, hc, hin, hlen, hst⟩ := sem hstep
  have enc : (⟨k, imm⟩ : Op).encode = [UInt8.ofNat k] := enc_of le
  rw [enc] at atpc ⊢
  have pos := at_bound atpc (by simp)
  obtain ⟨e', mv, r⟩ := plain rep (rep.decode atpc dec width) cost mem di ao safe hin
    (by omega) (by omega) (show fee ≤ g - s.cost by omega) pos
    (fun f n hf he _ => hst f n hf (by rw [he]; exact rep.value) (by rw [he]; exact rep.data))
  refine ⟨e', mv, ?_⟩
  rw [hm, show g - t.cost = g - s.cost - fee by omega]
  exact r

theorem bin_normal {k imm : Nat} {op : Opcode} {F : UInt256 → UInt256 → UInt256}
    (hk : k ∈ [1, 2, 3, 16, 17, 18, 20, 22, 23, 26, 27, 28])
    (dec : parseInstr (UInt8.ofNat k) = some op) (width : argOnNBytesOfInstr op = 0)
    (cost : ∀ s : Frame, C' s op = if k = 2 then 5 else 3)
    (mem : ∀ s : Frame, memoryExpansionCost s op = 0)
    (di : δ op = some 2) (ao : α op = some 1) (safe : Safe op)
    (hop : ∀ (n fee : Nat) (s : Frame), EvmYul.EVM.step (n+1) fee (some (op, none)) s =
      EvmYul.EVM.execBinOp F (stepPre fee s))
    (hF : ∀ x y v, bin k x y = some v → F (liftW x) (liftW y) = liftW v) :
    NormalAt prog (modelFor prog) ⟨k, imm⟩ := by
  have le : k ≤ 95 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  refine (@normal_of prog k imm op _ 2 1 le dec width cost mem di ao (by decide) safe (fun hs => ?_) :)
  obtain ⟨x, y, ys, v, hxs, hb, ht, hm, hc⟩ := step_bin hk hs
  refine ⟨hm, hc, by simp [hxs], by simp [hxs, ht], fun f n hf _ _ => ?_⟩
  rw [ht, List.map_cons, ← hF x y v hb]
  exact step_binOp (hop n _) (by rw [hf, hxs]; rfl)

theorem iszero_normal (imm : Nat) : NormalAt prog (modelFor prog) ⟨21, imm⟩ := by
  refine normal_of (op := .ISZERO) (by decide) rfl rfl (fun _ => rfl)
    (fun _ => by simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self])
    rfl rfl (by decide) (by decide) (fun hs => ?_)
  obtain ⟨x, ys, hxs, ht, hm, hc⟩ := step_iszero hs
  refine ⟨hm, hc, by simp [hxs], by simp [hxs, ht], fun f n hf _ _ => ?_⟩
  rw [ht, List.map_cons, ← lift_isZero]
  exact step_ISZERO (by rw [hf, hxs]; rfl)

theorem pop_normal (imm : Nat) : NormalAt prog (modelFor prog) ⟨80, imm⟩ := by
  refine normal_of (op := .POP) (by decide) rfl rfl (fun _ => rfl)
    (fun _ => by simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self])
    rfl rfl (by decide) (by decide) (fun hs => ?_)
  obtain ⟨x, ys, hxs, ht, hm, hc⟩ := step_pop hs
  refine ⟨hm, hc, by simp [hxs], by simp [hxs, ht], fun f n hf _ _ => ?_⟩
  rw [ht]
  exact step_POP (by rw [hf, hxs]; rfl)

theorem jumpdest_normal (imm : Nat) : NormalAt prog (modelFor prog) ⟨91, imm⟩ := by
  refine normal_of (op := .JUMPDEST) (by decide) rfl rfl (fun _ => rfl)
    (fun _ => by simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self])
    rfl rfl (by decide) (by decide) (fun hs => ?_)
  obtain ⟨ht, hm, hc⟩ := step_push (v := 0) (.inl rfl)
    ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ rfl hs
  simp only [↓reduceIte] at ht hc
  refine ⟨hm, hc, Nat.zero_le _, by simp [ht], fun f n hf _ _ => ?_⟩
  rw [ht, ← hf]
  exact step_JUMPDEST'

theorem callvalue_normal (imm : Nat) : NormalAt prog (modelFor prog) ⟨52, imm⟩ := by
  refine normal_of (op := .CALLVALUE) (by decide) rfl rfl (fun _ => rfl)
    (fun _ => by simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self])
    rfl rfl (by decide) (by decide) (@fun c _ _ hs => ?_)
  obtain ⟨ht, hm, hc⟩ := step_push (v := c.value) (.inr (.inl rfl))
    ⟨fun _ => rfl, fun h => absurd h (by decide)⟩ rfl hs
  simp only [show (52 : Nat) ≠ 91 by decide, ↓reduceIte] at ht hc
  refine ⟨hm, hc, Nat.zero_le _, by simp [ht], fun f n hf hv _ => ?_⟩
  rw [ht, List.map_cons, ← hf, ← hv]
  exact step_CALLVALUE

theorem calldatasize_normal (imm : Nat) : NormalAt prog (modelFor prog) ⟨54, imm⟩ := by
  refine normal_of (op := .CALLDATASIZE) (by decide) rfl rfl (fun _ => rfl)
    (fun _ => by simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self])
    rfl rfl (by decide) (by decide) (@fun c _ _ hs => ?_)
  obtain ⟨ht, hm, hc⟩ := step_push (v := BitVec.ofNat 256 c.data.length) (.inr (.inr rfl))
    ⟨fun h => absurd h (by decide), fun _ => rfl⟩ rfl hs
  simp only [show (54 : Nat) ≠ 91 by decide, ↓reduceIte] at ht hc
  refine ⟨hm, hc, Nat.zero_le _, by simp [ht], fun f n hf _ hd => ?_⟩
  have hsz : liftW (BitVec.ofNat 256 c.data.length) = .ofNat f.executionEnv.calldata.size := by
    rw [hd]
    simp [liftW, UInt256.ofNat, ByteArray.size]
  rw [ht, List.map_cons, ← hf, hsz]
  exact step_CALLDATASIZE

/-- A binary opcode, given its EvmYul name and the word lemma for its result. -/
local macro "bin_case " op:term:max lem:term:max : tactic =>
  `(tactic| exact @bin_normal _ _ _ $op _ (by simp) rfl rfl (fun _ => rfl)
    (fun _ => by simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self])
    rfl rfl (by decide) (fun _ _ _ => rfl) (fun x y v h => by cases h; exact $lem x y))

theorem stack (k imm : Nat)
    (hk : k ∈ [1, 2, 3, 16, 17, 18, 20, 21, 22, 23, 26, 27, 28, 52, 54, 80, 91]) :
    NormalAt prog (modelFor prog) ⟨k, imm⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · bin_case .ADD lift_add
  · bin_case .MUL lift_mul
  · bin_case .SUB lift_sub
  · bin_case .LT lift_lt
  · bin_case .GT lift_gt
  · bin_case .SLT lift_slt
  · bin_case .EQ lift_eq
  · exact iszero_normal imm
  · bin_case .AND lift_and
  · bin_case .OR lift_or
  · bin_case .BYTE lift_byte
  · bin_case .SHL lift_shl
  · bin_case .SHR lift_shr
  · exact callvalue_normal imm
  · exact calldatasize_normal imm
  · exact pop_normal imm
  · exact jumpdest_normal imm

end Comparison.Ve
