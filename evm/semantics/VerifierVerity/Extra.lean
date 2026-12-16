import VerifierVerity.Memory
import VerifierVerity.Stack

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256 MachineState)
open EvmYul.EVM (Cₘ memoryExpansionCost)
open EvmYul.EVM.Proof

private theorem lift_xor (x y : Wd) : UInt256.xor (liftW x) (liftW y) = liftW (x ^^^ y) := by
  apply congrArg UInt256.mk
  apply BitVec.eq_of_toNat_eq
  simp [Fin.xor, liftW, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.isLt y.isLt)]

private theorem xor_extra (imm : Nat) : Extra (modelFor .geas) ⟨24, imm⟩ := by
  intro c cap pc g s t e _ loc depth run _ paid rep
  obtain ⟨stk, m, cost, top⟩ := s
  rcases stk with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> cases run
  rw [enc_of (by simp)] at loc ⊢
  dsimp only [List.length_cons, List.length_nil] at depth paid rep ⊢
  have dec := rep.decode loc (op := .XOR) rfl rfl
  rw [← Nat.sub_sub]
  refine plain rep (delta := 1) (fee := 3) (ins := 2) (outs := 1) dec (fun _ => rfl)
    (fun _ => by simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self])
    rfl rfl (by decide) (by simp) (by simp only [List.length_cons]; omega)
    (by simp only [List.length_cons]; omega) (by omega)
    (at_bound (prog := .geas) loc (by simp)) ?_
  intro f n h _ _
  rw [List.map_cons, ← lift_xor]
  exact step_binOp (fun _ => rfl) h

private theorem pc_extra (imm : Nat) : Extra (modelFor .geas) ⟨88, imm⟩ := by
  intro c cap pc g s t e arg loc depth run _ paid rep
  have hi : imm = pc := arg rfl
  subst imm
  cases run
  rw [enc_of (by simp)] at loc ⊢
  dsimp only [List.length_cons, List.length_nil] at paid ⊢
  have dec := rep.decode loc (op := .PC) rfl rfl
  rw [← Nat.sub_sub]
  refine plain rep (delta := 1) (fee := 2) (ins := 0) (outs := 1) dec (fun _ => rfl)
    (fun _ => by simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self])
    rfl rfl (by decide) (Nat.zero_le _) (by omega) (by simp only [List.length_cons]; omega)
    (by omega) (at_bound (prog := .geas) loc (by simp)) ?_
  intro f n h _ hp
  have pos : liftW (BitVec.ofNat 256 pc) = f.pc := by
    rw [hp, ← rep.pos]
    simp only [liftW, UInt256.toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [List.map_cons, pos, ← h]
  rfl

/-- EvmYul short-circuits a read beyond either the byte buffer or the active words.
Both checks must agree with the zero-filled memory of the local machine. -/
private theorem lookup {c cap pc xs m g e} (r : Rep .geas c cap pc xs m g e) (x : Wd) :
    e.toMachineState.lookupMemory (liftW x) = liftW (word (m x.toNat 32)) := by
  unfold MachineState.lookupMemory
  split
  · rename_i h
    have empty : m x.toNat 32 = List.replicate 32 0 := by
      rcases h with h | h
      · change e.memory.size ≤ x.toNat at h
        rw [r.reads, slice, List.drop_eq_nil_of_le (by simpa using h)]
        simp [Nat.sub_eq_zero_of_le h]
      · change (e.activeWords.toBitVec * (32 : Wd)).toNat ≤ x.toNat at h
        have b := r.bound
        have := r.small
        unfold words at b
        rw [BitVec.toNat_mul] at h
        change e.activeWords.toNat * 32 % 2^256 ≤ x.toNat at h
        rw [Nat.mod_eq_of_lt (by omega)] at h
        exact r.active _ h
    rw [empty]
    rfl
  · dsimp only
    rw [fromBE, read_eq _ _ _ (by decide), r.reads]
    rfl

private theorem run_mload {fuel fee : Nat} {f : Frame} {a : UInt256} {rest : List UInt256}
    (h : f.stack = a :: rest) :
    StepOk (fuel+1) fee (.MLOAD, none) f
      ({ stepPre fee f with activeWords := after f.activeWords a.toNat 32 }.replaceStackAndIncrPC
        (f.toMachineState.lookupMemory a :: rest)) := by
  unfold StepOk Step
  conv_lhs => rw [show f = { f with stack := a :: rest } by rw [← h]]
  rfl

private theorem run_mstore8 {fuel fee : Nat} {f : Frame} {a b : UInt256} {rest : List UInt256}
    (h : f.stack = a :: b :: rest) :
    StepOk (fuel+1) fee (.MSTORE8, none) f
      ({ stepPre fee f with
          memory := ByteArray.write ⟨#[UInt8.ofNat b.toNat]⟩ 0 f.memory a.toNat 1
          activeWords := after f.activeWords a.toNat 1 }.replaceStackAndIncrPC rest) := by
  show EvmYul.step (τ := .EVM) .MSTORE8 none (stepPre fee f) = _
  show EvmYul.EVM.binaryMachineStateOp MachineState.mstore8 (stepPre fee f) = _
  unfold EvmYul.EVM.binaryMachineStateOp
  rw [show (stepPre fee f).stack = f.stack from rfl, h]
  rfl

private theorem mload_extra (imm : Nat) : Extra (modelFor .geas) ⟨81, imm⟩ := by
  intro c cap pc g s t e _ loc depth run top paid rep
  obtain ⟨stk, m, cost, old⟩ := s
  rcases stk with _ | ⟨x, xs⟩ <;> cases run
  rw [enc_of (by simp)] at loc ⊢
  dsimp only [List.length_cons, List.length_nil] at depth top paid rep ⊢
  have hst : e.stack = liftW x :: xs.map liftW := rep.stack
  have dec := rep.decode loc (op := .MLOAD) rfl rfl
  have fits := Comparison.Eth.Memory.touch_fits top
  obtain ⟨pay, bound, credit⟩ := charge (base := 3) rep.bound rep.small rep.paid fits (by omega)
  have hz := accept rep (op := .MLOAD) (ins := 1) (outs := 1) (fee := 3)
    (exp := Cₘ (after e.activeWords x.toNat 32) - Cₘ e.activeWords) rfl
    (by simp [memoryExpansionCost, memoryExpansionCost.μᵢ', hst]) rfl rfl
    (checks_of_safe e (by decide)) (by simp) (by simp; omega) pay
  refine advance rep loc dec hz (fun k => run_mload hst) (by simp [H]) rfl rfl rfl pay ?_ rep.reads
    (rep.active.expand rep.bound rep.small fits) bound ?_ (by simp; omega)
  · change e.toMachineState.lookupMemory (liftW x) :: xs.map liftW = _
    rw [lookup rep]; rfl
  · change _ ≤ (debit (debit e _) _).gasAvailable.toNat + Cₘ (after e.activeWords x.toNat 32)
    rw [gas_two pay, ← Nat.sub_sub]
    exact credit

private theorem mstore8_extra (imm : Nat) : Extra (modelFor .geas) ⟨83, imm⟩ := by
  intro c cap pc g s t e _ loc depth run top paid rep
  obtain ⟨stk, m, cost, old⟩ := s
  rcases stk with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> cases run
  rw [enc_of (by simp)] at loc ⊢
  dsimp only [List.length_cons, List.length_nil] at depth top paid rep ⊢
  have hst : e.stack = liftW x :: liftW y :: xs.map liftW := rep.stack
  have dec := rep.decode loc (op := .MSTORE8) rfl rfl
  have fits := Comparison.Eth.Memory.touch_fits top
  have fit : x.toNat + 1 ≤ cap := fits.resolve_left (by decide)
  obtain ⟨pay, bound, credit⟩ := charge (base := 3) rep.bound rep.small rep.paid fits (by omega)
  have hz := accept rep (op := .MSTORE8) (ins := 2) (outs := 0) (fee := 3)
    (exp := Cₘ (after e.activeWords x.toNat 1) - Cₘ e.activeWords) rfl
    (by simp [memoryExpansionCost, memoryExpansionCost.μᵢ', hst]) rfl rfl
    (checks_of_safe e (by decide)) (by simp) (by simp; omega) pay
  have w := write_eq rep.reads ⟨#[UInt8.ofNat y.toNat]⟩ 0 x.toNat 1 (by have := rep.small; omega)
  refine advance rep loc dec hz (fun k => run_mstore8 hst) (by simp [H]) rfl rfl rfl pay rfl w
    (rep.active.write rep.bound rep.small fit (by decide)) bound ?_ (by omega)
  change _ ≤ (debit (debit e _) _).gasAvailable.toNat + Cₘ (after e.activeWords x.toNat 1)
  rw [gas_two pay, ← Nat.sub_sub]
  exact credit

theorem extra (o : Op) (h : o.tag ∈ [24, 81, 83, 88]) : Extra (modelFor .geas) o := by
  obtain ⟨k, imm⟩ := o
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact xor_extra imm
  · exact mload_extra imm
  · exact mstore8_extra imm
  · exact pc_extra imm

end Comparison.Ve
