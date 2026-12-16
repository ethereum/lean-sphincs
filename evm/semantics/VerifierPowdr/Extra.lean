module

public import VerifierPowdr.Memory
public import VerifierPowdr.Stack

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge Comparison.Eth.Memory
open EvmSemantics (UInt256 MachineState)
open EvmSemantics.EVM (Step Gas.baseCost Gas.mloadTotal Gas.mstore8Total)

private theorem lift_xor (x y : Wd) : liftW (x ^^^ y) = UInt256.xor (liftW x) (liftW y) := by
  apply liftW_eq
  simp only [UInt256.xor, UInt256.toNat, Fin.xor, liftW, BitVec.toNat_xor]
  exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.isLt y.isLt)).symm

variable {imm : Nat}

private theorem xor_extra : Extra (modelFor .geas) ⟨24, imm⟩ := by
  intro c cap pc g s t e _ atpc depth hstep _ paid r
  obtain ⟨stk, m, cost, top⟩ := s
  rcases stk with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp [Geas.straight, step] at hstep
  subst hstep
  change RepFor .geas c cap pc (x :: y :: xs) m (g - cost) e at r
  dsimp only at paid
  simp only [List.length_cons] at depth
  have cr := r.credit
  have hop := r.decode (op := .XOR) atpc rfl rfl rfl
  have gas : Gas.baseCost e.fork .XOR = 3 := rfl
  refine ⟨_, Move.running r.running r.notPre (.xor_ e (liftW x) (liftW y) (xs.map liftW)
    hop (by rw [gas]; omega) r.stack
    (by rw [r.stack, List.length_map]; show _ + 1 ≤ 1024 + 2; simp only [List.length_cons]; omega)), ?_⟩
  change RepFor .geas c cap (pc + 1) ((x ^^^ y) :: xs) m (g - (cost + 3)) _
  rw [gas, ← lift_xor, ← Nat.sub_sub]
  exact tick_rep r atpc (by omega) (by simp only [List.length_cons]; omega)

private theorem pc_extra : Extra (modelFor .geas) ⟨88, imm⟩ := by
  intro c cap pc g s t e pos atpc depth hstep _ paid r
  have eq : imm = pc := pos rfl
  subst imm
  simp only [Geas.straight, Option.some.injEq] at hstep
  subst hstep
  change RepFor .geas c cap pc s.stk s.mem (g - s.cost) e at r
  dsimp only at paid
  have cr := r.credit
  have hop := r.decode (op := .PC) atpc rfl rfl rfl
  have gas : Gas.baseCost e.fork .PC = 2 := rfl
  have word : liftW (BitVec.ofNat 256 pc) = e.pc := by
    apply liftW_eq
    rw [BitVec.toNat_ofNat, ← r.pos]
    exact Nat.mod_eq_of_lt e.pc.val.isLt
  refine ⟨_, Move.running r.running r.notPre (.pc e hop (by rw [gas]; omega)
    (by rw [r.stack, List.length_map]; exact depth)), ?_⟩
  change RepFor .geas c cap (pc + 1) (BitVec.ofNat 256 pc :: s.stk) s.mem (g - (s.cost + 2)) _
  rw [gas, ← Nat.sub_sub]
  have next := tick_rep r atpc (ys := BitVec.ofNat 256 pc :: s.stk) (cost := 2) (by omega) depth
  rw [List.map_cons, word, ← r.stack] at next
  exact next

private theorem mload_extra : Extra (modelFor .geas) ⟨81, imm⟩ := by
  intro c cap pc g s t e _ atpc _ hstep fits paid r
  obtain ⟨stk, m, cost, top⟩ := s
  rcases stk with _ | ⟨x, xs⟩ <;> simp [Geas.straight, step] at hstep
  subst hstep
  change RepFor .geas c cap pc (x :: xs) m (g - cost) e at r
  dsimp only at paid fits
  have hop := r.decode (op := .MLOAD) atpc rfl rfl rfl
  obtain ⟨g1, g2, g3⟩ := expand (base := 3) (n := 32) e.activeWords.val.isLt x.isLt (by decide)
    r.bound r.paid (touch_fits fits) (by omega)
  have gas : Gas.mloadTotal e (liftW x) =
      3 + MachineState.memExpansionDelta e.activeWords.toNat x.toNat 32 := rfl
  refine ⟨_, Move.running r.running r.notPre (.mload e (liftW x) (xs.map liftW) hop r.stack
    (by rw [gas]; exact g1) (by rw [r.stack, List.length_map]; exact Nat.add_le_add_right r.depth 1)), ?_⟩
  change RepFor .geas c cap (pc + 1) (word (m x.toNat 32) :: xs) m (g - (cost + 3)) _
  rw [gas, ← Nat.sub_sub]
  refine r.next atpc (mem := e.memory) ?_ r.reads g2 g3 r.depth
  rw [Reads.readWord r.reads, lift_nat, List.map_cons]

private theorem mstore8_extra : Extra (modelFor .geas) ⟨83, imm⟩ := by
  intro c cap pc g s t e _ atpc depth hstep fits paid r
  obtain ⟨stk, m, cost, top⟩ := s
  rcases stk with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp [Geas.straight, step] at hstep
  subst hstep
  change RepFor .geas c cap pc (x :: y :: xs) m (g - cost) e at r
  dsimp only at paid fits
  simp only [List.length_cons] at depth
  have hop := r.decode (op := .MSTORE8) atpc rfl rfl rfl
  obtain ⟨g1, g2, g3⟩ := expand (base := 3) (n := 1) e.activeWords.val.isLt x.isLt (by decide)
    r.bound r.paid (touch_fits fits) (by omega)
  have gas : Gas.mstore8Total e (liftW x) =
      3 + MachineState.memExpansionDelta e.activeWords.toNat x.toNat 1 := rfl
  refine ⟨_, Move.running r.running r.notPre (.mstore8 e (liftW x) (liftW y) (xs.map liftW)
    hop r.stack (by rw [gas]; exact g1)
    (by rw [r.stack, List.length_map]; show _ + 0 ≤ 1024 + 2; simp only [List.length_cons]; omega)), ?_⟩
  change RepFor .geas c cap (pc + 1) xs (Geas.store8 m x.toNat y) (g - (cost + 3)) _
  rw [gas, ← Nat.sub_sub]
  exact r.next atpc rfl (Reads.mstore8 r.reads) g2 g3 (by omega)

/-- The additional straight-line instructions of the Geas listing. -/
theorem extra_normal (o : Op) (h : o.tag ∈ [24, 81, 83, 88]) : Extra (modelFor .geas) o := by
  obtain ⟨tag, imm⟩ := o
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact xor_extra
  · exact mload_extra
  · exact mstore8_extra
  · exact pc_extra

end Comparison.Pw
