module

public import Proof.Evm.Execution

/-!
# The local memory instructions, inverted

What a step of KECCAK256, CALLDATALOAD, CALLDATACOPY or MSTORE in the local semantics needs of
its stack, and the state it gives.
-/

@[expose] public section
namespace Comparison.Eth.Memory
open leanSphincs leanSphincs.Evm Spec

variable {H : Hashes Id} {c : Input} {s t : State} {imm : Nat}

theorem step_keccak (h : step H c s ⟨32, imm⟩ = some t) :
    ∃ x y ys, s.stk = x :: y :: ys ∧
      t = ⟨hash H (s.mem x.toNat y.toNat) :: ys, s.mem, s.cost + 30 + 6 * words y.toNat,
        touch s x.toNat y.toNat⟩ := by
  obtain ⟨stk, mem, cost, top⟩ := s
  rcases stk with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp [step] at h
  exact ⟨x, y, ys, rfl, h.symm⟩

theorem step_calldataload (h : step H c s ⟨53, imm⟩ = some t) :
    ∃ x xs, s.stk = x :: xs ∧
      t = ⟨load c.data x.toNat :: xs, s.mem, s.cost + 3, s.top⟩ := by
  obtain ⟨stk, mem, cost, top⟩ := s
  rcases stk with _ | ⟨x, xs⟩ <;> simp [step] at h
  exact ⟨x, xs, rfl, h.symm⟩

theorem step_calldatacopy (h : step H c s ⟨55, imm⟩ = some t) :
    ∃ x y n zs, s.stk = x :: y :: n :: zs ∧
      t = ⟨zs, write s.mem x.toNat n.toNat (slice c.data y.toNat n.toNat),
        s.cost + 3 + 3 * words n.toNat, touch s x.toNat n.toNat⟩ := by
  obtain ⟨stk, mem, cost, top⟩ := s
  rcases stk with _ | ⟨x, _ | ⟨y, _ | ⟨n, zs⟩⟩⟩ <;> simp [step] at h
  exact ⟨x, y, n, zs, rfl, h.symm⟩

theorem step_mstore (h : step H c s ⟨82, imm⟩ = some t) :
    ∃ x y ys, s.stk = x :: y :: ys ∧
      t = ⟨ys, store s.mem x.toNat y, s.cost + 3, touch s x.toNat 32⟩ := by
  obtain ⟨stk, mem, cost, top⟩ := s
  rcases stk with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp [step] at h
  exact ⟨x, y, ys, rfl, h.symm⟩

theorem touch_fits {s : State} {a n cap : Nat} (h : touch s a n ≤ cap) : n = 0 ∨ a + n ≤ cap := by
  unfold touch at h
  split at h
  · exact .inl ‹_›
  · exact .inr (by omega)

theorem encode_length {o : Op} (h : o.tag ∈ [32, 53, 55, 82]) : o.encode.length = 1 := by
  have w : o.width = 0 := by
    unfold Op.width
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    split <;> omega
  simp [Op.encode, be, w]

end Comparison.Eth.Memory
