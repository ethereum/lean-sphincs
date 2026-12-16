import VerifierVerity.Rules
import VerifierVerity.JumpDest

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256)
open EvmYul.EVM (Cₘ X)
open EvmYul.EVM.Proof

variable {prog : Bridge.Program}

/-- JUMP and JUMPI leave the pre-state of `step` with a new pc and stack. -/
def jumped (fee : Nat) (e : Frame) (pc : UInt256) (xs : List Wd) : Frame :=
  { stepPre fee e with pc := pc, stack := xs.map liftW }

theorem jumped_rep {c : Input} {cap pc g fee : Nat} {ys xs : List Wd} {m : Mem} {e : Frame}
    {q : UInt256} (r : Rep prog c cap pc ys m g e) (hg : fee ≤ g) (hx : xs.length ≤ ys.length) :
    Rep prog c cap q.toNat xs m (g - fee) (jumped fee (debit e 0) q xs) :=
  ⟨r.code, r.data, r.value, rfl, rfl, r.reads, r.active, r.bound, by
    change g - fee + memCost cap ≤ (debit (debit e 0) fee).gasAvailable.toNat + Cₘ e.activeWords
    have h := r.credit
    have z := debit_nat (e := e) (Nat.zero_le _)
    rw [debit_nat (by omega), z]
    have := r.paid
    omega, Nat.le_trans hx r.depth, r.small⟩

theorem jump : JumpAt prog (modelFor prog) := by
  intro c cap pc g d xs m e at_pc dest hg r
  have dec := r.decode at_pc (op := .JUMP) rfl rfl
  have hz := accept r (op := .JUMP) (ins := 1) (outs := 0) (fee := 8) (exp := 0) rfl
    (by simp only [EvmYul.EVM.memoryExpansionCost, EvmYul.EVM.memoryExpansionCost.μᵢ',
      Nat.sub_self]) rfl rfl
    (checks_jump (by rw [r.stack]; exact notIn_dest dest)) (by simp)
    (by have := r.depth; simp at this ⊢; omega) (by have := r.credit; omega)
  have st : ∀ k, StepOk (k+1) 8 (.JUMP, none) (debit e 0) (jumped 8 (debit e 0) (liftW d) xs) := by
    intro k
    change (match (debit e 0).stack.pop with
      | some ⟨stack, μ₀⟩ => Except.ok { stepPre 8 (debit e 0) with pc := μ₀, stack := stack }
      | _ => Except.error EvmYul.EVM.ExecutionException.StackUnderflow) = _
    change (match e.stack.pop with
      | some ⟨stack, μ₀⟩ => Except.ok { stepPre 8 (debit e 0) with pc := μ₀, stack := stack }
      | _ => Except.error EvmYul.EVM.ExecutionException.StackUnderflow) = _
    rw [r.stack]
    rfl
  exact ⟨_, ⟨fun k => X_succ_of_continue dec hz (st k) rfl, rfl,
    gas_le (e := e) (exp := 0) (fee := 8) (by have := r.credit; omega)⟩,
    jumped_rep r hg (by simp)⟩

theorem branch : BranchAt prog (modelFor prog) := by
  intro c cap pc g d v xs m e at_pc dest hg r
  have dec := r.decode at_pc (op := .JUMPI) rfl rfl
  have hz := accept r (op := .JUMPI) (ins := 2) (outs := 0) (fee := 10) (exp := 0) rfl
    (by simp only [EvmYul.EVM.memoryExpansionCost, EvmYul.EVM.memoryExpansionCost.μᵢ',
      Nat.sub_self]) rfl rfl
    (checks_branch (by
      rw [r.stack]
      intro hv
      refine notIn_dest (dest fun h => hv ?_)
      subst h
      rfl)) (by simp)
    (by have := r.depth; simp at this ⊢; omega) (by have := r.credit; omega)
  let q : UInt256 := if liftW v != ⟨0⟩ then liftW d else e.pc + ⟨1⟩
  have st : ∀ k, StepOk (k+1) 10 (.JUMPI, none) (debit e 0) (jumped 10 (debit e 0) q xs) := by
    intro k
    change (match e.stack.pop2 with
      | some ⟨stack, μ₀, μ₁⟩ =>
        Except.ok { stepPre 10 (debit e 0) with
          pc := if μ₁ != (⟨0⟩ : UInt256) then μ₀ else (debit e 0).pc + (⟨1⟩ : UInt256), stack := stack }
      | _ => Except.error EvmYul.EVM.ExecutionException.StackUnderflow) = _
    rw [r.stack]
    rfl
  have hq : q.toNat = if v = 0 then pc + 1 else d.toNat := by
    by_cases hv : v = 0
    · subst hv
      have b := at_bound at_pc (by simp)
      simp only [q, ↓reduceIte]
      exact pc_add r b
    · have : (liftW v != ⟨0⟩) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h
        exact hv (congrArg UInt256.toBitVec h)
      simp only [q, this, ↓reduceIte, hv, lift_nat]
  refine ⟨_, ⟨fun k => X_succ_of_continue dec hz (st k) rfl, rfl,
    gas_le (e := e) (exp := 0) (fee := 10) (by have := r.credit; omega)⟩, ?_⟩
  rw [← hq]
  exact jumped_rep r hg (by simp only [List.length_cons]; omega)

end Comparison.Ve
