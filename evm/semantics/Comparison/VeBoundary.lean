import Comparison.VeBoundaryStep

namespace Comparison.Ve.Nested
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (Account UInt256)
open EvmYul.EVM (ExecutionException)

/-- Input is read from the pre-call memory with the interpreter's own padding.
No preallocation, alignment, disjointness, or warmth condition is needed. -/
structure PoisedFor (pr : Bridge.Program) (c : Input) (e : Frame) (a : CallArgs) (gw : UInt256) : Prop
    extends Poised e a gw where
  depth : e.executionEnv.depth < 1024
  ordinary : a.addr ∉ EvmYul.π
  deployed : ∃ acc : Account .EVM, e.accountMap.get? a.addr = some acc ∧ acc.code = raw pr
  value : c.value = 0
  input : e.memory.readWithPadding a.inOffset.toNat a.inSize.toNat = ⟨c.data.toArray⟩

variable {pr : Bridge.Program} {c : Input} {e post : Frame} {a : CallArgs} {gw refund : UInt256} {k : Nat}

theorem PoisedFor.code (p : PoisedFor pr c e a gw) :
    EvmYul.toExecute .EVM e.accountMap a.addr = .Code (raw pr) := by
  obtain ⟨acc, found, code⟩ := p.deployed
  simp only [EvmYul.toExecute, ite_eq_right p.ordinary, found, code]
  rfl

/-- `k` is the fuel for `Ξ`. The message, opcode and next iteration all use
that same execution. An empty revert rolls back to the exact original map;
on success, zero-value updates may rebalance the tree but preserve all lookups. -/
structure Invocation (pr : Bridge.Program) (c : Input) (e : Frame) (a : CallArgs)
    (gw : UInt256) (k : Nat) (refund : UInt256) (post : Frame) : Prop where
  child : childRun pr k e a (grant e a gw) =
    .ok (exitResult (outcome pr c) (childState pr e a (grant e a gw)).toState refund)
  message : messageAt (k+1) e a (grant e a gw) =
    .ok (e.createdAccounts, returnedMap e a (outcome pr c), refund, e.substate.addAccessedAccount a.addr,
      succeeded (outcome pr c), ⟨(output (outcome pr c)).toArray⟩)
  left : grant e a gw - budget pr ≤ refund.toNat
  upper : refund.toNat ≤ grant e a gw
  resumed : Resumption e a gw (k+3) (returnedMap e a (outcome pr c)) refund
    (succeeded (outcome pr c)) ⟨(output (outcome pr c)).toArray⟩ post
  accounts : ∀ addr, post.accountMap.get? addr = e.accountMap.get? addr
  rollback : succeeded (outcome pr c) = false → post.accountMap = e.accountMap
  spent : post.gasAvailable.toNat + growth e a + access e a + (grant e a gw - refund.toNat) =
    e.gasAvailable.toNat

/-- Both pinned programs, arbitrary operands and caller state. The sufficient
budget applies to the actual capped grant, not to the gas operand. -/
theorem invoke (p : PoisedFor pr c e a gw) (hg : budget pr ≤ grant e a gw) :
    ∃ bound, ∀ k, bound ≤ k → ∃ refund post, Invocation pr c e a gw k refund post := by
  have s := child_start pr (e := e) (a := a) p.value p.input p.fits
  unfold childState at s
  obtain ⟨bound, run⟩ := run_xi s hg
  refine ⟨bound, fun k hk => ?_⟩
  obtain ⟨gas, child, lo, hi⟩ := run k hk
  rw [p.fits] at lo hi
  have msg := message_result (out := outcome pr c) (fuel := k) (g := grant e a gw) p.code child
  obtain ⟨post, r⟩ := resume (fuel := k+1) p.toPoised (by rw [reply, ite_eq_left p.depth]; exact msg) hi
  refine ⟨gas, post, child, msg, lo, hi, r, ?_, ?_, ?_⟩
  · intro addr; rw [r.accounts, returnedMap_lookup]
  · intro rev; rw [r.accounts, returnedMap, rev]; rfl
  · have paid := p.paid
    rw [r.gas]
    unfold fee at paid ⊢
    omega

private theorem no_copy {fuel : Nat} (r : Resumption e a gw fuel e.accountMap refund false .empty post) :
    post.memory = e.memory := by
  have z : min a.outSize (UInt256.ofNat ByteArray.empty.size) = UInt256.ofNat 0 := by
    change (if a.outSize ≤ UInt256.ofNat 0 then a.outSize else UInt256.ofNat 0) = _
    split
    · rename_i h
      exact UInt256.ext (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero h))
    · rfl
  rw [r.memory, z]
  rfl

/-- A depth failure is silent, not a caller exception. The target becomes warm,
memory expansion is charged, but no bytes change and all forwarded gas comes back. -/
theorem depth_limit (p : Poised e a gw) (depth : e.executionEnv.depth = 1024) (k : Nat) :
    ∃ post, Resumption e a gw (k+2) e.accountMap (.ofNat (grant e a gw)) false .empty post ∧
      post.stack = (⟨0⟩ : UInt256) :: a.rest ∧ post.memory = e.memory ∧
      post.gasAvailable.toNat + growth e a + access e a = e.gasAvailable.toNat := by
  have silent : reply k e a gw = .ok (e.createdAccounts, e.accountMap, .ofNat (grant e a gw),
      e.substate.addAccessedAccount a.addr, false, .empty) := by
    rw [reply, ite_eq_right (by omega)]
  obtain ⟨post, r⟩ := resume p silent p.fits.le
  refine ⟨post, r, r.stack, no_copy r, ?_⟩
  have paid := p.paid
  rw [r.gas, p.fits]
  unfold fee at paid ⊢
  omega

/-- If the real child hits an EVM exception, `Θ` reports failure and *zero*
refund. Interpreter `OutOfFuel` is different: it propagates instead. -/
theorem exceptional (p : PoisedFor pr c e a gw) {err : ExecutionException}
    (evm : err ≠ .OutOfFuel) (h : childRun pr k e a (grant e a gw) = .error err) :
    messageAt (k+1) e a (grant e a gw) = .ok (e.createdAccounts, e.accountMap, ⟨0⟩,
      e.substate.addAccessedAccount a.addr, false, .empty) ∧
    ∃ post, Resumption e a gw (k+3) e.accountMap ⟨0⟩ false .empty post ∧
      post.stack = (⟨0⟩ : UInt256) :: a.rest ∧ post.memory = e.memory ∧
      post.gasAvailable.toNat + growth e a + fee e a gw = e.gasAvailable.toNat := by
  have msg := message_exception p.code evm h
  have failed : reply (k+1) e a gw = .ok (e.createdAccounts, e.accountMap, ⟨0⟩,
      e.substate.addAccessedAccount a.addr, false, .empty) := by rw [reply, ite_eq_left p.depth]; exact msg
  obtain ⟨post, r⟩ := resume p.toPoised failed (Nat.zero_le _)
  refine ⟨msg, post, r, r.stack, no_copy r, ?_⟩
  have paid := p.paid
  rw [r.gas, show (⟨0⟩ : UInt256).toNat = 0 from rfl]
  omega

end Comparison.Ve.Nested
