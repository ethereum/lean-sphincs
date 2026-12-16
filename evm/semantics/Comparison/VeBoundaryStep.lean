import Comparison.GeasVeChild

namespace Comparison.Ve.Nested
open EvmYul (AccountMap UInt256)
open EvmYul.EVM (Ccallgas X call)
open EvmYul.EVM.Proof

variable {e : Frame} {a : CallArgs} {gw gas : UInt256} {fuel : Nat}
  {σ : AccountMap .EVM} {ok : Bool} {data : ByteArray}

/-- Before the depth limit the caller runs `Θ`. At and above the limit it does
not run a message and refunds the entire grant, even for a cold destination. -/
def reply (fuel : Nat) (e : Frame) (a : CallArgs) (gw : UInt256) :=
  if e.executionEnv.depth < 1024 then messageAt fuel e a (grant e a gw)
  else .ok (e.createdAccounts, e.accountMap, .ofNat (grant e a gw),
    e.substate.addAccessedAccount a.addr, false, .empty)

private def tick (e : Frame) : Frame := { e with execLength := e.execLength + 1 }

private def returned (e : Frame) (a : CallArgs) (gw : UInt256)
    (σ : AccountMap .EVM) (gas : UInt256) (data : ByteArray) : Frame :=
  let paid := debit (tick (debit e (growth e a))) (fee e a gw)
  { paid with
    accountMap := σ, substate := e.substate.addAccessedAccount a.addr
    memory := data.write 0 e.memory a.outOffset.toNat (min a.outSize (.ofNat data.size)).toNat
    returnData := data, gasAvailable := paid.gasAvailable + gas, activeWords := expanded e a }

private def status (e : Frame) (ok : Bool) : UInt256 :=
  let insufficient : Bool := (⟨0⟩ : UInt256) >
    ((e.accountMap.get? e.executionEnv.codeOwner).elim (⟨0⟩ : UInt256) (·.balance))
  if !ok || insufficient || (e.executionEnv.depth == 1024) then ⟨0⟩ else ⟨1⟩

private theorem status_eq (h : reply fuel e a gw = .ok (e.createdAccounts, σ, gas,
    e.substate.addAccessedAccount a.addr, ok, data)) : status e ok = ok.toUInt256 := by
  by_cases depth : e.executionEnv.depth < 1024
  · cases ok <;> simp [status, Nat.ne_of_lt depth] <;> rfl
  · rw [reply, ite_eq_right depth] at h
    cases h
    rfl

private theorem call_result (p : Poised e a gw)
    (h : reply fuel e a gw = .ok (e.createdAccounts, σ, gas, e.substate.addAccessedAccount a.addr, ok, data)) :
    call (fuel+1) (fee e a gw) e.executionEnv.blobVersionedHashes gw
      (.ofNat e.executionEnv.codeOwner) a.target a.target ⟨0⟩ ⟨0⟩ a.inOffset a.inSize
      a.outOffset a.outSize false (tick (debit e (growth e a))) =
      .ok (ok.toUInt256, returned e a gw σ gas data) := by
  let amount := Ccallgas a.addr a.addr ⟨0⟩ gw e.accountMap (debit e (growth e a)).toMachineState e.substate
  let A := e.substate.addAccessedAccount a.addr
  let b := (e.accountMap.get? e.executionEnv.codeOwner).option (⟨0⟩ : UInt256) (·.balance)
  show (do
    let (created, m, refund, sub, success, output) ← do
      if (⟨0⟩ : UInt256) ≤ b ∧ e.executionEnv.depth < 1024 then
        let t ← messageAt fuel e a amount
        pure t
      else Except.ok (e.createdAccounts, e.accountMap, UInt256.ofNat amount, A, false, ByteArray.empty)
    Except.ok (status e success, { returned e a gw m refund output with createdAccounts := created, substate := sub })
    : Except EvmYul.EVM.ExecutionException _) = _
  rw [show amount = grant e a gw from p.callgas, ← status_eq h]
  by_cases d : e.executionEnv.depth < 1024
  · rw [ite_eq_left (And.intro (show (⟨0⟩ : UInt256) ≤ b from Nat.zero_le _) d)]
    rw [reply, ite_eq_left d] at h
    rw [h]
    rfl
  · rw [ite_eq_right (fun hd => d hd.2)]
    rw [reply, ite_eq_right d] at h
    cases h
    rfl

private theorem step_result (p : Poised e a gw)
    (h : reply fuel e a gw = .ok (e.createdAccounts, σ, gas, e.substate.addAccessedAccount a.addr, ok, data)) :
    StepOk (fuel+2) (fee e a gw) (.STATICCALL, none) (debit e (growth e a))
      ((returned e a gw σ gas data).replaceStackAndIncrPC (ok.toUInt256 :: a.rest)) := by
  show (do
    let (rest, g, t, i, n, o, m) ← e.stack.pop6.option (.error .StackUnderflow) Except.ok
    let (x, s) ← call (fuel+1) (fee e a gw) e.executionEnv.blobVersionedHashes g
      (.ofNat e.executionEnv.codeOwner) t t ⟨0⟩ ⟨0⟩ i n o m false (tick (debit e (growth e a)))
    Except.ok (s.replaceStackAndIncrPC (x :: rest))
    : Except EvmYul.EVM.ExecutionException _) = _
  rw [p.stack]
  change (do
    let (x, s) ← call (fuel+1) (fee e a gw) e.executionEnv.blobVersionedHashes gw
      (.ofNat e.executionEnv.codeOwner) a.target a.target ⟨0⟩ ⟨0⟩ a.inOffset a.inSize
      a.outOffset a.outSize false (tick (debit e (growth e a)))
    Except.ok (s.replaceStackAndIncrPC (x :: a.rest))
    : Except EvmYul.EVM.ExecutionException _) = _
  rw [call_result p h]
  rfl

/-- Exact caller effects, with the gas returned by the same invocation. The
`XStepAt` label is the opcode cost; `Z` separately debits memory expansion. -/
structure Resumption (e : Frame) (a : CallArgs) (gw : UInt256) (fuel : Nat)
    (σ : AccountMap .EVM) (refund : UInt256) (ok : Bool) (data : ByteArray) (post : Frame) : Prop where
  step : XStepAt (callerJumps e) fuel (fee e a gw) e post
  continuation : X (fuel+1) (callerJumps e) e = X fuel (callerJumps e) post
  stack : post.stack = ok.toUInt256 :: a.rest
  pc : post.pc = e.pc + 1
  env : post.executionEnv = e.executionEnv
  active : post.activeWords = expanded e a
  output : post.returnData = data
  memory : post.memory = data.write 0 e.memory a.outOffset.toNat (min a.outSize (.ofNat data.size)).toNat
  gas : post.gasAvailable.toNat = e.gasAvailable.toNat - growth e a - fee e a gw + refund.toNat
  accounts : post.accountMap = σ
  created : post.createdAccounts = e.createdAccounts
  substate : post.substate = e.substate.addAccessedAccount a.addr

private theorem refunded (p : Poised e a gw) (hi : gas.toNat ≤ grant e a gw) :
    (returned e a gw σ gas data).gasAvailable.toNat =
      e.gasAvailable.toNat - growth e a - fee e a gw + gas.toNat := by
  have limit : e.gasAvailable.toNat < 2^256 := e.gasAvailable.val.isLt
  have paid := p.paid
  change ((debit (debit e (growth e a)) (fee e a gw)).gasAvailable.toNat + gas.toNat) % 2^256 = _
  rw [gas_two paid, Nat.mod_eq_of_lt (by unfold fee at *; omega)]

theorem resume (p : Poised e a gw)
    (h : reply fuel e a gw = .ok (e.createdAccounts, σ, gas, e.substate.addAccessedAccount a.addr, ok, data))
    (hi : gas.toNat ≤ grant e a gw) : ∃ post, Resumption e a gw (fuel+2) σ gas ok data post := by
  let post := (returned e a gw σ gas data).replaceStackAndIncrPC (ok.toUInt256 :: a.rest)
  have step : XStepAt (callerJumps e) (fuel+2) (fee e a gw) e post := by
    unfold XStepAt
    rw [p.decode]
    exact ⟨_, p.checks, step_result p h, rfl⟩
  exact ⟨post, step, step.X_succ, rfl, rfl, rfl, rfl, rfl, rfl, refunded p hi, rfl, rfl, rfl⟩

end Comparison.Ve.Nested
