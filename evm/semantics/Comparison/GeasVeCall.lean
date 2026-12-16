import Comparison.VeBoundaryGas

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (Account MachineState UInt256)
open EvmYul.EVM (Ccallgas L X)
open EvmYul.EVM.Proof

def Allocated (e : Frame) (off size : UInt256) : Prop :=
  size.toNat = 0 ∨ off.toNat + size.toNat ≤ 32 * e.activeWords.toNat

/-- Conditions on the *caller* before fetching STATICCALL. Input and output may overlap.
There is no bound on the requested output size beyond preallocation. -/
structure Ready (c : Input) (e : Frame) (a : CallArgs) : Prop where
  fetch : e.executionEnv.code.get? e.pc.toNat = some 0xfa
  stack : e.stack = a.stack e.gasAvailable
  height : a.rest.length + 6 ≤ 1024
  depth : e.executionEnv.depth < 1024
  gas : 77867 ≤ e.gasAvailable.toNat
  warm : e.substate.accessedAccounts.contains a.addr = true
  ordinary : a.addr ∉ EvmYul.π
  deployed : ∃ acc : Account .EVM, e.accountMap.get? a.addr = some acc ∧ acc.code = raw .geas
  value : c.value = 0
  size : a.inSize.toNat = c.data.length
  input : e.memory.readWithPadding a.inOffset.toNat a.inSize.toNat = ⟨c.data.toArray⟩
  allocatedIn : Allocated e a.inOffset a.inSize
  allocatedOut : Allocated e a.outOffset a.outSize

def output : SmallStep.Halt → Bytes
  | .ret b | .revert b => b

def succeeded : SmallStep.Halt → Bool
  | .ret _ => true
  | .revert _ => false

def forwarded (e : Frame) : Nat := L (e.gasAvailable.toNat - 100)

/-- The next nonhalting iteration of the upstream iterator. Its `fuel` is the bound
passed to the opcode, one less than the bound at the head of the iteration. -/
structure Resumed (e : Frame) (a : CallArgs) (out : SmallStep.Halt) (fuel : Nat) (post : Frame) : Prop where
  step : XStepAt (callerJumps e) fuel (forwarded e + 100) e post
  continuation : X (fuel+1) (callerJumps e) e = X fuel (callerJumps e) post
  stack : post.stack = (succeeded out).toUInt256 :: a.rest
  pc : post.pc = e.pc + 1
  env : post.executionEnv = e.executionEnv
  active : post.activeWords = e.activeWords
  data : post.returnData = ⟨(output out).toArray⟩
  memory : post.memory = post.returnData.write 0 e.memory a.outOffset.toNat
    (min a.outSize (.ofNat post.returnData.size)).toNat
  gas : e.gasAvailable.toNat - 76652 ≤ post.gasAvailable.toNat ∧
    post.gasAvailable.toNat ≤ e.gasAvailable.toNat - 100
  accounts : ∀ addr, post.accountMap.get? addr = e.accountMap.get? addr
  rollback : succeeded out = false → post.accountMap = e.accountMap
  created : post.createdAccounts = e.createdAccounts
  substate : post.substate = e.substate.addAccessedAccount a.addr

def Staticcall (c : Input) (out : SmallStep.Halt) : Prop :=
  ∀ (e : Frame) (a : CallArgs), Ready c e a →
    ∃ bound, ∀ fuel, bound ≤ fuel → ∃ post, Resumed e a out fuel post

variable {c : Input} {e : Frame} {a : CallArgs}

theorem Ready.code (r : Ready c e a) :
    EvmYul.toExecute .EVM e.accountMap a.addr = .Code (raw .geas) := by
  obtain ⟨acc, found, code⟩ := r.deployed
  simp only [EvmYul.toExecute, ite_eq_right r.ordinary, found, code]
  rfl

theorem Allocated.noExpansion {off size : UInt256} (h : Allocated e off size) :
    MachineState.M e.activeWords.toNat off.toNat size.toNat = e.activeWords.toNat := by
  rcases h with h | h
  · rw [h]; rfl
  unfold MachineState.M
  split
  · rfl
  · apply max_eq_left; omega

theorem Ready.active (r : Ready c e a) :
    UInt256.ofNat (MachineState.M (MachineState.M e.activeWords.toNat a.inOffset.toNat a.inSize.toNat)
      a.outOffset.toNat a.outSize.toNat) = e.activeWords := by
  rw [r.allocatedIn.noExpansion, r.allocatedOut.noExpansion]
  simp only [UInt256.ofNat, UInt256.toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem Ready.forward (r : Ready c e a) : 76552 ≤ forwarded e ∧ forwarded e + 100 ≤ e.gasAvailable.toNat := by
  have := r.gas
  unfold forwarded L
  omega

theorem Ready.growth (r : Ready c e a) : Nested.growth e a = 0 := by
  rw [Nested.growth, show Nested.expanded e a = e.activeWords from r.active, Nat.sub_self]

theorem Ready.access (r : Ready c e a) : Nested.access e a = 100 := by
  rw [Nested.access, ite_eq_left r.warm]

theorem Ready.poised (r : Ready c e a) : Nested.Poised e a e.gasAvailable :=
  ⟨r.fetch, r.stack, r.height, by rw [r.growth, r.access]; have := r.gas; omega⟩

theorem Ready.grant (r : Ready c e a) : Nested.grant e a e.gasAvailable = forwarded e := by
  rw [Nested.grant, r.growth, r.access, Nat.sub_zero]
  exact min_eq_left (show forwarded e ≤ _ from (Nat.le_add_right _ 100).trans r.forward.2)

theorem Ready.fee (r : Ready c e a) : Nested.fee e a e.gasAvailable = forwarded e + 100 := by
  rw [Nested.fee, r.grant, r.access]

theorem Ready.decode (r : Ready c e a) : decodeAt e = (.STATICCALL, none) := r.poised.decode

private theorem no_debit (r : Ready c e a) : debit e (Nested.growth e a) = e := by
  rw [debit, r.growth, show e.gasAvailable - UInt256.ofNat 0 = e.gasAvailable from
    UInt256.ext (BitVec.sub_zero _)]

theorem Ready.callgas (r : Ready c e a) :
    Ccallgas a.addr a.addr ⟨0⟩ e.gasAvailable e.accountMap e.toMachineState e.substate = forwarded e := by
  simpa only [no_debit r, r.grant] using r.poised.callgas

theorem Ready.checks (r : Ready c e a) :
    Z (callerJumps e) .STATICCALL e = .ok (e, forwarded e + 100) := by
  simpa only [no_debit r, r.fee] using r.poised.checks

end Comparison.Ve
