import VerifierVerity.Memory

namespace Comparison.Ve
open EvmYul (AccountAddress MachineState UInt256)
open EvmYul.EVM (Cₘ C' Ccall Ccallgas Cextra Cgascap Caccess Cnew Cxfer L memoryExpansionCost)
open EvmYul.EVM.Proof

/-- All STATICCALL operands except the gas word. The target is truncated to
an address by the interpreter. -/
structure CallArgs where
  target : UInt256
  inOffset : UInt256
  inSize : UInt256
  outOffset : UInt256
  outSize : UInt256
  rest : List UInt256

def CallArgs.addr (a : CallArgs) := AccountAddress.ofUInt256 a.target

def CallArgs.stack (a : CallArgs) (gas : UInt256) : List UInt256 :=
  gas :: a.target :: a.inOffset :: a.inSize :: a.outOffset :: a.outSize :: a.rest

def callerJumps (e : Frame) := EvmYul.EVM.D_J e.executionEnv.code ⟨0⟩

namespace Nested

/-- Both memory regions participate in expansion, even if the child writes no bytes. -/
def expanded (e : Frame) (a : CallArgs) : UInt256 :=
  .ofNat (MachineState.M (MachineState.M e.activeWords.toNat a.inOffset.toNat a.inSize.toNat)
    a.outOffset.toNat a.outSize.toNat)

def growth (e : Frame) (a : CallArgs) := Cₘ (expanded e a) - Cₘ e.activeWords

def access (e : Frame) (a : CallArgs) :=
  if e.substate.accessedAccounts.contains a.addr then 100 else 2600

/-- The cap is applied after charging for both expansion and target access. -/
def grant (e : Frame) (a : CallArgs) (gw : UInt256) :=
  min (L (e.gasAvailable.toNat - growth e a - access e a)) gw.toNat

def fee (e : Frame) (a : CallArgs) (gw : UInt256) := grant e a gw + access e a

/-- Only conditions for the caller to attempt the opcode; no assumptions about
call depth, deployment, the subcall result, or the amount of gas requested. -/
structure Poised (e : Frame) (a : CallArgs) (gw : UInt256) : Prop where
  fetch : e.executionEnv.code.get? e.pc.toNat = some 0xfa
  stack : e.stack = a.stack gw
  height : a.rest.length + 6 ≤ 1024
  gas : growth e a + access e a ≤ e.gasAvailable.toNat

variable {e : Frame} {a : CallArgs} {gw : UInt256}

theorem Poised.decode (p : Poised e a gw) : decodeAt e = (.STATICCALL, none) := by
  unfold decodeAt EvmYul.EVM.decode
  rw [p.fetch]
  rfl

theorem Poised.paid (p : Poised e a gw) : growth e a + fee e a gw ≤ e.gasAvailable.toNat := by
  have := p.gas
  unfold fee grant L
  omega

theorem Poised.fits (p : Poised e a gw) : (UInt256.ofNat (grant e a gw)).toNat = grant e a gw := by
  have h := p.paid
  unfold fee at h
  have limit : e.gasAvailable.toNat < 2^256 := e.gasAvailable.val.isLt
  exact ofNat_toNat (by omega)

private theorem extra_fee (e : Frame) (a : CallArgs) :
    Cextra a.addr a.addr ⟨0⟩ e.accountMap e.substate = access e a := by
  simp [Cextra, Caccess, Cxfer, Cnew, access, GasConstants.Gwarmaccess, GasConstants.Gcoldaccountaccess]

theorem Poised.callgas (p : Poised e a gw) :
    Ccallgas a.addr a.addr ⟨0⟩ gw e.accountMap (debit e (growth e a)).toMachineState e.substate =
      grant e a gw := by
  have := p.gas
  change Cgascap a.addr a.addr ⟨0⟩ gw e.accountMap (debit e (growth e a)).toMachineState e.substate = _
  rw [Cgascap, extra_fee, debit_nat (by omega), ite_eq_left (by omega)]
  rfl

theorem Poised.checks (p : Poised e a gw) :
    Z (callerJumps e) .STATICCALL e = .ok (debit e (growth e a), fee e a gw) := by
  have mem : memoryExpansionCost e .STATICCALL = growth e a := by
    simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', p.stack, CallArgs.stack,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rfl
  have cost : C' (debit e (growth e a)) .STATICCALL = fee e a gw := by
    simp only [C', show (debit e (growth e a)).stack = e.stack from rfl, p.stack, CallArgs.stack,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Ccall]
    exact congrArg₂ Nat.add p.callgas (extra_fee e a)
  have len : e.stack.length = a.rest.length + 6 := by rw [p.stack]; rfl
  have paid := p.paid
  have pay₁ : growth e a ≤ e.gasAvailable.toNat := by omega
  have pay₂ : fee e a gw ≤ (debit e (growth e a)).gasAvailable.toNat := by rw [debit_nat pay₁]; omega
  have height := p.height
  unfold debit at cost pay₂ ⊢
  simp only [Z, mem, not_lt.mpr pay₁, cost, not_lt.mpr pay₂,
    show EvmYul.EVM.δ .STATICCALL = some 6 from rfl,
    show EvmYul.EVM.α .STATICCALL = some 1 from rfl, Option.getD_some, len,
    show ¬ a.rest.length + 6 < 6 by omega, show ¬ a.rest.length + 6 - 6 + 1 > 1024 by omega,
    show EvmYul.EVM.Proof.W .STATICCALL e.stack = false by simp [EvmYul.EVM.Proof.W],
    show EvmYul.Operation.isCreate (.STATICCALL : Opcode) = false from rfl,
    reduceCtorEq, and_false, false_and, Bool.false_eq_true, ite_false,
    bind, Except.bind, pure, Except.pure]

end Nested
end Comparison.Ve
