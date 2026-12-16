import Comparison.VeWorld
import Comparison.GeasVeCall
import EvmYul.MetaSpecs.StateLensAlgebra

namespace Comparison.Ve.Nested
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (AccountAddress AccountMap ExecutionEnv UInt256)
open EvmYul.EVM (ExecutionException ExecutionResult Ξ Θ)
open EvmYul.EVM.Proof

/-- The two zero-value balance updates done by `Θ`. They can change the tree's
representation, but cannot affect any lookup. -/
private def credit (σ : AccountMap .EVM) (r : AccountAddress) :=
  match σ.get? r with
  | none => σ
  | some acc => σ.insert r { acc with balance := acc.balance + (⟨0⟩ : UInt256) }

private def transfer (σ : AccountMap .EVM) (r s : AccountAddress) :=
  let σ' := credit σ r
  match σ'.get? s with
  | none => σ'
  | some acc => σ'.insert s { acc with balance := acc.balance - (⟨0⟩ : UInt256) }

private theorem insert_same (σ : AccountMap .EVM) (r : AccountAddress) {acc}
    (h : σ.get? r = some acc) (k : AccountAddress) :
    (σ.insert r acc).get? k = σ.get? k := by
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  split
  · rename_i eq
    have : r = k := Std.LawfulEqCmp.eq_of_compare eq
    subst k
    exact h.symm
  · rfl

private theorem transfer_lookup (σ : AccountMap .EVM) (r s k : AccountAddress) :
    (transfer σ r s).get? k = σ.get? k := by
  have h : (credit σ r).get? k = σ.get? k := by
    unfold credit
    split
    · rfl
    · rename_i acc ha
      rw [show acc.balance + (⟨0⟩ : UInt256) = acc.balance from UInt256.ext (BitVec.add_zero _)]
      exact insert_same σ r ha k
  unfold transfer
  dsimp only
  split
  · exact h
  · rename_i acc ha
    rw [show acc.balance - (⟨0⟩ : UInt256) = acc.balance from UInt256.ext (BitVec.sub_zero _)]
    exact (insert_same _ s ha k).trans h

private def source (e : Frame) := AccountAddress.ofUInt256 (.ofNat e.executionEnv.codeOwner)

private def childEnv (pr : Bridge.Program) (e : Frame) (a : CallArgs) : ExecutionEnv .EVM :=
  { codeOwner := a.addr, sender := e.executionEnv.sender
    gasPrice := (UInt256.ofNat e.executionEnv.gasPrice).toNat
    calldata := e.memory.readWithPadding a.inOffset.toNat a.inSize.toNat
    source := source e, weiValue := ⟨0⟩, depth := e.executionEnv.depth + 1, perm := false
    code := raw pr, header := e.executionEnv.header
    blobVersionedHashes := e.executionEnv.blobVersionedHashes }

def childState (pr : Bridge.Program) (e : Frame) (a : CallArgs) (g : Nat) : Frame :=
  xiState e.createdAccounts e.genesisBlockHeader e.blocks (transfer e.accountMap a.addr (source e)) e.σ₀
    (.ofNat g) (e.substate.addAccessedAccount a.addr) (childEnv pr e a)

def childRun (pr : Bridge.Program) (fuel : Nat) (e : Frame) (a : CallArgs) (g : Nat) :=
  Ξ fuel e.createdAccounts e.genesisBlockHeader e.blocks (transfer e.accountMap a.addr (source e)) e.σ₀
    (.ofNat g) (e.substate.addAccessedAccount a.addr) (childEnv pr e a)

variable {pr : Bridge.Program} {c : Input} {out : SmallStep.Halt} {e : Frame} {a : CallArgs}
  {fuel g : Nat} {gas : UInt256}

theorem child_start (pr : Bridge.Program) (value : c.value = 0)
    (input : e.memory.readWithPadding a.inOffset.toNat a.inSize.toNat = ⟨c.data.toArray⟩)
    (fits : (UInt256.ofNat g).toNat = g) : StartFor pr c g (childState pr e a g) := by
  refine ⟨rfl, input, ?_, rfl, rfl, rfl, rfl, fits.ge⟩
  rw [value]; rfl

/-- The message invocation as issued by `call`, before any outcome is known. -/
def messageAt (fuel : Nat) (e : Frame) (a : CallArgs) (g : Nat) :=
  Θ fuel e.executionEnv.blobVersionedHashes e.createdAccounts e.genesisBlockHeader e.blocks
    e.accountMap e.σ₀ (e.substate.addAccessedAccount a.addr) (source e) e.executionEnv.sender a.addr
    (EvmYul.toExecute .EVM e.accountMap a.addr) (.ofNat g) (.ofNat e.executionEnv.gasPrice)
    ⟨0⟩ ⟨0⟩ (e.memory.readWithPadding a.inOffset.toNat a.inSize.toNat) (e.executionEnv.depth + 1)
    e.executionEnv.header false

def message (fuel : Nat) (e : Frame) (a : CallArgs) := messageAt fuel e a (forwarded e)

/-- On success `Θ` keeps its zero-transfer map unless the upstream empty-map check fires.
On revert it restores the original one. -/
def returnedMap (e : Frame) (a : CallArgs) (out : SmallStep.Halt) :=
  let σ := transfer e.accountMap a.addr (source e)
  if succeeded out then (if σ == ∅ then e.accountMap else σ) else e.accountMap

theorem returnedMap_lookup (e : Frame) (a : CallArgs) (out : SmallStep.Halt) (k : AccountAddress) :
    (returnedMap e a out).get? k = e.accountMap.get? k := by
  simp only [returnedMap]
  split_ifs <;> first | rfl | exact transfer_lookup _ _ _ _

/-- Upstream `Θ` propagates interpreter fuel exhaustion but swallows EVM
exceptions. In the latter case the child burns its grant and rolls back. -/
private theorem message_eq (code : EvmYul.toExecute .EVM e.accountMap a.addr = .Code (raw pr)) :
    messageAt (fuel+1) e a g = (do
      let (created, ok, σ, gas', sub, data) ←
        match childRun pr fuel e a g with
        | .error err => do
          if err == ExecutionException.OutOfFuel then throw ExecutionException.OutOfFuel
          pure (e.createdAccounts, false, e.accountMap, (⟨0⟩ : UInt256),
            e.substate.addAccessedAccount a.addr, ByteArray.empty)
        | .ok (.revert gas o) =>
          pure (e.createdAccounts, false, e.accountMap, gas, e.substate.addAccessedAccount a.addr, o)
        | .ok (.success (ca, m, gas, sub) o) => pure (ca, true, m, gas, sub, o)
      Except.ok (created, if σ == ∅ then e.accountMap else σ, gas',
        if σ == ∅ then e.substate.addAccessedAccount a.addr else sub, ok, data)) := by
  unfold messageAt
  rw [code]
  rfl

theorem message_result (code : EvmYul.toExecute .EVM e.accountMap a.addr = .Code (raw pr))
    (h : childRun pr fuel e a g = .ok (exitResult out (childState pr e a g).toState gas)) :
    messageAt (fuel+1) e a g = .ok (e.createdAccounts, returnedMap e a out, gas,
      e.substate.addAccessedAccount a.addr, succeeded out, ⟨(output out).toArray⟩) := by
  rw [message_eq code, h]
  cases out <;> simp [exitResult, childState, xiState, succeeded, output, returnedMap,
    bind, Except.bind, pure, Except.pure]

theorem message_exception (code : EvmYul.toExecute .EVM e.accountMap a.addr = .Code (raw pr))
    {err : ExecutionException} (err' : err ≠ .OutOfFuel) (h : childRun pr fuel e a g = .error err) :
    messageAt (fuel+1) e a g = .ok (e.createdAccounts, e.accountMap, ⟨0⟩,
      e.substate.addAccessedAccount a.addr, false, .empty) := by
  have test : (err == ExecutionException.OutOfFuel) = false := by cases err <;> first | rfl | contradiction
  rw [message_eq code, h]
  simp only [test, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure, ite_self]

theorem message_exec (run : Geas.Done hashes c 0 [] zero out 76378) (r : Ready c e a) :
    ∃ bound, ∀ fuel, bound ≤ fuel → ∃ gas : UInt256,
      message fuel e a = .ok (e.createdAccounts, returnedMap e a out, gas,
        e.substate.addAccessedAccount a.addr, succeeded out, ⟨(output out).toArray⟩) ∧
      forwarded e - 76552 ≤ gas.toNat ∧ gas.toNat ≤ forwarded e := by
  have ⟨lo, hi⟩ := r.forward
  have limit : e.gasAvailable.toNat < 2^256 := e.gasAvailable.val.isLt
  have fits : (UInt256.ofNat (forwarded e)).toNat = forwarded e := ofNat_toNat (by omega)
  have s := child_start .geas (a := a) (e := e) r.value r.input fits
  have cost : memCost Geas.limit = 174 := by decide
  obtain ⟨n, hn⟩ := geas_exits (reserve := forwarded e - 76552) run (s.rep (by decide) (by
    change _ ≤ (UInt256.ofNat (forwarded e)).toNat
    omega))
  refine ⟨n+2, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ fuel by omega)
  obtain ⟨gas, h, left, upper⟩ := hn k (by omega)
  refine ⟨gas, message_result (fuel := k+1) r.code ?_, left, upper.trans fits.le⟩
  rw [childRun, Ξ_succ_eq]
  exact h.project

end Comparison.Ve.Nested
