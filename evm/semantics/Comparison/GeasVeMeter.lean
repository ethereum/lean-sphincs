import Comparison.VeProbe
import Comparison.ProbeWindow
import Comparison.GeasNestedAgreement

namespace Comparison.Ve.Probe
open leanSphincs leanSphincs.Evm Spec Comparison.Window
open EvmYul (UInt256 AccountAddress)
open EvmYul.EVM.Proof (XRuns XStepAt)
open Eth.Harness (afterCall)
open Eth.Harness.Probe (Region)

structure Entry (c : Input) (cd aw cont : Wd) (rest : List Wd) (e : Frame) : Prop where
  layout : Layout c cd rest e.executionEnv.code e.memory e.pc.toNat e.gasAvailable.toNat e.activeWords.toNat
  stack : e.stack = (start cd aw cont rest).map liftW
  depth : e.executionEnv.depth < 1024
  warm : e.substate.accessedAccounts.contains (AccountAddress.ofUInt256 (liftW aw)) = true
  ordinary : AccountAddress.ofUInt256 (liftW aw) ∉ EvmYul.π
  code : ∃ acc : EvmYul.Account .EVM, e.accountMap.get? (AccountAddress.ofUInt256 (liftW aw)) = some acc ∧
    acc.code = raw .geas
  size : c.data.length < 2^32

def operands (e : Frame) (cd aw cont : Wd) (rest : List Wd) : CallArgs :=
  ⟨liftW aw, liftW (cd + 32), liftW (load e cd.toNat), liftW 0, liftW 32,
    (saved e.gasAvailable.toNat cont rest).map liftW⟩

def callFrame (e : Frame) (cd aw cont : Wd) (rest : List Wd) :=
  post e 9 (e.gasAvailable.toNat - 25) (args e.gasAvailable.toNat cd aw cont (load e cd.toNat) rest)

/-- `rem` is the caller's remaining interpreter fuel, not its EVM gas. The
message witness returns exactly the refund used to compute the measured word. -/
structure Measurement (d : Option Bool) (cd aw cont : Wd) (rest : List Wd)
    (rem : Nat) (e call resumed sample last : Frame) (refund : UInt256) : Prop where
  prefixRun : ∃ tr, XRuns (callerJumps e) (rem+17) e tr (rem+8) call
  pcCall : call.pc.toNat = e.pc.toNat + 9
  callGas : call.gasAvailable.toNat = e.gasAvailable.toNat - 25
  invocation : Resumed call (operands e cd aw cont rest) (geasHalt d) (rem+7) resumed
  message : let a := operands e cd aw cont rest
    Nested.message (rem+5) call a = .ok (call.createdAccounts, Nested.returnedMap call a (geasHalt d), refund,
      call.substate.addAccessedAccount a.addr, succeeded (geasHalt d), ⟨(output (geasHalt d)).toArray⟩)
  suffixRun : ∃ tr, XRuns (callerJumps e) (rem+7) resumed tr (rem+2) sample
  pcSample : sample.pc.toNat = e.pc.toNat + 15
  sampled : sample.stack = (readings e.gasAvailable.toNat resumed.gasAvailable.toNat cont rest d).map liftW
  secondGas : sample.gasAvailable.toNat = (second resumed.gasAvailable.toNat).toNat
  deltaRun : ∃ tr, XRuns (callerJumps e) (rem+2) sample tr rem last
  steps : ∃ tr, XRuns (callerJumps e) (rem+17) e tr rem last ∧ tr.length = 17
  continuation : EvmYul.EVM.X (rem+17) (callerJumps e) e = EvmYul.EVM.X rem (callerJumps e) last
  pc : last.pc.toNat = e.pc.toNat + 17
  stack : last.stack = (result e.gasAvailable.toNat resumed.gasAvailable.toNat cont rest d).map liftW
  meter : Meter e.gasAvailable.toNat resumed.gasAvailable.toNat last.gasAvailable.toNat (forwarded call) refund.toNat

variable {c : Input} {cd aw cont : Wd} {rest : List Wd} {e : Frame} {d : Option Bool}

private theorem length (p : Entry c cd aw cont rest e) : (load e cd.toNat).toNat = c.data.length := by
  have l := p.layout
  have fits := l.noWrap
  have allocated := l.allocated
  have addr : UInt256.ofNat cd.toNat = liftW cd := by simp only [UInt256.ofNat, liftW, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← l.length, load, addr, EvmYul.MachineState.lookupMemory]
  split
  · rename_i h
    rcases h with h | h
    · change e.memory.size ≤ cd.toNat at h
      rw [slice, List.drop_eq_nil_of_le (by simpa using h)]
      simp only [Array.length_toList, ByteArray.size_data, Nat.sub_eq_zero_of_le h]
      rfl
    · change (e.activeWords.toBitVec * (32 : Wd)).toNat ≤ cd.toNat at h
      rw [BitVec.toNat_mul] at h
      change e.activeWords.toNat * 32 % 2^256 ≤ cd.toNat at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · dsimp only
    rw [fromBE, read_eq _ _ _ (by decide)]
    rfl

private theorem setup (p : Entry c cd aw cont rest e) :
    let call := callFrame e cd aw cont rest
    call.pc.toNat = e.pc.toNat + 9 ∧ call.gasAvailable.toNat = e.gasAvailable.toNat - 25 ∧
    Ready c call (operands e cd aw cont rest) ∧
    ∀ rem, ∃ tr, XRuns (callerJumps e) (rem+17) e tr (rem+8) call := by
  intro call
  have l := p.layout
  have pc := l.pcFits
  have space := l.space
  have gas := l.gas
  have allocated := l.allocated
  have pos : call.pc.toNat = e.pc.toNat + 9 := ofNat_toNat (n := e.pc.toNat + 9) (by omega)
  have cg : call.gasAvailable.toNat = e.gasAvailable.toNat - 25 := l.request
  have fetch : call.executionEnv.code[call.pc.toNat]? = some 0xfa := by rw [pos]; exact l.regions.2.1
  obtain ⟨lt, op⟩ := getElem?_eq_some_iff.mp fetch
  refine ⟨pos, cg, ⟨?_, rfl, ?_, p.depth, by omega, p.warm, p.ordinary, p.code, l.value,
    length p, ?_, .inr ?_, .inr ?_⟩, ?_⟩
  · rw [ByteArray.get?, dite_eq_left lt]; exact congrArg some op
  · simp only [operands, List.length_map, Window.saved, List.length_cons]; omega
  · apply bytes_eq
    change (e.memory.readWithPadding (cd + 32).toNat (load e cd.toNat).toNat).data.toList = c.data
    rw [l.offset, length p, read_eq _ _ _ p.size]; exact l.data
  · change (cd + 32).toNat + (load e cd.toNat).toNat ≤ 32 * e.activeWords.toNat
    rw [l.offset, length p]; exact allocated
  · exact (show 0 + 32 ≤ 32 * e.activeWords.toNat by omega)
  · intro rem
    obtain ⟨tr, pre, _, _⟩ := block (rem := rem+8) (callerJumps e) (by omega) l.regions.1
      (by change e.pc.toNat + 9 < _; omega) p.stack (by simp only [start, List.length_cons]; omega)
      (prepare l _ aw cont)
    exact ⟨tr, pre⟩

private theorem mask {call resumed : Frame} {s : Wd} {xs : List UInt256}
    (read : Read d call resumed) (st : resumed.stack = liftW s :: xs) :
    (load resumed 0 &&& s) = bit d := by
  have h := read.1
  rw [st, List.headD_cons, show resumed.toMachineState.lookupMemory (liftW 0) = liftW (load resumed 0) from rfl,
    lift_and, lift_nat] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.and_comm, h, bit]; split <;> rfl

/-- For every sufficiently large recursion bound the entire caller window
executes. The labelled trace records the real `STATICCALL` between the probes. -/
theorem used (run : NestedRead c d) (p : Entry c cd aw cont rest e) :
    ∃ bound, ∀ rem, bound ≤ rem → ∃ call resumed sample last refund,
      Measurement d cd aw cont rest rem e call resumed sample last refund := by
  let call := callFrame e cd aw cont rest
  obtain ⟨pos, cg, ready, before⟩ := setup p
  have l := p.layout
  have pc := l.pcFits
  have space := l.space
  obtain ⟨bound, exec⟩ := run ready rfl rfl (show call.activeWords.toNat * 32 < 2^256 by rw [Nat.mul_comm]; exact l.noWrap)
  refine ⟨bound + 1, fun rem hf => ?_⟩
  obtain ⟨pre, preRun⟩ := before rem
  obtain ⟨a, r, ⟨refund, msg, lo, hi, gas⟩, _, read⟩ := exec (rem + 7) (by omega)
  have fwd : forwarded call = e.gasAvailable.toNat - 125 - (e.gasAvailable.toNat - 125) / 64 := by
    rw [forwarded, EvmYul.EVM.L, show call.gasAvailable.toNat = _ from cg, Nat.sub_sub e.gasAvailable.toNat 25 100]
  have afford := ready.forward.2
  have resume : e.gasAvailable.toNat - 25 = a.gasAvailable.toNat + 100 + (forwarded call - refund.toNat) := by
    rw [gas]; unfold call; omega
  obtain ⟨enough, paid⟩ := meter l.gas l.fits fwd hi (by unfold call; omega) resume
  have code : a.executionEnv = e.executionEnv := r.env
  have active : a.activeWords = e.activeWords := r.active
  have next : a.pc.toNat = e.pc.toNat + 10 := by
    rw [r.pc]
    change ((callFrame e cd aw cont rest).pc.toNat + 1) % 2^256 = _
    rw [pos, Nat.mod_eq_of_lt (by omega)]
  have bytes : Region a.executionEnv.code a.pc.toNat afterCall := by rw [code, next]; exact l.regions.2.2.1
  have fit : a.pc.toNat + afterCall.length < 2^256 := by change a.pc.toNat + 5 < _; omega
  let s : Wd := if d.isSome then 1 else 0
  have st : a.stack = liftW s :: (saved e.gasAvailable.toNat cont rest).map liftW := by rw [r.stack]; cases d <;> rfl
  have out : 32 ≤ 32 * a.activeWords.toNat := by rw [active]; have := l.allocated; omega
  have tailRun := finish (g := e.gasAvailable.toNat) (cont := cont) enough space out (mask read st)
  obtain ⟨tail, tailSteps, samplePc, sampleGas⟩ := block (rem := rem+2) (callerJumps e) (by omega) bytes fit
    (xs := s :: saved e.gasAvailable.toNat cont rest) st (by simp only [Window.saved, List.length_cons]; omega) tailRun
  let sample := post a 5 (a.gasAvailable.toNat - 13) (readings e.gasAvailable.toNat a.gasAvailable.toNat cont rest d)
  have atSample : sample.pc.toNat = e.pc.toNat + 15 := by rw [next] at samplePc; exact samplePc
  have delta : Region sample.executionEnv.code sample.pc.toNat gasDelta := by
    rw [atSample, show sample.executionEnv = e.executionEnv from code]; exact l.regions.2.2.2
  have sg : sample.gasAvailable.toNat = a.gasAvailable.toNat - 13 := sampleGas
  obtain ⟨sub, subRun, finalPc, finalGas⟩ := block (xs := readings e.gasAvailable.toNat a.gasAvailable.toNat cont rest d)
    (left := a.gasAvailable.toNat - 19) (ys := result e.gasAvailable.toNat a.gasAvailable.toNat cont rest d)
    (rem := rem) (callerJumps e) (by omega) delta (by change sample.pc.toNat + 2 < _; omega) rfl
    (by simp only [readings, List.length_cons]; omega) (by rw [sg]; exact subtract enough space)
  have trace := preRun.trans (.cons r.step (tailSteps.trans subRun))
  refine ⟨call, a, sample, _, refund, ⟨pre, preRun⟩, pos, cg, r, msg, ⟨tail, tailSteps⟩, atSample,
    rfl, ?_, ⟨sub, subRun⟩, ⟨_, trace, by have := trace.length; omega⟩, trace.X_eq, ?_, rfl, ?_⟩
  · rw [sg, paid.second_eq]; omega
  · rw [atSample] at finalPc; exact finalPc
  · rw [finalGas]; exact paid

end Comparison.Ve.Probe
