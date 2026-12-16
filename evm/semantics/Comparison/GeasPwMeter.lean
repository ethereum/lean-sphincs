import Comparison.PwProbe
import Comparison.ProbeWindow
import Comparison.GeasNestedAgreement

namespace Comparison.Pw.Probe
open leanSphincs leanSphincs.Evm Spec Comparison.Window
open EvmSemantics (AccountAddress MachineState UInt256)
open EvmSemantics.EVM (Steps Precompile.isPrecompileWithConfig)
open Eth.Harness (afterCall)
open Eth.Harness.Probe (Region)

structure Entry (c : Input) (cd aw cont : Wd) (rest : List Wd) (e : Frame) : Prop where
  layout : Layout c cd rest e.executionEnv.code e.memory e.pc.toNat e.gasAvailable e.activeWords.toNat
  stack : e.stack = (start cd aw cont rest).map liftW
  running : e.halt = .Running
  fork : e.fork = .Cancun
  caller : Precompile.isPrecompileWithConfig e.executionEnv.precompileConfig e.fork e.executionEnv.codeAddr = false
  depth : e.executionEnv.depth < 1024
  warm : e.substate.isWarmAccount (AccountAddress.ofUInt256 (liftW aw)) = true
  target : Precompile.isPrecompileWithConfig e.executionEnv.precompileConfig e.fork (AccountAddress.ofUInt256 (liftW aw)) = false
  code : (e.accountMap (AccountAddress.ofUInt256 (liftW aw))).code = rawFor .geas

def callFrame (e : Frame) (cd aw cont : Wd) (rest : List Wd) :=
  post e (gasWindow.take 9) (e.gasAvailable - 25) (args e.gasAvailable cd aw cont (load e cd.toNat) rest)

structure Measurement (c : Input) (d : Option Bool) (cd aw cont : Wd) (rest : List Wd)
    (e call child resumed sample last : Frame) : Prop where
  prefixRun : Steps e call
  pcCall : call.pc.toNat = e.pc.toNat + 9
  callGas : call.gasAvailable = e.gasAvailable - 25
  invocation : Invocation c (liftW (request e.gasAvailable)) (liftW aw) (liftW (cd + 32))
    (liftW (load e cd.toNat)) (liftW 0) (liftW 32) ((saved e.gasAvailable cont rest).map liftW)
    call (geasHalt d) child resumed
  suffixRun : Steps resumed sample
  pcSample : sample.pc.toNat = e.pc.toNat + 15
  sampled : sample.stack = (readings e.gasAvailable resumed.gasAvailable cont rest d).map liftW
  secondGas : sample.gasAvailable = (second resumed.gasAvailable).toNat
  deltaRun : Steps sample last
  steps : Steps e last
  running : last.halt = .Running
  pc : last.pc.toNat = e.pc.toNat + 17
  stack : last.stack = (result e.gasAvailable resumed.gasAvailable cont rest d).map liftW
  meter : Meter e.gasAvailable resumed.gasAvailable last.gasAvailable (grant call) child.gasAvailable

variable {c : Input} {cd aw cont : Wd} {rest : List Wd} {e : Frame} {d : Option Bool}

private theorem setup (p : Entry c cd aw cont rest e) :
    let call := callFrame e cd aw cont rest
    Steps e call ∧ call.pc.toNat = e.pc.toNat + 9 ∧
    Poised c (liftW (request e.gasAvailable)) (liftW aw) (liftW (cd + 32)) (liftW (load e cd.toNat))
      (liftW 0) (liftW 32) ((saved e.gasAvailable cont rest).map liftW) call := by
  intro call
  have l := p.layout
  have space := l.space
  have pc := l.pcFits
  have fits : e.pc.toNat + (gasWindow.take 9).length < 2^256 := by change e.pc.toNat + 9 < _; omega
  have pre : Steps e call := block p.running p.fork p.caller l.regions.1 fits p.stack
    (by simp only [start, List.length_cons]; omega) (prepare l _ aw cont)
  have pos : call.pc.toNat = e.pc.toNat + 9 := post_pc _ _ fits
  have fetch : call.executionEnv.code[call.pc.toNat]? = some 0xfa := by rw [pos]; exact l.regions.2.1
  obtain ⟨lt, op⟩ := getElem?_eq_some_iff.mp fetch
  have len : (liftW (load e cd.toNat)).toNat = c.data.length := by
    have r : Bridge.Reads (slice e.memory.data.toList) e.memory := fun _ _ => rfl
    rw [lift_load, Reads.readWord r, lift_nat]; exact l.length
  have allocated := l.allocated
  have gas := l.gas
  refine ⟨pre, pos, p.running, p.fork, p.caller, lt, op, rfl, ?_, p.depth, p.warm, p.target, p.code,
    l.value, ?_, .inr ?_, .inr ?_, ?_, ?_⟩
  · change ((args e.gasAvailable cd aw cont (load e cd.toNat) rest).map liftW).length ≤ 1024
    simp only [args, Window.saved, List.length_map, List.length_cons]; omega
  · apply byteArray_eq
    rw [readPadded_eq, lift_nat, l.offset, len]; exact l.data
  · rw [lift_nat, l.offset, len]; exact allocated
  · exact (show 0 + 32 ≤ 32 * e.activeWords.toNat by omega)
  · exact (show 77867 ≤ e.gasAvailable - 25 by omega)
  · exact l.request.ge

private theorem mask {call resumed : Frame} {s : Wd} {xs : List UInt256}
    (read : Read d call resumed) (st : resumed.stack = liftW s :: xs) :
    (load resumed 0 &&& s) = bit d := by
  have h := read.1
  rw [st, List.headD_cons, ← lift_load, ← lift_and, lift_nat] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.and_comm, h, bit]; split <;> rfl

/-- The actual caller trace reaches the subtraction, and the resulting word
charges exactly the non-refunded child gas plus the warm probe overhead. -/
theorem used (run : NestedRead c d) (p : Entry c cd aw cont rest e) :
    ∃ call child resumed sample last, Measurement c d cd aw cont rest e call child resumed sample last := by
  let call := callFrame e cd aw cont rest
  obtain ⟨pre, pos, ready⟩ := setup p
  obtain ⟨child, a, inv, _, _, read⟩ := run ready
  have l := p.layout
  have pc := l.pcFits
  have space := l.space
  have cg : call.gasAvailable = e.gasAvailable - 25 := rfl
  have fwd : grant call = e.gasAvailable - 125 - (e.gasAvailable - 125) / 64 := by
    rw [grant, cg, Nat.sub_sub e.gasAvailable 25 100]
  obtain ⟨enough, paid⟩ := meter l.gas l.fits fwd inv.refund inv.spent inv.gas
  have code : a.executionEnv = e.executionEnv := inv.env
  have fork : a.fork = .Cancun := by change a.executionEnv.fork = _; rw [code]; exact p.fork
  have plain : Precompile.isPrecompileWithConfig a.executionEnv.precompileConfig a.fork a.executionEnv.codeAddr = false := by
    rw [fork, code, ← p.fork]; exact p.caller
  have active : a.activeWords = e.activeWords := inv.active
  have atCall : call.pc.toNat = e.pc.toNat + 9 := pos
  have next : a.pc.toNat = e.pc.toNat + 10 := by
    rw [inv.pc]
    change (call.pc.toNat + 1) % 2^256 = _
    rw [atCall, Nat.mod_eq_of_lt (by omega)]
  have bytes : Region a.executionEnv.code a.pc.toNat afterCall := by rw [code, next]; exact l.regions.2.2.1
  have fit : a.pc.toNat + afterCall.length < 2^256 := by change a.pc.toNat + 5 < _; omega
  let s : Wd := if d.isSome then 1 else 0
  have st : a.stack = liftW s :: (saved e.gasAvailable cont rest).map liftW := by rw [inv.stack]; cases d <;> rfl
  have out : 32 ≤ 32 * a.activeWords.toNat := by rw [active]; have := l.allocated; omega
  have tailRun := finish (g := e.gasAvailable) (cont := cont) enough space out (mask read st)
  have tailSteps := block inv.running fork plain bytes fit
    (xs := s :: saved e.gasAvailable cont rest) st (by simp only [Window.saved, List.length_cons]; omega) tailRun
  let sample := post a afterCall (a.gasAvailable - 13) (readings e.gasAvailable a.gasAvailable cont rest d)
  have samplePc : sample.pc.toNat = e.pc.toNat + 15 := by
    rw [show sample.pc.toNat = a.pc.toNat + 5 from post_pc _ _ fit, next]
  have delta : Region sample.executionEnv.code sample.pc.toNat gasDelta := by
    rw [samplePc, show sample.executionEnv = e.executionEnv from code]; exact l.regions.2.2.2
  have fit' : sample.pc.toNat + gasDelta.length < 2^256 := by change sample.pc.toNat + 2 < _; omega
  have sub := block (e := sample) inv.running fork plain delta fit' (xs := readings e.gasAvailable a.gasAvailable cont rest d)
    rfl (by simp only [readings, List.length_cons]; omega) (subtract enough space)
  have sg : sample.gasAvailable = (second a.gasAvailable).toNat := by
    change a.gasAvailable - 13 = _
    rw [paid.second_eq]; omega
  refine ⟨call, child, a, sample, _, pre, pos, cg, inv, tailSteps, samplePc, rfl, sg, sub,
    pre.append (inv.steps.append (tailSteps.append sub)), inv.running, ?_, rfl, paid⟩
  rw [post_pc _ _ fit', samplePc]; rfl

end Comparison.Pw.Probe
