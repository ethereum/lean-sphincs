import Comparison.ProbeBlock
import VerifierPowdr.Push

namespace Comparison.Pw.Probe
open leanSphincs leanSphincs.Evm Spec
open EvmSemantics (UInt256 MachineState Operation)
open EvmSemantics.EVM (StepRunning Steps Gas.mloadTotal Precompile.isPrecompileWithConfig)

def load (e : Frame) (i : Nat) : Wd :=
  BitVec.ofNat 256 (MachineState.readWord e.memory i).toNat

private theorem ofNat_toNat (x : UInt256) : UInt256.ofNat x.toNat = x := by
  apply congrArg UInt256.mk
  exact Fin.ext (Nat.mod_eq_of_lt x.val.isLt)

theorem lift_load (e : Frame) (i : Nat) : liftW (load e i) = MachineState.readWord e.memory i := by
  rw [load, lift_ofNat, ofNat_toNat]

private theorem decode {e : Frame} {byte : UInt8} {op : Operation} (fork : e.fork = .Cancun)
    (fetch : e.executionEnv.code[e.pc.toNat]? = some byte)
    (dec : EvmSemantics.EVM.Decode.opcodeOf byte = some op)
    (avail : op.availableInFork .Cancun = true) (simple : Simple op = true) :
    e.decodedOp = some op := by
  obtain ⟨lt, hb⟩ := getElem?_eq_some_iff.mp fetch
  apply EvmSemantics.EVM.State.decoded_to_op (imm := none)
  rw [EvmSemantics.EVM.State.decoded, simple_decode lt (hb ▸ dec) simple, fork]
  simp [avail]

private theorem decode_push0 {e : Frame} (fork : e.fork = .Cancun)
    (fetch : e.executionEnv.code[e.pc.toNat]? = some 0x5f) :
    e.decodedOp = some (.Push ⟨0, by decide⟩) := by
  obtain ⟨lt, hb⟩ := getElem?_eq_some_iff.mp fetch
  rw [EvmSemantics.EVM.State.decodedOp, EvmSemantics.EVM.State.decoded,
    EvmSemantics.EVM.Decode.decodeAt, dite_eq_left lt, hb, fork]
  rfl

private theorem mload {e : Frame} {x : Wd} {xs : List Wd}
    (op : e.decodedOp = some .MLOAD) (stack : e.stack = (x :: xs).map liftW)
    (cap : e.stack.length ≤ 1024) (paid : 3 ≤ e.gasAvailable)
    (fits : x.toNat + 32 ≤ 32 * e.activeWords.toNat) :
    StepRunning e { e with
      pc := e.pc.succ, gasAvailable := e.gasAvailable - 3
      stack := (load e x.toNat :: xs).map liftW } := by
  have same : MachineState.activeWordsAfter e.activeWords.toNat x.toNat 32 = e.activeWords.toNat := by
    unfold MachineState.activeWordsAfter
    exact Nat.max_eq_left (by omega)
  have cost : Gas.mloadTotal e (liftW x) = 3 := by
    change 3 + MachineState.memExpansionDelta e.activeWords.toNat x.toNat 32 = 3
    rw [MachineState.memExpansionDelta, same, Nat.sub_self]
  have st := StepRunning.mload e (liftW x) (xs.map liftW) op stack (by rwa [cost])
    (Nat.add_le_add_right cap 1)
  rw [cost, EvmSemantics.EVM.State.activeWordsAfterUInt256, lift_nat, same, ofNat_toNat] at st
  rw [List.map_cons, lift_load]
  exact st

private theorem one {e : Frame} {byte : UInt8} {g left : Nat} {xs ys : List Wd}
    (fork : e.fork = .Cancun) (fetch : e.executionEnv.code[e.pc.toNat]? = some byte)
    (gas : e.gasAvailable = g) (stack : e.stack = xs.map liftW) (height : xs.length ≤ 1024)
    (run : Window.One (load e) e.activeWords.toNat byte g xs left ys) :
    StepRunning e { e with pc := e.pc.succ, gasAvailable := left, stack := ys.map liftW } := by
  have cap : e.stack.length ≤ 1024 := by rwa [stack, List.length_map]
  subst g
  cases run with
  | gas paid space =>
    rw [List.map_cons, lift_ofNat, ← stack]
    exact .gas e (decode fork fetch rfl rfl rfl) paid (by rwa [stack, List.length_map])
  | push0 paid space =>
    rw [List.map_cons, ← stack]
    exact .push0 e (decode_push0 fork fetch) paid (by rwa [stack, List.length_map])
  | dup n paid space get =>
    rw [List.map_cons, ← stack]
    exact .dup e n _ (decode fork fetch (dup_op n _ rfl) rfl rfl) paid
      (by rw [stack, List.getElem?_map, get]; rfl) (by rwa [stack, List.length_map])
  | swap n paid get =>
    exact .swap e n _ (decode fork fetch (swap_op n _ rfl) rfl rfl) paid
      (by rw [stack]; simp [List.exchange, List.getElem?_map, get, List.map_set])
      (by simp only [Operation.pushArity, Operation.popArity]; omega)
  | mload paid fits => exact mload (decode fork fetch rfl rfl rfl) stack cap paid fits
  | @add _ xs x y paid =>
    rw [List.map_cons, lift_add]
    exact .add e (liftW x) (liftW y) (xs.map liftW) (decode fork fetch rfl rfl rfl) paid stack
      (by change e.stack.length + 1 ≤ 1024 + 2; omega)
  | @and _ xs x y paid =>
    rw [List.map_cons, lift_and]
    exact .and e (liftW x) (liftW y) (xs.map liftW) (decode fork fetch rfl rfl rfl) paid stack
      (by change e.stack.length + 1 ≤ 1024 + 2; omega)
  | @sub _ xs x y paid =>
    rw [List.map_cons, lift_sub]
    exact .sub e (liftW x) (liftW y) (xs.map liftW) (decode fork fetch rfl rfl rfl) paid stack
      (by change e.stack.length + 1 ≤ 1024 + 2; omega)

private theorem height_after {read : Nat → Wd} {words g left : Nat} {byte : UInt8} {xs ys : List Wd}
    (run : Window.One read words byte g xs left ys) (height : xs.length ≤ 1024) : ys.length ≤ 1024 := by
  cases run <;> simp only [List.length_cons, List.length_set] at height ⊢ <;> omega

/-- Ordinary probe instructions only change the PC, gas and operand stack. -/
def post (e : Frame) (bs : Bytes) (left : Nat) (ys : List Wd) : Frame :=
  { e with pc := UInt256.ofNat (e.pc.toNat + bs.length), gasAvailable := left, stack := ys.map liftW }

theorem post_pc {e : Frame} {bs : Bytes} (left : Nat) (ys : List Wd)
    (fit : e.pc.toNat + bs.length < 2^256) : (post e bs left ys).pc.toNat = e.pc.toNat + bs.length :=
  Nat.mod_eq_of_lt fit

theorem block {e : Frame} {bs : Bytes} {xs ys : List Wd} {left : Nat}
    (running : e.halt = .Running) (fork : e.fork = .Cancun)
    (caller : Precompile.isPrecompileWithConfig e.executionEnv.precompileConfig e.fork
      e.executionEnv.codeAddr = false)
    (code : Eth.Harness.Probe.Region e.executionEnv.code e.pc.toNat bs)
    (fit : e.pc.toNat + bs.length < 2^256) (stack : e.stack = xs.map liftW)
    (height : xs.length ≤ 1024)
    (run : Window.Block (load e) e.activeWords.toNat bs e.gasAvailable xs left ys) :
    Steps e (post e bs left ys) := by
  generalize hl : load e = read, hw : e.activeWords.toNat = words, hg : e.gasAvailable = g at run
  induction run generalizing e with
  | nil =>
    rw [post, List.length_nil, Nat.add_zero, ofNat_toNat, ← stack, ← hg]
    exact .refl _
  | @cons byte bs g xs g' ys left zs first _ ih =>
    rw [← hl, ← hw] at first
    refine .trans (.running running caller (one fork code.head hg stack height first)) ?_
    rw [List.length_cons] at fit
    have pc : e.pc.succ.toNat = e.pc.toNat + 1 := by
      change (e.pc.toNat + 1) % 2^256 = _
      exact Nat.mod_eq_of_lt (by omega)
    let mid : Frame := { e with pc := e.pc.succ, gasAvailable := g', stack := ys.map liftW }
    have tail := ih (e := mid) running fork caller
      (by change Eth.Harness.Probe.Region _ e.pc.succ.toNat bs; rw [pc]; exact code.tail)
      (by change e.pc.succ.toNat + bs.length < 2^256; omega) rfl (height_after first height) hl hw rfl
    have eq : post mid bs left zs = post e (byte :: bs) left zs := by
      simp only [post, mid, pc, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    rw [eq] at tail
    exact tail

end Comparison.Pw.Probe
