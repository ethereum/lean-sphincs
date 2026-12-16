module

public import VerifierPowdr.Helpers
public import VerifierPowdr.Buffer
public import VerifierPowdr.MemoryGas
public import Comparison.EthMemoryStep

/-!
# The memory instructions and RETURN in powdr's semantics

KECCAK256, CALLDATALOAD, CALLDATACOPY and MSTORE move a powdr frame along with the local
step, keeping `RepFor`. RETURN finishes the frame with the bytes that the local memory reads.
-/

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge Comparison.Eth.Memory
open EvmSemantics (UInt256 MachineState)
open EvmSemantics.EVM (Step StepRunning)

variable {prog : Bridge.Program}

/-- A frame one byte further on, with a new stack, gas, active words and memory. -/
theorem RepFor.next {c : Input} {cap pc : Nat} {xs : List Wd} {m : Mem} {credit : Nat} {e : Frame}
    (h : RepFor prog c cap pc xs m credit e) {tag : UInt8} {tail : List UInt8}
    (atpc : At prog.code pc (tag :: tail)) {xs' : List Wd} {m' : Mem} {credit' gas : Nat}
    {stk : List UInt256} {aw : UInt256} {mem : ByteArray}
    (hst : stk = xs'.map liftW) (reads : Reads m' mem) (bound : aw.toNat ≤ words cap)
    (paid : credit' + memCost cap ≤ gas + MachineState.memCost aw.toNat)
    (depth : xs'.length ≤ 1024) :
    RepFor prog c cap (pc + 1) xs' m' credit'
      { e with
          stack := stk
          pc := e.pc.succ
          gasAvailable := gas
          activeWords := aw
          memory := mem } :=
  ⟨h.running, h.notPre, h.fork, h.code, h.data, h.value, h.succ atpc, hst, reads,
    bound, paid, depth⟩

theorem byteArray_eq {v : ByteArray} {d : Bytes} (h : v.data.toList = d) : v = ⟨d.toArray⟩ := by
  cases v
  subst h
  simp

theorem calldata_reads (d : Bytes) : Reads (fun i n => slice d i n) ⟨d.toArray⟩ := by
  intro i n
  simp

theorem load_eq (d : Bytes) (i : Nat) : load d i = word (slice d i 32) := by
  rw [load, slice, List.length_drop]

theorem memory_normal {o : leanSphincs.Evm.Op} (h : o.tag ∈ [32, 53, 55, 82]) :
    NormalAt prog (modelFor prog) o := by
  intro c cap pc g s t e _ atpc slen hstep htop hcost hrep
  change RepFor prog c cap pc s.stk s.mem (g - s.cost) e at hrep
  change step hashes c s o = some t at hstep
  change ∃ e', Move e e' ∧ RepFor prog c cap (pc + o.encode.length) t.stk t.mem (g - t.cost) e'
  rw [encode_length h]
  have credit := hrep.credit
  have hc : e.activeWords.toNat < 2^256 := e.activeWords.val.isLt
  have len : e.stack.length = s.stk.length := by rw [hrep.stack, List.length_map]
  obtain ⟨tag, imm⟩ := o
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · obtain ⟨x, y, ys, hs, rfl⟩ := step_keccak hstep
    dsimp only at hcost htop ⊢
    have hop := hrep.decode (op := .KECCAK256) atpc rfl rfl rfl
    have hst : e.stack = liftW x :: liftW y :: ys.map liftW := by rw [hrep.stack, hs]; rfl
    obtain ⟨g1, g2, g3⟩ := expand (base := 30 + 6 * words y.toNat) hc x.isLt y.isLt hrep.bound
      hrep.paid (touch_fits htop) (by omega)
    have tot : EvmSemantics.EVM.Gas.keccakTotal e (liftW x) (liftW y) =
        30 + MachineState.memExpansionDelta e.activeWords.toNat x.toNat y.toNat +
          6 * words y.toNat := rfl
    refine ⟨_, .running hrep.running hrep.notPre (.keccak256 e (liftW x) (liftW y) (ys.map liftW)
      hop hst (by omega) (by rw [len]; show _ + 1 ≤ 1024 + 2; omega)),
      hrep.next atpc ?_ hrep.reads g2 ?_ ?_⟩
    · rw [List.map_cons, ← hash_eq, Reads.readPadded hrep.reads, lift_nat, lift_nat]
    · rw [tot]
      simp only [EvmSemantics.EVM.State.activeWordsAfterUInt256, lift_nat]
      omega
    · have := hrep.depth
      rw [hs] at this
      simp only [List.length_cons] at this ⊢
      omega
  · obtain ⟨x, xs, hs, rfl⟩ := step_calldataload hstep
    dsimp only at hcost htop ⊢
    have hop := hrep.decode (op := .CALLDATALOAD) atpc rfl rfl rfl
    have hst : e.stack = liftW x :: xs.map liftW := by rw [hrep.stack, hs]; rfl
    have b3 : EvmSemantics.EVM.Gas.baseCost e.executionEnv.fork .CALLDATALOAD = 3 := rfl
    have paid := hrep.paid
    refine ⟨_, .running hrep.running hrep.notPre (.calldataload e (liftW x) (xs.map liftW)
      hop (by rw [b3]; omega) hst (by rw [len]; show _ + 1 ≤ 1024 + 1; omega)),
      hrep.next atpc (aw := e.activeWords) (mem := e.memory) ?_ hrep.reads hrep.bound ?_ ?_⟩
    · rw [List.map_cons, hrep.data, Reads.readWord (calldata_reads c.data), lift_nat, load_eq]
    · rw [b3]
      omega
    · have := hrep.depth
      rw [hs] at this
      simp only [List.length_cons] at this ⊢
      omega
  · obtain ⟨x, y, n, zs, hs, rfl⟩ := step_calldatacopy hstep
    dsimp only at hcost htop ⊢
    have hop := hrep.decode (op := .CALLDATACOPY) atpc rfl rfl rfl
    have hst : e.stack = liftW x :: liftW y :: liftW n :: zs.map liftW := by
      rw [hrep.stack, hs]; rfl
    obtain ⟨g1, g2, g3⟩ := expand (base := 3 + 3 * words n.toNat) hc x.isLt n.isLt hrep.bound
      hrep.paid (touch_fits htop) (by omega)
    have tot : EvmSemantics.EVM.Gas.calldatacopyTotal e (liftW x) (liftW n) =
        3 + MachineState.memExpansionDelta e.activeWords.toNat x.toNat n.toNat +
          3 * words n.toNat := rfl
    have hv : (MachineState.readPadded e.executionEnv.calldata (liftW y).toNat
        (liftW n).toNat).data.toList = slice c.data y.toNat n.toNat := by
      rw [hrep.data, readPadded_eq]
      simp
    have reads := Reads.writeBytes (a := (liftW x).toNat) hrep.reads hv
    rw [size_readPadded] at reads
    refine ⟨_, .running hrep.running hrep.notPre (.calldatacopy e (liftW x) (liftW y) (liftW n)
      (zs.map liftW) hop hst (by omega) (by rw [len]; show _ + 0 ≤ 1024 + 3; omega)),
      hrep.next atpc rfl reads g2 ?_ ?_⟩
    · rw [tot]
      simp only [EvmSemantics.EVM.State.activeWordsAfterUInt256, lift_nat]
      omega
    · have := hrep.depth
      rw [hs] at this
      simp only [List.length_cons] at this ⊢
      omega
  · obtain ⟨x, y, ys, hs, rfl⟩ := step_mstore hstep
    dsimp only at hcost htop ⊢
    have hop := hrep.decode (op := .MSTORE) atpc rfl rfl rfl
    have hst : e.stack = liftW x :: liftW y :: ys.map liftW := by rw [hrep.stack, hs]; rfl
    obtain ⟨g1, g2, g3⟩ := expand (base := 3) (n := 32) hc x.isLt (by decide) hrep.bound
      hrep.paid (touch_fits htop) (by omega)
    have tot : EvmSemantics.EVM.Gas.mstoreTotal e (liftW x) =
        3 + MachineState.memExpansionDelta e.activeWords.toNat x.toNat 32 := rfl
    refine ⟨_, .running hrep.running hrep.notPre (.mstore e (liftW x) (liftW y) (ys.map liftW)
      hop hst (by omega) (by rw [len]; show _ + 0 ≤ 1024 + 2; omega)),
      hrep.next atpc rfl (Reads.mstore hrep.reads) g2 ?_ ?_⟩
    · rw [tot]
      simp only [EvmSemantics.EVM.State.activeWordsAfterUInt256, lift_nat]
      omega
    · have := hrep.depth
      rw [hs] at this
      simp only [List.length_cons] at this ⊢
      omega

theorem ret_paid {c : Input} {cap pc g : Nat} {a n : Wd} {xs : List Wd} {m : Mem} {e : Frame}
    (atpc : At prog.code pc [243]) (fits : n = 0 ∨ a.toNat + n.toNat ≤ cap)
    (hrep : RepFor prog c cap pc (a :: n :: xs) m g e) :
    ∃ f, Move e f ∧ f.halt = .Returned ∧ f.hReturn = ⟨(m a.toNat n.toNat).toArray⟩ ∧
      g ≤ f.gasAvailable := by
  have fits' : n.toNat = 0 ∨ a.toNat + n.toNat ≤ cap :=
    fits.imp (fun h => by rw [h]; rfl) id
  have hc : e.activeWords.toNat < 2^256 := e.activeWords.val.isLt
  have hop := hrep.decode (op := .RETURN) atpc rfl rfl rfl
  have hst : e.stack = liftW a :: liftW n :: xs.map liftW := by rw [hrep.stack]; rfl
  obtain ⟨g1, bound, paid⟩ := expand (base := 0) hc a.isLt n.isLt hrep.bound hrep.paid fits'
    (Nat.zero_le _)
  have tot : EvmSemantics.EVM.Gas.returnTotal e (liftW a) (liftW n) =
      0 + MachineState.memExpansionDelta e.activeWords.toNat a.toNat n.toNat := rfl
  have depth := hrep.depth
  refine ⟨_, .running hrep.running hrep.notPre (.return_ e (liftW a) (liftW n) (xs.map liftW)
    hop hst (by rw [tot]; exact g1) (by rw [hst]; simp only [List.length_cons, List.length_map] at depth ⊢; show _ + 0 ≤ 1024 + 2; omega)), rfl,
    byteArray_eq (Reads.readPadded hrep.reads _ _), ?_⟩
  change g ≤ e.gasAvailable - EvmSemantics.EVM.Gas.returnTotal e (liftW a) (liftW n)
  rw [tot]
  have upper := memCost_mono bound
  rw [← memCost_words] at upper
  omega

theorem ret : ReturnAt prog (modelFor prog) := by
  intro c cap pc g a n xs m e atpc fits hrep
  obtain ⟨f, mv, halt, data, _⟩ := ret_paid (prog := prog) atpc fits hrep
  exact ⟨f, mv, halt, data⟩

end Comparison.Pw
