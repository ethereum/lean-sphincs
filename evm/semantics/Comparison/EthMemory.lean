module

public import Comparison.EthHelpers
public import Comparison.EthBytes
public import Comparison.EthBuffer
public import Comparison.EthMemoryRun
public import Comparison.EthMemoryStep

/-!
# The memory instructions and RETURN: the local semantics in EthLib

KECCAK256, CALLDATALOAD, CALLDATACOPY and MSTORE move a frame of EthLib along with the local
step, keeping `Rep`. RETURN finishes the frame with the bytes that the local memory reads.
-/

@[expose] public section
namespace Comparison.Eth
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EthLib.Execution.Evm (Stack memoryExtend memoryWrite memoryReadBytes bufferBytes
  wordBytes keccak loadWord bufferRead keccak256Step calldataloadStep copyToMemory mstoreStep
  returnStep)

variable {pr : Bridge.Program}

namespace Memory

theorem size_of_toList {v : ByteArray} {d : Bytes} (h : v.data.toList = d) :
    v.size = d.length := by
  rw [← h, ByteArray.size, Array.length_toList]

theorem eq_of_toList {v : ByteArray} {d : Bytes} (h : v.data.toList = d) : v = ⟨d.toArray⟩ := by
  cases v
  subst h
  simp

theorem keccak_eq {v : ByteArray} {d : Bytes} (h : v.data.toList = d) :
    keccak v = hash hashes d := by
  rw [eq_of_toList h]
  simp only [keccak, EthLib.Base.U256.fromBeBytes, Evm.hash, word, ofBE_eq]
  rfl

theorem loadWord_eq (d : Bytes) (x : Nat) : loadWord ⟨d.toArray⟩ x 32 = load d x := by
  simp only [loadWord, bufferRead, buffer_eq, ofBE_eq, load, word, slice, List.length_drop]

theorem rep_update {c : Input} {cap pc credit : Nat} {xs : List Wd} {m : Mem} {e : Frame}
    (h : RepFor pr c cap pc xs m credit e) {xs' : List Wd} {m' : Mem} {credit' gas : Nat}
    {st : Stack} {mem : ByteArray} (hst : st.val = xs') (reads : Reads m' mem)
    (aligned : mem.size % 32 = 0) (bound : mem.size ≤ 32 * words cap)
    (paid : credit' + memCost cap ≤ gas + memCost mem.size) :
    RepFor pr c cap (pc + 1) xs' m' credit'
      { e with pc := e.pc + 1, stack := st, gas := gas, memory := mem } :=
  ⟨h.running, h.error, h.code, h.flags, h.data, h.value, by rw [← h.pos], hst, reads, aligned,
    bound, paid⟩

end Memory

open Memory

theorem memory_normal {o : leanSphincs.Evm.Op} (h : o.tag ∈ [32, 53, 55, 82]) :
    NormalAt pr (modelFor pr) o := by
  intro c cap pc g s t e _ atpc _ hstep htop hcost hrep
  change RepFor pr c cap pc s.stk s.mem (g - s.cost) e at hrep
  change step hashes c s o = some t at hstep
  change ∃ e', Move e e' ∧ RepFor pr c cap (pc + o.encode.length) t.stk t.mem (g - t.cost) e'
  rw [encode_length h]
  obtain ⟨tag, imm⟩ := o
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · obtain ⟨x, y, ys, hs, rfl⟩ := step_keccak hstep
    obtain ⟨k, gas, p, hrun, h1, h2, h3, h4⟩ := keccak_run (hrep.stack.trans hs) hrep.aligned
      hrep.bound hrep.paid (touch_fits htop) (by dsimp only at hcost; omega)
    have hb : y.toNat = 0 ∨ x.toNat + y.toNat ≤ (memoryExtend e.memory k).size := by
      rw [size_extend]
      exact h4
    refine ⟨_, ⟨hrep.running, dispatch (op := .keccak256) (run := keccak256Step) hrep.code
      hrep.pos atpc rfl rfl hrun, ⟨rfl, rfl, rfl, rfl⟩⟩,
      rep_update hrep ?_ (Reads.extend hrep.reads k) ?_ ?_ ?_⟩
    · exact congrArg (· :: ys) (keccak_eq (Reads.readBytes (Reads.extend hrep.reads k) hb))
    · rw [size_extend]
      exact h2
    · rw [size_extend]
      exact h3
    · rw [size_extend]
      dsimp only at hcost ⊢
      omega
  · obtain ⟨x, xs, hs, rfl⟩ := step_calldataload hstep
    have credit := hrep.credit
    obtain ⟨p, hrun⟩ := calldataload_run (hrep.stack.trans hs) (by dsimp only at hcost; omega)
    refine ⟨_, ⟨hrep.running, dispatch (op := .calldataload) (run := calldataloadStep) hrep.code
      hrep.pos atpc rfl rfl hrun, ⟨rfl, rfl, rfl, rfl⟩⟩, ?_⟩
    have r := rep_update (st := ⟨loadWord e.message.data x.toNat 32 :: xs, p⟩) (gas := e.gas - 3)
      (credit' := g - (s.cost + 3)) hrep (xs' := load c.data x.toNat :: xs) ?_ hrep.reads
      hrep.aligned hrep.bound ?_
    · exact r
    · show loadWord e.message.data x.toNat 32 :: xs = _
      rw [hrep.data, loadWord_eq]
    · have := hrep.paid
      dsimp only at hcost
      omega
  · obtain ⟨x, y, n, zs, hs, rfl⟩ := step_calldatacopy hstep
    obtain ⟨k, gas, p, hrun, h1, h2, h3, h4⟩ := calldatacopy_run (hrep.stack.trans hs)
      hrep.aligned hrep.bound hrep.paid (touch_fits htop) (by dsimp only at hcost; omega)
    have hb : n.toNat = 0 ∨ x.toNat + n.toNat ≤ (memoryExtend e.memory k).size := by
      rw [size_extend]
      exact h4
    have hv : (bufferBytes e.message.data y.toNat n.toNat).data.toList =
        slice c.data y.toNat n.toNat := by
      rw [hrep.data, buffer_eq]
    have hn := size_bufferBytes e.message.data y.toNat n.toNat
    have hs : (memoryWrite (memoryExtend e.memory k) x.toNat
        (bufferBytes e.message.data y.toNat n.toNat)).size = e.memory.size + k := by
      rw [size_write (by rw [hn]; exact hb), size_extend]
    refine ⟨_, ⟨hrep.running, dispatch (op := .calldatacopy)
      (run := fun evm => copyToMemory EthLib.Execution.Evm.GasCosts.OPCODE_CALLDATACOPY_BASE
        evm.message.data evm) hrep.code hrep.pos atpc rfl rfl hrun, ⟨rfl, rfl, rfl, rfl⟩⟩,
      rep_update hrep rfl (Reads.write (Reads.extend hrep.reads k) hv hn hb) ?_ ?_ ?_⟩
    · rw [hs]
      exact h2
    · rw [hs]
      exact h3
    · rw [hs]
      dsimp only at hcost ⊢
      omega
  · obtain ⟨x, y, ys, hs, rfl⟩ := step_mstore hstep
    have fits : x.toNat + 32 ≤ cap := (touch_fits htop).resolve_left (by decide)
    obtain ⟨k, gas, p, hrun, h1, h2, h3, h4⟩ := mstore_run (hrep.stack.trans hs) hrep.aligned
      hrep.bound hrep.paid fits (by dsimp only at hcost; omega)
    have hb : 32 = 0 ∨ x.toNat + 32 ≤ (memoryExtend e.memory k).size := by
      rw [size_extend]
      exact .inr h4
    have hv := wordBytes_eq y
    have hn : (wordBytes y).size = 32 := by
      rw [size_of_toList hv, bytes, length_be]
    refine ⟨_, ⟨hrep.running, dispatch (op := .mstore) (run := mstoreStep) hrep.code hrep.pos
      atpc rfl rfl hrun, ⟨rfl, rfl, rfl, rfl⟩⟩,
      rep_update hrep rfl (Reads.write (Reads.extend hrep.reads k) hv hn hb) ?_ ?_ ?_⟩
    · rw [size_write (hn ▸ hb), size_extend]
      exact h2
    · rw [size_write (hn ▸ hb), size_extend]
      exact h3
    · rw [size_write (hn ▸ hb), size_extend]
      dsimp only at hcost ⊢
      omega

theorem ret_paid {c : Input} {cap pc g : Nat} {a n : Wd} {xs : List Wd} {m : Mem} {e : Frame}
    (atpc : At pr.code pc [243]) (fits : n = 0 ∨ a.toNat + n.toNat ≤ cap)
    (hrep : RepFor pr c cap pc (a :: n :: xs) m g e) :
    ∃ f, Move e f ∧ f.running = false ∧ f.error = none ∧
      f.output.data.toList = m a.toNat n.toNat ∧ g ≤ f.gas := by
  have fits' : n.toNat = 0 ∨ a.toNat + n.toNat ≤ cap :=
    fits.imp (fun h => by rw [h]; rfl) id
  obtain ⟨k, gas, p, hrun, h4, paid⟩ := return_run hrep.stack hrep.aligned hrep.bound hrep.paid fits'
  have hb : n.toNat = 0 ∨ a.toNat + n.toNat ≤ (memoryExtend e.memory k).size := by
    rw [size_extend]
    exact h4
  exact ⟨_, ⟨hrep.running, dispatch (op := .«return») (run := returnStep) hrep.code hrep.pos
    atpc rfl rfl hrun, ⟨rfl, rfl, rfl, rfl⟩⟩, rfl, hrep.error,
    Reads.readBytes (Reads.extend hrep.reads k) hb, paid⟩

theorem ret : ReturnAt pr (modelFor pr) := by
  intro c cap pc g a n xs m e atpc fits hrep
  obtain ⟨f, step, stop, ok, output, _⟩ := ret_paid atpc fits hrep
  exact ⟨f, step, stop, ok, output⟩

end Comparison.Eth
