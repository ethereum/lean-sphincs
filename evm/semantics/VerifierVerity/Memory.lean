import VerifierVerity.MemoryStep
import VerifierVerity.Buffer
import VerifierVerity.Bytes
import Comparison.EthMemoryStep

/-!
# The memory instructions and RETURN in EvmYul

KECCAK256, CALLDATALOAD, CALLDATACOPY and MSTORE move an EvmYul frame along with the local
step, keeping `Rep`. RETURN finishes the frame with the bytes that the local memory reads.
-/

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256)
open EvmYul.EVM (Cₘ memoryExpansionCost)
open EvmYul.EVM.Proof

variable {prog : Bridge.Program}

theorem bytes_eq {v : ByteArray} {d : Bytes} (h : v.data.toList = d) : v = ⟨d.toArray⟩ := by
  cases v
  subst h
  simp

theorem slice_bytes (v : Wd) : slice (Evm.bytes v) 0 32 = Evm.bytes v := by
  have hl : (Evm.bytes v).length = 32 := by rw [Evm.bytes, length_be]
  simp [slice, hl, List.take_of_length_le (le_of_eq hl)]

/-- A memory instruction that does not halt moves the frame one byte on. -/
theorem advance {c cap pc xs m g e} (r : Rep prog c cap pc xs m g e) {tag : UInt8}
    {tail : List UInt8} (atpc : At prog.code pc (tag :: tail)) {op : Opcode} {fee exp : Nat}
    {post : Frame} {ys : List Wd} {m' : Mem} {g' : Nat}
    (dec : decodeAt e = (op, none)) (hz : Z (jumps prog) op e = .ok (debit e exp, fee))
    (st : ∀ k, StepOk (k+1) fee (op, none) (debit e exp) post)
    (hH : H post.toMachineState op = none)
    (hpc : post.pc = e.pc + UInt256.ofNat 1) (world : post.toState = e.toState)
    (gas : post.gasAvailable = (debit (debit e exp) fee).gasAvailable)
    (pay : exp + fee ≤ e.gasAvailable.toNat)
    (stk : post.stack = ys.map liftW) (reads : Reads m' post.memory)
    (active : Active m' post.activeWords)
    (bound : post.activeWords.toNat ≤ words cap)
    (paid : g' + memCost cap ≤ post.gasAvailable.toNat + Cₘ post.activeWords)
    (depth : ys.length ≤ 1024) : ∃ e', Move prog e e' ∧ Rep prog c cap (pc+1) ys m' g' e' := by
  have pos := at_bound atpc (List.cons_ne_nil _ _)
  simp only [List.length_cons] at pos
  have env : post.executionEnv = e.executionEnv := congrArg EvmYul.State.executionEnv world
  refine ⟨post, ⟨fun k => X_succ_of_continue dec hz (st k) hH, world, by rw [gas]; exact gas_le pay⟩,
    by rw [env]; exact r.code,
    by rw [env]; exact r.data, by rw [env]; exact r.value,
    by rw [hpc]; exact pc_add r (by omega), stk, reads, active, bound, paid, depth, r.small⟩

theorem memory (k imm : Nat) (hk : k ∈ [32, 53, 55, 82]) : NormalAt prog (modelFor prog) ⟨k, imm⟩ := by
  intro c cap pc g s t e _ atpc slen hstep htop hcost hrep
  change Rep prog c cap pc s.stk s.mem (g - s.cost) e at hrep
  change step hashes c s ⟨k, imm⟩ = some t at hstep
  change ∃ e', Move prog e e' ∧
    Rep prog c cap (pc + (Op.encode ⟨k, imm⟩).length) t.stk t.mem (g - t.cost) e'
  rw [Comparison.Eth.Memory.encode_length (o := ⟨k, imm⟩) hk]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · obtain ⟨x, y, ys, hs, rfl⟩ := Comparison.Eth.Memory.step_keccak hstep
    dsimp only at hcost htop ⊢
    rw [hs] at slen
    simp only [List.length_cons] at slen
    have fits := Comparison.Eth.Memory.touch_fits htop
    have hn : y.toNat < 2^32 := by have := hrep.small; omega
    have hst : e.stack = liftW x :: liftW y :: ys.map liftW := by rw [hrep.stack, hs]; rfl
    have hop := hrep.decode (op := .KECCAK256) atpc rfl rfl
    obtain ⟨g1, g2, g3⟩ := charge (base := 30 + 6 * words y.toNat) hrep.bound hrep.small
      hrep.paid fits (by omega)
    have hz := accept hrep (exp := Cₘ (after e.activeWords x.toNat y.toNat) - Cₘ e.activeWords)
      (cost_keccak hst) (exp_keccak hst) rfl rfl (checks_of_safe e (by decide))
      (by rw [hs]; simp) (by rw [hs]; simp only [List.length_cons]; omega) (by omega)
    refine advance hrep atpc hop hz (fun k => run_keccak hst) (by simp [H]) rfl rfl rfl g1 ?_
      hrep.reads (hrep.active.expand hrep.bound hrep.small fits) g2 ?_ (by simp only [List.length_cons]; omega)
    · show digest (e.memory.readWithPadding x.toNat y.toNat) :: ys.map liftW =
        liftW (hash hashes (s.mem x.toNat y.toNat)) :: ys.map liftW
      rw [hrep.reads, ← read_eq _ _ _ hn, hash_eq]
    · change _ ≤ (debit (debit e _) _).gasAvailable.toNat +
        Cₘ (after e.activeWords x.toNat y.toNat)
      rw [gas_two (by omega)]
      omega
  · obtain ⟨x, xs, hs, rfl⟩ := Comparison.Eth.Memory.step_calldataload hstep
    dsimp only at hcost ⊢
    have hop := hrep.decode (op := .CALLDATALOAD) atpc rfl rfl
    have pos : pc + 1 < 2^256 := by
      have := at_bound atpc (by simp [Op.encode])
      rwa [Comparison.Eth.Memory.encode_length (o := ⟨53, imm⟩) (by simp)] at this
    rw [hs] at hrep slen
    simp only [List.length_cons] at slen
    rw [← Nat.sub_sub]
    refine plain hrep (ys := load c.data x.toNat :: xs) (delta := 1) hop cost_calldataload
      (fun s => by simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self])
      rfl rfl (by decide) (by simp) (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega) (by omega) (by omega) ?_
    intro f k hf henv _
    have h1 := run_calldataload (fuel := k) (fee := 3) (a := liftW x) (rest := xs.map liftW) hf
    rw [henv, hrep.data, load_eq] at h1
    exact h1
  · obtain ⟨x, y, n, zs, hs, rfl⟩ := Comparison.Eth.Memory.step_calldatacopy hstep
    dsimp only at hcost htop ⊢
    rw [hs] at slen
    simp only [List.length_cons] at slen
    have fits := Comparison.Eth.Memory.touch_fits htop
    have hst : e.stack = liftW x :: liftW y :: liftW n :: zs.map liftW := by
      rw [hrep.stack, hs]; rfl
    have hop := hrep.decode (op := .CALLDATACOPY) atpc rfl rfl
    obtain ⟨g1, g2, g3⟩ := charge (base := 3 + 3 * words n.toNat) hrep.bound hrep.small
      hrep.paid fits (by omega)
    have hz := accept hrep (exp := Cₘ (after e.activeWords x.toNat n.toNat) - Cₘ e.activeWords)
      (cost_calldatacopy hst) (exp_calldatacopy hst) rfl rfl (checks_of_safe e (by decide))
      (by rw [hs]; simp) (by rw [hs]; simp only [List.length_cons]; omega) (by omega)
    have w := write_eq hrep.reads e.executionEnv.calldata y.toNat x.toNat n.toNat
      (by have := hrep.small; omega)
    have hd : e.executionEnv.calldata.data.toList = c.data := by rw [hrep.data]
    rw [hd] at w
    refine advance hrep atpc hop hz (fun k => run_calldatacopy hst) (by simp [H]) rfl rfl rfl g1 rfl
      w ?_ g2 ?_ (by omega)
    · by_cases hn : n.toNat = 0
      · have empty : Evm.write s.mem x.toNat n.toNat (slice c.data y.toNat n.toNat) = s.mem := by
          funext i j
          rw [w, hrep.reads, hn, ByteArray.write, ite_eq_left rfl]
        change Active (Evm.write s.mem x.toNat n.toNat (slice c.data y.toNat n.toNat)) _
        rw [empty]
        exact hrep.active.expand hrep.bound hrep.small fits
      · exact hrep.active.write hrep.bound hrep.small (fits.resolve_left hn) hn
    change _ ≤ (debit (debit e _) _).gasAvailable.toNat + Cₘ (after e.activeWords x.toNat n.toNat)
    rw [gas_two (by omega)]
    omega
  · obtain ⟨x, y, ys, hs, rfl⟩ := Comparison.Eth.Memory.step_mstore hstep
    dsimp only at hcost htop ⊢
    rw [hs] at slen
    simp only [List.length_cons] at slen
    have fits := Comparison.Eth.Memory.touch_fits htop
    have fit : x.toNat + 32 ≤ cap := fits.resolve_left (by decide)
    have hst : e.stack = liftW x :: liftW y :: ys.map liftW := by rw [hrep.stack, hs]; rfl
    have hop := hrep.decode (op := .MSTORE) atpc rfl rfl
    obtain ⟨g1, g2, g3⟩ := charge (base := 3) (n := 32) hrep.bound hrep.small hrep.paid fits
      (by omega)
    have hz := accept hrep (exp := Cₘ (after e.activeWords x.toNat 32) - Cₘ e.activeWords)
      (cost_mstore _) (exp_mstore hst) rfl rfl (checks_of_safe e (by decide))
      (by rw [hs]; simp) (by rw [hs]; simp only [List.length_cons]; omega) (by omega)
    have w := write_eq hrep.reads (liftW y).toByteArray 0 x.toNat 32
      (by have := hrep.small; omega)
    rw [toBytes, slice_bytes] at w
    refine advance hrep atpc hop hz (fun k => run_mstore hst) (by simp [H]) rfl rfl rfl g1 rfl
      w (hrep.active.write hrep.bound hrep.small fit (by decide)) g2 ?_ (by omega)
    change _ ≤ (debit (debit e _) _).gasAvailable.toNat + Cₘ (after e.activeWords x.toNat 32)
    rw [gas_two (by omega)]
    omega

theorem return_result {c cap pc g a n xs m e} (atpc : At prog.code pc [243])
    (fits' : n.toNat = 0 ∨ a.toNat + n.toNat ≤ cap)
    (hrep : Rep prog c cap pc (a :: n :: xs) m g e) (k : Nat) :
    ∃ f, EvmYul.EVM.X (k+2) (jumps prog) e = .ok (.success f ⟨(m a.toNat n.toNat).toArray⟩) ∧
      f.toState = e.toState ∧ g ≤ f.gasAvailable.toNat ∧ f.gasAvailable.toNat ≤ e.gasAvailable.toNat := by
  have hn : n.toNat < 2^32 := by have := hrep.small; omega
  have hst : e.stack = liftW a :: liftW n :: xs.map liftW := by rw [hrep.stack]; rfl
  have hop := hrep.decode (op := .RETURN) atpc rfl rfl
  obtain ⟨g1, bound, paid⟩ := charge (base := 0) hrep.bound hrep.small hrep.paid fits' (Nat.zero_le _)
  have depth := hrep.depth
  simp only [List.length_cons] at depth
  have hz := accept hrep (exp := Cₘ (after e.activeWords a.toNat n.toNat) - Cₘ e.activeWords)
    (cost_return _) (exp_return hst) rfl rfl (checks_return e) (by simp)
    (by simp only [List.length_cons]; omega) (by omega)
  have hr : e.memory.readWithPadding a.toNat n.toNat = ⟨(m a.toNat n.toNat).toArray⟩ :=
    bytes_eq (by rw [read_eq _ _ _ hn, hrep.reads])
  refine ⟨_, X_succ_of_halt hop hz (run_return hst) (by simp [H]; exact hr) (by decide), rfl,
    ?_, gas_le g1⟩
  change g ≤ (debit (debit e _) _).gasAvailable.toNat
  rw [gas_two g1]
  have := cm_memCost bound
  omega

theorem ret : ReturnAt prog (modelFor prog) := by
  intro c cap pc g a n xs m e atpc fits hrep k
  obtain ⟨f, h, -⟩ := return_result atpc (fits.imp (fun h => by rw [h]; rfl) id) hrep k
  exact ⟨f, h⟩

end Comparison.Ve
