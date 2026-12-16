module

public import VerifierPowdr.Helpers

/-! PUSH0 to PUSH32, DUP1 to DUP16 and SWAP1 to SWAP16 of the local machine are steps of the
powdr semantics at Cancun. -/

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics (Operation UInt256)
open EvmSemantics.EVM (Step StepRunning)

variable {prog : Bridge.Program}

/-- A step that pays `k` of the credit, sets the stack to `ys` and moves the program counter by `n`
keeps the representation. -/
private theorem RepFor.move {c : Input} {cap pc : Nat} {xs : List Wd} {m : Mem} {g : Nat} {e : Frame}
    (r : RepFor prog c cap pc xs m g e) {k g' n : Nat} {pc' : UInt256} {ys : List UInt256} {zs : List Wd}
    (hg : g' + k ≤ g) (hpc : pc'.toNat = pc + n) (hy : ys = zs.map liftW)
    (hd : zs.length ≤ 1024) :
    RepFor prog c cap (pc + n) zs m g'
      { e with stack := ys, pc := pc', gasAvailable := e.gasAvailable - k } := by
  have cr := r.credit
  have p := r.paid
  exact { running := r.running, notPre := r.notPre, fork := r.fork,
          code := r.code, data := r.data, value := r.value, pos := hpc, stack := hy,
          reads := r.reads, bound := r.bound, paid := by simp only; omega, depth := hd }

/-! ## Decoding -/

private theorem push_op : ∀ k : Fin 33, ∀ n : Nat, n = 95 + k.val →
    EvmSemantics.EVM.Decode.opcodeOf (UInt8.ofNat n) = some (.Push ⟨k⟩) := by
  intro k n h
  subst h
  revert k
  decide

theorem dup_op : ∀ k : Fin 16, ∀ n : Nat, n = 128 + k.val →
    EvmSemantics.EVM.Decode.opcodeOf (UInt8.ofNat n) = some (.Dup ⟨k⟩) := by
  intro k n h
  subst h
  revert k
  decide

theorem swap_op : ∀ k : Fin 16, ∀ n : Nat, n = 144 + k.val →
    EvmSemantics.EVM.Decode.opcodeOf (UInt8.ofNat n) = some (.Swap ⟨k⟩) := by
  intro k n h
  subst h
  revert k
  decide

private theorem lift_ofNat (x : Nat) : UInt256.ofNat x = liftW (BitVec.ofNat 256 x) := by
  simp only [liftW, UInt256.ofNat]
  congr 1

/-- The decoded PUSH at `pc`, with the immediate read big-endian from the code. -/
private theorem push_decoded {c : Input} {cap pc : Nat} {xs : List Wd} {m : Mem} {g : Nat}
    {e : Frame} (r : RepFor prog c cap pc xs m g e) {o : Op} (lo : 95 ≤ o.tag) (hi : o.tag ≤ 127)
    (atpc : At prog.code pc o.encode) :
    e.decoded = some (.Push ⟨⟨o.tag - 95, by omega⟩⟩,
      some (liftW (BitVec.ofNat 256 (o.imm % 256 ^ o.width)), o.tag - 95)) := by
  have hw : o.width = o.tag - 95 := by simp [Op.width, hi]
  have atpc' : At prog.code pc (UInt8.ofNat o.tag :: be o.width o.imm) := atpc
  obtain ⟨lt, byte⟩ := read_tag r.code atpc'
  obtain ⟨tail, hat⟩ := atpc'
  have hdata : UInt256.ofNat (EvmSemantics.Data.Bytes.bytesToBigEndianNat
      ((rawFor prog).extract (pc + 1) (pc + 1 + (o.tag - 95)))) =
      liftW (BitVec.ofNat 256 (o.imm % 256 ^ o.width)) := by
    have h1 : prog.code.drop (pc + 1) = be o.width o.imm ++ tail := by
      rw [← List.drop_drop, hat]; rfl
    rw [bigEndian, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
    simp only [rawFor, List.toList_toArray]
    rw [h1, Nat.add_sub_cancel_left, ← hw,
      List.take_append_of_le_length (by rw [length_be]), List.take_of_length_le (by rw [length_be]),
      toNat_be, lift_ofNat]
  rw [EvmSemantics.EVM.State.decoded, r.pos, EvmSemantics.EVM.Decode.decodeAt, dite_eq_left lt, byte,
    push_op ⟨o.tag - 95, by omega⟩ o.tag (by simp only; omega), r.code, r.fork]
  simp only [Option.bind_eq_bind]
  simp [Operation.availableInFork]
  exact ⟨Or.inr (by decide), hdata⟩

/-! ## PUSH -/

private theorem push_normal_push {o : Op} (lo : 95 ≤ o.tag) (hi : o.tag ≤ 127) :
    NormalAt prog (modelFor prog) o := by
  intro c cap pc g s t e _ atpc depth hstep _ hcost rep
  have ht := push_step lo hi hstep
  subst ht
  dsimp only at hcost ⊢
  have hw : o.width = o.tag - 95 := by simp [Op.width, hi]
  have len : o.encode.length = 1 + (o.tag - 95) := by
    simp [Op.encode, length_be, hw]; omega
  have cr := rep.credit
  have bound := at_bound atpc (by simp [Op.encode])
  have dec := push_decoded rep lo hi atpc
  have hcap : e.stack.length < 1024 := by rw [rep.stack, List.length_map]; exact depth
  by_cases h0 : o.tag = 95
  · simp only [h0, ↓reduceIte] at hcost ⊢
    have gas : EvmSemantics.EVM.Gas.baseCost e.fork (.Push ⟨0, by decide⟩) = 2 := by
      rw [rep.fork]; rfl
    have op : e.decodedOp = some (.Push ⟨0, by decide⟩) := by
      have := EvmSemantics.EVM.State.decoded_to_op dec
      simpa [h0] using this
    refine ⟨_, Move.running rep.running rep.notPre
      (StepRunning.push0 e op (by rw [gas]; omega) hcap), ?_⟩
    rw [len, gas]
    refine rep.move (k := 2) (by omega) ?_ ?_ (by simp only [List.length_cons]; omega)
    · rw [rep.succ atpc, h0]
    · rw [rep.stack, hw, h0, List.map_cons, Nat.sub_self, Nat.pow_zero, Nat.mod_one]
      rfl
  · simp only [h0, ↓reduceIte] at hcost ⊢
    have gas : EvmSemantics.EVM.Gas.baseCost e.fork (.Push ⟨⟨o.tag - 95, by omega⟩⟩) = 3 := by
      rw [rep.fork]
      simp only [EvmSemantics.EVM.Gas.baseCost]
      split <;> omega
    refine ⟨_, Move.running rep.running rep.notPre
      (StepRunning.pushN e ⟨o.tag - 95, by omega⟩ _ _ (by simp only; omega) dec
        (by rw [gas]; omega) hcap), ?_⟩
    rw [len, gas]
    refine rep.move (k := 3) (by omega) ?_ ?_ (by simp only [List.length_cons]; omega)
    · rw [len] at bound
      change (e.pc.toNat + (o.tag - 95 + 1) % 2^256) % 2^256 = _
      rw [rep.pos, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [rep.stack, List.map_cons]

/-! ## DUP -/

private theorem push_normal_dup {o : Op} (lo : 128 ≤ o.tag) (hi : o.tag ≤ 143) :
    NormalAt prog (modelFor prog) o := by
  intro c cap pc g s t e _ atpc depth hstep _ hcost rep
  obtain ⟨v, hv, ht⟩ := dup_step lo hi hstep
  subst ht
  dsimp only at hcost ⊢
  have hw : o.width = 0 := by simp [Op.width, show ¬ o.tag ≤ 127 by omega]
  have len : o.encode.length = 1 := by simp [Op.encode, length_be, hw]
  have cr := rep.credit
  have atpc' : At prog.code pc (UInt8.ofNat o.tag :: be o.width o.imm) := atpc
  have op := rep.decode atpc' (dup_op ⟨o.tag - 128, by omega⟩ o.tag (by simp only; omega)) rfl rfl
  have gas : EvmSemantics.EVM.Gas.baseCost e.fork (.Dup ⟨⟨o.tag - 128, by omega⟩⟩) = 3 := by
    rw [rep.fork]; rfl
  have hcap : e.stack.length < 1024 := by rw [rep.stack, List.length_map]; exact depth
  have get : e.stack[(⟨o.tag - 128, by omega⟩ : Fin 16).val]? = some (liftW v) := by
    rw [rep.stack, List.getElem?_map]
    simp [hv]
  refine ⟨_, Move.running rep.running rep.notPre
    (StepRunning.dup e _ _ op (by rw [gas]; omega) get hcap), ?_⟩
  rw [len, gas]
  refine rep.move (k := 3) (by omega) (rep.succ atpc') ?_ (by simp only [List.length_cons]; omega)
  rw [rep.stack, List.map_cons]

/-! ## SWAP -/

private theorem push_normal_swap {o : Op} (lo : 144 ≤ o.tag) (hi : o.tag ≤ 159) :
    NormalAt prog (modelFor prog) o := by
  intro c cap pc g s t e _ atpc depth hstep _ hcost rep
  obtain ⟨x, xs, y, hs, hy, ht⟩ := swap_step lo hi hstep
  subst ht
  dsimp only at hcost ⊢
  have hw : o.width = 0 := by simp [Op.width, show ¬ o.tag ≤ 127 by omega]
  have len : o.encode.length = 1 := by simp [Op.encode, length_be, hw]
  have cr := rep.credit
  have atpc' : At prog.code pc (UInt8.ofNat o.tag :: be o.width o.imm) := atpc
  have op := rep.decode atpc' (swap_op ⟨o.tag - 144, by omega⟩ o.tag (by simp only; omega)) rfl rfl
  have gas : EvmSemantics.EVM.Gas.baseCost e.fork (.Swap ⟨⟨o.tag - 144, by omega⟩⟩) = 3 := by
    rw [rep.fork]; rfl
  have hcap : e.stack.length + Operation.pushArity (.Swap ⟨⟨o.tag - 144, by omega⟩⟩) ≤
      1024 + Operation.popArity (.Swap ⟨⟨o.tag - 144, by omega⟩⟩) := by
    simp only [Operation.pushArity, Operation.popArity, rep.stack, List.length_map]
    omega
  have ex : e.stack.exchange 0 ((⟨o.tag - 144, by omega⟩ : Fin 16).val + 1) =
      some ((y :: xs.set (o.tag - 144) x).map liftW) := by
    rw [rep.stack, hs]
    simp [List.exchange, List.getElem?_map, hy, List.map_set]
  refine ⟨_, Move.running rep.running rep.notPre
    (StepRunning.swap e _ _ op (by rw [gas]; omega) ex hcap), ?_⟩
  rw [len, gas]
  exact rep.move (k := 3) (by omega) (rep.succ atpc') rfl
    (by rw [hs] at depth; simp only [List.length_cons, List.length_set] at depth ⊢; omega)

/-- PUSH0 to PUSH32, DUP1 to DUP16 and SWAP1 to SWAP16 are steps of the powdr semantics. -/
theorem push_normal {o : Op} (h : 95 ≤ o.tag ∧ o.tag ≤ 159) : NormalAt prog (modelFor prog) o := by
  obtain ⟨lo, hi⟩ := h
  by_cases h1 : o.tag ≤ 127
  · exact push_normal_push lo h1
  by_cases h2 : o.tag ≤ 143
  · exact push_normal_dup (by omega) h2
  · exact push_normal_swap (by omega) hi

end Comparison.Pw
