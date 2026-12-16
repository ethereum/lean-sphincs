import VerifierVerity.Rules
import VerifierVerity.Bytes

/-! PUSH0 to PUSH32, DUP1 to DUP16 and SWAP1 to SWAP16 of the local machine are steps of
EVMYulLean's executable interpreter. -/

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256)
open EvmYul.EVM (C' δ α memoryExpansionCost parseInstr argOnNBytesOfInstr)
open EvmYul.EVM.Proof

variable {prog : Bridge.Program}

/-- The interpreter facts `plain` needs about an opcode, and that `EVM.step` hands the opcode to
`EvmYul.step` on the debited state. -/
structure Plain (op : Opcode) (fee ins outs : Nat) : Prop where
  cost : ∀ s : Frame, C' s op = fee
  mem : ∀ s : Frame, memoryExpansionCost s op = 0
  di : δ op = some ins
  ao : α op = some outs
  safe : Safe op
  step : ∀ (k fee' : Nat) (arg : Option (UInt256 × Nat)) (f : Frame),
    EvmYul.EVM.step (k+1) fee' (some (op, arg)) f = EvmYul.step op arg (stepPre fee' f)

/-! ## Decoding tables -/

theorem push0_op : parseInstr (UInt8.ofNat 95) = some (.Push .PUSH0) ∧
    argOnNBytesOfInstr (.Push .PUSH0) = 0 ∧ Plain (.Push .PUSH0) 2 0 1 ∧
    ∀ arg (s : Frame), EvmYul.step (.Push .PUSH0) arg s =
      .ok (s.replaceStackAndIncrPC (⟨0⟩ :: s.stack)) :=
  ⟨rfl, rfl, ⟨fun _ => rfl, fun _ => by
    simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self], rfl, rfl, by decide,
    fun _ _ _ _ => rfl⟩, fun _ _ => rfl⟩

private theorem push_op : ∀ k : Fin 32, ∃ op, parseInstr (UInt8.ofNat (96 + k.val)) = some op ∧
    argOnNBytesOfInstr op = k.val + 1 ∧ Plain op 3 0 1 ∧
    ∀ (v : UInt256) (w : Nat) (s : Frame), EvmYul.step op (some (v, w)) s =
      .ok (s.replaceStackAndIncrPC (v :: s.stack) (w + 1)) := by
  intro ⟨k, hk⟩
  repeat (rcases k with _ | k; refine ⟨_, rfl, rfl, ⟨fun _ => rfl, fun _ => by
    simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self], rfl, rfl, by decide,
    fun _ _ _ _ => rfl⟩, fun _ _ _ => rfl⟩)
  omega

theorem dup_op : ∀ k : Fin 16, ∃ op, parseInstr (UInt8.ofNat (128 + k.val)) = some op ∧
    argOnNBytesOfInstr op = 0 ∧ Plain op 3 (k.val+1) (k.val+2) ∧
    ∀ arg, EvmYul.step op arg = EvmYul.dup (k.val+1) := by
  intro ⟨k, hk⟩
  repeat (rcases k with _ | k; refine ⟨_, rfl, rfl, ⟨fun _ => rfl, fun _ => by
    simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self], rfl, rfl, by decide,
    fun _ _ _ _ => rfl⟩, fun _ => rfl⟩)
  omega

theorem swap_op : ∀ k : Fin 16, ∃ op, parseInstr (UInt8.ofNat (144 + k.val)) = some op ∧
    argOnNBytesOfInstr op = 0 ∧ Plain op 3 (k.val+2) (k.val+2) ∧
    ∀ arg, EvmYul.step op arg = EvmYul.swap (k.val+1) := by
  intro ⟨k, hk⟩
  repeat (rcases k with _ | k; refine ⟨_, rfl, rfl, ⟨fun _ => rfl, fun _ => by
    simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self], rfl, rfl, by decide,
    fun _ _ _ _ => rfl⟩, fun _ => rfl⟩)
  omega

/-! ## Stack shuffles -/

theorem dup_list {β : Type} [Inhabited β] {l : List β} {k : Nat} (h : k < l.length) :
    (l.take (k+1)).length = k+1 ∧ (l.take (k+1)).getLast! = l[k] := by
  refine ⟨by simp only [List.length_take]; omega, ?_⟩
  simp [List.getLast?_take, h]

theorem swap_list {β : Type} [Inhabited β] {x : β} {l : List β} {k : Nat}
    (h : k < l.length) :
    ((x :: l).take (k+2)).length = k+2 ∧
    ((x :: l).take (k+2)).getLast! :: ((x :: l).take (k+2)).tail!.dropLast ++
      [((x :: l).take (k+2)).head!] ++ (x :: l).drop (k+2) = l[k] :: l.set k x := by
  refine ⟨by simp only [List.length_take, List.length_cons]; omega, ?_⟩
  rw [List.set_eq_take_append_cons_drop, ite_eq_left_of_eq_true _ _ (eq_true h)]
  simp only [List.take_succ_cons, List.drop_succ_cons, List.tail!_cons, List.head!_cons,
    List.dropLast_take (show k+1 ≤ l.length by omega), Nat.add_sub_cancel]
  simp [List.getLast?_cons, List.getLast?_take, h]

/-! ## Running one instruction -/

/-- `plain` for an opcode whose `EvmYul.step` replaces the stack and moves the counter. -/
private theorem run {c : Input} {cap pc : Nat} {xs : List Wd} {m : Mem} {g : Nat} {e : Frame}
    (r : Rep prog c cap pc xs m g e) {op : Opcode} {arg : Option (UInt256 × Nat)}
    {fee delta ins outs : Nat} {ys : List Wd} (dec : decodeAt e = (op, arg))
    (P : Plain op fee ins outs) (depth : ins ≤ xs.length) (fit : xs.length - ins + outs ≤ 1024)
    (depth' : ys.length ≤ 1024) (paid : fee ≤ g) (pos : pc + delta < 2^256)
    (st : ∀ f : Frame, f.stack = xs.map liftW → EvmYul.step op arg (stepPre fee f) =
      .ok ((stepPre fee f).replaceStackAndIncrPC (ys.map liftW) delta)) :
    ∃ e', Move prog e e' ∧ Rep prog c cap (pc + delta) ys m (g - fee) e' :=
  plain r dec P.cost P.mem P.di P.ao P.safe depth fit depth' paid pos
    fun f k hs _ _ => (P.step k fee arg f).trans (st f hs)

/-! ## PUSH -/

private theorem push_imm {c : Input} {cap pc : Nat} {xs : List Wd} {m : Mem} {g : Nat}
    {e : Frame} (r : Rep prog c cap pc xs m g e) {o : Op} {op : Opcode} (lo : 96 ≤ o.tag)
    (hi : o.tag ≤ 127) (atpc : At prog.code pc o.encode) (dec : parseInstr (UInt8.ofNat o.tag) = some op)
    (width : argOnNBytesOfInstr op = o.tag - 95) :
    decodeAt e = (op, some (liftW (BitVec.ofNat 256 (o.imm % 256 ^ o.width)), o.tag - 95)) := by
  have hw : o.width = o.tag - 95 := by simp [Op.width, hi]
  have atpc' : At prog.code pc (UInt8.ofNat o.tag :: be o.width o.imm) := atpc
  obtain ⟨lt, byte⟩ := read_tag r.code atpc'
  have len := congrArg List.length atpc'.choose_spec
  simp only [List.length_drop, List.length_append, List.length_cons, length_be] at len
  have := prog.small
  simp only [decodeAt, EvmYul.EVM.decode, r.pos, ByteArray.get?, dite_eq_left lt]
  change (do let instr ← parseInstr (e.executionEnv.code[pc]);
             let w := argOnNBytesOfInstr instr
             some (instr, if w == 0 then none else some (EvmYul.uInt256OfByteArray
               (e.executionEnv.code.extract' pc.succ (pc.succ+w)), w))).getD _ = _
  rw [byte, dec]
  obtain ⟨tail, hat⟩ := atpc'
  have h1 : prog.code.drop (pc + 1) = be o.width o.imm ++ tail := by
    rw [← List.drop_drop, hat]; rfl
  have hne : (o.tag - 95 == 0) = false := by simp; omega
  have hlt : (pc + 1 < 2^64 && pc + 1 + (o.tag - 95) < 2^64) = true := by simp; omega
  simp only [Option.bind_eq_bind, Option.bind_some, Option.getD_some, width, hne,
    Bool.false_eq_true, ite_false, ByteArray.extract', r.code, Nat.succ_eq_add_one, hlt, ite_true,
    ofBytes, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  simp only [raw, List.toList_toArray, h1, Nat.add_sub_cancel_left, ← hw]
  rw [List.take_append_of_le_length (by rw [length_be]), List.take_of_length_le (by rw [length_be]),
    word, toNat_be]

private theorem push_push {o : Op} (lo : 95 ≤ o.tag) (hi : o.tag ≤ 127) : NormalAt prog (modelFor prog) o := by
  intro c cap pc g s t e _ atpc depth hstep _ hcost rep
  have ht := push_step lo hi hstep
  subst ht
  dsimp only at hcost ⊢
  have hw : o.width = o.tag - 95 := by simp [Op.width, hi]
  have len : o.encode.length = 1 + (o.tag - 95) := by
    simp [Op.encode, length_be, hw]; omega
  have bound := at_bound atpc (by simp [Op.encode])
  rw [Nat.sub_add_eq]
  by_cases h0 : o.tag = 95
  · simp only [h0, ↓reduceIte] at hcost ⊢
    obtain ⟨dec, w, P, sem⟩ := push0_op
    have atpc' : At prog.code pc (UInt8.ofNat o.tag :: be o.width o.imm) := atpc
    rw [h0] at atpc'
    rw [len, h0] at bound ⊢
    refine run rep (rep.decode atpc' dec w) P (Nat.zero_le _) (by omega)
      (by simp only [List.length_cons]; omega) (by omega) bound fun f hs => ?_
    rw [sem, hw, h0, Nat.sub_self, Nat.pow_zero, Nat.mod_one, List.map_cons, ← hs]
    rfl
  · simp only [h0, ↓reduceIte] at hcost ⊢
    obtain ⟨op, dec, w, P, sem⟩ := push_op ⟨o.tag - 96, by omega⟩
    simp only [show 96 + (o.tag - 96) = o.tag by omega, show o.tag - 96 + 1 = o.tag - 95 by omega]
      at dec w
    rw [len] at bound ⊢
    refine run rep (push_imm rep (by omega) hi atpc dec w) P (Nat.zero_le _) (by omega)
      (by simp only [List.length_cons]; omega) (by omega) (by omega) fun f hs => ?_
    rw [sem, List.map_cons, ← hs, Nat.add_comm]
    rfl

/-! ## DUP -/

private theorem push_dup {o : Op} (lo : 128 ≤ o.tag) (hi : o.tag ≤ 143) : NormalAt prog (modelFor prog) o := by
  intro c cap pc g s t e _ atpc depth hstep _ hcost rep
  obtain ⟨v, hv, ht⟩ := dup_step lo hi hstep
  subst ht
  dsimp only at hcost ⊢
  have hw : o.width = 0 := by simp [Op.width, show ¬ o.tag ≤ 127 by omega]
  have len : o.encode.length = 1 := by simp [Op.encode, length_be, hw]
  have atpc' : At prog.code pc (UInt8.ofNat o.tag :: be o.width o.imm) := atpc
  have bound := at_bound atpc (by simp [Op.encode])
  obtain ⟨op, dec, w, P, sem⟩ := dup_op ⟨o.tag - 128, by omega⟩
  simp only [show 128 + (o.tag - 128) = o.tag by omega] at dec
  obtain ⟨hk, hget⟩ := List.getElem?_eq_some_iff.mp hv
  rw [len] at bound ⊢
  rw [Nat.sub_add_eq]
  refine run rep (rep.decode atpc' dec w) P (by simp only; omega) (by simp only; omega)
    (by simp only [List.length_cons]; omega) (by omega) bound fun f hs => ?_
  have hk' : o.tag - 128 < f.stack.length := by rw [hs, List.length_map]; exact hk
  rw [hs] at hk'
  obtain ⟨l1, l2⟩ := dup_list (β := UInt256) hk'
  rw [sem]
  simp only [EvmYul.dup, stepPre, hs, l1, ↓reduceIte, l2, List.getElem_map, hget, List.map_cons]

/-! ## SWAP -/

private theorem push_swap {o : Op} (lo : 144 ≤ o.tag) (hi : o.tag ≤ 159) : NormalAt prog (modelFor prog) o := by
  intro c cap pc g s t e _ atpc depth hstep _ hcost rep
  obtain ⟨x, xs, y, hs, hy, ht⟩ := swap_step lo hi hstep
  subst ht
  dsimp only at hcost ⊢
  have hw : o.width = 0 := by simp [Op.width, show ¬ o.tag ≤ 127 by omega]
  have len : o.encode.length = 1 := by simp [Op.encode, length_be, hw]
  have atpc' : At prog.code pc (UInt8.ofNat o.tag :: be o.width o.imm) := atpc
  have bound := at_bound atpc (by simp [Op.encode])
  obtain ⟨op, dec, w, P, sem⟩ := swap_op ⟨o.tag - 144, by omega⟩
  simp only [show 144 + (o.tag - 144) = o.tag by omega] at dec
  obtain ⟨hk, hget⟩ := List.getElem?_eq_some_iff.mp hy
  rw [len] at bound ⊢
  rw [Nat.sub_add_eq]
  rw [hs] at rep depth
  simp only [List.length_cons] at depth
  refine run rep (rep.decode atpc' dec w) P (by simp only [List.length_cons]; omega)
    (by simp only [List.length_cons]; omega)
    (by simp only [List.length_cons, List.length_set]; omega) (by omega) bound
    fun f hst => ?_
  have hk' : o.tag - 144 < (xs.map liftW).length := by rw [List.length_map]; exact hk
  obtain ⟨l1, l2⟩ := swap_list (x := liftW x) hk'
  rw [sem]
  simp only [EvmYul.swap, stepPre, hst, List.map_cons, l1, ↓reduceIte, l2, List.getElem_map, hget,
    List.map_set]

/-- PUSH0 to PUSH32, DUP1 to DUP16 and SWAP1 to SWAP16 are steps of EVMYulLean. -/
theorem push (o : Op) (lo : 95 ≤ o.tag) (hi : o.tag ≤ 159) : NormalAt prog (modelFor prog) o := by
  by_cases h1 : o.tag ≤ 127
  · exact push_push lo h1
  by_cases h2 : o.tag ≤ 143
  · exact push_dup (by omega) h2
  · exact push_swap (by omega) hi

end Comparison.Ve
