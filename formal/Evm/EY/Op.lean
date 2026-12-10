import Evm.EY.Bnd

/-!
# One operation: our builtin and EVMYulLean's `step`

On a state whose memory and calldata agree with ours, an operation of the verifier does in EVMYulLean
what our `builtin` does: the same values (as words), memory that agrees, or the same returned bytes.
-/

namespace leanSphincs.EY
open EvmYul EvmYul.Yul leanSphincs.Evm

/-- What the model's opaque `KEC` is: the Keccak-256 of the context. -/
def KecSpec (c : Ctx) : Prop := ∀ b : ByteArray, (ffi.KEC b).data.toList = c.keccak b.data.toList

theorem mb_eq_getD (m : ByteArray) (i : ℕ) : mb m i = m.data.toList.getD i 0 := by
  simp [mb, List.getD_eq_getElem?_getD]

theorem ofFn_toList (n : ℕ) (f : ℕ → UInt8) : (ofFn n f).data.toList = (List.range n).map f := by
  simp [ofFn]

/-- The address and length conditions of EVMYulLean's memory, on an operation's arguments. -/
def addrOk : Op → List UInt256 → Prop
  | .mstore, [a, _] => a.toNat + 32 < 2 ^ 32
  | .calldatacopy, [d, _, l] => d.toNat + l.toNat < 2 ^ 32
  | .keccak256, [_, l] | .ret, [_, l] => l.toNat < 2 ^ 32
  | _, _ => True

theorem read_eq (m : ByteArray) (s : Evm.State) (hm : ∀ i, mb m i = s.mem i) (hz : ZeroesSpec) (p n : ℕ)
    (hn : n < 2 ^ 32) : (m.readWithPadding p n).data.toList = s.read p n := by
  rw [readWithPadding_eq hz _ _ _ hn, ofFn_toList, Evm.State.read]
  simp [hm]

theorem tw_bool' (b : Bool) : tw (if b then UInt256.ofNat 1 else UInt256.ofNat 0) = if b then 1 else 0 := by
  cases b <;> simp [tw_ofNat]

/-- **One operation.** -/
theorem op_sim (hz : ZeroesSpec) (c : Ctx) (hk : KecSpec c) (o : Op) (sh : SharedState .Yul) (st : VarStore)
    (s : Evm.State) (args : List UInt256) (hm : ∀ i, mb sh.memory i = s.mem i)
    (hcd : sh.executionEnv.calldata.data.toList = c.calldata) (har : args.length = arity o)
    (ha : addrOk o args) :
    match builtin c s o (args.map tw) with
    | .ok (vs, s') => ∃ sh' lit, step (toPrim o) .none (.Ok sh st) args = .ok (.Ok sh' st, lit) ∧
        vs = lit.toList.map tw ∧ (∀ i, mb sh'.memory i = s'.mem i) ∧ sh'.executionEnv = sh.executionEnv ∧
        sh'.accountMap = sh.accountMap ∧ s'.env = s.env
    | .error out => ∃ σ' x, step (toPrim o) .none (.Ok sh st) args = .error (.YulHalt σ' x) ∧
        σ'.toMachineState.H_return.data.toList = out := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩ <;> cases o <;> simp [arity] at har
  all_goals simp only [builtin, List.map, List.getD_cons_zero, List.getD_cons_succ]
  all_goals first
    | (refine ⟨sh, _, rfl, ?_, hm, rfl, rfl, trivial⟩
       simp only [Option.toList, List.map_cons, List.map_nil, List.cons.injEq, and_true]
       first
         | exact (tw_add a b).symm | exact (tw_sub a b).symm | exact (tw_mul a b).symm
         | exact (tw_land a b).symm | exact (tw_lor a b).symm | (rw [tw_toNat]; exact (tw_shl a b).symm)
         | (rw [tw_toNat]; exact (tw_shr a b).symm)
         | (rw [tw_byte, tw_toNat])
         | (rw [tw_lt, tw_toNat, tw_toNat]; simp)
         | (rw [tw_eq]; simp)
         | (rw [tw_isZero]; simp))
    | skip
  -- calldataload
  · refine ⟨sh, some (EvmYul.State.calldataload sh.toState a), rfl, ?_, hm, rfl, rfl, trivial⟩
    simp only [Option.toList, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [EvmYul.State.calldataload, uInt256OfByteArray, tw_ofBytes_rev, tw_toNat]
    show _ = ofBytes (sh.executionEnv.calldata.readBytes a.toNat 32).data.toList
    rw [readBytes_eq hz _ _ _ (by norm_num), ofFn_toList, Ctx.cd]
    simp [mb_eq_getD, hcd]
  -- keccak256
  · refine ⟨_, _, rfl, ?_, hm, rfl, rfl, trivial⟩
    simp only [Option.toList, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    simp only [fromByteArrayBigEndian, fromBytesBigEndian, Function.comp, toList_eq]
    rw [tw_ofNat, ← tw_ofNat, tw_ofBytes_rev, hk, tw_toNat, tw_toNat]
    change _ = ofBytes (c.keccak (sh.memory.readWithPadding a.toNat b.toNat).data.toList)
    rw [read_eq _ s hm hz _ _ (by simpa [addrOk] using ha)]
  -- mstore
  · refine ⟨_, none, rfl, rfl, ?_, rfl, rfl, rfl⟩
    intro i
    have ha' : a.toNat + 32 < 2 ^ 32 := by simpa [addrOk] using ha
    simp only [MachineState.mstore, MachineState.writeWord, writeBytes]
    rw [mb_write hz _ _ _ _ _ ha', Evm.State.write, tw_toNat]
    have hl : (tw b).bytes.length = 32 := by simp [Word.bytes, Spec.be]
    simp only [hl, Nat.zero_add]
    by_cases h : a.toNat ≤ i ∧ i < a.toNat + 32
    · rw [ite_eq_left h, ite_eq_left h]; exact mb_toByteArray hz b _ (by omega)
    · rw [ite_eq_right h, ite_eq_right h]; exact hm i
  -- return
  · refine ⟨_, _, rfl, ?_⟩
    rw [tw_toNat, tw_toNat]
    exact read_eq _ s hm hz _ _ (by simpa [addrOk] using ha)
  -- calldatacopy
  · refine ⟨_, none, rfl, rfl, ?_, rfl, rfl, rfl⟩
    intro i
    have ha' : a.toNat + d.toNat < 2 ^ 32 := by simpa [addrOk] using ha
    simp only [SharedState.calldatacopy]
    rw [mb_write hz _ _ _ _ _ ha', Evm.State.write, tw_toNat, tw_toNat, tw_toNat]
    have hl : (c.cd b.toNat d.toNat).length = d.toNat := by simp [Ctx.cd]
    simp only [hl]
    by_cases h : a.toNat ≤ i ∧ i < a.toNat + d.toNat
    · rw [ite_eq_left h, ite_eq_left h, mb_eq_getD]
      change sh.executionEnv.calldata.data.toList.getD _ 0 = _
      rw [hcd, Ctx.cd, List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map,
        List.getElem?_range (by omega)]
      simp [List.getD_eq_getElem?_getD]
    · rw [ite_eq_right h, ite_eq_right h]; exact hm i

end leanSphincs.EY
