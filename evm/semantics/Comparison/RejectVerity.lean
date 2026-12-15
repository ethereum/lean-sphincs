import VerifierVerity

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256 MachineState)
open EvmYul.EVM (X Ξ Cₘ C' memoryExpansionCost)
open EvmYul.EVM.Proof

/-- Every positive recursion bound ends the frame in an empty revert. -/
def Reverted (e : Frame) : Prop :=
  ∀ k : Nat, ∃ g, X (k+2) jumps e = .ok (.revert g ⟨#[]⟩)

private theorem cost_revert (e : Frame) : C' e .REVERT = 0 := by
  simp [C', EvmYul.EVM.InstructionGasGroups.Wcopy,
    EvmYul.EVM.InstructionGasGroups.Wextaccount, EvmYul.EVM.InstructionGasGroups.Wzero,
    GasConstants.Gzero]

private theorem exp_revert {e : Frame} {a b : Wd} {rest : List UInt256}
    (h : e.stack = liftW a :: liftW b :: rest) :
    memoryExpansionCost e .REVERT = Cₘ (after e.activeWords a.toNat b.toNat) - Cₘ e.activeWords := by
  simp [memoryExpansionCost, memoryExpansionCost.μᵢ', h]

private theorem run_revert {fuel fee : Nat} {f : Frame} {a b : UInt256} {rest : List UInt256}
    (h : f.stack = a :: b :: rest) : ∃ post, StepOk (fuel+1) fee (.REVERT, none) f post ∧
      post.H_return = f.memory.readWithPadding a.toNat b.toNat :=
  ⟨_, by
    show EvmYul.step (τ := .EVM) .REVERT none (stepPre fee f) = _
    show EvmYul.EVM.binaryMachineStateOp MachineState.evmRevert (stepPre fee f) = _
    unfold EvmYul.EVM.binaryMachineStateOp
    rw [show (stepPre fee f).stack = f.stack from rfl, h]
    rfl, by rfl⟩

private theorem checks_revert (e : Frame) : Checks e .REVERT := by
  simp [Checks, writes, EvmYul.Operation.isCreate]

theorem revert : Revert model Reverted := by
  intro c cap pc g xs m e atpc hrep
  change Rep c cap pc (0 :: 0 :: xs) m g e at hrep
  have hst : e.stack = liftW 0 :: liftW 0 :: xs.map liftW := by rw [hrep.stack]; rfl
  have hop := hrep.decode (op := .REVERT) atpc rfl rfl
  obtain ⟨g1, -, -⟩ := charge (base := 0) (x := 0) (n := 0) hrep.bound hrep.small hrep.paid
    (.inl rfl) (Nat.zero_le _)
  have depth := hrep.depth
  have hz := accept hrep (exp := Cₘ (after e.activeWords 0 0) - Cₘ e.activeWords)
    (cost_revert _) (exp_revert hst) rfl rfl (checks_revert e) (by simp)
    (by simp only [List.length_cons] at depth ⊢; omega) (by omega)
  have empty : e.memory.readWithPadding 0 0 = ⟨#[]⟩ :=
    bytes_eq (d := []) (by rw [read_eq _ _ _ (by decide)]; simp [slice])
  intro k
  obtain ⟨post, st, out⟩ := run_revert (fuel := k) (f := debit e _) (fee := 0) hst
  exact ⟨_, X_succ_of_revert hop hz st (by simp [H, out]; exact empty) rfl⟩

/-- No frame halts normally at recursion bound 1: the instruction itself has no fuel. -/
private theorem one {e : Frame} {s : Frame} {o : ByteArray} : X 1 jumps e ≠ .ok (.success s o) := by
  intro h
  cases X_succ_complete jumps 0 e with
  | exception _ _ hx | stepError _ _ _ _ _ hx | revert _ _ _ _ _ _ _ _ hx => rw [hx] at h; contradiction
  | progress _ _ _ _ _ _ hx => rw [hx, X_zero] at h; contradiction
  | halt mid post fee o _ hs _ _ _ =>
    change Except.error EvmYul.EVM.ExecutionException.OutOfFuel = Except.ok post at hs
    contradiction

/-- A simulated rejection reverts with empty output at every large recursion bound, and halts
normally at none. -/
theorem halts {e : Frame} (h : Halts model Reverted e) :
    (∃ n, ∀ k, n ≤ k → ∃ g, X k jumps e = .ok (.revert g ⟨#[]⟩)) ∧
      ∀ k s o, X k jumps e ≠ .ok (.success s o) := by
  induction h with
  | last stop =>
    refine ⟨⟨2, fun k hk => ?_⟩, fun k s o => ?_⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact stop i
    · match k with
      | 0 => rw [X_zero]; exact fun h => nomatch h
      | 1 => exact one
      | i+2 =>
        obtain ⟨_, hx⟩ := stop i
        rw [hx]
        exact fun h => nomatch h
  | next mv _ ih =>
    obtain ⟨⟨n, hn⟩, ok⟩ := ih
    refine ⟨⟨n+2, fun k hk => ?_⟩, fun k s o => ?_⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
      rw [mv i]
      exact hn (i+1) (by omega)
    · match k with
      | 0 => rw [X_zero]; exact fun h => nomatch h
      | 1 => exact one
      | i+2 => rw [mv i]; exact ok (i+1) s o

/-- `Ξ` at recursion bound `fuel` reverts the call with empty output. -/
def RevertedAt (static : Bool) (c : Input) (g fuel : Nat) : Prop :=
  ∃ g', Ξ fuel ∅ Inhabited.default #[] ∅ ∅ (.ofNat g) Inhabited.default (env static c) =
    .ok (.revert g' ⟨#[]⟩)

/-- Every sufficiently large recursion bound reverts with empty output, and no bound gives a
successful call, whatever its result. -/
def RevertsIn (static : Bool) (c : Input) (g : Nat) : Prop :=
  (∃ bound, ∀ fuel, bound ≤ fuel → RevertedAt static c g fuel) ∧
    ∀ fuel s o, Ξ fuel ∅ Inhabited.default #[] ∅ ∅ (.ofNat g) Inhabited.default (env static c) ≠
      .ok (.success s o)

theorem RevertsIn.not_returns {static : Bool} {c : Input} {g : Nat} (h : RevertsIn static c g)
    (out : Bytes) : ¬ ReturnsDataIn static c g out :=
  fun ⟨fuel, f, hf⟩ => h.2 fuel f _ hf

theorem rejects (static : Bool) {c : Input} {g credit : Nat} (fits : g < 2^256)
    (run : Rejects hashes c 0 [] zero credit) (paid : credit + memCost 950 ≤ g) :
    RevertsIn static c g := by
  obtain ⟨⟨n, hn⟩, ok⟩ := halts (reject sound revert run (init_rep static (by decide) fits paid))
  have eq (fuel : Nat) :
      Ξ (fuel+1) ∅ Inhabited.default #[] ∅ ∅ (.ofNat g) Inhabited.default (env static c) =
        xiResult (X fuel jumps (initialIn static c g)) := Ξ_succ_eq ..
  refine ⟨⟨n+1, fun fuel hf => ?_⟩, fun fuel s o => ?_⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ fuel by omega)
    obtain ⟨g', hx⟩ := hn i (by omega)
    exact ⟨g', by rw [eq, hx]; rfl⟩
  · match fuel with
    | 0 => rw [Ξ_zero]; exact fun h => nomatch h
    | i+1 =>
      rw [eq]
      have := ok i
      cases hx : X i jumps (initialIn static c g) with
      | error => exact fun h => nomatch h
      | ok r =>
        cases r with
        | revert => exact fun h => nomatch h
        | success s' o' => exact absurd hx (this s' o')

theorem rejects_not_returns (static : Bool) {c : Input} {g credit : Nat} (fits : g < 2^256)
    (run : Rejects hashes c 0 [] zero credit) (paid : credit + memCost 950 ≤ g) (out : Bytes) :
    ¬ ReturnsDataIn static c g out :=
  (rejects static fits run paid).not_returns out

end Comparison.Ve

/-- info: 'Comparison.Ve.rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Ve.rejects
