import VerifierVerity.Model
import Statements.Evm

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256 ExecutionEnv)
open EvmYul.EVM (X Ξ)
open EvmYul.EVM.Proof

variable {prog : Bridge.Program}

/-- The environment of a message to the verifier. A STATICCALL-mode frame
(`static = true`) has no permission to modify state: `I_w = false`. -/
def envFor (prog : Bridge.Program) (static : Bool) (c : Input) : ExecutionEnv .EVM :=
  { (default : ExecutionEnv .EVM) with
    code := raw prog, calldata := ⟨c.data.toArray⟩, weiValue := liftW c.value, perm := !static }

abbrev env := envFor .solidity

def initialFor (prog : Bridge.Program) (static : Bool) (c : Input) (g : Nat) : Frame :=
  xiState ∅ default #[] ∅ ∅ (.ofNat g) default (envFor prog static c)

abbrev initialIn := initialFor .solidity
abbrev initial := initialIn false
abbrev staticInitial := initialIn true

/-- `fuel` is the interpreter's recursion bound, separate from EVM gas. -/
def ReturnedAtFor (prog : Bridge.Program) (static : Bool) (c : Input) (g fuel : Nat) (out : Bytes) : Prop :=
  ∃ f, Ξ fuel ∅ default #[] ∅ ∅ (.ofNat g) default (envFor prog static c) = .ok (.success f ⟨out.toArray⟩)

abbrev ReturnedAtIn := ReturnedAtFor .solidity
abbrev ReturnedAt := ReturnedAtIn false

def ReturnsDataFor (prog : Bridge.Program) (static : Bool) (c : Input) (g : Nat) (out : Bytes) : Prop :=
  ∃ fuel, ReturnedAtFor prog static c g fuel out

abbrev ReturnsDataIn := ReturnsDataFor .solidity
abbrev ReturnsData := ReturnsDataIn false
abbrev StaticReturnsData := ReturnsDataIn true

theorem init_rep (static : Bool) {c : Input} {g cap credit : Nat} (small : cap < 2^32)
    (fits : g < 2^256) (paid : credit + memCost cap ≤ g) :
    Rep prog c cap 0 [] zero credit (initialFor prog static c g) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun _ _ => rfl, Nat.zero_le _, ?_, Nat.zero_le _, small⟩
  · intro i n
    change List.replicate n (0 : UInt8) = slice [] i n
    simp [slice]
  · change credit + memCost cap ≤ g % 2^256 + _
    rw [Nat.mod_eq_of_lt fits]
    exact paid.trans (Nat.le_add_right _ _)

private def Success (prog : Bridge.Program) (e : Frame) (fuel : Nat) (out : Bytes) : Prop :=
  ∃ f, X fuel (jumps prog) e = .ok (.success f ⟨out.toArray⟩)

private theorem enter (static : Bool) (c : Input) (g fuel : Nat) (out : Bytes) :
    ReturnedAtFor prog static c g (fuel+1) out ↔ Success prog (initialFor prog static c g) fuel out := by
  unfold ReturnedAtFor
  rw [Ξ_succ_eq]
  change (∃ f, xiResult (X fuel (jumps prog) (initialFor prog static c g)) = .ok (.success f ⟨out.toArray⟩)) ↔ _
  unfold Success
  cases X fuel (jumps prog) (initialFor prog static c g) with
  | error => simp [xiResult]
  | ok result => cases result <;> simp [xiResult]

/-- At recursion bound one, the instruction itself has no fuel. -/
theorem X_one_ne_success {e s : Frame} {o : ByteArray} :
    X 1 (jumps prog) e ≠ .ok (.success s o) := by
  intro h
  cases X_succ_complete (jumps prog) 0 e with
  | exception _ _ hx | stepError _ _ _ _ _ hx | revert _ _ _ _ _ _ _ _ hx => rw [hx] at h; contradiction
  | progress _ _ _ _ _ _ hx => rw [hx, X_zero] at h; contradiction
  | halt mid post fee o _ hs _ _ _ =>
    change Except.error EvmYul.EVM.ExecutionException.OutOfFuel = Except.ok post at hs
    contradiction

private theorem complete {e : Frame} {out : Bytes} (run : Executes (modelFor prog) out e) :
    ∃ threshold : Nat, ∀ k, threshold ≤ k → Success prog e k out := by
  induction run with
  | last stop =>
    refine ⟨2, fun k hk => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact stop i
  | next mv _ ih =>
    obtain ⟨n, h⟩ := ih
    refine ⟨n+2, fun k hk => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
    obtain ⟨f, hf⟩ := h (i+1) (by omega)
    exact ⟨f, (mv.run i).trans hf⟩

private theorem unique {e : Frame} {out : Bytes} (run : Executes (modelFor prog) out e)
    {k : Nat} {other : Bytes} (ret : Success prog e k other) : other = out := by
  induction run generalizing k with
  | last stop =>
    match k with
    | 0 => obtain ⟨_, h⟩ := ret; rw [X_zero] at h; contradiction
    | 1 => obtain ⟨_, h⟩ := ret; exact (X_one_ne_success h).elim
    | i+2 =>
      obtain ⟨_, ho⟩ := stop i
      obtain ⟨_, ha⟩ := ret
      rw [ho] at ha
      simp only [Except.ok.injEq, EvmYul.EVM.ExecutionResult.success.injEq, ByteArray.mk.injEq] at ha
      simpa using congrArg Array.toList ha.2.symm
  | next mv _ ih =>
    match k with
    | 0 => obtain ⟨_, h⟩ := ret; rw [X_zero] at h; contradiction
    | 1 => obtain ⟨_, h⟩ := ret; exact (X_one_ne_success h).elim
    | i+2 =>
      obtain ⟨f, hf⟩ := ret
      exact ih (k := i+1) ⟨f, (mv.run i).symm.trans hf⟩

/-- Simulate a witness of less than 2^28 gas in a frame with at least as much gas.
Larger frame budgets need not increase the memory cap or the recursion depth. -/
theorem execute_at (sound : Sound model) {static : Bool} {c : Input} {g w : Nat} {out : Bytes}
    (small : w < 2^28) (hg : w ≤ g) (fits : g < 2^256) (run : Returns image hashes c w out) :
    Executes model out (initialIn static c g) := by
  obtain ⟨cap, credit, gas, run⟩ := run
  have bound : cap < 2^32 := by unfold memCost words at gas; omega
  exact simulate sound run (init_rep static bound fits (gas.trans hg))

/-- Simulate the bounded witness at the sufficient gas threshold. -/
theorem execute (sound : Sound model) {static : Bool} {c : Input} {g : Nat} {out : Bytes}
    (hg : 91194 ≤ g) (fits : g < 2^256) (run : Returns image hashes c 91194 out) :
    Executes model out (initialIn static c g) :=
  execute_at sound (by decide) hg fits run

theorem of_execution {static : Bool} {c : Input} {g : Nat} {out : Bytes}
    (run : Executes (modelFor prog) out (initialFor prog static c g)) :
    (∃ bound : Nat, ∀ fuel, bound ≤ fuel → ReturnedAtFor prog static c g fuel out) ∧
      ∀ other, ReturnsDataFor prog static c g other ↔ other = out := by
  obtain ⟨n, h⟩ := complete run
  refine ⟨⟨n+1, ?_⟩, fun other => ⟨?_, ?_⟩⟩
  · rintro (_ | i) hi
    · omega
    exact (enter ..).mpr (h i (by omega))
  · rintro ⟨(_ | i), ha⟩
    · obtain ⟨_, eq⟩ := ha; rw [Ξ_zero] at eq; contradiction
    exact unique run ((enter ..).mp ha)
  · rintro rfl
    exact ⟨n+1, (enter ..).mpr (h n le_rfl)⟩

/-- A local run of less than 2^28 gas gives the same unique return in either mode. -/
theorem forward (sound : Sound model) {static : Bool} {c : Input} {g w : Nat} {out : Bytes}
    (small : w < 2^28) (hg : w ≤ g) (fits : g < 2^256) (run : Returns image hashes c w out) :
    ∀ other, ReturnsDataIn static c g other ↔ other = out :=
  (of_execution (execute_at sound small hg fits run)).2

theorem equivalentIn (sound : Sound model) (static : Bool) (sig : Bytes) (p r m n : Wd)
    (hs : sig.length < 2^64) (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsDataIn static (abi sig p r m n) g out ↔ Returns image hashes (abi sig p r m n) g out := by
  have run := run_verify hashes sig p r m n hs 91194 le_rfl
  rw [ReturnsDataIn, (of_execution (execute (static := static) sound hg fits run)).2 out]
  exact ⟨fun eq => eq.symm ▸ run_verify hashes sig p r m n hs g hg, fun h => h.unique run⟩

theorem equivalent (sound : Sound model) (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image hashes (abi sig p r m n) g out :=
  equivalentIn sound false sig p r m n hs g hg fits out

theorem static_equivalent (sound : Sound model) (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 91194 ≤ g) (fits : g < 2^256) (out : Bytes) :
    StaticReturnsData (abi sig p r m n) g out ↔ Returns image hashes (abi sig p r m n) g out :=
  equivalentIn sound true sig p r m n hs g hg fits out

end Comparison.Ve
