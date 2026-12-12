import VerifierVerity.Model
import Statements.Evm

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256 ExecutionEnv)
open EvmYul.EVM (X Ξ)
open EvmYul.EVM.Proof

def env (c : Input) : ExecutionEnv .EVM :=
  { (default : ExecutionEnv .EVM) with
    code := raw, calldata := ⟨c.data.toArray⟩, weiValue := liftW c.value, perm := true }

def initial (c : Input) (g : Nat) : Frame :=
  xiState ∅ default #[] ∅ ∅ (.ofNat g) default (env c)

/-- `fuel` is the interpreter's recursion bound, separate from EVM gas. -/
def ReturnedAt (c : Input) (g fuel : Nat) (out : Bytes) : Prop :=
  ∃ f, Ξ fuel ∅ default #[] ∅ ∅ (.ofNat g) default (env c) = .ok (.success f ⟨out.toArray⟩)

def ReturnsData (c : Input) (g : Nat) (out : Bytes) : Prop := ∃ fuel, ReturnedAt c g fuel out

private def Success (e : Frame) (fuel : Nat) (out : Bytes) : Prop :=
  ∃ f, X fuel jumps e = .ok (.success f ⟨out.toArray⟩)

private theorem enter (c : Input) (g fuel : Nat) (out : Bytes) :
    ReturnedAt c g (fuel+1) out ↔ Success (initial c g) fuel out := by
  unfold ReturnedAt
  rw [Ξ_succ_eq]
  change (∃ f, xiResult (X fuel jumps (initial c g)) = .ok (.success f ⟨out.toArray⟩)) ↔ _
  unfold Success
  cases X fuel jumps (initial c g) with
  | error => simp [xiResult]
  | ok result => cases result <;> simp [xiResult]

private theorem one {e : Frame} {out : Bytes} : ¬ Success e 1 out := by
  rintro ⟨f, h⟩
  cases X_succ_complete jumps 0 e with
  | exception _ _ hx | stepError _ _ _ _ _ hx | revert _ _ _ _ _ _ _ _ hx => rw [hx] at h; contradiction
  | progress _ _ _ _ _ _ hx => rw [hx, X_zero] at h; contradiction
  | halt mid post fee o _ hs _ _ _ =>
    change Except.error EvmYul.EVM.ExecutionException.OutOfFuel = Except.ok post at hs
    contradiction

private theorem complete {e : Frame} {out : Bytes} (run : Executes model out e) :
    ∃ threshold : Nat, ∀ k, threshold ≤ k → Success e k out := by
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
    exact ⟨f, (mv i).trans hf⟩

private theorem unique {e : Frame} {out : Bytes} (run : Executes model out e)
    {k : Nat} {other : Bytes} (ret : Success e k other) : other = out := by
  induction run generalizing k with
  | last stop =>
    match k with
    | 0 => obtain ⟨_, h⟩ := ret; rw [X_zero] at h; contradiction
    | 1 => exact (one ret).elim
    | i+2 =>
      obtain ⟨_, ho⟩ := stop i
      obtain ⟨_, ha⟩ := ret
      rw [ho] at ha
      simp only [Except.ok.injEq, EvmYul.EVM.ExecutionResult.success.injEq, ByteArray.mk.injEq] at ha
      simpa using congrArg Array.toList ha.2.symm
  | next mv _ ih =>
    match k with
    | 0 => obtain ⟨_, h⟩ := ret; rw [X_zero] at h; contradiction
    | 1 => exact (one ret).elim
    | i+2 =>
      obtain ⟨f, hf⟩ := ret
      exact ih (k := i+1) ⟨f, (mv i).symm.trans hf⟩

/-- Simulate the bounded witness at the sufficient gas threshold. Larger frame
budgets need not increase the memory cap or the interpreter's recursion depth. -/
theorem execute (sound : Sound model) {c : Input} {g : Nat} {out : Bytes}
    (hg : 407000 ≤ g) (fits : g < 2^256) (run : Returns image hashes c 407000 out) :
    Executes model out (initial c g) := by
  obtain ⟨cap, credit, gas, run⟩ := run
  have small : cap < 2^32 := by unfold memCost words at gas; omega
  have init : Rep c cap 0 [] zero credit (initial c g) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, Nat.zero_le _, ?_, Nat.zero_le _, small⟩
    · intro i n
      change List.replicate n (0 : UInt8) = slice [] i n
      simp [slice]
    · change credit + memCost cap ≤ g % 2^256 + _
      rw [Nat.mod_eq_of_lt fits]
      exact (gas.trans hg).trans (Nat.le_add_right _ _)
  exact simulate sound run init

theorem of_execution {c : Input} {g : Nat} {out : Bytes} (run : Executes model out (initial c g)) :
    (∃ bound : Nat, ∀ fuel, bound ≤ fuel → ReturnedAt c g fuel out) ∧
      ∀ other, ReturnsData c g other ↔ other = out := by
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

theorem equivalent (sound : Sound model) (sig : Bytes) (p r m n : Wd) (hs : sig.length < 2^64)
    (g : Nat) (hg : 407000 ≤ g) (fits : g < 2^256) (out : Bytes) :
    ReturnsData (abi sig p r m n) g out ↔ Returns image hashes (abi sig p r m n) g out := by
  have run := run_verify hashes sig p r m n hs 407000 le_rfl
  rw [(of_execution (execute sound hg fits run)).2 out]
  exact ⟨fun eq => eq.symm ▸ run_verify hashes sig p r m n hs g hg, fun h => h.unique run⟩

end Comparison.Ve
