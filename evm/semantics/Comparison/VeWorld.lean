import Comparison.ResultFor
import Comparison.GeasVe
import Statements.Geas

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmYul (UInt256)
open EvmYul.EVM (ExecutionResult ExecutionException X Ξ)
open EvmYul.EVM.Proof

/-- No restriction on the account maps, substate, addresses, depth, or write permission. -/
structure StartFor (pr : Bridge.Program) (c : Input) (g : Nat) (e : Frame) : Prop where
  code : e.executionEnv.code = raw pr
  data : e.executionEnv.calldata = ⟨c.data.toArray⟩
  value : e.executionEnv.weiValue = liftW c.value
  pc : e.pc.toNat = 0
  stack : e.stack = []
  memory : e.memory = .empty
  active : e.activeWords.toNat = 0
  gas : g ≤ e.gasAvailable.toNat

def budget : Bridge.Program → Nat
  | .geas => 76552
  | .solidity => 91194

/-- Classify with this interpreter's hash, not an assumption about the FFI. -/
def outcome : Bridge.Program → Input → SmallStep.Halt
  | .geas, c => Geas.resultFor hashes c
  | .solidity, c => (Comparison.resultFor hashes c).elim (.revert []) fun b => .ret (answer b)

/-- `X` supplies a final frame only on success. Its entire non-machine state is preserved. -/
def XPost (out : SmallStep.Halt) (s : EvmYul.State .EVM) (gas : UInt256)
    (r : Except ExecutionException (ExecutionResult Frame)) : Prop :=
  match out with
  | .ret b => ∃ f, r = .ok (.success f ⟨b.toArray⟩) ∧ f.toState = s ∧ f.gasAvailable = gas
  | .revert b => r = .ok (.revert gas ⟨b.toArray⟩)

/-- The world and gas visible at `Ξ`; rollback on REVERT belongs to `Θ`. -/
def exitResult (out : SmallStep.Halt) (s : EvmYul.State .EVM) (gas : UInt256) :=
  match out with
  | .ret b => ExecutionResult.success (s.createdAccounts, s.accountMap, gas, s.substate) ⟨b.toArray⟩
  | .revert b => ExecutionResult.revert gas ⟨b.toArray⟩

theorem XPost.project {out s gas r} (h : XPost out s gas r) :
    xiResult r = .ok (exitResult out s gas) := by
  cases out with
  | ret => obtain ⟨f, rfl, rfl, rfl⟩ := h; rfl
  | revert b => change r = .ok (.revert gas ⟨b.toArray⟩) at h; rw [h]; rfl

variable {pr : Bridge.Program} {c : Input} {g reserve : Nat} {e : Frame} {out : SmallStep.Halt}

theorem StartFor.rep (s : StartFor pr c g e) {cap credit : Nat} (small : cap < 2^32)
    (paid : credit + memCost cap ≤ e.gasAvailable.toNat) : Rep pr c cap 0 [] zero credit e := by
  refine ⟨s.code, s.data, s.value, s.pc, s.stack, ?_, fun _ _ => rfl, ?_,
    paid.trans (Nat.le_add_right _ _), Nat.zero_le _, small⟩
  · intro i n
    rw [s.memory]
    change List.replicate n (0 : UInt8) = slice [] i n
    simp [slice]
  · rw [s.active]; exact Nat.zero_le _

def Exits (pr : Bridge.Program) (reserve : Nat) (out : SmallStep.Halt) (e : Frame) : Prop :=
  ∃ bound, ∀ fuel, bound ≤ fuel → ∃ gas : UInt256,
    XPost out e.toState gas (X fuel (jumps pr) e) ∧
      reserve ≤ gas.toNat ∧ gas.toNat ≤ e.gasAvailable.toNat

private theorem back {f : Frame} (mv : Move pr e f) (h : Exits pr reserve out f) :
    Exits pr reserve out e := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n+2, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ fuel by omega)
  obtain ⟨gas, run, lo, hi⟩ := hn (k+1) (by omega)
  exact ⟨gas, by rw [mv.run, ← mv.world]; exact run, lo, hi.trans mv.gas⟩

private theorem returned {cap pc a n xs m} (loc : At pr.code pc [243])
    (fits : n.toNat = 0 ∨ a.toNat + n.toNat ≤ cap)
    (r : Rep pr c cap pc (a :: n :: xs) m reserve e) :
    Exits pr reserve (.ret (m a.toNat n.toNat)) e := by
  refine ⟨2, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  obtain ⟨post, h, world, paid⟩ := return_result loc fits r k
  exact ⟨post.gasAvailable, ⟨post, h, world, rfl⟩, paid⟩

private theorem reverted {cap pc xs m} (loc : At pr.code pc [253])
    (r : Rep pr c cap pc (0 :: 0 :: xs) m reserve e) : Exits pr reserve (.revert []) e := by
  refine ⟨2, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  exact revert_result loc r k

theorem geas_exits (run : Geas.Done hashes c 0 [] zero out 76378)
    (init : Rep .geas c Geas.limit 0 [] zero (76378 + reserve) e) : Exits .geas reserve out e := by
  have rules : GeasRules (modelFor .geas) (Reverted .geas) := ⟨soundFor .geas, extra, revert⟩
  exact GeasSim.doneWith rules reserve (Exits .geas reserve) back
    (fun loc fits rep => returned (pr := .geas) loc (.inr fits) rep)
    (fun loc rep => reverted (pr := .geas) loc rep) run Geas.full_zero init

private theorem solidity_return {cap pc xs m b}
    (run : Runs (assemble image) hashes c cap b pc xs m g)
    (init : Rep .solidity c cap pc xs m (g + reserve) e) : Exits .solidity reserve (.ret b) e := by
  induction run generalizing e with
  | jump body exit dest paid _ ih =>
    refine block_run sound back body (by omega) init ?_
    intro f pos loc _ hf
    rw [exit] at loc
    obtain ⟨_, mv, rep'⟩ := sound.jump loc dest (by omega) hf
    exact back mv (ih (sound.weaken (by omega) rep'))
  | branch body exit dest paid _ ih =>
    refine block_run sound back body (by omega) init ?_
    intro f pos loc next hf
    rw [exit] at loc
    obtain ⟨_, mv, rep'⟩ := sound.branch loc dest (by omega) hf
    rw [next] at rep'
    exact back mv (ih (sound.weaken (by omega) rep'))
  | ret body exit fits paid res =>
    refine block_run sound back body (by omega) init ?_
    intro f pos loc _ hf
    rw [exit] at loc
    rw [← res]
    exact returned loc (fits.imp (fun h => by rw [h]; rfl) id) (sound.weaken (by omega) hf)

private theorem solidity_revert {pc xs m} (run : Rejects hashes c pc xs m g)
    (init : Rep .solidity c 950 pc xs m (g + reserve) e) : Exits .solidity reserve (.revert []) e := by
  induction run generalizing e with
  | branch body exit dest paid _ ih =>
    refine block_run sound back body (by omega) init ?_
    intro f pos loc next hf
    rw [exit] at loc
    obtain ⟨_, mv, rep'⟩ := sound.branch loc dest (by omega) hf
    rw [next] at rep'
    exact back mv (ih (sound.weaken (by omega) rep'))
  | revert body exit paid =>
    refine block_run sound back body (by omega) init ?_
    intro f pos loc _ hf
    rw [exit] at loc
    exact reverted loc (sound.weaken (by omega) hf)

/-- At all sufficiently large recursion bounds the *actual* frame loses at most
`budget pr` gas, including memory expansion, for every calldata and call value. -/
theorem StartFor.run (s : StartFor pr c g e) (hg : budget pr ≤ g) :
    Exits pr (e.gasAvailable.toNat - budget pr) (outcome pr c) e := by
  have paid := hg.trans s.gas
  cases pr with
  | geas =>
    have cost : memCost Geas.limit = 174 := by decide
    simp only [budget] at paid ⊢
    exact geas_exits (Geas.run hashes c) (s.rep (by decide) (by omega))
  | solidity =>
    simp only [budget, outcome, Comparison.resultFor] at paid ⊢
    cases h : decode c with
    | none =>
      have cost : 276 + memCost 950 ≤ 91194 := by decide
      exact solidity_revert (dispatch_invalid hashes c h) (s.rep (by decide) (by omega))
    | some sig =>
      obtain ⟨cap, credit, cost, run⟩ := run_decoded hashes c sig h 91194 le_rfl
      have small : cap < 2^32 := by unfold memCost words at cost; omega
      exact solidity_return run (s.rep small (by omega))

/-- Start `Ξ` on an arbitrary caller-supplied world, without constructing a default environment. -/
theorem run_xi {created genesis blocks σ σ₀ A I} {gas : UInt256}
    (s : StartFor pr c g (xiState created genesis blocks σ σ₀ gas A I)) (hg : budget pr ≤ g) :
    ∃ bound, ∀ fuel, bound ≤ fuel → ∃ refund : UInt256,
      Ξ fuel created genesis blocks σ σ₀ gas A I =
        .ok (exitResult (outcome pr c) (xiState created genesis blocks σ σ₀ gas A I).toState refund) ∧
      gas.toNat - budget pr ≤ refund.toNat ∧ refund.toNat ≤ gas.toNat := by
  obtain ⟨n, hn⟩ := s.run hg
  refine ⟨n+1, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ fuel by omega)
  obtain ⟨refund, run, paid⟩ := hn k (by omega)
  have code : I.code = raw pr := s.code
  refine ⟨refund, ?_, paid⟩
  rw [Ξ_succ_eq, xiJumps, code]
  exact run.project

end Comparison.Ve
