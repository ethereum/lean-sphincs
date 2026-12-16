module

public import VerifierPowdr.Helpers
public import VerifierPowdr.JumpDest

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec Comparison.Bridge
open EvmSemantics (Operation UInt256)
open EvmSemantics.EVM (Step StepRunning Gas.baseCost)

variable {prog : Bridge.Program}

/-- The frame after a control transfer to `dest` that pays `cost` and leaves `ys`. -/
theorem moved {c : Input} {cap pc g : Nat} {xs ys : List Wd} {m : Mem} {e : Frame}
    (r : RepFor prog c cap pc xs m g e) {q cost : Nat} {dest : UInt256} (hq : dest.toNat = q)
    (hg : cost ≤ g) (hy : ys.length ≤ 1024) :
    RepFor prog c cap q ys m (g - cost)
      { e with stack := ys.map liftW, pc := dest, gasAvailable := e.gasAvailable - cost } where
  running := r.running
  notPre := r.notPre
  fork := r.fork
  code := r.code
  data := r.data
  value := r.value
  pos := hq
  stack := rfl
  reads := r.reads
  bound := r.bound
  paid := by
    have p := r.paid
    have cr := r.credit
    dsimp only
    omega
  depth := hy

theorem jump : JumpAt prog (modelFor prog) := by
  intro c cap pc g d xs m e atpc dest hg r
  have cr := r.credit
  have dp := r.depth
  rw [List.length_cons] at dp
  have hb : Gas.baseCost e.fork .JUMP = 8 := by rw [r.fork]; rfl
  refine ⟨_, Move.running r.running r.notPre
    (StepRunning.jump e (liftW d) (xs.map liftW)
      (r.decode atpc rfl rfl rfl) (by omega) (by rw [r.stack]; rfl)
      (by rw [r.code]; exact valid_dest dest)
      (by rw [r.stack, List.map_cons, List.length_cons, List.length_map]
          change _ + 0 ≤ 1024 + 1
          omega)), ?_⟩
  rw [hb]
  exact moved r rfl hg (by omega)

theorem branch : BranchAt prog (modelFor prog) := by
  intro c cap pc g d v xs m e atpc dest hg r
  have cr := r.credit
  have dp := r.depth
  simp only [List.length_cons] at dp
  have hb : Gas.baseCost e.fork .JUMPI = 10 := by rw [r.fork]; rfl
  have cap' : e.stack.length + Operation.pushArity .JUMPI ≤ 1024 + Operation.popArity .JUMPI := by
    rw [r.stack, List.map_cons, List.map_cons, List.length_cons, List.length_cons, List.length_map]
    change _ + 0 ≤ 1024 + 2
    omega
  have hs : e.stack = liftW d :: liftW v :: xs.map liftW := by rw [r.stack]; rfl
  by_cases hv : v = 0
  · refine ⟨_, Move.running r.running r.notPre
      (StepRunning.jumpi_notTaken e (liftW d) (liftW v) (xs.map liftW)
        (r.decode atpc rfl rfl rfl) (by omega) hs
        (by simp [EvmSemantics.UInt256.isTrue, hv]) cap'), ?_⟩
    rw [hb]; simp only [hv, ↓reduceIte]
    exact moved r (r.succ atpc) hg (by omega)
  · refine ⟨_, Move.running r.running r.notPre
      (StepRunning.jumpi_taken e (liftW d) (liftW v) (xs.map liftW)
        (r.decode atpc rfl rfl rfl) (by omega) hs
        (by
          intro h
          exact hv (BitVec.eq_of_toNat_eq h))
        (by rw [r.code]; exact valid_dest (dest hv)) cap'), ?_⟩
    rw [hb]; simp only [hv, ↓reduceIte]
    exact moved r rfl hg (by omega)

end Comparison.Pw
