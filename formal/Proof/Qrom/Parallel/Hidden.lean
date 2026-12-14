module

public import Proof.Qrom.Parallel.Comparison
public import Proof.Qrom.Parallel.Program

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Parallel

open Assembly Assembly.Staged Private Stopped StaticWave Coordinates QuantumBridge Spec
  _root_.Quantum _root_.Quantum.Parallel _root_.Quantum.Qrom _root_.Quantum.Sponge
open scoped ENNReal

/-- Apply the comparison to the actual logged verifier game. The width occurs
inside the lane mass, whereas only the number of layers multiplies that mass. -/
theorem hidden_bound (p : Profile) {N q : ℕ} {b : QuantumGame.Parallel.Adversary N OnlyH}
    (hb : QuantumGame.Parallel.Bounded b q p.limit) :
    Graph.rankedWin p (QuantumGame.Parallel.serial N (regroup b)) ^ (2⁻¹ : ℝ) ≤
      emptyWin p (QuantumGame.Parallel.serial N (regroup b)) ^ (2⁻¹ : ℝ) +
        QuantumGame.Parallel.hidden p N q := by
  let _ := p.params
  refine ranked_shift p _ _ fun a R ↦ ?_
  choose x h using grouped_program p a R hb
  refine compare_layers p a R _ (P := N) (q := q)
    (QuantumGame.Parallel.bounded_serial (bounded_regroup b hb)) x (fun w ↦ (h w).1) ?_
  intro w
  have he : clock (X := DigestResponse) (Z := Address) (S := Coord)
      (M := Selector.Memory) (N := N) 1 = fun i ↦
      if roundCls DigestResponse Address Coord Selector.Memory N i then 0 else 1 := by
    funext i
    cases i <;> rfl
  have hc := (h w).2 1
  rw [he, Nat.one_mul] at hc
  exact hc

end leanSphincs.QuantumGame.Qrom.Parallel
