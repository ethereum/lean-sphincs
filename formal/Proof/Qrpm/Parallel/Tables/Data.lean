module

public import Proof.Qrpm.Parallel.Tables.Certificate
public import Proof.Qrom.Parallel.Tables.Data

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec

/-- The largest width `P` at each depth row whose `raw` bound at `slots m P` is at most a half. -/
def lastWidth : Profile → Mode → Fin 6 → ℕ
  | .standard, .direct =>
    ![7403580417263344626331276992, 9943045753285439759564, 9594047798358749, 9152953758, 8729, 34]
  | .standard, .coherent =>
    ![3701790208631672313165638496, 4971522876642719879782, 4797023899179374, 4576476879, 4364, 17]
  | .automated, .direct =>
    ![8270683807166434950769459421, 7894789050878693562853, 7529273781387155, 7180481470, 6847, 26]
  | .automated, .coherent =>
    ![4135341903583217475384729710, 3947394525439346781426, 3764636890693577, 3590240735, 3423, 13]

/-- Logical work at the half-success boundary; coherent work counts logical uses. -/
def work (p : Profile) (m : Mode) (i : Fin 6) : ℕ := lastWidth p m i * depth i

/-- Pairs `(n,e)` denote `n / 2^e`; `(1,0)` is the trivial probability cap. -/
def entries : Profile → Mode → Fin 6 → Fin 7 → ℕ × ℕ
  | .standard, .direct =>
    ![![(513,61), (513,61), (513,61), (531,61), (638,60), (761,53), (688,43)],
      ![(513,61), (528,61), (567,60), (551,53), (977,44), (973,34), (973,24)],
      ![(565,60), (545,53), (966,44), (962,34), (962,24), (962,14), (1,0)],
      ![(965,44), (962,34), (962,24), (962,14), (1,0), (1,0), (1,0)],
      ![(962,24), (962,14), (1,0), (1,0), (1,0), (1,0), (1,0)],
      ![(962,16), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)]]
  | .standard, .coherent =>
    ![![(513,61), (513,61), (513,61), (539,61), (846,60), (739,52), (687,42)],
      ![(513,61), (535,61), (731,60), (532,52), (976,43), (973,33), (973,23)],
      ![(727,60), (526,52), (965,43), (962,33), (962,23), (962,13), (1,0)],
      ![(964,43), (962,33), (962,23), (962,13), (1,0), (1,0), (1,0)],
      ![(962,23), (962,13), (1,0), (1,0), (1,0), (1,0), (1,0)],
      ![(962,15), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)]]
  | .automated, .direct =>
    ![![(513,55), (513,55), (513,55), (515,55), (585,55), (651,52), (631,43)],
      ![(513,55), (515,55), (585,55), (651,52), (631,43), (614,33), (613,23)],
      ![(585,55), (651,52), (631,43), (614,33), (613,23), (613,13), (1,0)],
      ![(631,43), (614,33), (613,23), (613,13), (1,0), (1,0), (1,0)],
      ![(613,23), (613,13), (1,0), (1,0), (1,0), (1,0), (1,0)],
      ![(613,15), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)]]
  | .automated, .coherent =>
    ![![(513,55), (513,55), (513,55), (516,55), (616,55), (537,51), (626,42)],
      ![(513,55), (516,55), (616,55), (537,51), (625,42), (613,32), (613,22)],
      ![(616,55), (537,51), (625,42), (613,32), (613,22), (613,12), (1,0)],
      ![(625,42), (613,32), (613,22), (613,12), (1,0), (1,0), (1,0)],
      ![(613,22), (613,12), (1,0), (1,0), (1,0), (1,0), (1,0)],
      ![(613,14), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)]]

noncomputable def upper (p : Profile) (m : Mode) (i : Fin 6) (j : Fin 7) : ℝ≥0∞ :=
  Certificate.dyad (entries p m i j).1 (entries p m i j).2

/-- Cell check by explicit natural cross-products at the common scale `2^560`. -/
def gridTest (p : Profile) (m : Mode) (i : Fin 6) (j : Fin 7) : Bool :=
  let t := entries p m i j
  t == (1,0) || decide (ampHigh p (slots m (width j)) (depth i) ^ 2 * 2^t.2 ≤ t.1 * 2^(2*280))

/-- Both sides of the half boundary between neighbouring widths. -/
def boundaryTest (p : Profile) (m : Mode) (i : Fin 6) : Bool :=
  decide (ampHigh p (slots m (lastWidth p m i)) (depth i) ^ 2 * 2 ≤ 2^(2*280) ∧
    2^(2*280) < ampLow p (slots m (lastWidth p m i + 1)) (depth i) ^ 2 * 2)

end leanSphincs.QuantumGame.Parallel.Qrpm
