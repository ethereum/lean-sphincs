module

public import Scheme.Spec
public import Proof.Quantum.Bounds.Grid

@[expose] public section

/-!
# The parallel QROM table

Data only: the certified upper bound `upper p i j` of the parallel QROM curve at depth `depth i`
and width `width j`, and the largest width `lastWidth p i` whose bound is at most a half, with its
work `work p i`. The supplemental row at depth `depth72` is `upper72 p j`, `lastWidth72 p` and
`work72 p`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open Spec

def lastWidth : Profile → Fin 6 → ℕ
  | .standard => ![18943234588306882827259680295154411, 25821152313115710202325545550,
      24928684079549277789357, 23782983328917544, 22681492770, 88599606]
  | .automated => ![18929525504284501941084308654271045, 18058368243043639736985298870,
      17221973870681635632715, 16424159280783646, 15663299027, 61184761]

def work (p : Profile) (i : Fin 6) := lastWidth p i * depth i

/-- The largest width at depth `depth72` whose bound is at most a half. -/
def lastWidth72 : Profile → ℕ
  | .standard => 1351
  | .automated => 933

def work72 (p : Profile) := lastWidth72 p * depth72

/-- Pairs `(m,e)` denote `m / 2^e`; `(1,0)` uses the subprobability cap. -/
def entries : Profile → Fin 6 → Fin 7 → ℕ × ℕ
  | .standard =>
    ![![(521,97), (524,97), (621,97), (1009,94), (574,84), (562,74), (562,64)],
      ![(604,97), (778,94), (806,85), (787,75), (786,65), (786,55), (786,45)],
      ![(796,85), (777,75), (776,65), (776,55), (776,45), (776,35), (776,25)],
      ![(776,65), (776,55), (776,45), (776,35), (776,25), (776,15), (1,0)],
      ![(776,45), (776,35), (776,25), (776,15), (1,0), (1,0), (1,0)],
      ![(776,37), (776,27), (776,17), (1,0), (1,0), (1,0), (1,0)]]
  | .automated =>
    ![![(806,97), (809,97), (929,97), (570,93), (577,84), (563,74), (562,64)],
      ![(929,97), (569,93), (577,84), (563,74), (562,64), (562,54), (562,44)],
      ![(577,84), (563,74), (562,64), (562,54), (562,44), (562,34), (562,24)],
      ![(562,64), (562,54), (562,44), (562,34), (562,24), (562,14), (1,0)],
      ![(562,44), (562,34), (562,24), (562,14), (1,0), (1,0), (1,0)],
      ![(562,36), (562,26), (562,16), (1,0), (1,0), (1,0), (1,0)]]

/-- The supplemental row at depth `depth72`, in the format of `entries`. -/
def entries72 : Profile → Fin 7 → ℕ × ℕ
  | .standard => ![(776,21), (776,11), (1,0), (1,0), (1,0), (1,0), (1,0)]
  | .automated => ![(562,20), (562,10), (1,0), (1,0), (1,0), (1,0), (1,0)]

noncomputable def upper (p : Profile) (i : Fin 6) (j : Fin 7) : ℝ≥0∞ :=
  Certificate.dyad (entries p i j).1 (entries p i j).2

noncomputable def upper72 (p : Profile) (j : Fin 7) : ℝ≥0∞ :=
  Certificate.dyad (entries72 p j).1 (entries72 p j).2

end leanSphincs.QuantumGame.Parallel
