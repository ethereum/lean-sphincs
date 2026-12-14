module

public import Proof.Qrom.Parallel.Tables.Enclosure

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open Spec Stopped StaticWave Curves

/-- MAXDEPTH rows and widths, in increasing order. -/
def depth (i : Fin 6) : ℕ := 2 ^ (![20,30,40,50,60,64] i : ℕ)

def width (j : Fin 7) : ℕ := 2 ^ (10*j.val)

def lastWidth : Profile → Fin 6 → ℕ
  | .standard => ![338809395761360330144493162203, 367713028550299244514530, 352146811582041086, 335877271395, 320318, 1251]
  | .automated => ![307432711658161319015700021022, 293287292780071791167918, 279703438437946948, 266746071279, 254388, 993]

def work (p : Profile) (i : Fin 6) := lastWidth p i * depth i

/-- Pairs `(m,e)` denote `m / 2^e`; `(1,0)` uses the subprobability cap. -/
def entries : Profile → Fin 6 → Fin 7 → ℕ × ℕ
  | .standard =>
    ![![(533,95), (935,95), (572,88), (964,79), (958,69), (958,59), (958,49)],
      ![(1016,89), (847,79), (842,69), (842,59), (842,49), (842,39), (842,29)],
      ![(839,69), (839,59), (839,49), (839,39), (839,29), (839,19), (1,0)],
      ![(839,49), (839,39), (839,29), (839,19), (1,0), (1,0), (1,0)],
      ![(839,29), (839,19), (1,0), (1,0), (1,0), (1,0), (1,0)],
      ![(839,21), (839,11), (1,0), (1,0), (1,0), (1,0), (1,0)]]
  | .automated =>
    ![![(599,89), (648,89), (810,87), (553,78), (529,68), (528,58), (528,48)],
      ![(810,87), (553,78), (529,68), (528,58), (528,48), (528,38), (528,28)],
      ![(529,68), (528,58), (528,48), (528,38), (528,28), (528,18), (1,0)],
      ![(528,48), (528,38), (528,28), (528,18), (1,0), (1,0), (1,0)],
      ![(528,28), (528,18), (1,0), (1,0), (1,0), (1,0), (1,0)],
      ![(528,20), (528,10), (1,0), (1,0), (1,0), (1,0), (1,0)]]

noncomputable def upper (p : Profile) (i : Fin 6) (j : Fin 7) : ℝ≥0∞ :=
  Certificate.dyad (entries p i j).1 (entries p i j).2

namespace Certificate

def gridTest (p : Profile) (i : Fin 6) (j : Fin 7) : Bool :=
  let t := entries p i j
  t == (1,0) || decide (upper p (width j) (depth i) ^ 2 * 2^t.2 ≤ t.1 * 2^416)

def boundaryTest (p : Profile) (i : Fin 6) : Bool :=
  decide (upper p (lastWidth p i) (depth i) ^ 2 * 2 ≤ 2^416 ∧
    2^416 < lower p (lastWidth p i + 1) (depth i) ^ 2 * 2)

end Certificate

end leanSphincs.QuantumGame.Parallel
