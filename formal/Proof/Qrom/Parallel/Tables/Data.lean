module

public import Proof.Qrom.Parallel.Tables.Enclosure
public import Proof.Quantum.Bounds.QromTables

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open Spec Stopped StaticWave Curves

namespace Certificate

def gridTest (p : Profile) (i : Fin 6) (j : Fin 7) : Bool :=
  let t := entries p i j
  t == (1,0) || decide (upper p (width j) (depth i) ^ 2 * 2^t.2 ≤ t.1 * 2^416)

def boundaryTest (p : Profile) (i : Fin 6) : Bool :=
  decide (upper p (lastWidth p i) (depth i) ^ 2 * 2 ≤ 2^416 ∧
    2^416 < lower p (lastWidth p i + 1) (depth i) ^ 2 * 2)

def gridTest72 (p : Profile) (j : Fin 7) : Bool :=
  let t := entries72 p j
  t == (1,0) || decide (upper p (width j) depth72 ^ 2 * 2^t.2 ≤ t.1 * 2^416)

def boundaryTest72 (p : Profile) : Bool :=
  decide (upper p (lastWidth72 p) depth72 ^ 2 * 2 ≤ 2^416 ∧
    2^416 < lower p (lastWidth72 p + 1) depth72 ^ 2 * 2)

end Certificate

end leanSphincs.QuantumGame.Parallel
