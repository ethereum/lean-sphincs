module

public import Proof.Quantum.Results.ParallelQrom
public import Proof.Quantum.Results.ParallelQrpm
import Proof.Quantum.Parallel.One
import Proof.Qrom.Parallel.Tables.Work
import Proof.Qrpm.Parallel.Tables.Work

/-!
# Sequential estimates through depth 2^72

Transport width one, not a doubled sequential budget. The first column of each table
already includes the cost of the corresponding choice of ports.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel

open QuantumBridge QuantumEstimates Spec
open scoped ENNReal

variable {D : Type} [Fintype D] [DecidableEq D] {q : ℕ}

theorem romAt_depth72 (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (hq : q ≤ 2^72) (a : QuantumGame.Adversary (romReg D)) :
    QuantumGame.romAtWithin enc p q p.limit a ≤ upper72 p 0 := by
  have hs := (secure_one_iff (uniform (HashWorld D)) (fun w ↦ romAct w.1 w.2.1)
    (hashHonest enc p) p.limit (curve p 1)).mp (qromParallelUnforgeability enc hi p 1)
  exact (hs q a).trans (curve_grid72 p 0 (by decide) hq)

theorem romChoiceAt_depth72 (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (hq : q ≤ 2^72) (a : QuantumGame.Adversary (choiceReg D)) :
    QuantumGame.Choice.romChoiceAtWithin enc p q p.limit a ≤ upper72 p 0 := by
  have hs := (secure_one_iff (uniform (HashWorld D))
    (fun w ↦ QuantumGame.Choice.choiceAct (QuantumGame.Choice.romSplit D) (romAct w.1 w.2.1))
    (hashHonest enc p) p.limit (curve p 1)).mp (qromParallelChoiceUnforgeability enc hi p 1)
  exact (hs q a).trans (curve_grid72 p 0 (by decide) hq)

theorem rpmWin_depth72 (p : Profile) (hq : q ≤ 2^72) (a : QuantumGame.Adversary Rpm) :
    QuantumGame.rpmWinWithin p q p.limit a ≤ Qrpm.upper72 p .direct 0 := by
  have hs := (parallelQrpmSecure_one p _).mp (parallelQrpmUnforgeability p 1)
  exact (hs q a).trans (Qrpm.curve_grid72 (P := 1) p .direct 0 (by decide) hq)

theorem rpmChoiceWin_depth72 (p : Profile) (hq : q ≤ 2^72) (a : QuantumGame.Adversary RpmC) :
    QuantumGame.Choice.rpmChoiceWinWithin p q p.limit a ≤ Qrpm.upper72 p .coherent 0 := by
  have hs := (parallelQrpmChoiceSecure_one p _).mp (parallelQrpmChoiceUnforgeability p 1)
  exact (hs q a).trans (Qrpm.curve_grid72 (P := 1) p .coherent 0 (by decide) hq)

end leanSphincs.QuantumGame.Parallel
