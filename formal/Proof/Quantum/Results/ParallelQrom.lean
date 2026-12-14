module

public import Proof.Quantum.Games.Encoding
public import Proof.Quantum.Parallel.OneDef
public import Proof.Quantum.Bounds.Parallel
public import Proof.Quantum.Bounds.QromTables
import Proof.Quantum.Parallel.Within
import Proof.Qrom.Parallel.Security
import Proof.Qrom.Parallel.Tables.Polynomial
import Proof.Qrom.Parallel.Tables.Work

@[expose] public section

/-!
# Parallel-depth quantum strong unforgeability

`P` simultaneous slots share the same two random functions. `q` charges direct layers,
not individual slots. The same curve holds for classical port vectors and for a coherent
port choice on every slot. The signing cap is independent of both width and depth.
-/

namespace leanSphincs.QuantumEstimates

open QuantumGame QuantumBridge Spec
open scoped ENNReal

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## Width one -/

theorem parallelRomAt_one (enc : Bytes → D) (p : Profile) (q s : ℕ)
    (a : Parallel.Adversary 1 (romReg D)) :
    Parallel.romAtWithin enc p q s a = romAtWithin enc p q s (Parallel.toScalar a) :=
  Parallel.romAtWithin_one enc p q s a

theorem parallelRomChoiceAt_one (enc : Bytes → D) (p : Profile) (q s : ℕ)
    (a : Parallel.Adversary 1 (Parallel.choiceReg D)) :
    Parallel.romChoiceAtWithin enc p q s a = Choice.romChoiceAtWithin enc p q s (Parallel.toScalar a) :=
  Parallel.romChoiceAtWithin_one enc p q s a

/-! ## Unrestricted width and depth -/

theorem qromParallelChoiceUnforgeability (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) (p : Profile) (P : ℕ) :
    Parallel.Secure P (Parallel.choiceReg D) (uniform (QuantumGame.HashWorld D))
      (Parallel.choiceHashes P) (hashHonest enc p) p.limit (Parallel.curve p P) :=
  Parallel.Qrom.secure enc hi p

theorem qromParallelUnforgeability (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) (p : Profile) (P : ℕ) :
    Parallel.Secure P (romReg D) (uniform (QuantumGame.HashWorld D))
      (Parallel.hashes P) (hashHonest enc p) p.limit (Parallel.curve p P) :=
  Parallel.direct_secure enc p (qromParallelChoiceUnforgeability enc hi p P)

theorem qromParallelUnforgeabilityStandard (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) (P : ℕ) :
    Parallel.Secure P (romReg D) (uniform (QuantumGame.HashWorld D))
      (Parallel.hashes P) (hashHonest enc .standard) 130_687 (Parallel.curve .standard P) :=
  qromParallelUnforgeability enc hi .standard P

theorem qromParallelUnforgeabilityAutomated (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) (P : ℕ) :
    Parallel.Secure P (romReg D) (uniform (QuantumGame.HashWorld D))
      (Parallel.hashes P) (hashHonest enc .automated) 33_981_680 (Parallel.curve .automated P) :=
  qromParallelUnforgeability enc hi .automated P

theorem qromParallelChoiceUnforgeabilityStandard (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) (P : ℕ) :
    Parallel.Secure P (Parallel.choiceReg D) (uniform (QuantumGame.HashWorld D))
      (Parallel.choiceHashes P) (hashHonest enc .standard) 130_687 (Parallel.curve .standard P) :=
  qromParallelChoiceUnforgeability enc hi .standard P

theorem qromParallelChoiceUnforgeabilityAutomated (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) (P : ℕ) :
    Parallel.Secure P (Parallel.choiceReg D) (uniform (QuantumGame.HashWorld D))
      (Parallel.choiceHashes P) (hashHonest enc .automated) 33_981_680 (Parallel.curve .automated P) :=
  qromParallelChoiceUnforgeability enc hi .automated P

theorem parallelRomAt_le (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (P q : ℕ) (a : Parallel.Adversary P (romReg D)) : Parallel.romAtWithin enc p q p.limit a ≤ Parallel.curve p P q :=
  qromParallelUnforgeability enc hi p P q a

theorem parallelRomChoiceAt_le (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (P q : ℕ) (a : Parallel.Adversary P (Parallel.choiceReg D)) : Parallel.romChoiceAtWithin enc p q p.limit a ≤ Parallel.curve p P q :=
  qromParallelChoiceUnforgeability enc hi p P q a

theorem parallelRomWin_le (p : Profile) (P q : ℕ)
    (a : Parallel.Adversary P (romReg Address)) :
    Parallel.romWinWithin p q p.limit a ≤ Parallel.curve p P q :=
  parallelRomAt_le address (fun _ hx _ hy ↦ address_inj hx hy) p P q a

theorem parallelRomChoiceWin_le (p : Profile) (P q : ℕ)
    (a : Parallel.Adversary P (Parallel.choiceReg Address)) :
    Parallel.romChoiceWinWithin p q p.limit a ≤ Parallel.curve p P q :=
  parallelRomChoiceAt_le address (fun _ hx _ hy ↦ address_inj hx hy) p P q a

/-! ## Closed forms -/

theorem parallelRom_standard_closed (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) (P q : ℕ)
    (a : Parallel.Adversary P (romReg D)) :
    Parallel.romAtWithin enc .standard q 130_687 a ≤ 73 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 / 2^160 +
      3 * (P : ℝ≥0∞) * (q : ℝ≥0∞) * 2^20 / 2^160 + (2 : ℝ≥0∞)⁻¹ ^ 84 :=
  (parallelRomAt_le enc hi .standard P q a).trans (Parallel.standard_closed P q)

theorem parallelRom_automated_closed (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) (P q : ℕ)
    (a : Parallel.Adversary P (romReg D)) :
    Parallel.romAtWithin enc .automated q 33_981_680 a ≤ 106 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 / 2^160 +
      3 * (P : ℝ≥0∞) * (q : ℝ≥0∞) / 2^160 + (2 : ℝ≥0∞)⁻¹ ^ 84 :=
  (parallelRomAt_le enc hi .automated P q a).trans (Parallel.automated_closed P q)

theorem parallelRomChoice_standard_closed (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) (P q : ℕ)
    (a : Parallel.Adversary P (Parallel.choiceReg D)) :
    Parallel.romChoiceAtWithin enc .standard q 130_687 a ≤ 73 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 / 2^160 +
      3 * (P : ℝ≥0∞) * (q : ℝ≥0∞) * 2^20 / 2^160 + (2 : ℝ≥0∞)⁻¹ ^ 84 :=
  (parallelRomChoiceAt_le enc hi .standard P q a).trans (Parallel.standard_closed P q)

theorem parallelRomChoice_automated_closed (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) (P q : ℕ)
    (a : Parallel.Adversary P (Parallel.choiceReg D)) :
    Parallel.romChoiceAtWithin enc .automated q 33_981_680 a ≤ 106 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 / 2^160 +
      3 * (P : ℝ≥0∞) * (q : ℝ≥0∞) / 2^160 + (2 : ℝ≥0∞)⁻¹ ^ 84 :=
  (parallelRomChoiceAt_le enc hi .automated P q a).trans (Parallel.automated_closed P q)

/-- Combine the two terms with the same denominator in the explicit bounds. -/
theorem combineBound {w a b d : ℝ≥0∞} {k : ℕ}
    (h : w ≤ a / d + b / d + (2 : ℝ≥0∞)⁻¹ ^ k) : w ≤ (a + b) / d + 1 / 2^k := by
  simpa only [ENNReal.add_div, one_div, ENNReal.inv_pow] using h

/-! ## Depth, width and total-work certificates -/

theorem parallelRom_grid (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (i : Fin 6) (j : Fin 7) (P q : ℕ)
    (hw : P ≤ Parallel.width j) (hq : q ≤ Parallel.depth i)
    (a : Parallel.Adversary P (romReg D)) :
    Parallel.romAtWithin enc p q p.limit a ≤ Parallel.upper p i j :=
  (parallelRomAt_le enc hi p P q a).trans (Parallel.curve_grid p i j hw hq)

theorem parallelRomChoice_grid (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (i : Fin 6) (j : Fin 7) (P q : ℕ)
    (hw : P ≤ Parallel.width j) (hq : q ≤ Parallel.depth i)
    (a : Parallel.Adversary P (Parallel.choiceReg D)) :
    Parallel.romChoiceAtWithin enc p q p.limit a ≤ Parallel.upper p i j :=
  (parallelRomChoiceAt_le enc hi p P q a).trans (Parallel.curve_grid p i j hw hq)

theorem parallelRom_work_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (i : Fin 6) (P q : ℕ)
    (hq : q ≤ Parallel.depth i) (hw : P * q ≤ Parallel.work p i)
    (a : Parallel.Adversary P (romReg D)) :
    Parallel.romAtWithin enc p q p.limit a ≤ 2⁻¹ :=
  (parallelRomAt_le enc hi p P q a).trans (Parallel.work_half p i hq hw)

theorem parallelRomChoice_work_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (i : Fin 6) (P q : ℕ)
    (hq : q ≤ Parallel.depth i) (hw : P * q ≤ Parallel.work p i)
    (a : Parallel.Adversary P (Parallel.choiceReg D)) :
    Parallel.romChoiceAtWithin enc p q p.limit a ≤ 2⁻¹ :=
  (parallelRomChoiceAt_le enc hi p P q a).trans (Parallel.work_half p i hq hw)

theorem parallelRom_depth40_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (P q : ℕ)
    (hq : q ≤ 2^40) (hw : P * q ≤ (if p = .standard then 2^114 else 2^113)) (a : Parallel.Adversary P (romReg D)) : Parallel.romAtWithin enc p q p.limit a ≤ 2⁻¹ :=
  (parallelRomAt_le enc hi p P q a).trans (Parallel.depth40_half p hq hw)

theorem parallelRomChoice_depth40_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (P q : ℕ)
    (hq : q ≤ 2^40) (hw : P * q ≤ (if p = .standard then 2^114 else 2^113)) (a : Parallel.Adversary P (Parallel.choiceReg D)) : Parallel.romChoiceAtWithin enc p q p.limit a ≤ 2⁻¹ :=
  (parallelRomChoiceAt_le enc hi p P q a).trans (Parallel.depth40_half p hq hw)

theorem parallelWidth_boundary (p : Profile) (i : Fin 6) :
    Parallel.raw p (Parallel.lastWidth p i) (Parallel.depth i) ≤ 2⁻¹ ∧
    2⁻¹ < Parallel.raw p (Parallel.lastWidth p i + 1) (Parallel.depth i) :=
  Parallel.boundary p i

end leanSphincs.QuantumEstimates
