module

public import Proof.Qrom.Parallel.Security
public import Proof.Qrom.Parallel.Tables.Polynomial
public import Proof.Qrom.Parallel.Tables.Work

@[expose] public section

/-!
# Parallel-depth quantum strong unforgeability

`P` simultaneous slots share the same two random functions. `q` charges direct layers,
not individual slots. The same curve holds for classical port vectors and for a coherent
port choice on every slot. The signing cap is independent of both width and depth.
-/

namespace leanSphincs

open QuantumGame QuantumBridge Spec
open _root_.Quantum (QReg)
open scoped ENNReal

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## Width one -/

theorem parallelSecure_one {I Ω : Type} {R : I → QReg} (μ : Distribution Ω)
    (A : Ω → QuantumGame.Action R) (h : Ω → Honest) (s : ℕ) (bound : ℕ → ℝ≥0∞) :
    Parallel.Secure 1 R μ (fun w => Parallel.oracle 1 (A w)) h s bound ↔
      QuantumGame.Secure μ (fun w => unitaryOracle (A w)) h s bound :=
  Parallel.secure_one_iff μ A h s bound

theorem parallelRomAt_one (enc : Bytes → D) (p : Profile)
    (a : Parallel.Adversary 1 (romReg D)) :
    Parallel.romAt enc p a = romAt enc p (Parallel.toScalar a) :=
  Parallel.romAt_one enc p a

theorem parallelRomChoiceAt_one (enc : Bytes → D) (p : Profile)
    (a : Parallel.Adversary 1 (Parallel.choiceReg D)) :
    Parallel.romChoiceAt enc p a = Choice.romChoiceAt enc p (Parallel.toScalar a) :=
  Parallel.romChoiceAt_one enc p a

/-! ## Unrestricted width and depth -/

theorem qromParallelChoiceUnforgeability (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) (p : Profile) {P : ℕ} :
    Parallel.Secure P (Parallel.choiceReg D) (uniform (QuantumGame.HashWorld D))
      (Parallel.choiceHashes P) (hashHonest enc p) p.limit (Parallel.curve p P) :=
  Parallel.Qrom.secure enc hi p

theorem qromParallelUnforgeability (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) (p : Profile) {P : ℕ} :
    Parallel.Secure P (romReg D) (uniform (QuantumGame.HashWorld D))
      (Parallel.hashes P) (hashHonest enc p) p.limit (Parallel.curve p P) :=
  Parallel.direct_secure enc p (qromParallelChoiceUnforgeability enc hi p)

theorem qromParallelUnforgeabilityStandard (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) {P : ℕ} :
    Parallel.Secure P (romReg D) (uniform (QuantumGame.HashWorld D))
      (Parallel.hashes P) (hashHonest enc .standard) 340_000 (Parallel.curve .standard P) :=
  qromParallelUnforgeability enc hi .standard

theorem qromParallelUnforgeabilityAutomated (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) {P : ℕ} :
    Parallel.Secure P (romReg D) (uniform (QuantumGame.HashWorld D))
      (Parallel.hashes P) (hashHonest enc .automated) 32_610_000 (Parallel.curve .automated P) :=
  qromParallelUnforgeability enc hi .automated

theorem qromParallelChoiceUnforgeabilityStandard (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) {P : ℕ} :
    Parallel.Secure P (Parallel.choiceReg D) (uniform (QuantumGame.HashWorld D))
      (Parallel.choiceHashes P) (hashHonest enc .standard) 340_000 (Parallel.curve .standard P) :=
  qromParallelChoiceUnforgeability enc hi .standard

theorem qromParallelChoiceUnforgeabilityAutomated (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) {P : ℕ} :
    Parallel.Secure P (Parallel.choiceReg D) (uniform (QuantumGame.HashWorld D))
      (Parallel.choiceHashes P) (hashHonest enc .automated) 32_610_000 (Parallel.curve .automated P) :=
  qromParallelChoiceUnforgeability enc hi .automated

theorem parallelRomAt_le (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) {P q : ℕ} {a : Parallel.Adversary P (romReg D)}
    (ha : Parallel.Bounded a q p.limit) : Parallel.romAt enc p a ≤ Parallel.curve p P q :=
  qromParallelUnforgeability enc hi p q a ha

theorem parallelRomChoiceAt_le (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) {P q : ℕ} {a : Parallel.Adversary P (Parallel.choiceReg D)}
    (ha : Parallel.Bounded a q p.limit) : Parallel.romChoiceAt enc p a ≤ Parallel.curve p P q :=
  qromParallelChoiceUnforgeability enc hi p q a ha

theorem parallelRomWin_le (p : Profile) {P q : ℕ}
    {a : Parallel.Adversary P (romReg Address)} (ha : Parallel.Bounded a q p.limit) :
    Parallel.romWin p a ≤ Parallel.curve p P q :=
  parallelRomAt_le address (fun _ hx _ hy ↦ address_inj hx hy) p ha

theorem parallelRomChoiceWin_le (p : Profile) {P q : ℕ}
    {a : Parallel.Adversary P (Parallel.choiceReg Address)} (ha : Parallel.Bounded a q p.limit) :
    Parallel.romChoiceWin p a ≤ Parallel.curve p P q :=
  parallelRomChoiceAt_le address (fun _ hx _ hy ↦ address_inj hx hy) p ha

/-! ## Closed forms -/

theorem parallelRom_standard_closed (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) {P q : ℕ}
    {a : Parallel.Adversary P (romReg D)} (ha : Parallel.Bounded a q 340_000) :
    Parallel.romAt enc .standard a ≤ 79 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 / 2^144 +
      3 * (P : ℝ≥0∞) * (q : ℝ≥0∞) * 2^17 / 2^144 + (2 : ℝ≥0∞)⁻¹ ^ 84 :=
  (parallelRomAt_le enc hi .standard ha).trans (Parallel.standard_closed P q)

theorem parallelRom_automated_closed (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) {P q : ℕ}
    {a : Parallel.Adversary P (romReg D)} (ha : Parallel.Bounded a q 32_610_000) :
    Parallel.romAt enc .automated a ≤ 99 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 / 2^144 +
      3 * (P : ℝ≥0∞) * (q : ℝ≥0∞) / 2^144 + (2 : ℝ≥0∞)⁻¹ ^ 78 :=
  (parallelRomAt_le enc hi .automated ha).trans (Parallel.automated_closed P q)

theorem parallelRomChoice_standard_closed (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) {P q : ℕ}
    {a : Parallel.Adversary P (Parallel.choiceReg D)} (ha : Parallel.Bounded a q 340_000) :
    Parallel.romChoiceAt enc .standard a ≤ 79 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 / 2^144 +
      3 * (P : ℝ≥0∞) * (q : ℝ≥0∞) * 2^17 / 2^144 + (2 : ℝ≥0∞)⁻¹ ^ 84 :=
  (parallelRomChoiceAt_le enc hi .standard ha).trans (Parallel.standard_closed P q)

theorem parallelRomChoice_automated_closed (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) {P q : ℕ}
    {a : Parallel.Adversary P (Parallel.choiceReg D)} (ha : Parallel.Bounded a q 32_610_000) :
    Parallel.romChoiceAt enc .automated a ≤ 99 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 / 2^144 +
      3 * (P : ℝ≥0∞) * (q : ℝ≥0∞) / 2^144 + (2 : ℝ≥0∞)⁻¹ ^ 78 :=
  (parallelRomChoiceAt_le enc hi .automated ha).trans (Parallel.automated_closed P q)

/-! ## Depth, width and total-work certificates -/

theorem parallelRom_grid (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) (i : Fin 6) (j : Fin 7) {P q : ℕ}
    (hw : P ≤ Parallel.width j) (hq : q ≤ Parallel.depth i)
    {a : Parallel.Adversary P (romReg D)} (ha : Parallel.Bounded a q p.limit) :
    Parallel.romAt enc p a ≤ Parallel.upper p i j :=
  (parallelRomAt_le enc hi p ha).trans (Parallel.curve_grid p i j hw hq)

theorem parallelRomChoice_grid (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) (i : Fin 6) (j : Fin 7) {P q : ℕ}
    (hw : P ≤ Parallel.width j) (hq : q ≤ Parallel.depth i)
    {a : Parallel.Adversary P (Parallel.choiceReg D)} (ha : Parallel.Bounded a q p.limit) :
    Parallel.romChoiceAt enc p a ≤ Parallel.upper p i j :=
  (parallelRomChoiceAt_le enc hi p ha).trans (Parallel.curve_grid p i j hw hq)

theorem parallelRom_work_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) (i : Fin 6) {P q : ℕ}
    (hq : q ≤ Parallel.depth i) (hw : P * q ≤ Parallel.work p i)
    {a : Parallel.Adversary P (romReg D)} (ha : Parallel.Bounded a q p.limit) :
    Parallel.romAt enc p a ≤ 2⁻¹ :=
  (parallelRomAt_le enc hi p ha).trans (Parallel.work_half p i hq hw)

theorem parallelRomChoice_work_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) (i : Fin 6) {P q : ℕ}
    (hq : q ≤ Parallel.depth i) (hw : P * q ≤ Parallel.work p i)
    {a : Parallel.Adversary P (Parallel.choiceReg D)} (ha : Parallel.Bounded a q p.limit) :
    Parallel.romChoiceAt enc p a ≤ 2⁻¹ :=
  (parallelRomChoiceAt_le enc hi p ha).trans (Parallel.work_half p i hq hw)

theorem parallelRom_depth40_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) {P q : ℕ}
    (hq : q ≤ 2^40) (hw : P * q ≤ 2^97) {a : Parallel.Adversary P (romReg D)}
    (ha : Parallel.Bounded a q p.limit) : Parallel.romAt enc p a ≤ 2⁻¹ :=
  (parallelRomAt_le enc hi p ha).trans (Parallel.depth40_half p hq hw)

theorem parallelRomChoice_depth40_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) {P q : ℕ}
    (hq : q ≤ 2^40) (hw : P * q ≤ 2^97) {a : Parallel.Adversary P (Parallel.choiceReg D)}
    (ha : Parallel.Bounded a q p.limit) : Parallel.romChoiceAt enc p a ≤ 2⁻¹ :=
  (parallelRomChoiceAt_le enc hi p ha).trans (Parallel.depth40_half p hq hw)

theorem parallelWidth_boundary (p : Profile) (i : Fin 6) :
    Parallel.raw p (Parallel.lastWidth p i) (Parallel.depth i) ≤ 2⁻¹ ∧
    2⁻¹ < Parallel.raw p (Parallel.lastWidth p i + 1) (Parallel.depth i) :=
  Parallel.boundary p i

end leanSphincs
