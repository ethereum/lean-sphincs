module

public import Proof.Qrom.Multi.One
public import Proof.Qrom.Multi.Security
public import Proof.Qrom.Multi.Tables.Work
public import Proof.Quantum.Multi.One

/-!
# Multi-user QROM estimates

Both port conventions use the very same curve. The general estimates accept an arbitrary total
signing budget. The closed forms, grids and work thresholds use the two signing policies and the
four certified population tiers. All probabilities include the budget tests on the winning run.
-/

@[expose] public section

namespace leanSphincs.QuantumEstimates

open QuantumGame QuantumBridge Spec
open scoped ENNReal

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## One user -/

theorem multiRomAt_one (enc : Bytes → D) (p : Profile) (q B s : ℕ) {P : ℕ}
    (a : Multi.Adversary 1 P (romReg D)) :
    Multi.romAtWithin enc p q B s a =
      Parallel.romAtWithin enc p q (min B s) (Multi.toParallel a) :=
  Multi.multiRomAtWithin_one enc p q B s a

theorem multiRomChoiceAt_one (enc : Bytes → D) (p : Profile) (q B s : ℕ) {P : ℕ}
    (a : Multi.Adversary 1 P (Parallel.choiceReg D)) :
    Multi.romChoiceAtWithin enc p q B s a =
      Parallel.romChoiceAtWithin enc p q (min B s) (Multi.toParallel a) :=
  Multi.multiRomChoiceAtWithin_one enc p q B s a

/-! ## Arbitrary total cap and the per-user profile limit -/

theorem qromMultiUnforgeability (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) (p : Profile) {n : ℕ} (hn : 0 < n) (B P : ℕ) :
    Multi.Secure n P (romReg D) (uniform (Multi.HashWorld n D))
      (Multi.hashes P) (Multi.hashHonest enc p) B p.limit (Multi.curve p n B P) :=
  Multi.direct_secure enc hi p hn B P

theorem qromMultiUnforgeabilityStandard (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) {n : ℕ} (hn : 0 < n) (B P : ℕ) :
    Multi.Secure n P (romReg D) (uniform (Multi.HashWorld n D))
      (Multi.hashes P) (Multi.hashHonest enc .standard) B 130_687 (Multi.curve .standard n B P) :=
  qromMultiUnforgeability enc hi .standard hn B P

theorem qromMultiUnforgeabilityAutomated (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) {n : ℕ} (hn : 0 < n) (B P : ℕ) :
    Multi.Secure n P (romReg D) (uniform (Multi.HashWorld n D))
      (Multi.hashes P) (Multi.hashHonest enc .automated) B 33_981_680 (Multi.curve .automated n B P) :=
  qromMultiUnforgeability enc hi .automated hn B P

theorem qromMultiChoiceUnforgeability (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) (p : Profile) {n : ℕ} (hn : 0 < n) (B P : ℕ) :
    Multi.Secure n P (Parallel.choiceReg D) (uniform (Multi.HashWorld n D))
      (Multi.choiceHashes P) (Multi.hashHonest enc p) B p.limit (Multi.curve p n B P) :=
  Multi.choice_secure enc hi p hn B P

theorem qromMultiChoiceUnforgeabilityStandard (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) {n : ℕ} (hn : 0 < n) (B P : ℕ) :
    Multi.Secure n P (Parallel.choiceReg D) (uniform (Multi.HashWorld n D))
      (Multi.choiceHashes P) (Multi.hashHonest enc .standard) B 130_687 (Multi.curve .standard n B P) :=
  qromMultiChoiceUnforgeability enc hi .standard hn B P

theorem qromMultiChoiceUnforgeabilityAutomated (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 842}) {n : ℕ} (hn : 0 < n) (B P : ℕ) :
    Multi.Secure n P (Parallel.choiceReg D) (uniform (Multi.HashWorld n D))
      (Multi.choiceHashes P) (Multi.hashHonest enc .automated) B 33_981_680 (Multi.curve .automated n B P) :=
  qromMultiChoiceUnforgeability enc hi .automated hn B P

/-! ## Direct port vectors -/

theorem multiRomAt_le (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) {n P : ℕ} (hn : 0 < n) (q B : ℕ) (a : Multi.Adversary n P (romReg D)) :
    Multi.romAtWithin enc p q B p.limit a ≤ Multi.curve p n B P q :=
  qromMultiUnforgeability enc hi p hn B P q a

theorem multiRomAt_forecast (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) {n P : ℕ} (hn : 0 < n) (q B : ℕ) (a : Multi.Adversary n P (romReg D)) :
    Multi.romAtWithin enc p q B p.limit a ≤
      min 1 (Multi.rawAt p n B P q (Multi.forecastPrice p n B)) := by
  rw [Multi.romAtWithin_eq_stop]
  exact Multi.direct_forecast enc hi p hn (Multi.bounded_stop q B p.limit a)

theorem multiRomWin_le (p : Profile) {n P : ℕ} (hn : 0 < n) (q B : ℕ)
    (a : Multi.Adversary n P (romReg Address)) :
    Multi.romWinWithin p q B p.limit a ≤ Multi.curve p n B P q :=
  multiRomAt_le address (fun _ hx _ hy ↦ address_inj hx hy) p hn q B a

theorem multiRom_closed (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (l : Multi.Policy) (k : Fin 4) {n P : ℕ} (hn : 0 < n) (hu : n ≤ Multi.users k)
    (q : ℕ) (a : Multi.Adversary n P (romReg D)) :
    Multi.romAtWithin enc p q (Multi.cap p n l) p.limit a ≤ min 1
      ((↑(Multi.c1 p l k * P * q^2) : ℝ≥0∞) / 2^160 +
       ↑(3 * P * q * Stopped.limit p) / 2^160 + (2^(Multi.floorBits p l k))⁻¹) :=
  (multiRomAt_le enc hi p hn q _ a).trans (Multi.curve_closed p l k hn hu)

theorem multiRom_grid (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (l : Multi.Policy) (k : Fin 4) (i j : Fin 7) {n P q : ℕ}
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hp : P ≤ Parallel.width j) (hq : q ≤ Multi.tableDepth i)
    (a : Multi.Adversary n P (romReg D)) :
    Multi.romAtWithin enc p q (Multi.cap p n l) p.limit a ≤ Multi.upper p l k i j :=
  (multiRomAt_le enc hi p hn q _ a).trans (Multi.curve_grid p l k i j hn hu hp hq)

theorem multiRom_work_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (l : Multi.Policy) (k : Fin 4) (i : Fin 7) {n P q : ℕ}
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hq : q ≤ Multi.tableDepth i)
    (hw : P*q ≤ Multi.work p l k i) (a : Multi.Adversary n P (romReg D)) :
    Multi.romAtWithin enc p q (Multi.cap p n l) p.limit a ≤ 2⁻¹ :=
  (multiRomAt_le enc hi p hn q _ a).trans (Multi.curve_work_half p l k i hn hu hq hw)

theorem multiRom_depth40_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (l : Multi.Policy) {n P q : ℕ} (hn : 0 < n) (hu : n ≤ 2^40)
    (hq : q ≤ 2^40) (hw : P*q ≤ Multi.depth40Work p l)
    (a : Multi.Adversary n P (romReg D)) :
    Multi.romAtWithin enc p q (Multi.cap p n l) p.limit a ≤ 2⁻¹ :=
  (multiRomAt_le enc hi p hn q _ a).trans (Multi.curve_depth40_half p l hn hu hq hw)

/-! ## Coherent per-slot choices -/

theorem multiRomChoiceAt_le (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) {n P : ℕ} (hn : 0 < n) (q B : ℕ) (a : Multi.Adversary n P (Parallel.choiceReg D)) :
    Multi.romChoiceAtWithin enc p q B p.limit a ≤ Multi.curve p n B P q :=
  qromMultiChoiceUnforgeability enc hi p hn B P q a

theorem multiRomChoiceAt_forecast (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) {n P : ℕ} (hn : 0 < n) (q B : ℕ) (a : Multi.Adversary n P (Parallel.choiceReg D)) :
    Multi.romChoiceAtWithin enc p q B p.limit a ≤
      min 1 (Multi.rawAt p n B P q (Multi.forecastPrice p n B)) := by
  rw [Multi.romChoiceAtWithin_eq_stop]
  exact Multi.choice_forecast enc hi p hn (Multi.bounded_stop q B p.limit a)

theorem multiRomChoiceWin_le (p : Profile) {n P : ℕ} (hn : 0 < n) (q B : ℕ)
    (a : Multi.Adversary n P (Parallel.choiceReg Address)) :
    Multi.romChoiceWinWithin p q B p.limit a ≤ Multi.curve p n B P q :=
  multiRomChoiceAt_le address (fun _ hx _ hy ↦ address_inj hx hy) p hn q B a

theorem multiRomChoice_closed (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (l : Multi.Policy) (k : Fin 4) {n P : ℕ} (hn : 0 < n) (hu : n ≤ Multi.users k)
    (q : ℕ) (a : Multi.Adversary n P (Parallel.choiceReg D)) :
    Multi.romChoiceAtWithin enc p q (Multi.cap p n l) p.limit a ≤ min 1
      ((↑(Multi.c1 p l k * P * q^2) : ℝ≥0∞) / 2^160 +
       ↑(3 * P * q * Stopped.limit p) / 2^160 + (2^(Multi.floorBits p l k))⁻¹) :=
  (multiRomChoiceAt_le enc hi p hn q _ a).trans (Multi.curve_closed p l k hn hu)

theorem multiRomChoice_grid (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (l : Multi.Policy) (k : Fin 4) (i j : Fin 7) {n P q : ℕ}
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hp : P ≤ Parallel.width j) (hq : q ≤ Multi.tableDepth i)
    (a : Multi.Adversary n P (Parallel.choiceReg D)) :
    Multi.romChoiceAtWithin enc p q (Multi.cap p n l) p.limit a ≤ Multi.upper p l k i j :=
  (multiRomChoiceAt_le enc hi p hn q _ a).trans (Multi.curve_grid p l k i j hn hu hp hq)

theorem multiRomChoice_work_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (l : Multi.Policy) (k : Fin 4) (i : Fin 7) {n P q : ℕ}
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hq : q ≤ Multi.tableDepth i)
    (hw : P*q ≤ Multi.work p l k i) (a : Multi.Adversary n P (Parallel.choiceReg D)) :
    Multi.romChoiceAtWithin enc p q (Multi.cap p n l) p.limit a ≤ 2⁻¹ :=
  (multiRomChoiceAt_le enc hi p hn q _ a).trans (Multi.curve_work_half p l k i hn hu hq hw)

theorem multiRomChoice_depth40_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 842})
    (p : Profile) (l : Multi.Policy) {n P q : ℕ} (hn : 0 < n) (hu : n ≤ 2^40)
    (hq : q ≤ 2^40) (hw : P*q ≤ Multi.depth40Work p l)
    (a : Multi.Adversary n P (Parallel.choiceReg D)) :
    Multi.romChoiceAtWithin enc p q (Multi.cap p n l) p.limit a ≤ 2⁻¹ :=
  (multiRomChoiceAt_le enc hi p hn q _ a).trans (Multi.curve_depth40_half p l hn hu hq hw)

/-- Exact last width at half success for the unclipped certified curve. -/
theorem multiWidth_boundary (p : Profile) (l : Multi.Policy) (k : Fin 4) (i : Fin 7) :
    let n := Multi.users k
    let B := Multi.cap p n l
    let w := Multi.lastWidth p l k i
    Multi.raw p n B w (Multi.tableDepth i) ≤ 2⁻¹ ∧
      2⁻¹ < Multi.raw p n B (w+1) (Multi.tableDepth i) :=
  Multi.width_boundary p l k i

/-! ## The largest population tier, with either port convention -/

private theorem both {p : Profile} {n P q B : ℕ} (hn : 0 < n) {b : ℝ≥0∞}
    (h : Multi.curve p n B P q ≤ b) : Multi.QromSecure p n P q B p.limit b := by
  intro D _ _ enc hi
  exact ⟨fun a ↦ (multiRomAt_le enc hi p hn q B a).trans h,
    fun a ↦ (multiRomChoiceAt_le enc hi p hn q B a).trans h⟩

/-- The linear numerator in the two profile-specific closed forms. -/
noncomputable def multiScanTerm (P q : ℕ) : Profile → ℝ≥0∞
  | .standard => 3 * (P : ℝ≥0∞) * q * 2^20
  | .automated => 3 * (P : ℝ≥0∞) * q

theorem multiQromBounds (p : Profile) (l : Multi.Policy) {n : ℕ} (hn : 0 < n) (hu : n ≤ 2^40)
    (P q : ℕ) :
    Multi.QromSecure p n P q (Multi.cap p n l) p.limit
      ((Multi.c1 p l 3 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + multiScanTerm P q p) / 2^160 +
        1 / 2^(Multi.floorBits p l 3)) ∧
    (q ≤ 2^40 → P*q ≤ Multi.depth40Work p l →
      Multi.QromSecure p n P q (Multi.cap p n l) p.limit (1 / 2)) := by
  constructor
  · apply both hn
    have scan : multiScanTerm P q p = 3 * (P : ℝ≥0∞) * q * Stopped.limit p := by
      cases p
      · simp only [multiScanTerm, Stopped.limit, Nat.cast_pow, Nat.cast_ofNat]
      · simp only [multiScanTerm, Stopped.limit, Nat.cast_one, mul_one]
    rw [scan, ENNReal.add_div, one_div]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
      (Multi.curve_closed p l 3 (P := P) (q := q) hn hu).trans (min_le_right ..)
  · intro hq hw
    apply both hn
    rw [one_div]
    exact Multi.curve_depth40_half p l hn hu hq hw

end leanSphincs.QuantumEstimates
