module

public import Proof.Qrom.Multi.One
public import Proof.Qrom.Multi.Security
public import Proof.Qrom.Multi.Tables.Polynomial
public import Proof.Qrom.Multi.Tables.Work
public import Proof.Quantum.Multi.One

@[expose] public section

/-!
# Multi-user parallel-depth quantum strong unforgeability

The users share the same two random functions. Each signing attempt consumes one unit of
both the global cap `B` and the selected user's cap. One depth unit permits `P` simultaneous
queries. Coherent per-slot port choices and classical port vectors have the same bound.
-/

namespace leanSphincs

open QuantumGame QuantumBridge Spec
open _root_.Quantum (QReg QuantumRuntime)
open scoped ENNReal

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## One user -/

theorem multiSecure_one {I Ω : Type} {R : I → QReg} (P : ℕ) (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R)))
    (h : Ω → QuantumGame.Honest) (B s : ℕ) (f : ℕ → ℝ≥0∞) :
    Multi.Secure 1 P R μ O (fun w _ => h w) B s f ↔
      Parallel.Secure P R μ O h (min B s) f :=
  Multi.multiSecure_one P μ O h B s f

theorem multiSecure_one_one {I Ω : Type} {R : I → QReg} (μ : Distribution Ω)
    (A : Ω → QuantumGame.Action R) (h : Ω → QuantumGame.Honest)
    (B s : ℕ) (f : ℕ → ℝ≥0∞) :
    Multi.Secure 1 1 R μ (fun w => Parallel.oracle 1 (A w)) (fun w _ => h w) B s f ↔
      QuantumGame.Secure μ (fun w => unitaryOracle (A w)) h (min B s) f :=
  Multi.multiSecure_one_one μ A h B s f

theorem multiRomAt_one (enc : Bytes → D) (p : Profile) {P : ℕ}
    (a : Multi.Adversary 1 P (romReg D)) :
    Multi.romAt enc p a = Parallel.romAt enc p (Multi.toParallel a) :=
  Multi.multiRomAt_one enc p a

theorem multiRomChoiceAt_one (enc : Bytes → D) (p : Profile) {P : ℕ}
    (a : Multi.Adversary 1 P (Parallel.choiceReg D)) :
    Multi.romChoiceAt enc p a = Parallel.romChoiceAt enc p (Multi.toParallel a) :=
  Multi.multiRomChoiceAt_one enc p a

/-! ## Arbitrary total cap and the per-user profile limit -/

theorem qromMultiUnforgeability (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) (p : Profile) {n : ℕ} (hn : 0 < n) (B P : ℕ) :
    Multi.Secure n P (romReg D) (uniform (Multi.HashWorld n D))
      (Multi.hashes P) (Multi.hashHonest enc p) B p.limit (Multi.curve p n B P) :=
  Multi.direct_secure enc hi p hn B P

theorem qromMultiUnforgeabilityStandard (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) {n : ℕ} (hn : 0 < n) (B P : ℕ) :
    Multi.Secure n P (romReg D) (uniform (Multi.HashWorld n D))
      (Multi.hashes P) (Multi.hashHonest enc .standard) B 340_000 (Multi.curve .standard n B P) :=
  qromMultiUnforgeability enc hi .standard hn B P

theorem qromMultiUnforgeabilityAutomated (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) {n : ℕ} (hn : 0 < n) (B P : ℕ) :
    Multi.Secure n P (romReg D) (uniform (Multi.HashWorld n D))
      (Multi.hashes P) (Multi.hashHonest enc .automated) B 32_610_000 (Multi.curve .automated n B P) :=
  qromMultiUnforgeability enc hi .automated hn B P

theorem qromMultiChoiceUnforgeability (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) (p : Profile) {n : ℕ} (hn : 0 < n) (B P : ℕ) :
    Multi.Secure n P (Parallel.choiceReg D) (uniform (Multi.HashWorld n D))
      (Multi.choiceHashes P) (Multi.hashHonest enc p) B p.limit (Multi.curve p n B P) :=
  Multi.choice_secure enc hi p hn B P

theorem qromMultiChoiceUnforgeabilityStandard (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) {n : ℕ} (hn : 0 < n) (B P : ℕ) :
    Multi.Secure n P (Parallel.choiceReg D) (uniform (Multi.HashWorld n D))
      (Multi.choiceHashes P) (Multi.hashHonest enc .standard) B 340_000 (Multi.curve .standard n B P) :=
  qromMultiChoiceUnforgeability enc hi .standard hn B P

theorem qromMultiChoiceUnforgeabilityAutomated (enc : Bytes → D)
    (hi : Set.InjOn enc {m | m.length ≤ 688}) {n : ℕ} (hn : 0 < n) (B P : ℕ) :
    Multi.Secure n P (Parallel.choiceReg D) (uniform (Multi.HashWorld n D))
      (Multi.choiceHashes P) (Multi.hashHonest enc .automated) B 32_610_000 (Multi.curve .automated n B P) :=
  qromMultiChoiceUnforgeability enc hi .automated hn B P

/-! ## Direct port vectors -/

theorem multiRomAt_le (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) {n B P q : ℕ} (hn : 0 < n) {a : Multi.Adversary n P (romReg D)}
    (ha : Multi.Bounded a q B p.limit) : Multi.romAt enc p a ≤ Multi.curve p n B P q :=
  qromMultiUnforgeability enc hi p hn B P q a ha

theorem multiRomAt_forecast (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) {n B P q : ℕ} (hn : 0 < n) {a : Multi.Adversary n P (romReg D)}
    (ha : Multi.Bounded a q B p.limit) :
    Multi.romAt enc p a ≤ min 1 (Multi.rawAt p n B P q (Multi.forecastPrice p n B)) :=
  Multi.direct_forecast enc hi p hn ha

theorem multiRomWin_le (p : Profile) {n B P q : ℕ} (hn : 0 < n)
    {a : Multi.Adversary n P (romReg Address)} (ha : Multi.Bounded a q B p.limit) :
    Multi.romWin p a ≤ Multi.curve p n B P q :=
  multiRomAt_le address (fun _ hx _ hy ↦ address_inj hx hy) p hn ha

theorem multiRom_closed (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) (l : Multi.Policy) (k : Fin 4) {n P q : ℕ}
    (hn : 0 < n) (hu : n ≤ Multi.users k) {a : Multi.Adversary n P (romReg D)}
    (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) :
    Multi.romAt enc p a ≤ min 1
      ((↑(Multi.c1 p l k * P * q^2) : ℝ≥0∞) / 2^144 +
       ↑(3 * P * q * Stopped.limit p) / 2^144 + (2^(Multi.floorBits p l k))⁻¹) :=
  (multiRomAt_le enc hi p hn ha).trans
    (Multi.curve_closed p l k hn hu)

theorem multiRom_grid (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) (l : Multi.Policy) (k : Fin 4) (i : Fin 6) (j : Fin 7) {n P q : ℕ}
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hp : P ≤ Parallel.width j) (hq : q ≤ Parallel.depth i)
    {a : Multi.Adversary n P (romReg D)} (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) :
    Multi.romAt enc p a ≤ Multi.upper p l k i j :=
  (multiRomAt_le enc hi p hn ha).trans
    (Multi.curve_grid p l k i j hn hu hp hq)

theorem multiRom_work_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) (l : Multi.Policy) (k : Fin 4) (i : Fin 6) {n P q : ℕ}
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hq : q ≤ Parallel.depth i)
    (hw : P*q ≤ Multi.work p l k i) {a : Multi.Adversary n P (romReg D)}
    (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) : Multi.romAt enc p a ≤ 2⁻¹ :=
  (multiRomAt_le enc hi p hn ha).trans
    (Multi.curve_work_half p l k i hn hu hq hw)

theorem multiRom_depth40_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) (l : Multi.Policy) {n P q : ℕ} (hn : 0 < n) (hu : n ≤ 2^40)
    (hq : q ≤ 2^40) (hw : P*q ≤ if l = .shared then 2^97 else 2^83)
    {a : Multi.Adversary n P (romReg D)} (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) :
    Multi.romAt enc p a ≤ 2⁻¹ :=
  (multiRomAt_le enc hi p hn ha).trans
    (Multi.curve_depth40_half p l hn hu hq hw)

/-! ## Coherent per-slot choices -/

theorem multiRomChoiceAt_le (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) {n B P q : ℕ} (hn : 0 < n) {a : Multi.Adversary n P (Parallel.choiceReg D)}
    (ha : Multi.Bounded a q B p.limit) : Multi.romChoiceAt enc p a ≤ Multi.curve p n B P q :=
  qromMultiChoiceUnforgeability enc hi p hn B P q a ha

theorem multiRomChoiceAt_forecast (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) {n B P q : ℕ} (hn : 0 < n) {a : Multi.Adversary n P (Parallel.choiceReg D)}
    (ha : Multi.Bounded a q B p.limit) :
    Multi.romChoiceAt enc p a ≤ min 1 (Multi.rawAt p n B P q (Multi.forecastPrice p n B)) :=
  Multi.choice_forecast enc hi p hn ha

theorem multiRomChoiceWin_le (p : Profile) {n B P q : ℕ} (hn : 0 < n)
    {a : Multi.Adversary n P (Parallel.choiceReg Address)} (ha : Multi.Bounded a q B p.limit) :
    Multi.romChoiceWin p a ≤ Multi.curve p n B P q :=
  multiRomChoiceAt_le address (fun _ hx _ hy ↦ address_inj hx hy) p hn ha

theorem multiRomChoice_closed (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) (l : Multi.Policy) (k : Fin 4) {n P q : ℕ}
    (hn : 0 < n) (hu : n ≤ Multi.users k) {a : Multi.Adversary n P (Parallel.choiceReg D)}
    (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) :
    Multi.romChoiceAt enc p a ≤ min 1
      ((↑(Multi.c1 p l k * P * q^2) : ℝ≥0∞) / 2^144 +
       ↑(3 * P * q * Stopped.limit p) / 2^144 + (2^(Multi.floorBits p l k))⁻¹) :=
  (multiRomChoiceAt_le enc hi p hn ha).trans
    (Multi.curve_closed p l k hn hu)

theorem multiRomChoice_grid (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) (l : Multi.Policy) (k : Fin 4) (i : Fin 6) (j : Fin 7) {n P q : ℕ}
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hp : P ≤ Parallel.width j) (hq : q ≤ Parallel.depth i)
    {a : Multi.Adversary n P (Parallel.choiceReg D)} (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) :
    Multi.romChoiceAt enc p a ≤ Multi.upper p l k i j :=
  (multiRomChoiceAt_le enc hi p hn ha).trans
    (Multi.curve_grid p l k i j hn hu hp hq)

theorem multiRomChoice_work_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) (l : Multi.Policy) (k : Fin 4) (i : Fin 6) {n P q : ℕ}
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hq : q ≤ Parallel.depth i)
    (hw : P*q ≤ Multi.work p l k i) {a : Multi.Adversary n P (Parallel.choiceReg D)}
    (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) : Multi.romChoiceAt enc p a ≤ 2⁻¹ :=
  (multiRomChoiceAt_le enc hi p hn ha).trans
    (Multi.curve_work_half p l k i hn hu hq hw)

theorem multiRomChoice_depth40_half (enc : Bytes → D) (hi : Set.InjOn enc {m | m.length ≤ 688})
    (p : Profile) (l : Multi.Policy) {n P q : ℕ} (hn : 0 < n) (hu : n ≤ 2^40)
    (hq : q ≤ 2^40) (hw : P*q ≤ if l = .shared then 2^97 else 2^83)
    {a : Multi.Adversary n P (Parallel.choiceReg D)} (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) :
    Multi.romChoiceAt enc p a ≤ 2⁻¹ :=
  (multiRomChoiceAt_le enc hi p hn ha).trans
    (Multi.curve_depth40_half p l hn hu hq hw)

/-- Exact last width at half success for the unclipped certified curve. -/
theorem multiWidth_boundary (p : Profile) (l : Multi.Policy) (k : Fin 4) (i : Fin 6) :
    let n := Multi.users k
    let B := Multi.cap p n l
    let w := Multi.lastWidth p l k i
    Multi.raw p n B w (Parallel.depth i) ≤ 2⁻¹ ∧
      2⁻¹ < Multi.raw p n B (w+1) (Parallel.depth i) :=
  Multi.width_boundary p l k i

end leanSphincs
