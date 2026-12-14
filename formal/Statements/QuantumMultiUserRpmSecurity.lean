module

public import Proof.Qrpm.Multi.Security
public import Proof.Qrpm.Multi.Closed
public import Proof.Qrpm.Multi.Tables.Work
public import Proof.Qrpm.Multi.Tables.Grid

@[expose] public section

/-!
# Multi-user parallel-depth strong unforgeability in the quantum permutation model

One permutation is shared by all users and both directions. The total signing cap `B` is
simultaneous with each user's profile limit. A coherent direction choice in each slot uses
twice the width in the bound and does not increase depth. Work counts logical slots.
-/

namespace leanSphincs

open QuantumGame QuantumBridge Spec Model
open scoped ENNReal

variable {n B P q : ℕ}

/-! ## One key, with both signing caps -/

theorem multiPermutationWin_one (p : Profile) (a : Multi.Adversary 1 P Parallel.Rpm) :
  Multi.permutationWin keccakStateEquiv p a =
    Parallel.permutationWin keccakStateEquiv p (Multi.toParallel a) :=
  Multi.permutationWin_one p a

theorem multiRpmChoiceWin_one (p : Profile) (a : Multi.Adversary 1 P Parallel.RpmC) :
  Multi.rpmChoiceWin p a = Parallel.rpmChoiceWin p (Multi.toParallel a) :=
  Multi.rpmChoiceWin_one p a

theorem multiQrpmSecure_one (p : Profile) (P B : ℕ) (b : ℕ → ℝ≥0∞) :
  Multi.Secure 1 P Parallel.Rpm (uniform (Multi.PermWorld 1)) (Multi.permutations P)
    (Multi.permHonest p) B p.limit b ↔
  Parallel.Secure P Parallel.Rpm (uniform PermWorld) (Parallel.permutations P)
    (permHonest p) (min B p.limit) b :=
  Multi.rpmSecure_one p P B b

theorem multiQrpmChoiceSecure_one (p : Profile) (P B : ℕ) (b : ℕ → ℝ≥0∞) :
  Multi.Secure 1 P Parallel.RpmC (uniform (Multi.PermWorld 1)) (Multi.choicePermutations P)
    (Multi.permHonest p) B p.limit b ↔
  Parallel.Secure P Parallel.RpmC (uniform PermWorld) (Parallel.choicePermutations P)
    (permHonest p) (min B p.limit) b :=
  Multi.rpmChoiceSecure_one p P B b

theorem multiPermutationWin_one_one (p : Profile) (a : Multi.Adversary 1 1 Parallel.Rpm) :
  Multi.permutationWin keccakStateEquiv p a =
    QuantumGame.permutationWin keccakStateEquiv p (Parallel.toScalar (Multi.toParallel a)) :=
  (Multi.permutationWin_one p a).trans (Parallel.permutationWin_one p _)

theorem multiRpmChoiceWin_one_one (p : Profile) (a : Multi.Adversary 1 1 Parallel.RpmC) :
  Multi.rpmChoiceWin p a = Choice.rpmChoiceWin p (Parallel.toScalar (Multi.toParallel a)) :=
  (Multi.rpmChoiceWin_one p a).trans (Parallel.rpmChoiceWin_one p _)

theorem multiQrpmSecure_one_one (p : Profile) (B : ℕ) (b : ℕ → ℝ≥0∞) :
  Multi.Secure 1 1 Parallel.Rpm (uniform (Multi.PermWorld 1)) (Multi.permutations 1)
    (Multi.permHonest p) B p.limit b ↔
  QuantumGame.Secure (uniform PermWorld) quantumPermutation (permHonest p) (min B p.limit) b :=
  Multi.rpmSecure_one_one p B b

theorem multiQrpmChoiceSecure_one_one (p : Profile) (B : ℕ) (b : ℕ → ℝ≥0∞) :
  Multi.Secure 1 1 Parallel.RpmC (uniform (Multi.PermWorld 1)) (Multi.choicePermutations 1)
    (Multi.permHonest p) B p.limit b ↔
  QuantumGame.Secure (uniform PermWorld)
    (fun w ↦ unitaryOracle (Choice.choiceAct (Choice.rpmSplit (X × Z)) (rpmAction w.1))) (permHonest p) (min B p.limit) b :=
  Multi.rpmChoiceSecure_one_one p B b

/-! ## Arbitrary total cap and parallel width -/

theorem qrpmMultiUnforgeability (p : Profile) (n B P : ℕ) :
  Multi.Secure n P Parallel.Rpm (uniform (Multi.PermWorld n)) (Multi.permutations P)
    (Multi.permHonest p) B p.limit (Multi.Qrpm.curve p n B P) :=
  Multi.Qrpm.secure p n B P

theorem qrpmMultiUnforgeabilityStandard (n B P : ℕ) :
  Multi.Secure n P Parallel.Rpm (uniform (Multi.PermWorld n)) (Multi.permutations P)
    (Multi.permHonest .standard) B 340_000 (Multi.Qrpm.curve .standard n B P) :=
  qrpmMultiUnforgeability .standard n B P

theorem qrpmMultiUnforgeabilityAutomated (n B P : ℕ) :
  Multi.Secure n P Parallel.Rpm (uniform (Multi.PermWorld n)) (Multi.permutations P)
    (Multi.permHonest .automated) B 32_610_000 (Multi.Qrpm.curve .automated n B P) :=
  qrpmMultiUnforgeability .automated n B P

theorem qrpmMultiChoiceUnforgeability (p : Profile) (n B P : ℕ) :
  Multi.Secure n P Parallel.RpmC (uniform (Multi.PermWorld n)) (Multi.choicePermutations P)
    (Multi.permHonest p) B p.limit (Multi.Qrpm.curve p n B (2 * P)) :=
  Multi.rpmSecure_widen p (qrpmMultiUnforgeability p n B (2 * P))

theorem qrpmMultiChoiceUnforgeabilityStandard (n B P : ℕ) :
  Multi.Secure n P Parallel.RpmC (uniform (Multi.PermWorld n)) (Multi.choicePermutations P)
    (Multi.permHonest .standard) B 340_000 (Multi.Qrpm.curve .standard n B (2 * P)) :=
  qrpmMultiChoiceUnforgeability .standard n B P

theorem qrpmMultiChoiceUnforgeabilityAutomated (n B P : ℕ) :
  Multi.Secure n P Parallel.RpmC (uniform (Multi.PermWorld n)) (Multi.choicePermutations P)
    (Multi.permHonest .automated) B 32_610_000 (Multi.Qrpm.curve .automated n B (2 * P)) :=
  qrpmMultiChoiceUnforgeability .automated n B P

theorem multiRpmWin_eq (p : Profile) (a : Multi.Adversary n P Parallel.Rpm) :
  Multi.rpmWin p a = Multi.permutationWin keccakStateEquiv p a :=
  Multi.rpmWin_eq p a

theorem multiRpmWin_le (p : Profile) {a : Multi.Adversary n P Parallel.Rpm}
    (ha : Multi.Bounded a q B p.limit) : Multi.rpmWin p a ≤ Multi.Qrpm.curve p n B P q :=
  qrpmMultiUnforgeability p n B P q a ha

theorem multiPermutationWin_le (p : Profile) {a : Multi.Adversary n P Parallel.Rpm}
    (ha : Multi.Bounded a q B p.limit) :
  Multi.permutationWin keccakStateEquiv p a ≤ Multi.Qrpm.curve p n B P q :=
  (multiRpmWin_eq p a).symm.trans_le (multiRpmWin_le p ha)

theorem multiRpmChoiceWin_le (p : Profile) {a : Multi.Adversary n P Parallel.RpmC}
    (ha : Multi.Bounded a q B p.limit) : Multi.rpmChoiceWin p a ≤ Multi.Qrpm.curve p n B (2 * P) q :=
  qrpmMultiChoiceUnforgeability p n B P q a ha

theorem multiPermutationWin_forecast (p : Profile) {a : Multi.Adversary n P Parallel.Rpm}
    (ha : Multi.Bounded a q B p.limit) : Multi.permutationWin keccakStateEquiv p a ≤
  min 1 (Multi.Qrpm.rawAt p n B P q (Multi.forecastPrice p n B)) :=
  (multiRpmWin_eq p a).symm.trans_le (Multi.Qrpm.secure_forecast p n B P q a ha)

theorem multiRpmChoiceWin_forecast (p : Profile) {a : Multi.Adversary n P Parallel.RpmC}
    (ha : Multi.Bounded a q B p.limit) : Multi.rpmChoiceWin p a ≤
  min 1 (Multi.Qrpm.rawAt p n B (2 * P) q (Multi.forecastPrice p n B)) :=
  Multi.rpmSecure_widen p (Multi.Qrpm.secure_forecast p n B (2 * P)) q a ha

/-! ## Direction vectors -/

theorem multiPermutationWin_closed (p : Profile) (l : Multi.Policy) (k : Fin 4)
    (hn : 0 < n) (hu : n ≤ Multi.users k) {a : Multi.Adversary n P Parallel.Rpm}
    (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) :
  Multi.permutationWin keccakStateEquiv p a ≤ min 1 ((↑(Multi.Qrpm.c1 p l k .direct * P * q^2) : ℝ≥0∞) / 2^144 +
    ↑(1587 * P * q * Stopped.limit p) / 2^144 + (2^(Multi.Qrpm.floorBits k))⁻¹) :=
  (multiPermutationWin_le p ha).trans
    (Multi.Qrpm.curve_closed p l k .direct hn hu)

theorem multiPermutationWin_grid (p : Profile) (l : Multi.Policy) (k : Fin 4) (i : Fin 6) (j : Fin 7)
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hp : P ≤ Parallel.width j)
    (hq : q ≤ Parallel.depth i) {a : Multi.Adversary n P Parallel.Rpm}
    (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) : Multi.permutationWin keccakStateEquiv p a ≤ Multi.Qrpm.upper p l k .direct i j :=
  (multiPermutationWin_le p ha).trans
    (Multi.Qrpm.curve_grid p l k .direct i j hn hu hp hq)

theorem multiPermutationWin_work_half (p : Profile) (l : Multi.Policy) (k : Fin 4) (i : Fin 6)
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hq : q ≤ Parallel.depth i)
    (hw : P*q ≤ Multi.Qrpm.work p l k .direct i) {a : Multi.Adversary n P Parallel.Rpm}
    (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) : Multi.permutationWin keccakStateEquiv p a ≤ 2⁻¹ :=
  (multiPermutationWin_le p ha).trans
    (Multi.Qrpm.curve_work_half p l k .direct i hn hu hq hw)

theorem multiPermutationWin_depth40_half (p : Profile) (l : Multi.Policy)
    (hn : 0 < n) (hu : n ≤ 2^40) (hq : q ≤ 2^40)
    (hw : P*q ≤ if l = .shared then 2^92 else 2^78) {a : Multi.Adversary n P Parallel.Rpm}
    (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) : Multi.permutationWin keccakStateEquiv p a ≤ 2⁻¹ :=
  (multiPermutationWin_le p ha).trans
    (Multi.Qrpm.curve_depth40_half_direct p l hn hu hq hw)

/-! ## Coherent directions -/

theorem multiRpmChoiceWin_closed (p : Profile) (l : Multi.Policy) (k : Fin 4)
    (hn : 0 < n) (hu : n ≤ Multi.users k) {a : Multi.Adversary n P Parallel.RpmC}
    (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) :
  Multi.rpmChoiceWin p a ≤ min 1 ((↑(Multi.Qrpm.c1 p l k .coherent * P * q^2) : ℝ≥0∞) / 2^144 +
    ↑(3174 * P * q * Stopped.limit p) / 2^144 + (2^(Multi.Qrpm.floorBits k))⁻¹) :=
  (multiRpmChoiceWin_le p ha).trans
    (Multi.Qrpm.curve_closed p l k .coherent hn hu)

theorem multiRpmChoiceWin_grid (p : Profile) (l : Multi.Policy) (k : Fin 4) (i : Fin 6) (j : Fin 7)
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hp : P ≤ Parallel.width j)
    (hq : q ≤ Parallel.depth i) {a : Multi.Adversary n P Parallel.RpmC}
    (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) : Multi.rpmChoiceWin p a ≤ Multi.Qrpm.upper p l k .coherent i j :=
  (multiRpmChoiceWin_le p ha).trans
    (Multi.Qrpm.curve_grid p l k .coherent i j hn hu hp hq)

theorem multiRpmChoiceWin_work_half (p : Profile) (l : Multi.Policy) (k : Fin 4) (i : Fin 6)
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hq : q ≤ Parallel.depth i)
    (hw : P*q ≤ Multi.Qrpm.work p l k .coherent i) {a : Multi.Adversary n P Parallel.RpmC}
    (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) : Multi.rpmChoiceWin p a ≤ 2⁻¹ :=
  (multiRpmChoiceWin_le p ha).trans
    (Multi.Qrpm.curve_work_half p l k .coherent i hn hu hq hw)

theorem multiRpmChoiceWin_depth40_half (p : Profile) (l : Multi.Policy)
    (hn : 0 < n) (hu : n ≤ 2^40) (hq : q ≤ 2^40)
    (hw : P*q ≤ if l = .shared then 2^91 else 2^77) {a : Multi.Adversary n P Parallel.RpmC}
    (ha : Multi.Bounded a q (Multi.cap p n l) p.limit) : Multi.rpmChoiceWin p a ≤ 2⁻¹ :=
  (multiRpmChoiceWin_le p ha).trans
    (Multi.Qrpm.curve_depth40_half_coherent p l hn hu hq hw)

/-- The boundary is for the certified curve, not a lower bound on attack success. -/
theorem multiRpmWidth_boundary (p : Profile) (l : Multi.Policy) (k : Fin 4)
    (mode : Multi.Qrpm.Mode) (i : Fin 6) :
  let n := Multi.users k
  let z := Multi.Qrpm.lastWidth p l k mode i
  let f := fun P => Multi.Qrpm.curve p n (Multi.cap p n l) (Parallel.Qrpm.slots mode P) (Parallel.depth i)
  f z ≤ 2⁻¹ ∧ 2⁻¹ < f (z+1) :=
  Multi.Qrpm.width_boundary p l k mode i

end leanSphincs
