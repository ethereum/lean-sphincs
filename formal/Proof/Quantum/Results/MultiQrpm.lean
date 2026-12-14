module

public import Proof.Qrpm.Multi.One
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

namespace leanSphincs.QuantumEstimates

open QuantumGame QuantumBridge Spec Model
open scoped ENNReal

variable {n B P q : ℕ}

/-! ## One key, with both signing caps -/

theorem multiPermutationWin_one (p : Profile) (q B s : ℕ)
    (a : Multi.Adversary 1 P Parallel.Rpm) :
    Multi.permutationWinWithin keccakStateEquiv p q B s a =
      Parallel.permutationWinWithin keccakStateEquiv p q (min B s) (Multi.toParallel a) :=
  Multi.permutationWinWithin_one p q B s a

theorem multiRpmChoiceWin_one (p : Profile) (q B s : ℕ)
    (a : Multi.Adversary 1 P Parallel.CoherentPermutationPorts) :
    Multi.rpmChoiceWinWithin p q B s a =
      Parallel.rpmChoiceWinWithin p q (min B s) (Multi.toParallel a) :=
  Multi.rpmChoiceWinWithin_one p q B s a

theorem multiQrpmSecure_one (p : Profile) (P B : ℕ) (b : ℕ → ℝ≥0∞) :
  Multi.Secure 1 P Parallel.Rpm (uniform (Multi.PermWorld 1)) (Multi.permutations P)
    (Multi.permHonest p) B p.limit b ↔
  Parallel.Secure P Parallel.Rpm (uniform PermWorld) (Parallel.permutations P)
    (permHonest p) (min B p.limit) b :=
  Multi.rpmSecure_one p P B p.limit b

theorem multiQrpmChoiceSecure_one (p : Profile) (P B : ℕ) (b : ℕ → ℝ≥0∞) :
  Multi.Secure 1 P Parallel.CoherentPermutationPorts (uniform (Multi.PermWorld 1)) (Multi.choicePermutations P)
    (Multi.permHonest p) B p.limit b ↔
  Parallel.Secure P Parallel.CoherentPermutationPorts (uniform PermWorld) (Parallel.choicePermutations P)
    (permHonest p) (min B p.limit) b :=
  Multi.rpmChoiceSecure_one p P B p.limit b

theorem multiPermutationWin_one_one (p : Profile) (q B s : ℕ)
    (a : Multi.Adversary 1 1 Parallel.Rpm) :
    Multi.permutationWinWithin keccakStateEquiv p q B s a =
      QuantumGame.permutationWinWithin keccakStateEquiv p q (min B s) (Parallel.toScalar (Multi.toParallel a)) :=
  Multi.permutationWinWithin_one_one p q B s a

theorem multiRpmChoiceWin_one_one (p : Profile) (q B s : ℕ)
    (a : Multi.Adversary 1 1 Parallel.CoherentPermutationPorts) :
    Multi.rpmChoiceWinWithin p q B s a =
      Choice.rpmChoiceWinWithin p q (min B s) (Parallel.toScalar (Multi.toParallel a)) :=
  Multi.rpmChoiceWinWithin_one_one p q B s a

theorem multiQrpmSecure_one_one (p : Profile) (B : ℕ) (b : ℕ → ℝ≥0∞) :
  Multi.Secure 1 1 Parallel.Rpm (uniform (Multi.PermWorld 1)) (Multi.permutations 1)
    (Multi.permHonest p) B p.limit b ↔
  QuantumGame.Secure (uniform PermWorld) quantumPermutation (permHonest p) (min B p.limit) b :=
  Multi.rpmSecure_one_one p B p.limit b

theorem multiQrpmChoiceSecure_one_one (p : Profile) (B : ℕ) (b : ℕ → ℝ≥0∞) :
  Multi.Secure 1 1 Parallel.CoherentPermutationPorts (uniform (Multi.PermWorld 1)) (Multi.choicePermutations 1)
    (Multi.permHonest p) B p.limit b ↔
  QuantumGame.Secure (uniform PermWorld)
    (fun w ↦ unitaryOracle (Choice.choiceAct (Choice.rpmSplit (X × Z)) (rpmAction w.1))) (permHonest p) (min B p.limit) b :=
  Multi.rpmChoiceSecure_one_one p B p.limit b

/-! ## Arbitrary total cap and parallel width -/

theorem qrpmMultiUnforgeability (p : Profile) (n B P : ℕ) :
  Multi.Secure n P Parallel.Rpm (uniform (Multi.PermWorld n)) (Multi.permutations P)
    (Multi.permHonest p) B p.limit (Multi.Qrpm.curve p n B P) :=
  Multi.Qrpm.secure p n B P

theorem qrpmMultiUnforgeabilityStandard (n B P : ℕ) :
  Multi.Secure n P Parallel.Rpm (uniform (Multi.PermWorld n)) (Multi.permutations P)
    (Multi.permHonest .standard) B 130_687 (Multi.Qrpm.curve .standard n B P) :=
  qrpmMultiUnforgeability .standard n B P

theorem qrpmMultiUnforgeabilityAutomated (n B P : ℕ) :
  Multi.Secure n P Parallel.Rpm (uniform (Multi.PermWorld n)) (Multi.permutations P)
    (Multi.permHonest .automated) B 33_981_680 (Multi.Qrpm.curve .automated n B P) :=
  qrpmMultiUnforgeability .automated n B P

theorem qrpmMultiChoiceUnforgeability (p : Profile) (n B P : ℕ) :
  Multi.Secure n P Parallel.CoherentPermutationPorts (uniform (Multi.PermWorld n)) (Multi.choicePermutations P)
    (Multi.permHonest p) B p.limit (Multi.Qrpm.curve p n B (2 * P)) :=
  Multi.rpmSecure_widen p (qrpmMultiUnforgeability p n B (2 * P))

theorem qrpmMultiChoiceUnforgeabilityStandard (n B P : ℕ) :
  Multi.Secure n P Parallel.CoherentPermutationPorts (uniform (Multi.PermWorld n)) (Multi.choicePermutations P)
    (Multi.permHonest .standard) B 130_687 (Multi.Qrpm.curve .standard n B (2 * P)) :=
  qrpmMultiChoiceUnforgeability .standard n B P

theorem qrpmMultiChoiceUnforgeabilityAutomated (n B P : ℕ) :
  Multi.Secure n P Parallel.CoherentPermutationPorts (uniform (Multi.PermWorld n)) (Multi.choicePermutations P)
    (Multi.permHonest .automated) B 33_981_680 (Multi.Qrpm.curve .automated n B (2 * P)) :=
  qrpmMultiChoiceUnforgeability .automated n B P

theorem multiRpmWin_eq (p : Profile) (q B s : ℕ) (a : Multi.Adversary n P Parallel.Rpm) :
    Multi.rpmWinWithin p q B s a = Multi.permutationWinWithin keccakStateEquiv p q B s a :=
  Multi.rpmWinWithin_eq p q B s a

theorem multiRpmWin_le (p : Profile) (q B : ℕ) (a : Multi.Adversary n P Parallel.Rpm) :
    Multi.rpmWinWithin p q B p.limit a ≤ Multi.Qrpm.curve p n B P q :=
  qrpmMultiUnforgeability p n B P q a

theorem multiPermutationWin_le (p : Profile) (q B : ℕ) (a : Multi.Adversary n P Parallel.Rpm) :
    Multi.permutationWinWithin keccakStateEquiv p q B p.limit a ≤ Multi.Qrpm.curve p n B P q :=
  (multiRpmWin_eq p q B p.limit a).symm.trans_le (multiRpmWin_le p q B a)

theorem multiRpmChoiceWin_le (p : Profile) (q B : ℕ)
    (a : Multi.Adversary n P Parallel.CoherentPermutationPorts) :
    Multi.rpmChoiceWinWithin p q B p.limit a ≤ Multi.Qrpm.curve p n B (2 * P) q :=
  qrpmMultiChoiceUnforgeability p n B P q a

theorem multiPermutationWin_forecast (p : Profile) (q B : ℕ) (a : Multi.Adversary n P Parallel.Rpm) :
    Multi.permutationWinWithin keccakStateEquiv p q B p.limit a ≤
      min 1 (Multi.Qrpm.rawAt p n B P q (Multi.forecastPrice p n B)) :=
  (multiRpmWin_eq p q B p.limit a).symm.trans_le (Multi.Qrpm.secure_forecast p n B P q a)

theorem multiRpmChoiceWin_forecast (p : Profile) (q B : ℕ)
    (a : Multi.Adversary n P Parallel.CoherentPermutationPorts) :
    Multi.rpmChoiceWinWithin p q B p.limit a ≤
      min 1 (Multi.Qrpm.rawAt p n B (2 * P) q (Multi.forecastPrice p n B)) :=
  Multi.rpmSecure_widen p (Multi.Qrpm.secure_forecast p n B (2 * P)) q a

/-! ## Direction vectors -/

theorem multiPermutationWin_closed (p : Profile) (l : Multi.Policy) (k : Fin 4)
    (hn : 0 < n) (hu : n ≤ Multi.users k) (q : ℕ) (a : Multi.Adversary n P Parallel.Rpm) :
    Multi.permutationWinWithin keccakStateEquiv p q (Multi.cap p n l) p.limit a ≤ min 1
      ((↑(Multi.Qrpm.c1 p l k .direct * P * q^2) : ℝ≥0∞) / 2^160 +
        ↑(Multi.Qrpm.c2 .direct * P * q * Stopped.limit p) / 2^160 + (2^(Multi.Qrpm.floorBits k))⁻¹) :=
  (multiPermutationWin_le p q _ a).trans (Multi.Qrpm.curve_closed p l k .direct (P := P) hn hu)

theorem multiPermutationWin_grid (p : Profile) (l : Multi.Policy) (k : Fin 4) (i j : Fin 7)
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hp : P ≤ Parallel.width j) (hq : q ≤ Multi.tableDepth i)
    (a : Multi.Adversary n P Parallel.Rpm) :
    Multi.permutationWinWithin keccakStateEquiv p q (Multi.cap p n l) p.limit a ≤ Multi.Qrpm.upper p l k .direct i j :=
  (multiPermutationWin_le p q _ a).trans (Multi.Qrpm.curve_grid p l k .direct i j hn hu hp hq)

theorem multiPermutationWin_work_half (p : Profile) (l : Multi.Policy) (k : Fin 4) (i : Fin 7)
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hq : q ≤ Multi.tableDepth i)
    (hw : P*q ≤ Multi.Qrpm.work p l k .direct i) (a : Multi.Adversary n P Parallel.Rpm) :
    Multi.permutationWinWithin keccakStateEquiv p q (Multi.cap p n l) p.limit a ≤ 2⁻¹ :=
  (multiPermutationWin_le p q _ a).trans (Multi.Qrpm.curve_work_half p l k .direct i hn hu hq hw)

theorem multiPermutationWin_depth40_half (p : Profile) (l : Multi.Policy)
    (hn : 0 < n) (hu : n ≤ 2^40) (hq : q ≤ 2^40)
    (hw : P*q ≤ 2^Multi.Qrpm.depth40Exp p l .direct) (a : Multi.Adversary n P Parallel.Rpm) :
    Multi.permutationWinWithin keccakStateEquiv p q (Multi.cap p n l) p.limit a ≤ 2⁻¹ :=
  (multiPermutationWin_le p q _ a).trans (Multi.Qrpm.curve_depth40_half_direct p l hn hu hq hw)

/-! ## Coherent direction choices -/

theorem multiRpmChoiceWin_closed (p : Profile) (l : Multi.Policy) (k : Fin 4)
    (hn : 0 < n) (hu : n ≤ Multi.users k) (q : ℕ) (a : Multi.Adversary n P Parallel.CoherentPermutationPorts) :
    Multi.rpmChoiceWinWithin p q (Multi.cap p n l) p.limit a ≤ min 1
      ((↑(Multi.Qrpm.c1 p l k .coherent * P * q^2) : ℝ≥0∞) / 2^160 +
        ↑(Multi.Qrpm.c2 .coherent * P * q * Stopped.limit p) / 2^160 + (2^(Multi.Qrpm.floorBits k))⁻¹) :=
  (multiRpmChoiceWin_le p q _ a).trans (Multi.Qrpm.curve_closed p l k .coherent (P := P) hn hu)

theorem multiRpmChoiceWin_grid (p : Profile) (l : Multi.Policy) (k : Fin 4) (i j : Fin 7)
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hp : P ≤ Parallel.width j) (hq : q ≤ Multi.tableDepth i)
    (a : Multi.Adversary n P Parallel.CoherentPermutationPorts) :
    Multi.rpmChoiceWinWithin p q (Multi.cap p n l) p.limit a ≤ Multi.Qrpm.upper p l k .coherent i j :=
  (multiRpmChoiceWin_le p q _ a).trans (Multi.Qrpm.curve_grid p l k .coherent i j hn hu hp hq)

theorem multiRpmChoiceWin_work_half (p : Profile) (l : Multi.Policy) (k : Fin 4) (i : Fin 7)
    (hn : 0 < n) (hu : n ≤ Multi.users k) (hq : q ≤ Multi.tableDepth i)
    (hw : P*q ≤ Multi.Qrpm.work p l k .coherent i) (a : Multi.Adversary n P Parallel.CoherentPermutationPorts) :
    Multi.rpmChoiceWinWithin p q (Multi.cap p n l) p.limit a ≤ 2⁻¹ :=
  (multiRpmChoiceWin_le p q _ a).trans (Multi.Qrpm.curve_work_half p l k .coherent i hn hu hq hw)

theorem multiRpmChoiceWin_depth40_half (p : Profile) (l : Multi.Policy)
    (hn : 0 < n) (hu : n ≤ 2^40) (hq : q ≤ 2^40)
    (hw : P*q ≤ 2^Multi.Qrpm.depth40Exp p l .coherent) (a : Multi.Adversary n P Parallel.CoherentPermutationPorts) :
    Multi.rpmChoiceWinWithin p q (Multi.cap p n l) p.limit a ≤ 2⁻¹ :=
  (multiRpmChoiceWin_le p q _ a).trans (Multi.Qrpm.curve_depth40_half_coherent p l hn hu hq hw)

/-- The boundary is for the certified curve, not a lower bound on attack success. -/
theorem multiRpmWidth_boundary (p : Profile) (l : Multi.Policy) (k : Fin 4)
    (mode : Multi.Qrpm.Mode) (i : Fin 7) :
  let n := Multi.users k
  let z := Multi.Qrpm.lastWidth p l k mode i
  let f := fun P => Multi.Qrpm.curve p n (Multi.cap p n l) (Parallel.Qrpm.slots mode P) (Multi.tableDepth i)
  f z ≤ 2⁻¹ ∧ 2⁻¹ < f (z+1) :=
  Multi.Qrpm.width_boundary p l k mode i

/-! ## Both bounds at the largest population tier -/

noncomputable def multiRpmScanTerm (mode : Multi.Qrpm.Mode) (P q : ℕ) : Profile → ℝ≥0∞
  | .standard => Multi.Qrpm.c2 mode * (P : ℝ≥0∞) * q * 2^20
  | .automated => Multi.Qrpm.c2 mode * (P : ℝ≥0∞) * q

private theorem largestTier (p : Profile) (l : Multi.Policy) (mode : Multi.Qrpm.Mode)
    (hn : 0 < n) (hu : n ≤ 2^40) (P q : ℕ) :
    Multi.Qrpm.curve p n (Multi.cap p n l) (Parallel.Qrpm.slots mode P) q ≤
      (Multi.Qrpm.c1 p l 3 mode * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + multiRpmScanTerm mode P q p) /
        2^160 + 1 / 2^12 := by
  have scan : multiRpmScanTerm mode P q p =
      Multi.Qrpm.c2 mode * (P : ℝ≥0∞) * q * Stopped.limit p := by
    cases p
    · simp only [multiRpmScanTerm, Stopped.limit, Nat.cast_pow, Nat.cast_ofNat]
    · simp only [multiRpmScanTerm, Stopped.limit, Nat.cast_one, mul_one]
  rw [scan, ENNReal.add_div, one_div]
  simpa only [Nat.cast_mul, Nat.cast_pow, show Multi.Qrpm.floorBits 3 = 12 from rfl] using
    (Multi.Qrpm.curve_closed p l 3 mode (P := P) (q := q) hn hu).trans (min_le_right ..)

theorem multiQrpmDirectBounds (p : Profile) (l : Multi.Policy) (hn : 0 < n) (hu : n ≤ 2^40)
    (P q : ℕ) :
    Multi.QrpmDirectSecure p n P q (Multi.cap p n l) p.limit
      ((Multi.Qrpm.c1 p l 3 .direct * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + multiRpmScanTerm .direct P q p) /
        2^160 + 1 / 2^12) ∧
    (q ≤ 2^40 → P*q ≤ 2^Multi.Qrpm.depth40Exp p l .direct →
      Multi.QrpmDirectSecure p n P q (Multi.cap p n l) p.limit (1 / 2)) := by
  refine ⟨fun a ↦ (multiRpmWin_le p q _ a).trans (largestTier p l .direct hn hu P q), ?_⟩
  intro hq hw a
  rw [one_div]
  exact (multiRpmWin_le p q _ a).trans (Multi.Qrpm.curve_depth40_half_direct p l hn hu hq hw)

theorem multiQrpmCoherentBounds (p : Profile) (l : Multi.Policy) (hn : 0 < n) (hu : n ≤ 2^40)
    (P q : ℕ) :
    Multi.QrpmCoherentSecure p n P q (Multi.cap p n l) p.limit
      ((Multi.Qrpm.c1 p l 3 .coherent * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + multiRpmScanTerm .coherent P q p) /
        2^160 + 1 / 2^12) ∧
    (q ≤ 2^40 → P*q ≤ 2^Multi.Qrpm.depth40Exp p l .coherent →
      Multi.QrpmCoherentSecure p n P q (Multi.cap p n l) p.limit (1 / 2)) := by
  refine ⟨fun a ↦ (multiRpmChoiceWin_le p q _ a).trans (largestTier p l .coherent hn hu P q), ?_⟩
  intro hq hw a
  rw [one_div]
  exact (multiRpmChoiceWin_le p q _ a).trans (Multi.Qrpm.curve_depth40_half_coherent p l hn hu hq hw)

end leanSphincs.QuantumEstimates
