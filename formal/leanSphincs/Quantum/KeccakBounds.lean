module

public import leanSphincs.Quantum.KeccakSponge
public import leanSphincs.Quantum.CapacityEvents
public import leanSphincs.Quantum.PermutationGoodness
public import leanSphincs.Quantum.SpongeEvent

@[expose] public section

/-!
# The capacity bounds at Keccak sizes, for 144-bit hash values

Slice S1 of `quantum-security/qrpm-design.md` (the Keccak view at 144 bits), the numeric part.
The toolkit's capacity events (`Quantum/CapacityEvents.lean`, §3.5 of the design note) are
bounded for any sponge `Rate × Capacity` in terms of `|Rate|`, `|Capacity|`, the goodness bound
of the permutation and the size of the fibers of the output map. This file instantiates them at
Keccak's sizes, `|RateBits| = 2^1088` and `|CapacityBits| = 2^512` (`Quantum/SpongeState.lean`),
for the hash value `rateDigest` of `Quantum/KeccakSponge.lean` (the first `digestBits = 144` rate
bits, `2^944` rates per value):

* `prob_not_goodPermutation_keccak`: a uniform permutation of `SpongeState` fails
  `GoodPermutation π 18` with probability at most `2^-771` (`prob_not_goodPermutation_le` with
  `s = 6`). Every later bound assumes `GoodPermutation π 18`.
* `collisionRateBound_le_cube`, `preimageRateBound_le_cube`: for a goodness bound `G ≥ 2`, the
  per-port fractions of the toolkit are at most `max (size · fibers / |Rate|) (3 G (size+1)³ /
  |Capacity|)`, respectively with `fibers / |Rate|` as the first term.
* `keccak_collision_weight_le`: for `queries ≤ 2^k` with `k ≤ 179`, the sequential event weight
  `6 queries² ε` of `CollisionBad` is at most `2^(3k) / 2^141`: the hash-value term
  `6 queries³ / 2^144` dominates the capacity term. `keccak_preimage_weight_le`: for `k ≤ 119`,
  the weight of `PreimageBad` (and of `TargetBad`, which has the same per-port fractions) is at
  most `2^(2k) / 2^141`, the hash-value term `6 queries² / 2^144`.
* `keccak_eventWeight_collisionBad_le`, `keccak_eventWeight_preimageBad_le`,
  `keccak_eventWeight_targetBad_le`: the end-to-end forms over the compressed runtime
  `spongeCompressedRuntime RateBits CapacityBits` of `Quantum/SpongeEvent.lean`, for programs of
  at most `queries` calls, with `hashOutput`-independent constants.

The powers `2^1088`, `2^512`, `2^944` are never evaluated: every inequality is proved by
exponent arithmetic (`pow_add`, `Nat.pow_le_pow_right`), so the file needs no `set_option`.

**Status.** These are the capacity bounds at the specification's sizes, nothing more: the scheme
layer (slices S2 to S7) has still to relate the forging events to `CollisionBad`, `PreimageBad`
and `TargetBad` of the honest sponge tails, and no security theorem is proved at this stage.
-/

namespace leanSphincs.Quantum

open Finset
open _root_.Quantum
open scoped ENNReal Kronecker

universe u v w

/-! ## Arithmetic helpers -/

/-- A quotient of naturals in `ℝ≥0∞` is bounded by cross-multiplication. -/
theorem natCast_div_le_natCast_div {n m p q : ℕ} (hq : q ≠ 0) (h : n * q ≤ m * p) :
    (n : ℝ≥0∞) / m ≤ p / q := by
  apply ENNReal.div_le_of_le_mul
  rw [mul_comm, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hq))
    (Or.inl (ENNReal.natCast_ne_top q))]
  exact_mod_cast h

/-- `natCast_div_le_natCast_div` with a natural factor in front of the quotient. -/
theorem natCast_mul_div_le_natCast_div {c n m p q : ℕ} (hq : q ≠ 0) (h : c * n * q ≤ m * p) :
    (c : ℝ≥0∞) * ((n : ℝ≥0∞) / m) ≤ p / q := by
  rw [← mul_div_assoc, ← Nat.cast_mul]
  exact natCast_div_le_natCast_div hq h

/-! ## The permutation is good -/

section GoodPermutation

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [Fintype Capacity]
  [DecidableEq Capacity] [AddCommGroup Capacity]

/-- The two terms of `prob_not_goodPermutation_le` with `s = 6` at sizes `2^rateExp` and
`2^capacityExp`, in `ℝ`, are at most `2^(7 capacityExp) / 2^(4 rateExp + 3)`: the binomial
coefficient is at most `|Capacity|^6 / 720`, the denominator `N - 12` is at least `N / 2`, and
`(1 + 2^6) / 720 ≤ 1 / 8`. -/
theorem goodPermutation_terms_le {rateExp capacityExp : ℕ} (hsize : 5 ≤ rateExp + capacityExp) :
    ((2 : ℝ) ^ rateExp) ^ 2 * ((2 ^ capacityExp).choose 6 : ℕ) *
          ((2 : ℝ) ^ capacityExp / (2 ^ rateExp * 2 ^ capacityExp)) ^ 6 +
        ((2 : ℝ) ^ rateExp) ^ 2 * 2 ^ capacityExp * ((2 ^ capacityExp).choose 6 : ℕ) *
          ((2 : ℝ) ^ capacityExp / (2 ^ rateExp * 2 ^ capacityExp - 2 * 6)) ^ 6 ≤
      (2 : ℝ) ^ (7 * capacityExp) / 2 ^ (4 * rateExp + 3) := by
  set R : ℝ := 2 ^ rateExp with hR
  set C : ℝ := 2 ^ capacityExp with hC
  have hRpos : 0 < R := by positivity
  have hCpos : 0 < C := by positivity
  have hchoose : (((2 ^ capacityExp).choose 6 : ℕ) : ℝ) ≤ C ^ 6 / 720 :=
    (Nat.choose_le_pow_div (α := ℝ) 6 (2 ^ capacityExp)).trans_eq
      (by rw [show Nat.factorial 6 = 720 from rfl]; push_cast; rfl)
  have hchoose0 : (0 : ℝ) ≤ ((2 ^ capacityExp).choose 6 : ℕ) := by positivity
  -- `N = R C ≥ 2^5 = 32`, so `N - 12 ≥ N / 2`.
  have hN : (32 : ℝ) ≤ R * C := by
    rw [hR, hC, ← pow_add]
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (rateExp + capacityExp) := pow_le_pow_right₀ (by norm_num) hsize
  have hdenom : R * C / 2 ≤ R * C - 2 * 6 := by linarith
  have hdenom_pos : 0 < R * C - 2 * 6 := by linarith
  have hfrac : C / (R * C - 2 * 6) ≤ 2 / R := by
    rw [div_le_div_iff₀ hdenom_pos hRpos]
    nlinarith
  have hfrac0 : 0 ≤ C / (R * C - 2 * 6) := by positivity
  have hfirst : C / (R * C) = 1 / R := by
    field_simp
  calc R ^ 2 * ((2 ^ capacityExp).choose 6 : ℕ) * (C / (R * C)) ^ 6 +
        R ^ 2 * C * ((2 ^ capacityExp).choose 6 : ℕ) * (C / (R * C - 2 * 6)) ^ 6
      ≤ R ^ 2 * (C ^ 6 / 720) * (1 / R) ^ 6 + R ^ 2 * C * (C ^ 6 / 720) * (2 / R) ^ 6 := by
        rw [hfirst]
        gcongr
    _ = (1 + 64 * C) * C ^ 6 / (720 * R ^ 4) := by
        field_simp
        ring
    _ ≤ (C + 64 * C) * C ^ 6 / (720 * R ^ 4) := by
        gcongr
        have : (1 : ℝ) ≤ C := by rw [hC]; exact one_le_pow₀ (by norm_num)
        linarith
    _ = 65 * C ^ 7 / (720 * R ^ 4) := by ring
    _ ≤ 65 * C ^ 7 / (520 * R ^ 4) := by
        gcongr
        norm_num
    _ = C ^ 7 / (8 * R ^ 4) := by
        field_simp
        ring
    _ = 2 ^ (7 * capacityExp) / 2 ^ (4 * rateExp + 3) := by
        rw [hR, hC]
        ring

/-- `12 < 2^a · 2^b` for `4 ≤ a`, stated with variable exponents so that no large power is
evaluated. -/
theorem twelve_lt_two_pow_mul {a b : ℕ} (ha : 4 ≤ a) : 2 * 6 < 2 ^ a * 2 ^ b :=
  calc 2 * 6 < 2 ^ 4 * 1 := by norm_num
    _ ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha) Nat.one_le_two_pow

/-- **A uniform permutation of the sponge state is good.** At Keccak's sizes
(`|Rate| = 2^1088`, `|Capacity| = 2^512`), a uniform permutation of `Rate × Capacity` fails
`GoodPermutation π 18` with probability at most `2^-771`. -/
theorem prob_not_goodPermutation_keccak (hrate : Fintype.card Rate = 2 ^ rateBits)
    (hcapacity : Fintype.card Capacity = 2 ^ capacityBits) :
    (#(univ.filter fun π : Equiv.Perm (Rate × Capacity) ↦ ¬ GoodPermutation π 18) : ℝ) /
        Fintype.card (Equiv.Perm (Rate × Capacity)) ≤ 1 / 2 ^ 771 := by
  have hs : 2 * 6 < Fintype.card Rate * Fintype.card Capacity := by
    rw [hrate, hcapacity]
    exact twelve_lt_two_pow_mul (by decide)
  have h := prob_not_goodPermutation_le (Rate := Rate) (Capacity := Capacity) hs
  rw [hrate, hcapacity] at h
  push_cast at h
  refine h.trans ((goodPermutation_terms_le (rateExp := rateBits) (capacityExp := capacityBits)
    (by decide)).trans_eq ?_)
  rw [show 4 * rateBits + 3 = 7 * capacityBits + 771 by decide, pow_add, div_mul_eq_div_div,
    div_self (by positivity)]

end GoodPermutation

/-! ## The per-port fractions -/

section Rates

variable {Rate Capacity : Type} [Fintype Rate] [Fintype Capacity]

/-- The `capacityKeyIn` count of the toolkit is at most `3 G (size + 1)³`. -/
theorem capacityKeyIn_count_le (size bound : ℕ) :
    (size + 1) * ((size + 1) * size + 2 * size) * bound ≤ 3 * bound * (size + 1) ^ 3 := by
  have : (size + 1) * ((size + 1) * size + 2 * size) ≤ 3 * (size + 1) ^ 3 := by
    nlinarith [Nat.zero_le (size * size * size), Nat.zero_le (size * size)]
  calc _ = bound * ((size + 1) * ((size + 1) * size + 2 * size)) := by ring
    _ ≤ bound * (3 * (size + 1) ^ 3) := by gcongr
    _ = _ := by ring

/-- The `capacityKeyOut` count of the toolkit is at most `3 G (size + 1)³` for `G ≥ 2`. -/
theorem capacityKeyOut_count_le {bound : ℕ} (hbound : 2 ≤ bound) (size : ℕ) :
    (size + 1) + size * ((size + 1) * size + size + 1) * bound + size * size * bound + size ≤
      3 * bound * (size + 1) ^ 3 := by
  nlinarith [Nat.zero_le (bound * size * size * size), Nat.zero_le (bound * size * size),
    Nat.mul_le_mul hbound (le_refl size)]

/-- For `G ≥ 2`, the collision per-port fraction is at most
`max (size · fibers / |Rate|) (3 G (size + 1)³ / |Capacity|)`. -/
theorem collisionRateBound_le_cube {bound : ℕ} (hbound : 2 ≤ bound) (size fiberBound : ℕ) :
    collisionRateBound Rate Capacity size bound fiberBound ≤
      max ((size * fiberBound : ℕ) / Fintype.card Rate : ℝ≥0∞)
        ((3 * bound * (size + 1) ^ 3 : ℕ) / Fintype.card Capacity) :=
  max_le_max le_rfl (max_le
    (ENNReal.div_le_div_right (by exact_mod_cast capacityKeyIn_count_le size bound) _)
    (ENNReal.div_le_div_right (by exact_mod_cast capacityKeyOut_count_le hbound size) _))

/-- For `G ≥ 2`, the preimage per-port fraction is at most
`max (fibers / |Rate|) (3 G (size + 1)³ / |Capacity|)`. -/
theorem preimageRateBound_le_cube {bound : ℕ} (hbound : 2 ≤ bound) (size fiberBound : ℕ) :
    preimageRateBound Rate Capacity size bound fiberBound ≤
      max ((fiberBound : ℕ) / Fintype.card Rate : ℝ≥0∞)
        ((3 * bound * (size + 1) ^ 3 : ℕ) / Fintype.card Capacity) :=
  max_le_max le_rfl (max_le
    (ENNReal.div_le_div_right (by exact_mod_cast capacityKeyIn_count_le size bound) _)
    (ENNReal.div_le_div_right (by exact_mod_cast capacityKeyOut_count_le hbound size) _))

/-! ## Event weights at Keccak sizes -/

/-- The hash-value term of the collision weight: `6 T² (T 2^a) 2^b ≤ 2^n 2^(3k)` for `T ≤ 2^k`
and `a + b + 3 = n`. -/
theorem collision_rate_term_le {k queries a b n : ℕ} (hqueries : queries ≤ 2 ^ k)
    (hn : a + b + 3 = n) :
    6 * queries ^ 2 * (queries * 2 ^ a) * 2 ^ b ≤ 2 ^ n * 2 ^ (3 * k) := by
  subst hn
  calc 6 * queries ^ 2 * (queries * 2 ^ a) * 2 ^ b = 6 * queries ^ 3 * (2 ^ a * 2 ^ b) := by ring
    _ ≤ 2 ^ 3 * (2 ^ k) ^ 3 * (2 ^ a * 2 ^ b) := by gcongr; norm_num
    _ = 2 ^ (a + b + 3) * 2 ^ (3 * k) := by rw [pow_add, pow_add, pow_mul']; ring

/-- The hash-value term of the preimage weight: `6 T² 2^a 2^b ≤ 2^n 2^(2k)` for `T ≤ 2^k` and
`a + b + 3 = n`. -/
theorem preimage_rate_term_le {k queries a b n : ℕ} (hqueries : queries ≤ 2 ^ k)
    (hn : a + b + 3 = n) :
    6 * queries ^ 2 * 2 ^ a * 2 ^ b ≤ 2 ^ n * 2 ^ (2 * k) := by
  subst hn
  calc 6 * queries ^ 2 * 2 ^ a * 2 ^ b ≤ 2 ^ 3 * (2 ^ k) ^ 2 * 2 ^ a * 2 ^ b := by
        gcongr; norm_num
    _ = 2 ^ (a + b + 3) * 2 ^ (2 * k) := by rw [pow_add, pow_add, pow_mul']; ring

/-- The capacity term with `G = 18`: `6 T² · 3 G (T + 1)³ · 2^b ≤ 2^m 2^e` for `T ≤ 2^k` and
`5 k + 12 + b ≤ m + e`. -/
theorem capacity_term_le {k queries b m e : ℕ} (hqueries : queries ≤ 2 ^ k)
    (he : 5 * k + 12 + b ≤ m + e) :
    6 * queries ^ 2 * (3 * 18 * (queries + 1) ^ 3) * 2 ^ b ≤ 2 ^ m * 2 ^ e := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : queries + 1 ≤ 2 * 2 ^ k := by omega
  calc 6 * queries ^ 2 * (3 * 18 * (queries + 1) ^ 3) * 2 ^ b
      ≤ 6 * (2 ^ k) ^ 2 * (3 * 18 * (2 * 2 ^ k) ^ 3) * 2 ^ b := by gcongr
    _ = 2592 * (2 ^ k) ^ 5 * 2 ^ b := by ring
    _ ≤ 2 ^ 12 * (2 ^ k) ^ 5 * 2 ^ b := by gcongr; norm_num
    _ = 2 ^ (12 + k * 5 + b) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (m + e) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ m * 2 ^ e := pow_add _ _ _

/-- **Collision weight at Keccak sizes.** For `queries ≤ 2^k` with `k ≤ 179`, the sequential
event weight `6 queries² ε` of `CollisionBad` with `G = 18` and fibers of `2^944` rates (the
144-bit hash value) is at most `2^(3k) / 2^141`: the hash-value term `6 queries³ / 2^144`
dominates. -/
theorem keccak_collision_weight_le (hrate : Fintype.card Rate = 2 ^ rateBits)
    (hcapacity : Fintype.card Capacity = 2 ^ capacityBits) {k queries : ℕ} (hk : k ≤ 179)
    (hqueries : queries ≤ 2 ^ k) :
    6 * (queries : ℝ≥0∞) ^ 2 * collisionRateBound Rate Capacity queries 18 (2 ^ 944) ≤
      2 ^ (3 * k) / 2 ^ 141 := by
  calc 6 * (queries : ℝ≥0∞) ^ 2 * collisionRateBound Rate Capacity queries 18 (2 ^ 944)
      ≤ ((6 * queries ^ 2 : ℕ) : ℝ≥0∞) *
          max ((queries * 2 ^ 944 : ℕ) / Fintype.card Rate : ℝ≥0∞)
            ((3 * 18 * (queries + 1) ^ 3 : ℕ) / Fintype.card Capacity) := by
        rw [show (6 : ℝ≥0∞) * queries ^ 2 = ((6 * queries ^ 2 : ℕ) : ℝ≥0∞) by norm_cast]
        gcongr
        exact collisionRateBound_le_cube (by norm_num) queries _
    _ ≤ _ := by
        rw [mul_max_of_nonneg _ _ (by positivity), hrate, hcapacity]
        have hp : (2 : ℝ≥0∞) ^ (3 * k) / 2 ^ 141 =
            ((2 ^ (3 * k) : ℕ) : ℝ≥0∞) / (2 ^ 141 : ℕ) := by
          norm_cast
        rw [hp]
        exact max_le
          (natCast_mul_div_le_natCast_div (by positivity) (collision_rate_term_le hqueries rfl))
          (natCast_mul_div_le_natCast_div (by positivity)
            (capacity_term_le hqueries (by have : capacityBits = 512 := rfl; omega)))

/-- **Preimage weight at Keccak sizes.** For `queries ≤ 2^k` with `k ≤ 119`, the sequential
event weight `6 queries² ε` of `PreimageBad` (or `TargetBad`) with `G = 18` and fibers of `2^944`
rates is at most `2^(2k) / 2^141`: the hash-value term `6 queries² / 2^144` dominates. -/
theorem keccak_preimage_weight_le (hrate : Fintype.card Rate = 2 ^ rateBits)
    (hcapacity : Fintype.card Capacity = 2 ^ capacityBits) {k queries : ℕ} (hk : k ≤ 119)
    (hqueries : queries ≤ 2 ^ k) :
    6 * (queries : ℝ≥0∞) ^ 2 * preimageRateBound Rate Capacity queries 18 (2 ^ 944) ≤
      2 ^ (2 * k) / 2 ^ 141 := by
  calc 6 * (queries : ℝ≥0∞) ^ 2 * preimageRateBound Rate Capacity queries 18 (2 ^ 944)
      ≤ ((6 * queries ^ 2 : ℕ) : ℝ≥0∞) * max ((2 ^ 944 : ℕ) / Fintype.card Rate : ℝ≥0∞)
          ((3 * 18 * (queries + 1) ^ 3 : ℕ) / Fintype.card Capacity) := by
        rw [show (6 : ℝ≥0∞) * queries ^ 2 = ((6 * queries ^ 2 : ℕ) : ℝ≥0∞) by norm_cast]
        gcongr
        exact preimageRateBound_le_cube (by norm_num) queries (2 ^ 944)
    _ ≤ _ := by
        rw [mul_max_of_nonneg _ _ (by positivity), hrate, hcapacity]
        have hp : (2 : ℝ≥0∞) ^ (2 * k) / 2 ^ 141 =
            ((2 ^ (2 * k) : ℕ) : ℝ≥0∞) / (2 ^ 141 : ℕ) := by
          norm_cast
        rw [hp]
        exact max_le
          (natCast_mul_div_le_natCast_div (by positivity) (preimage_rate_term_le hqueries rfl))
          (natCast_mul_div_le_natCast_div (by positivity)
            (capacity_term_le hqueries (by have : capacityBits = 512 := rfl; omega)))

end Rates

/-! ## End-to-end event bounds on the sponge state -/

section Event

variable [Params] {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

open scoped Classical in
/-- A program of `queries ≤ 2^k` calls (`k ≤ 179`) to the compressed key tables on
`SpongeState`, for a permutation `π` with `GoodPermutation π 18`, ends with its databases bad or
holding a collision of the 144-bit hash value `rateDigest` with weight at most
`2^(3k) / 2^141`. -/
theorem keccak_eventWeight_collisionBad_le {π : Equiv.Perm SpongeState}
    (hπ : GoodPermutation π 18) {k queries : ℕ} (hk : k ≤ 179) (hqueries : queries ≤ 2 ^ k)
    (I : L.Interp) (x : QuantumComp L (spongeKeySpec RateBits CapacityBits) W A)
    (hx : x.IsTotalQueryBound queries) (ρ : SubState A) :
    (spongeCompressedRuntime RateBits CapacityBits).eventWeight I
        (databasesProjector (CollisionBad π rateDigest)) x
        (ρ.matrix ⊗ₖ (spongeCompressedRuntime RateBits CapacityBits).init.matrix) ≤
      2 ^ (3 * k) / 2 ^ 141 :=
  (eventWeight_spongeCompressedRuntime_le _ upwardClosed_collisionBad
    not_mem_collisionBad_emptyDatabases
    (freshCellBound_collisionBad hπ (fun digest ↦ (card_fiber_rateDigest digest).le) queries)
    I x hx ρ).trans (keccak_collision_weight_le card_rateBits card_capacityBits hk hqueries)

open scoped Classical in
/-- A program of `queries ≤ 2^k` calls (`k ≤ 119`) to the compressed key tables on
`SpongeState`, for a permutation `π` with `GoodPermutation π 18`, ends with its databases bad or
holding a tail whose hash value is `digest₀` with weight at most `2^(2k) / 2^141`. -/
theorem keccak_eventWeight_preimageBad_le {π : Equiv.Perm SpongeState}
    (hπ : GoodPermutation π 18) (digest₀ : Digest) {k queries : ℕ} (hk : k ≤ 119)
    (hqueries : queries ≤ 2 ^ k) (I : L.Interp)
    (x : QuantumComp L (spongeKeySpec RateBits CapacityBits) W A)
    (hx : x.IsTotalQueryBound queries) (ρ : SubState A) :
    (spongeCompressedRuntime RateBits CapacityBits).eventWeight I
        (databasesProjector (PreimageBad π rateDigest digest₀)) x
        (ρ.matrix ⊗ₖ (spongeCompressedRuntime RateBits CapacityBits).init.matrix) ≤
      2 ^ (2 * k) / 2 ^ 141 :=
  (eventWeight_spongeCompressedRuntime_le _ (upwardClosed_preimageBad digest₀)
    (not_mem_preimageBad_emptyDatabases digest₀)
    (freshCellBound_preimageBad hπ (fun digest ↦ (card_fiber_rateDigest digest).le) digest₀
      queries) I x hx ρ).trans
    (keccak_preimage_weight_le card_rateBits card_capacityBits hk hqueries)

open scoped Classical in
/-- A program of `queries ≤ 2^k` calls (`k ≤ 119`) to the compressed key tables on
`SpongeState`, for a permutation `π` with `GoodPermutation π 18`, ends with its databases bad or
holding a tail whose hash value is the target the tail prescribes (`TargetBad`, the per-tail
targets of §3.5) with weight at most `2^(2k) / 2^141`. -/
theorem keccak_eventWeight_targetBad_le {π : Equiv.Perm SpongeState}
    (hπ : GoodPermutation π 18) {target : List RateBits → Option Digest} {k queries : ℕ}
    (hk : k ≤ 119) (hqueries : queries ≤ 2 ^ k) (I : L.Interp)
    (x : QuantumComp L (spongeKeySpec RateBits CapacityBits) W A)
    (hx : x.IsTotalQueryBound queries) (ρ : SubState A) :
    (spongeCompressedRuntime RateBits CapacityBits).eventWeight I
        (databasesProjector (TargetBad π rateDigest target)) x
        (ρ.matrix ⊗ₖ (spongeCompressedRuntime RateBits CapacityBits).init.matrix) ≤
      2 ^ (2 * k) / 2 ^ 141 :=
  (eventWeight_spongeCompressedRuntime_le _ upwardClosed_targetBad
    not_mem_targetBad_emptyDatabases
    (freshCellBound_targetBad hπ (fun digest ↦ (card_fiber_rateDigest digest).le) queries)
    I x hx ρ).trans
    (keccak_preimage_weight_le card_rateBits card_capacityBits hk hqueries)

end Event

end leanSphincs.Quantum
