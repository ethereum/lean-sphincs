module

public import Quantum.AdmissibleFraction

@[expose] public section

/-!
# The honest rounds at the two pruning profiles

`honestRoundBound` (`Quantum/SignerRounds.lean`) is bounded by `2^88` uniformly over the parameter
class (`honestRoundBound_le`), and every bad fraction of the hiding step that is a union over the
honest rounds carries that `2^88`. In particular the two additive terms of the hiding step's bound
of the order `honestRoundBound / 2^144`, the non-head rate (`nonHeadRate`, `2^-56` under the
admits) and the separation rate (`separationRate`, `2^-55`), make a floor on the forging
probability (`quantum-security/OPEN-DECISIONS.md` §1.4).

This file evaluates `honestRoundBound` at the standard and the automated pruning profile by the
kernel, and gives the hiding step's bound there
(`rpow_inv_two_avg_gameLaw_le_of_rates` at the profile's rates):

* standard: `honestRoundBound = 24212220221762839 ≤ 2^55` (about `2^54.43`), non-head rate at
  most `2^-89`, separation rate at most `2^-88`, the floor at `K = 2` at most `2^-87`
  (`rpow_inv_two_avg_gameLaw_le_standardUsersKey`, `floor_le_standardUsersKey`);
* automated: `honestRoundBound = 6198328376771215631 ≤ 2^63` (about `2^62.43`), non-head rate at
  most `2^-81`, separation rate at most `2^-80`, the floor at `K = 2` at most `2^-79`
  (`rpow_inv_two_avg_gameLaw_le_automatedUsersKey`, `floor_le_automatedUsersKey`).

The floor is absorbed into the `C_grover` term by the least work `W_min` of the statement
(`Quantum/Statement.lean`, `floor_absorbed`): a floor `2^-e` needs
`C_grover² · W_min ≥ 2^(144 - e)`, that is `2^57` for the standard and `2^65` for the automated
profile.

Per landed index the count is dominated by two worst cases of the round count, not by the honest
work a signature typically does: every layer's counter search is charged its limit of `2^32`
encoding calls (`otsSignCost`; the expected number is about `1719`), and every layer is charged
the path of a tree of the top layer's height (`treePathBound`, about `2^31.6`), recomputed at every
landed index. Both are counted with `2^subtreeHeight` landed indices (`2^20` and `2^28`).

**When the parameters change** (for example the move to `λ = 160`), the kernel evaluations below
fail and the exponents have to be recomputed: `quantum-security/analysis/rounds.py` mirrors
`honestRoundBound` and prints `R`, the rates, the floor and the needed `C_grover² · W_min`. The
generic lemmas (`nonHeadRate_le_of_le`, `separationRate_le_of_le`) take any exponent `r` with
`honestRoundBound ≤ 2^r`; they are written for `λ = 144` (`hashBytes = 18`), as is the rest of the
development.

**Status.** No theorem concludes `QuantumStronglyUnforgeableRpm` at this stage.
-/

open scoped ENNReal

namespace leanSphincs.Quantum

open _root_.Quantum QuantumRuntime SufCma

section generic

variable [Params]

/-- The non-head rate when the honest rounds are at most `2^r`. -/
theorem nonHeadRate_le_of_le {r : ℕ} (hr : r ≤ 144) (hround : honestRoundBound ≤ 2 ^ r) :
    nonHeadRate ≤ ((2 : ℝ≥0∞) ^ (144 - r))⁻¹ := by
  have hround' : (honestRoundBound : ℝ≥0∞) ≤ 2 ^ r := by exact_mod_cast hround
  have hexp : (2 : ℝ≥0∞) ^ (8 * hashBytes) = 2 ^ ((144 - r) + r) := by
    rw [hashBytes_eq, Nat.sub_add_cancel hr]
  rw [nonHeadRate, hexp, mul_comm]
  exact (mul_le_mul' le_rfl hround').trans_eq (two_pow_inv_mul (144 - r) r)

/-- Two halves of `2^-n`. -/
theorem two_pow_inv_add_self (n : ℕ) :
    ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ + (2 ^ (n + 1))⁻¹ = (2 ^ n)⁻¹ := by
  have h := two_pow_inv_mul n 1
  rw [pow_one] at h
  rw [← two_mul, mul_comm, h]

/-- The separation rate when the honest rounds are at most `2^r`. -/
theorem separationRate_le_of_le {r : ℕ} (hr : r ≤ 88) (hround : honestRoundBound ≤ 2 ^ r) :
    separationRate ≤ ((2 : ℝ≥0∞) ^ (143 - r))⁻¹ := by
  have hround' : (honestRoundBound : ℝ≥0∞) ≤ 2 ^ r := by exact_mod_cast hround
  set s := 143 - r with hs
  have hexp : (2 : ℝ≥0∞) ^ (8 * hashBytes) = 2 ^ ((s + 1) + r) := by
    rw [hashBytes_eq]; congr 1; omega
  have hrate : (2 : ℝ≥0∞) ^ rateBits = 2 ^ ((1088 - 2 * r) + r * 2) := by
    rw [rateBits_eq]; congr 1; omega
  have h1 : ((2 : ℝ≥0∞) ^ 772)⁻¹ ≤ (2 ^ (s + 1 + 1))⁻¹ :=
    ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by omega))
  have h2 : (honestRoundBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (8 * hashBytes))⁻¹ ≤ (2 ^ (s + 1))⁻¹ := by
    rw [hexp, mul_comm]
    exact (mul_le_mul' le_rfl hround').trans_eq (two_pow_inv_mul (s + 1) r)
  have h3 : (honestRoundBound : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ rateBits)⁻¹ ≤ (2 ^ (s + 1 + 1))⁻¹ := by
    rw [hrate, mul_comm]
    refine (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hround' 2)).trans ?_
    rw [← pow_mul, two_pow_inv_mul (1088 - 2 * r) (r * 2)]
    exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by omega))
  calc separationRate
      ≤ (2 ^ (s + 1 + 1))⁻¹ + (2 ^ (s + 1))⁻¹ + (2 ^ (s + 1 + 1))⁻¹ :=
        add_le_add (add_le_add h1 h2) h3
    _ = ((2 : ℝ≥0∞) ^ (s + 1 + 1))⁻¹ + (2 ^ (s + 1 + 1))⁻¹ + (2 ^ (s + 1))⁻¹ :=
        add_right_comm _ _ _
    _ = ((2 : ℝ≥0∞) ^ (s + 1))⁻¹ + (2 ^ (s + 1))⁻¹ := by rw [two_pow_inv_add_self (s + 1)]
    _ = (2 ^ s)⁻¹ := two_pow_inv_add_self s

/-- **The floor at `K = 2`** with the separation rate `2^-(e+1)` and the non-head rate
`2^-(e+2)`: at most `2^-e`, the fibre term `2^-548` being below `2^-(e+2)`. -/
theorem floor_le_of {e : ℕ} (he : e + 2 ≤ 548) :
    ((2 : ℝ≥0∞) ^ (e + 1))⁻¹ + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (2 + 1))⁻¹ +
      ((2 : ℝ≥0∞) ^ (e + 2))⁻¹) ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  have hfib : (2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (2 + 1))⁻¹ = (2 ^ 548)⁻¹ := by
    rw [← pow_mul, show 575 * (2 + 1) = 548 + 1177 from rfl, mul_comm]
    exact two_pow_inv_mul 548 1177
  have hle : ((2 : ℝ≥0∞) ^ 548)⁻¹ ≤ (2 ^ (e + 1 + 1))⁻¹ :=
    ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by omega))
  rw [hfib]
  calc ((2 : ℝ≥0∞) ^ (e + 1))⁻¹ + ((2 ^ 548)⁻¹ + (2 ^ (e + 2))⁻¹)
      ≤ (2 ^ (e + 1))⁻¹ + ((2 ^ (e + 1 + 1))⁻¹ + (2 ^ (e + 1 + 1))⁻¹) :=
        add_le_add le_rfl (add_le_add hle le_rfl)
    _ = (2 ^ e)⁻¹ := by rw [two_pow_inv_add_self (e + 1), two_pow_inv_add_self e]

end generic

section standard

attribute [local instance] standardUsersKey

/-- **The honest rounds of the standard pruning profile.** -/
theorem honestRoundBound_standardUsersKey : honestRoundBound = 24212220221762839 := by
  decide +kernel

theorem honestRoundBound_standardUsersKey_le : honestRoundBound ≤ 2 ^ 55 := by
  decide +kernel

/-- The non-head rate of the standard pruning profile: at most `2^-89`. -/
theorem nonHeadRate_le_standardUsersKey : nonHeadRate ≤ ((2 : ℝ≥0∞) ^ 89)⁻¹ :=
  nonHeadRate_le_of_le (by norm_num) honestRoundBound_standardUsersKey_le

/-- The separation rate of the standard pruning profile: at most `2^-88`. -/
theorem separationRate_le_standardUsersKey : separationRate ≤ ((2 : ℝ≥0∞) ^ 88)⁻¹ :=
  separationRate_le_of_le (by norm_num) honestRoundBound_standardUsersKey_le

/-- The floor of the standard pruning profile at `K = 2`: at most `2^-87`. -/
theorem floor_le_standardUsersKey :
    ((2 : ℝ≥0∞) ^ 88)⁻¹ + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (2 + 1))⁻¹ +
      ((2 : ℝ≥0∞) ^ 89)⁻¹) ≤ ((2 : ℝ≥0∞) ^ 87)⁻¹ :=
  floor_le_of (by norm_num)

namespace SufCma

variable (A : SchemeAdversary) (K : ℕ)

open scoped Classical in
/-- **The hiding step's bound for the standard pruning profile**: `rpow_inv_two_avg_gameLaw_le_of_rates`
at the separation rate `2^-88` and the non-head rate `2^-89`. -/
theorem rpow_inv_two_avg_gameLaw_le_standardUsersKey {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins,
          (if Clean θ₀.2.1 θ₀.2.2 coins ∧ IndicesNodup θ₀.2.2 coins then 0 else
            tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) / (Fintype.card DecomposedTable * Fintype.card Coins) +
        (((2 : ℝ≥0∞) ^ 88)⁻¹ + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ +
          ((2 : ℝ≥0∞) ^ 89)⁻¹))) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) :=
  rpow_inv_two_avg_gameLaw_le_of_rates A K separationRate_le_standardUsersKey nonHeadRate_le_standardUsersKey
    hsign hN

end SufCma

end standard

section automated

attribute [local instance] automatedUsersKey

/-- **The honest rounds of the automated pruning profile.** -/
theorem honestRoundBound_automatedUsersKey : honestRoundBound = 6198328376771215631 := by
  decide +kernel

theorem honestRoundBound_automatedUsersKey_le : honestRoundBound ≤ 2 ^ 63 := by
  decide +kernel

/-- The non-head rate of the automated pruning profile: at most `2^-81`. -/
theorem nonHeadRate_le_automatedUsersKey : nonHeadRate ≤ ((2 : ℝ≥0∞) ^ 81)⁻¹ :=
  nonHeadRate_le_of_le (by norm_num) honestRoundBound_automatedUsersKey_le

/-- The separation rate of the automated pruning profile: at most `2^-80`. -/
theorem separationRate_le_automatedUsersKey : separationRate ≤ ((2 : ℝ≥0∞) ^ 80)⁻¹ :=
  separationRate_le_of_le (by norm_num) honestRoundBound_automatedUsersKey_le

/-- The floor of the automated pruning profile at `K = 2`: at most `2^-79`. -/
theorem floor_le_automatedUsersKey :
    ((2 : ℝ≥0∞) ^ 80)⁻¹ + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (2 + 1))⁻¹ +
      ((2 : ℝ≥0∞) ^ 81)⁻¹) ≤ ((2 : ℝ≥0∞) ^ 79)⁻¹ :=
  floor_le_of (by norm_num)

namespace SufCma

variable (A : SchemeAdversary) (K : ℕ)

open scoped Classical in
/-- **The hiding step's bound for the automated pruning profile**: `rpow_inv_two_avg_gameLaw_le_of_rates`
at the separation rate `2^-80` and the non-head rate `2^-81`. -/
theorem rpow_inv_two_avg_gameLaw_le_automatedUsersKey {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins,
          (if Clean θ₀.2.1 θ₀.2.2 coins ∧ IndicesNodup θ₀.2.2 coins then 0 else
            tableLaw (coinTable θ₀.1 θ₀.2.1 θ₀.2.2 coins) A {true}) +
        ∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) / (Fintype.card DecomposedTable * Fintype.card Coins) +
        (((2 : ℝ≥0∞) ^ 80)⁻¹ + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ +
          ((2 : ℝ≥0∞) ^ 81)⁻¹))) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) :=
  rpow_inv_two_avg_gameLaw_le_of_rates A K separationRate_le_automatedUsersKey nonHeadRate_le_automatedUsersKey
    hsign hN

end SufCma

end automated

end leanSphincs.Quantum
