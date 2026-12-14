module

public import Quantum.CleanFraction

@[expose] public section

/-!
# The honest rounds at the two pruning profiles

`honestRoundBound` (`Quantum/SignerRounds.lean`) is bounded by `2^88` uniformly over the parameter
class (`honestRoundBound_le`), and every bad fraction of the hiding step that is a union over the
honest rounds carries that `2^88`. In particular the two additive terms of the hiding step's bound
of the order `honestRoundBound / 2^144`, the non-head rate (`nonHeadRate`, `2^-56` under the
admits) and the separation rate (`separationRate`, `2^-55`), and, once the clean coins are
counted (`Quantum/CleanFraction.lean`), the cells rate (`cellsRate`, `(K + 1) 2^-336 + 2^-55`),
make a floor on the forging probability (`quantum-security/OPEN-DECISIONS.md` §1.4).

This file evaluates `honestRoundBound` at the standard and the automated pruning profile by the
kernel, and gives the hiding step's bound there, with the clean coins uncounted
(`rpow_inv_two_avg_gameLaw_le_of_rates` at the profile's rates) and counted under the structural
hypothesis (`rpow_inv_two_avg_gameLaw_le_of_structure`):

* standard: `honestRoundBound = 24212220221762839 ≤ 2^55` (about `2^54.43`), non-head rate at
  most `2^-89`, separation rate at most `2^-88`, cells rate at most `(K + 1) 2^-402 + 2^-88`;
  the floor at `K = 2` at most `2^-87` with the clean coins uncounted and `2^-86` with them
  counted (`rpow_inv_two_avg_gameLaw_le_standardUsersKey`, `floor_le_standardUsersKey`,
  `rpow_inv_two_avg_gameLaw_le_of_structure_standardUsersKey`,
  `structureFloor_le_standardUsersKey`);
* automated: `honestRoundBound = 6198328376771215631 ≤ 2^63` (about `2^62.43`), non-head rate at
  most `2^-81`, separation rate at most `2^-80`, cells rate at most `(K + 1) 2^-386 + 2^-80`;
  the floor at `K = 2` at most `2^-79` and `2^-78` (`rpow_inv_two_avg_gameLaw_le_automatedUsersKey`,
  `floor_le_automatedUsersKey`, `rpow_inv_two_avg_gameLaw_le_of_structure_automatedUsersKey`,
  `structureFloor_le_automatedUsersKey`).

The floor is absorbed into the `C_grover` term by the least work `W_min` of the statement
(`Quantum/Statement.lean`, `floor_absorbed`): a floor `2^-e` needs
`C_grover² · W_min ≥ 2^(144 - e)`, that is `2^58` for the standard and `2^66` for the automated
profile with every bad fraction counted.

Per landed index the count is dominated by two worst cases of the round count, not by the honest
work a signature typically does: every layer's counter search is charged its limit of `2^32`
encoding calls (`otsSignCost`; the expected number is about `1719`), and every layer is charged
the path of a tree of the top layer's height (`treePathBound`, about `2^31.6`), recomputed at every
landed index. Both are counted with `2^subtreeHeight` landed indices (`2^20` and `2^28`).

**When the parameters change** (for example the move to `λ = 160`), the kernel evaluations below
fail and the exponents have to be recomputed: `quantum-security/analysis/rounds.py` mirrors
`honestRoundBound` and prints `R`, the rates, the floor and the needed `C_grover² · W_min`. The
generic lemmas (`nonHeadRate_le_of_le`, `separationRate_le_of_le`, `cellsRate_le_of_le`) take any exponent `r` with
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

/-- The cells rate when the honest rounds are at most `2^r`: at most
`(K + 1) 2^-(512 - 2r) + 2^-(143 - r)`. -/
theorem cellsRate_le_of_le {r : ℕ} (hr : r ≤ 88) (hround : honestRoundBound ≤ 2 ^ r) (K : ℕ) :
    cellsRate K ≤ (K + 1) * ((2 : ℝ≥0∞) ^ (512 - 2 * r))⁻¹ + ((2 : ℝ≥0∞) ^ (143 - r))⁻¹ := by
  have hround' : (honestRoundBound : ℝ≥0∞) ≤ 2 ^ r := by exact_mod_cast hround
  have hcap : (2 : ℝ≥0∞) ^ capacityBits = 2 ^ ((512 - 2 * r) + r * 2) := by
    rw [capacityBits]; congr 1; omega
  have hrate : (2 : ℝ≥0∞) ^ rateBits = 2 ^ ((143 - r) + (r + 945)) := by
    rw [rateBits_eq, show (1088 : ℕ) = (143 - r) + (r + 945) by omega]
  have hpow : ((2 : ℝ≥0∞) ^ (rateBits - 8 * hashBytes) : ℝ≥0∞) = 2 ^ 944 := by
    rw [rateBits_eq, hashBytes_eq]
  unfold cellsRate
  refine add_le_add ?_ ?_
  · calc ((honestRoundBound ^ 2 * (K + 1) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ capacityBits)⁻¹
        = (K + 1) * (((2 : ℝ≥0∞) ^ ((512 - 2 * r) + r * 2))⁻¹ *
            (honestRoundBound : ℝ≥0∞) ^ 2) := by
          push_cast
          rw [hcap]
          ring
      _ ≤ (K + 1) * (((2 : ℝ≥0∞) ^ ((512 - 2 * r) + r * 2))⁻¹ * (2 ^ r) ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hround' 2))
      _ = (K + 1) * ((2 : ℝ≥0∞) ^ (512 - 2 * r))⁻¹ := by
          rw [← pow_mul, two_pow_inv_mul]
  · have hsum : (2 * ((2 : ℝ≥0∞) ^ r) ^ 2 + 2 ^ r + 2 ^ r * 2 ^ 944) ≤ 2 ^ (r + 945) := by
      have h1 : 2 * ((2 : ℝ≥0∞) ^ r) ^ 2 ≤ 2 ^ (r + 943) := by
        rw [← pow_mul, ← pow_succ']
        exact pow_le_pow_right₀ one_le_two (by omega)
      have h2 : (2 : ℝ≥0∞) ^ r ≤ 2 ^ (r + 943) := pow_le_pow_right₀ one_le_two (by omega)
      calc 2 * ((2 : ℝ≥0∞) ^ r) ^ 2 + 2 ^ r + 2 ^ r * 2 ^ 944
          ≤ 2 ^ (r + 943) + 2 ^ (r + 943) + 2 ^ (r + 944) := by
            rw [← pow_add]
            exact add_le_add (add_le_add h1 h2) le_rfl
        _ = 2 ^ (r + 945) := by
            rw [← two_mul, ← pow_succ', ← two_mul, ← pow_succ']
    calc ((2 * honestRoundBound ^ 2 + honestRoundBound +
          honestRoundBound * 2 ^ (rateBits - 8 * hashBytes) : ℕ) : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ rateBits)⁻¹
        = (2 * (honestRoundBound : ℝ≥0∞) ^ 2 + honestRoundBound + honestRoundBound * 2 ^ 944) *
          ((2 : ℝ≥0∞) ^ ((143 - r) + (r + 945)))⁻¹ := by
          push_cast
          rw [hrate, hpow]
      _ ≤ (2 * ((2 : ℝ≥0∞) ^ r) ^ 2 + 2 ^ r + 2 ^ r * 2 ^ 944) *
          ((2 : ℝ≥0∞) ^ ((143 - r) + (r + 945)))⁻¹ :=
          mul_le_mul' (add_le_add (add_le_add (mul_le_mul' le_rfl
            (pow_le_pow_left₀ zero_le hround' 2)) hround') (mul_le_mul' hround' le_rfl)) le_rfl
      _ ≤ 2 ^ (r + 945) * ((2 : ℝ≥0∞) ^ ((143 - r) + (r + 945)))⁻¹ := mul_le_mul' hsum le_rfl
      _ = ((2 : ℝ≥0∞) ^ (143 - r))⁻¹ := by rw [mul_comm, two_pow_inv_mul]

/-- `2^-(e + k)` as a multiple of `2^-(e + j)` for `k ≤ j`. -/
theorem two_pow_inv_eq_mul (e : ℕ) {k j : ℕ} (hk : k ≤ j) :
    ((2 : ℝ≥0∞) ^ (e + k))⁻¹ = ((2 : ℝ≥0∞) ^ (e + j))⁻¹ * 2 ^ (j - k) := by
  rw [← two_pow_inv_mul (e + k) (j - k)]
  congr 3
  omega

/-- **The floor at `K = 2` with the clean coins counted**: with the separation rate `2^-(e+2)`,
the non-head rate `2^-(e+3)` and the cells rate `3 · 2^-m + 2^-(e+2)`, the fibre term `2^-548`
counted twice, at most `2^-e`. -/
theorem structureFloor_le_of {e m : ℕ} (he : e + 5 ≤ 548) (hm : e + 7 ≤ m) :
    (((2 : ℝ≥0∞) ^ (e + 2))⁻¹ + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (2 + 1))⁻¹ +
      ((2 : ℝ≥0∞) ^ (e + 3))⁻¹)) +
      ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (2 + 1))⁻¹ +
        ((((2 : ℕ) : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ m)⁻¹ + ((2 : ℝ≥0∞) ^ (e + 2))⁻¹)) ≤
      ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  have hfib : (2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (2 + 1))⁻¹ = (2 ^ 548)⁻¹ := by
    rw [← pow_mul, show 575 * (2 + 1) = 548 + 1177 from rfl, mul_comm]
    exact two_pow_inv_mul 548 1177
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0∞, a = ((2 : ℝ≥0∞) ^ (e + 5))⁻¹ := ⟨_, rfl⟩
  have hF : ((2 : ℝ≥0∞) ^ 548)⁻¹ ≤ a :=
    ha ▸ ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two he)
  have hc : (((2 : ℕ) : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ m)⁻¹ ≤ a := by
    calc (((2 : ℕ) : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ m)⁻¹
        ≤ 2 ^ 2 * ((2 : ℝ≥0∞) ^ (e + 5 + 2))⁻¹ :=
          mul_le_mul' (by norm_num) (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two hm))
      _ = a := by rw [mul_comm, two_pow_inv_mul, ha]
  have h2 : ((2 : ℝ≥0∞) ^ (e + 2))⁻¹ = a * 2 ^ 3 := by
    rw [two_pow_inv_eq_mul e (show 2 ≤ 5 by norm_num), ha]
  have h3 : ((2 : ℝ≥0∞) ^ (e + 3))⁻¹ = a * 2 ^ 2 := by
    rw [two_pow_inv_eq_mul e (show 3 ≤ 5 by norm_num), ha]
  have h0 : ((2 : ℝ≥0∞) ^ e)⁻¹ = a * 2 ^ 5 := by
    rw [← two_pow_inv_mul e 5, ha]
  rw [hfib, h2, h3, h0]
  calc a * 2 ^ 3 + ((2 ^ 548)⁻¹ + a * 2 ^ 2) +
        ((2 ^ 548)⁻¹ + ((((2 : ℕ) : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ m)⁻¹ + a * 2 ^ 3))
      ≤ a * 2 ^ 3 + (a + a * 2 ^ 2) + (a + (a + a * 2 ^ 3)) :=
        add_le_add (add_le_add le_rfl (add_le_add hF le_rfl))
          (add_le_add hF (add_le_add hc le_rfl))
    _ = a * 23 := by ring
    _ ≤ a * 2 ^ 5 := mul_le_mul' le_rfl (by norm_num)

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

/-- The cells rate of the standard pruning profile: at most `(K + 1) 2^-402 + 2^-88`. -/
theorem cellsRate_le_standardUsersKey (K : ℕ) :
    cellsRate K ≤ (K + 1) * ((2 : ℝ≥0∞) ^ 402)⁻¹ + ((2 : ℝ≥0∞) ^ 88)⁻¹ :=
  cellsRate_le_of_le (by norm_num) honestRoundBound_standardUsersKey_le K

/-- The floor of the standard pruning profile at `K = 2` with the clean coins counted: at most
`2^-86`. -/
theorem structureFloor_le_standardUsersKey :
    (((2 : ℝ≥0∞) ^ 88)⁻¹ + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (2 + 1))⁻¹ +
      ((2 : ℝ≥0∞) ^ 89)⁻¹)) +
      ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (2 + 1))⁻¹ +
        ((((2 : ℕ) : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ 402)⁻¹ + ((2 : ℝ≥0∞) ^ 88)⁻¹)) ≤
      ((2 : ℝ≥0∞) ^ 86)⁻¹ :=
  structureFloor_le_of (e := 86) (by norm_num) (by norm_num)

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

open scoped Classical in
/-- **The hiding step's bound for the standard pruning profile with the clean coins counted**,
under the structural hypothesis: `rpow_inv_two_avg_gameLaw_le_of_structure` at the separation
rate `2^-88`, the non-head rate `2^-89` and the cells rate `(K + 1) 2^-402 + 2^-88`. -/
theorem rpow_inv_two_avg_gameLaw_le_of_structure_standardUsersKey
    (hstruct : ∀ (seed : MasterSeed) (coins : Coins),
      IndicesNodup seed coins ∧ OccurrencesSequential seed coins) {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) / (Fintype.card DecomposedTable * Fintype.card Coins) +
        ((((2 : ℝ≥0∞) ^ 88)⁻¹ + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ +
          ((2 : ℝ≥0∞) ^ 89)⁻¹)) +
          ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ +
            ((K + 1) * ((2 : ℝ≥0∞) ^ 402)⁻¹ + ((2 : ℝ≥0∞) ^ 88)⁻¹)))) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) :=
  rpow_inv_two_avg_gameLaw_le_of_structure A K separationRate_le_standardUsersKey
    nonHeadRate_le_standardUsersKey (cellsRate_le_standardUsersKey K) hstruct hsign hN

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

/-- The cells rate of the automated pruning profile: at most `(K + 1) 2^-386 + 2^-80`. -/
theorem cellsRate_le_automatedUsersKey (K : ℕ) :
    cellsRate K ≤ (K + 1) * ((2 : ℝ≥0∞) ^ 386)⁻¹ + ((2 : ℝ≥0∞) ^ 80)⁻¹ :=
  cellsRate_le_of_le (by norm_num) honestRoundBound_automatedUsersKey_le K

/-- The floor of the automated pruning profile at `K = 2` with the clean coins counted: at most
`2^-78`. -/
theorem structureFloor_le_automatedUsersKey :
    (((2 : ℝ≥0∞) ^ 80)⁻¹ + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (2 + 1))⁻¹ +
      ((2 : ℝ≥0∞) ^ 81)⁻¹)) +
      ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (2 + 1))⁻¹ +
        ((((2 : ℕ) : ℝ≥0∞) + 1) * ((2 : ℝ≥0∞) ^ 386)⁻¹ + ((2 : ℝ≥0∞) ^ 80)⁻¹)) ≤
      ((2 : ℝ≥0∞) ^ 78)⁻¹ :=
  structureFloor_le_of (e := 78) (by norm_num) (by norm_num)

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

open scoped Classical in
/-- **The hiding step's bound for the automated pruning profile with the clean coins counted**,
under the structural hypothesis: `rpow_inv_two_avg_gameLaw_le_of_structure` at the separation
rate `2^-80`, the non-head rate `2^-81` and the cells rate `(K + 1) 2^-386 + 2^-80`. -/
theorem rpow_inv_two_avg_gameLaw_le_of_structure_automatedUsersKey
    (hstruct : ∀ (seed : MasterSeed) (coins : Coins),
      IndicesNodup seed coins ∧ OccurrencesSequential seed coins) {num_signatures : ℕ}
    (hsign : ∀ pk, SigningRequestsAtMost (A pk) num_signatures) {N : ℕ}
    (hN : ∀ (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins),
      (hardwiredGame (coinData π seed coins) A).IsTotalQueryBound N) :
    ((∑ θ, gameLaw θ A {true}) / Fintype.card DecomposedTable) ^ (2⁻¹ : ℝ) ≤
      ((∑ θ₀ : DecomposedTable, ∑ coins, (if Admissible θ₀.2.1 θ₀.2.2 coins K then
          idealLaw θ₀.2.1 θ₀.2.2 A coins (emptyHardwiredCells RateBits CapacityBits) {true}
          else 0)) / (Fintype.card DecomposedTable * Fintype.card Coins) +
        ((((2 : ℝ≥0∞) ^ 80)⁻¹ + ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ +
          ((2 : ℝ≥0∞) ^ 81)⁻¹)) +
          ((2 : ℝ≥0∞) ^ 1177 * (((2 : ℝ≥0∞) ^ 575) ^ (K + 1))⁻¹ +
            ((K + 1) * ((2 : ℝ≥0∞) ^ 386)⁻¹ + ((2 : ℝ≥0∞) ^ 80)⁻¹)))) ^ (2⁻¹ : ℝ) +
      2 * (N * (N * ((K + 1) * ((2 : ℝ≥0∞) ^ 422)⁻¹ +
        (10 * ((2 : ℝ≥0∞) ^ 144)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹)))) ^ (2⁻¹ : ℝ) :=
  rpow_inv_two_avg_gameLaw_le_of_structure A K separationRate_le_automatedUsersKey
    nonHeadRate_le_automatedUsersKey (cellsRate_le_automatedUsersKey K) hstruct hsign hN

end SufCma

end automated

end leanSphincs.Quantum
