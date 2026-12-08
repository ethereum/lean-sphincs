module

public import Proof.Rpm.Headline
public import Proof.ShortSearches.Rpm

@[expose] public section

/-! The two keys in the proofs' form of the scheme (`Proof/Generic/Definitions.lean`) and their
security over the permutation, which `Proof/Spec/Main.lean` carries to `Scheme/Spec.lean`.

The slack is that of a signer whose searches stay short (`Proof/ShortSearches/Rpm.lean`): key
generation, the verification, and for each of the signatures the signer's calls outside its
searches, `2^22` randomizers (2 for the automated users, whose first randomizer is kept) and 393,216
counters for each of the three layers. That is 5,556,176 calls a signature for the standard users
and 1,361,874 for the automated users; the worst case is 17,180,051,408 (`Rpm.Cost.signCost`). The
slack is stated for any number `n` of signing requests up to the limit of the key
(`Rpm.standardUsers_requests`, `Rpm.automatedUsers_requests`), and at the limit. -/

namespace leanSphincs

open OracleComp OracleSpec ENNReal Model Signing Rpm.Cost

/-- The standard users' key: `2^9` of the `2^22` leaves of the top layer, at most 715,800 signatures. -/
abbrev standardUsersKey : Params := .hyper18 (H := 34) (lay := 3) (low := 6) (b := 9) (k := 18) (a := 9) (N := 715_800)

/-- The automated users' key: every leaf of the top layer, at most 1,480,000,000 signatures. -/
abbrev automatedUsersKey : Params := .hyper18 (H := 34) (lay := 3) (low := 6) (b := 22) (k := 18) (a := 9) (N := 1_480_000_000)

/-- The proofs' scheme with the standard users' key, at `n ≤ 715,800` signing requests: 143 bits with
the slack `n · 5,556,176 + 284,532`, the `n` signatures and key generation, the verification and two. -/
theorem Rpm.standardUsers_requests (n : ℕ) (hn : n ≤ 715_800) :
    letI := standardUsersKey
    StronglyUnforgeableOnPaths Rpm.rpmScheme n (n * 5_556_176 + 284_532) 143 := by
  let : Params := standardUsersKey
  have hland : landFail = 1 - ((2 : ℝ≥0∞) ^ 13)⁻¹ := rfl
  have henc : encodeFail = rejectShare := by simp [encodeFail, rejectShare, codeWords]
  have hsign : ShortSearches.shortSignCost 21 393216 = 5_556_176 := by decide +kernel
  -- 282,639 + 1,891 + 2
  have hrest : keygenCost + verifierCost + 2 = 284_532 := by decide +kernel
  refine Rpm.stronglyUnforgeable_mono_slack
    (ShortSearches.stronglyUnforgeable_of_budgeted (k := 143) (ℓ := 21) (Te := 393216)
      standardUsers_romBudgeted (by decide) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by decide +kernel) (by rw [hland]; exact ShortSearches.landShare_pow_short)
      (by rw [henc]; exact ShortSearches.rejectShare_pow_short) n hn) ?_
  rw [hsign]
  omega

/-- The proofs' scheme with the automated users' key, at `n ≤ 1,480,000,000` signing requests: 143
bits with the slack `n · 1,361,874 + 2,315,257,701`, the `n` signatures and key generation, the
verification and two. -/
theorem Rpm.automatedUsers_requests (n : ℕ) (hn : n ≤ 1_480_000_000) :
    letI := automatedUsersKey
    StronglyUnforgeableOnPaths Rpm.rpmScheme n (n * 1_361_874 + 2_315_257_701) 143 := by
  let : Params := automatedUsersKey
  have hland : landFail = 1 - ((2 : ℝ≥0∞) ^ 0)⁻¹ := rfl
  have henc : encodeFail = rejectShare := by simp [encodeFail, rejectShare, codeWords]
  have hsign : ShortSearches.shortSignCost 0 393216 = 1_361_874 := by decide +kernel
  -- 2,315,255,808 + 1,891 + 2
  have hrest : keygenCost + verifierCost + 2 = 2_315_257_701 := by decide +kernel
  refine Rpm.stronglyUnforgeable_mono_slack
    (ShortSearches.stronglyUnforgeable_of_budgeted (k := 143) (ℓ := 0) (Te := 393216)
      automatedUsers_romBudgeted (by decide) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by decide +kernel) (by rw [hland]; simp)
      (by rw [henc]; exact ShortSearches.rejectShare_pow_short) n hn) ?_
  rw [hsign]
  omega

/-- The proofs' scheme with the standard users' key has 143 bits of security. -/
theorem Rpm.standardUsers :
    letI := standardUsersKey
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit (2 ^ 42) 143 := by
  let : Params := standardUsersKey
  -- the slack: 715,800 · 5,556,176 + 284,532
  exact Rpm.stronglyUnforgeable_mono_slack (Rpm.standardUsers_requests 715_800 le_rfl) (by norm_num)

/-- The proofs' scheme with the automated users' key has 143 bits of security. -/
theorem Rpm.automatedUsers :
    letI := automatedUsersKey
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit (2 ^ 51) 143 := by
  let : Params := automatedUsersKey
  -- the slack: 1,480,000,000 · 1,361,874 + 2,315,257,701
  exact Rpm.stronglyUnforgeable_mono_slack (Rpm.automatedUsers_requests 1_480_000_000 le_rfl)
    (by norm_num)

end leanSphincs
