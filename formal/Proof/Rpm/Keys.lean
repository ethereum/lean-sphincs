module

public import Proof.Rpm.Headline
public import Proof.Rom.Security

@[expose] public section

/-! The security of the two keys (`Proof/Scheme/Basic.lean`) over the permutation, in the proofs' form of the
scheme (`Proof/Generic/Definitions.lean`); `Proof/Spec/Main.lean` carries it to `Scheme/Spec.lean`. -/

namespace leanSphincs

open OracleComp OracleSpec ENNReal Model

/-- The proofs' scheme with the standard users' key has 143 bits of security. The slack 829 is the
permutation calls of a verification; the proof needs 815. -/
theorem Rpm.standardUsers :
    letI := standardUsersKey
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit 829 143 :=
  letI := standardUsersKey
  Rpm.stronglyUnforgeable_mono_slack
    (stronglyUnforgeableRpm_of standardUsersKey standardUsers_rom (by norm_num) (by norm_num) (by decide +kernel))
    (by norm_num)

/-- The proofs' scheme with the automated users' key has 143 bits of security, with the same slack. -/
theorem Rpm.automatedUsers :
    letI := automatedUsersKey
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit 829 143 :=
  letI := automatedUsersKey
  Rpm.stronglyUnforgeable_mono_slack
    (stronglyUnforgeableRpm_of automatedUsersKey automatedUsers_rom (by norm_num) (by norm_num) (by decide +kernel))
    (by norm_num)

/-- The proofs' scheme with the standard users' key at its larger limit has 100 bits of security. -/
theorem Rpm.standardUsers100 :
    letI := standardUsersKey100
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit 829 100 :=
  letI := standardUsersKey100
  Rpm.stronglyUnforgeable_mono_slack
    (stronglyUnforgeableRpm_of standardUsersKey100 standardUsers100_rom (by norm_num) (by norm_num) (by decide +kernel))
    (by norm_num)

/-- The proofs' scheme with the automated users' key at its larger limit has 100 bits of security. -/
theorem Rpm.automatedUsers100 :
    letI := automatedUsersKey100
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit 829 100 :=
  letI := automatedUsersKey100
  Rpm.stronglyUnforgeable_mono_slack
    (stronglyUnforgeableRpm_of automatedUsersKey100 automatedUsers100_rom (by norm_num) (by norm_num)
      (by decide +kernel))
    (by norm_num)

/-- The proofs' scheme with the standard users' key at its limit of 128 bits has 128 bits of security. -/
theorem Rpm.standardUsers128 :
    letI := standardUsersKey128
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit 829 128 :=
  letI := standardUsersKey128
  Rpm.stronglyUnforgeable_mono_slack
    (stronglyUnforgeableRpm_of standardUsersKey128 standardUsers128_rom (by norm_num) (by norm_num) (by decide +kernel))
    (by norm_num)

/-- The proofs' scheme with the automated users' key at its limit of 128 bits has 128 bits of security. -/
theorem Rpm.automatedUsers128 :
    letI := automatedUsersKey128
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit 829 128 :=
  letI := automatedUsersKey128
  Rpm.stronglyUnforgeable_mono_slack
    (stronglyUnforgeableRpm_of automatedUsersKey128 automatedUsers128_rom (by norm_num) (by norm_num)
      (by decide +kernel))
    (by norm_num)

end leanSphincs
