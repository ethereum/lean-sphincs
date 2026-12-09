module

public import Proof.LifetimesH28
public import Proof.LifetimesH28Bits100
public import Proof.LifetimesH28Bits128

@[expose] public section

/-!
# The two keys in the random-oracle model

In the game of `Proof/Rom/Game.lean`, an adversary that itself makes at most `q` hash calls, in a game of at
most `q + 2^70` hash calls in all (key generation, the signer and the final verification included), forges with
probability at most `(q + 814) / 2^143`, for each of the two keys (`SecurityBits`), and with probability at most
`(q + 814) / 2^128` and `(q + 814) / 2^100` for the same keys at their larger limits (`standardUsersKey128`,
`standardUsersKey100` and the automated ones).
The constant 814 is the 812 hash calls of one verification and 2.
-/

namespace leanSphincs

/-- The standard users' key has 143 bits of security in the random-oracle model, at the adversary's own count. -/
theorem standardUsers_rom : SecurityBits standardUsersKey 143 814 :=
  LifetimesH28.kept20_bits _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (@Security.verifierHashCalls_h28 standardUsersKey rfl rfl rfl rfl) (by decide)

/-- The automated users' key has 143 bits of security in the random-oracle model, at the adversary's own count. -/
theorem automatedUsers_rom : SecurityBits automatedUsersKey 143 814 :=
  LifetimesH28.kept28_bits _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (@Security.verifierHashCalls_h28 automatedUsersKey rfl rfl rfl rfl) (by decide)

/-- The standard users' key at its larger limit has 100 bits of security in the random-oracle model. -/
theorem standardUsers100_rom : SecurityBits standardUsersKey100 100 814 :=
  LifetimesH28Bits100.kept20_bits100 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (@Security.verifierHashCalls_h28 standardUsersKey100 rfl rfl rfl rfl) (by decide)

/-- The automated users' key at its larger limit has 100 bits of security in the random-oracle model. -/
theorem automatedUsers100_rom : SecurityBits automatedUsersKey100 100 814 :=
  LifetimesH28Bits100.kept28_bits100 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (@Security.verifierHashCalls_h28 automatedUsersKey100 rfl rfl rfl rfl) (by decide)

/-- The standard users' key at its limit of 128 bits has 128 bits of security in the random-oracle model. -/
theorem standardUsers128_rom : SecurityBits standardUsersKey128 128 814 :=
  LifetimesH28Bits128.kept20_bits128 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (@Security.verifierHashCalls_h28 standardUsersKey128 rfl rfl rfl rfl) (by decide)

/-- The automated users' key at its limit of 128 bits has 128 bits of security in the random-oracle model. -/
theorem automatedUsers128_rom : SecurityBits automatedUsersKey128 128 814 :=
  LifetimesH28Bits128.kept28_bits128 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (@Security.verifierHashCalls_h28 automatedUsersKey128 rfl rfl rfl rfl) (by decide)

end leanSphincs
