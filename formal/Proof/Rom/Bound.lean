module

public import Proof.Rom.Potential.Closing
public import Proof.Rom.FrontEnd.Assembly
public import Proof.Rom.LoadLaw.Sound

@[expose] public section

/-!
# Security in the random-oracle model for the two kept-instance shapes

`automated_bits` and `standard_bits` prove `SecurityBits P 143 814` for every `Params` with a key's fields
(`totalHeight = 28`, FORS of `16` trees of height `10`, `812` hash calls per verification): an adversary that itself
makes at most `q` hash calls, in a game of at most `q + 2^70` hash calls in all, forges with probability at most
`(q + 814)/2^143`. `automated_bits` keeps every instance (`subtreeHeight = 28`) and allows `32,610,000` signatures;
`standard_bits` keeps the instances below `2^20` (`subtreeHeight = 20`) and allows `340,000` signatures.
`Proof/Rom/Security.lean` instantiates them at the two keys.

Each proof composes four parts:
1. the front end (`frontEnd`, `Proof/Rom/FrontEnd/Assembly.lean`): a forgery costs at most
   `2(q + 2^70)·2^-256 + ε_ctr` plus the probability that a strategy within `x = q + 812` paid steps and `N`
   signatures reaches a bad state of the hazard game;
2. the supersolution of the hazard game (`supersolutionAuto`, `supersolutionStd`, `Proof/Rom/Potential/Lift.lean`),
   whose value at the initial state bounds that bad probability;
3. the closing (`theoremC_auto`, `theoremC_std`, `Proof/Rom/Potential/Closing.lean`): that initial value is at most
   the numeric obligation's expectation plus terms below `u·2^-120`, `u = xν`, and the total is at most
   `(q + 814)/2^143` once the obligation holds;
4. the numeric obligation `OBL N`, `E[Φ⁺(c, ĉ, u)] ≤ 2u(1 − 2^-110)` on `[812ν, ½)` (`obl_auto`, `obl_std`,
   `Proof/Rom/LoadLaw/Sound.lean`), proved from a certificate that the kernel checks (`autoCert_ok`, `stdCert_ok`).
-/

namespace leanSphincs.Rom

/-- `λ = 1` when every index bit is kept (`subtreeHeight = totalHeight`). -/
theorem landE_eq_one [Params] (h : subtreeHeight = totalHeight) : landE = 1 := by
  unfold landE landNN
  rw [h, Nat.sub_self]
  simp

/-- **Every instance kept, 32,610,000 signatures** (automated profile): forgery probability at most
`(q + 814)/2^143` for `q` own hash calls. -/
theorem automated_bits (P : Params) (hH : totalHeight = 28) (hb : subtreeHeight = 28) (hk : forsTrees = 16)
    (ha : forsHeight = 10) (hV : Security.verifierHashCalls = 812) (hN : signatureLimit = 32610000) :
    SecurityBits P 143 814 := by
  obtain ⟨F⟩ := frontEnd hH hk ha
  exact theoremC_auto F hV (landE_eq_one (by rw [hH, hb])) hN hb hH hk ha (obl_auto hb hN hH hk ha)

/-- **The instances below `2^20`, 340,000 signatures** (standard profile): forgery probability at most
`(q + 814)/2^143` for `q` own hash calls. -/
theorem standard_bits (P : Params) (hH : totalHeight = 28) (hb : subtreeHeight = 20) (hk : forsTrees = 16)
    (ha : forsHeight = 10) (hV : Security.verifierHashCalls = 812) (hN : signatureLimit = 340000) :
    SecurityBits P 143 814 := by
  obtain ⟨F⟩ := frontEnd hH hk ha
  exact theoremC_std F hV hN hb hH hk ha (obl_std hb hN hH hk ha)

end leanSphincs.Rom
