module

public import Proof.V2.Core.Closing
public import Proof.V2.Front.Assembly
public import Proof.V2.Cert.Sound

@[expose] public section

/-!
# Security in the random-oracle model for the two kept-instance shapes (BLUEPRINT §0, §8; PHASE1B-v2 §8.1)

`automated_bits` and `standard_bits` hold for every `Params` with a key's fields: an adversary that itself makes
at most `q` hash calls, in a game of at most `q + 2^70` hash calls in all, forges with probability at most
`(q + 814)/2^143`. `Proof/Rom/Security.lean` instantiates them at the two keys.

The proof composes the front end (`frontEnd`, `Proof/V2/Front/Assembly.lean`), the supersolutions of the core
(`supersolutionAuto`, `supersolutionStd`, `Proof/V2/Core/Lift.lean`), Theorem C (`theoremC_auto`, `theoremC_std`,
`Proof/V2/Core/Closing.lean`) and the numeric obligation from the certificates (`obl_auto`, `obl_std`,
`Proof/V2/Cert/Sound.lean`).
-/

namespace leanSphincs.V2

/-- `λ = 1` when every index bit is kept (`subtreeHeight = totalHeight`). -/
theorem landE_eq_one [Params] (h : subtreeHeight = totalHeight) : landE = 1 := by
  unfold landE landNN
  rw [h, Nat.sub_self]
  simp

/-- **Every instance kept, 32,610,000 signatures** (automated profile): 143 bits with slack 814. -/
theorem automated_bits (P : Params) (hH : totalHeight = 28) (hb : subtreeHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10)
    (hV : Security.verifierHashCalls = 812) (hN : signatureLimit = 32610000) :
    SecurityBits P 143 814 := by
  obtain ⟨F⟩ := frontEnd hH hk ha
  exact theoremC_auto F hV (landE_eq_one (by rw [hH, hb])) hN hb hH hk ha (obl_auto hb hN hH hk ha)

/-- **The instances below 2^20, 340,000 signatures** (standard profile): 143 bits with slack 814. -/
theorem standard_bits (P : Params) (hH : totalHeight = 28) (hb : subtreeHeight = 20) (hk : forsTrees = 16) (ha : forsHeight = 10)
    (hV : Security.verifierHashCalls = 812) (hN : signatureLimit = 340000) :
    SecurityBits P 143 814 := by
  obtain ⟨F⟩ := frontEnd hH hk ha
  exact theoremC_std F hV hN hb hH hk ha (obl_std hb hN hH hk ha)

end leanSphincs.V2
