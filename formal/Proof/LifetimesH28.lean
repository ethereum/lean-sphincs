module

public import Proof.Own.Closing
public import Proof.Certificates.H28

@[expose] public section

/-! Proofs of the lifetimes at 159 bits of the key of height 28, at the adversary's own count: an adversary
that itself makes at most `q` hash calls forges with probability at most `(q + 900) / 2^159`, where 900 is the
898 hash calls of one verification and 2 (`SecurityBits`, `Rom/Game.lean`). Each theorem holds for every
`Params` with the key's fields and applies the unified Monotone-Poissonization + Cell-Thinning + Bellman
closing theorem of `Own/Closing.lean` to the certificates of `Certificates/H28.lean`. -/

namespace leanSphincs.LifetimesH28

open Security ForsPotential

/-- Every instance kept, 6,930,000 signatures. -/
theorem kept28_bits (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 160)
    (hv : numChains ≤ 40) (hnb : EncodingCode.neighborBound + 1 = 1561)
    (hH : totalHeight = 28) (hb : subtreeHeight = 28) (hk : forsTrees = 17) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 898) (hN : signatureLimit = 6930000) :
    SecurityBits P 159 900 := by
  have h := @det_bitsUnifiedFull P hb0 160 40 28 28 17 10 6930000 hD hv (by decide) hnb hH hb hk ha hN
    (by omega) Unified.cert_h28_b28 Unified.cert_h28_b28_ok (by decide)
  rwa [hV] at h

/-- The instances below 2^20 (2^10 of the 2^18 leaves of the top layer), 89,600 signatures. -/
theorem kept20_bits (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 160)
    (hv : numChains ≤ 40) (hnb : EncodingCode.neighborBound + 1 = 1561)
    (hH : totalHeight = 28) (hb : subtreeHeight = 20) (hk : forsTrees = 17) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 898) (hN : signatureLimit = 89600) :
    SecurityBits P 159 900 := by
  have h := @det_bitsUnified P hb0 160 40 28 20 17 10 89600 hD hv (by decide) hnb hH hb hk ha hN
    (by omega) Unified.cert_h28_b20 Unified.cert_h28_b20_ok [] [H0.coverh_h28_b20_0] H0.covers_h28_b20_ok
  rwa [hV] at h

end leanSphincs.LifetimesH28
