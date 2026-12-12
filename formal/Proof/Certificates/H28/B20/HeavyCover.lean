module

public import Proof.Certificates.H28.B20.HeavyCoverData

@[expose] public section

namespace leanSphincs.Security.H0

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem tabch_h28_b20_0_ok : checkPT tabch_h28_b20_0 = true := checkPT_poisOf (by decide +kernel)

theorem largeh_h28_b20_0_0_ok : checkOptBD 160 28 20 17 10 tabch_h28_b20_0 largeh_h28_b20_0_0 largeh_h28_b20_0_0_cB = true :=
    by decide +kernel

theorem coverh_h28_b20_0_ok : checkCoverHD 160 28 20 17 10 1 89600 361721655239398469010226459513012779533283098625 coverh_h28_b20_0 = true :=
  checkCoverHD_of_pt [largeh_h28_b20_0_0_cB]
    (.cons largeh_h28_b20_0_0_ok <| .nil)
    tabch_h28_b20_0_ok
    (by decide +kernel)

/-- The heavy cover reaches every budget below `2^159` starting at `361721655239398469010226459513012779533283098625`. -/
theorem covers_h28_b20_ok : ForsPotential.checkCoversHD 160 28 20 17 10 1 89600 361721655239398469010226459513012779533283098625 [] [coverh_h28_b20_0] = true := by
  simp only [ForsPotential.checkCoversHD, ForsPotential.checkCoversHeavyD, Bool.and_eq_true]
  exact ⟨coverh_h28_b20_0_ok, by decide +kernel⟩

end leanSphincs.Security.H0
