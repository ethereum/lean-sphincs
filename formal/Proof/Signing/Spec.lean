module

public import Proof.Adaptive.Final

@[expose] public section

/-! The signing bound of the scheme of `Scheme/Spec.lean` for the two profiles: the certificate of
each key over `limit + 1` signatures (`certificateN_standard`, `certificateN_automated`) with the
assembly `Spec.signsWithin_of_certificateN`. -/

namespace leanSphincs.Signing

open Model Rpm.Cost
open scoped ENNReal

/-- The standard profile signs a message of the adversary's choice within 353,936 calls of `π`. -/
theorem specScheme_signsWithin_standard :
    SignsWithin (Spec.scheme .standard) (maxSignings := 89_600) (calls := 353_936)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) := by
  obtain ⟨z, Mg, Mc, hz, hzt, hg, hg1, hc, hc1, hmain⟩ := certificateN_standard
  have h := Spec.signsWithin_of_certificateN .standard 276_129 hz hzt ?_ hg1 ?_ hc1 ?_
    (by decide +kernel)
  · rwa [show Spec.signFixed + 276_129 = 353_936 from by decide] at h
  all_goals
    have hland : (letI := Spec.Profile.standard.params; landFail) = 1 - ((2 : ℝ≥0∞) ^ 8)⁻¹ := rfl
    have henc : (letI := Spec.Profile.standard.params; encodeFail) = rejectShare := by
      simp [encodeFail, rejectShare, codeWords]
  · rwa [hland]
  · rwa [henc]
  · have hd : (letI := Spec.Profile.standard.params; digestCalls * digestCallCost) = 1 := by decide
    unfold freshBound
    rw [hland, henc, hd]
    exact hmain

/-- The automated profile signs a message of the adversary's choice within 362,628 calls of `π`. -/
theorem specScheme_signsWithin_automated :
    SignsWithin (Spec.scheme .automated) (maxSignings := 6_930_000) (calls := 362_628)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) := by
  obtain ⟨z, Mg, Mc, hz, hzt, hg, hg1, hc, hc1, hmain⟩ := certificateN_automated
  have h := Spec.signsWithin_of_certificateN .automated 284_821 hz hzt ?_ hg1 ?_ hc1 ?_
    (by decide +kernel)
  · rwa [show Spec.signFixed + 284_821 = 362_628 from by decide] at h
  all_goals
    have hland : (letI := Spec.Profile.automated.params; landFail) = 1 - ((2 : ℝ≥0∞) ^ 0)⁻¹ := rfl
    have henc : (letI := Spec.Profile.automated.params; encodeFail) = rejectShare := by
      simp [encodeFail, rejectShare, codeWords]
  · rwa [hland]
  · rwa [henc]
  · have hd : (letI := Spec.Profile.automated.params; digestCalls * digestCallCost) = 1 := by decide
    unfold freshBound
    rw [hland, henc, hd]
    exact hmain

end leanSphincs.Signing

end
