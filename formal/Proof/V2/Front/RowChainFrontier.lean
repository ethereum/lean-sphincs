module

public import Proof.V2.Front.RowChainLaw

@[expose] public section

/-!
# The chain frontier row (P1A L3.3, L3.2(a))

A frontier query is an unasked hash query at step `j = x_i − 1` of chain `i` of a key whose depth is unset and that
holds no ticket for the chain. Its contact with the hidden value `c_j` reaches the chain (`setDepth`); without a
contact, a hit on `c_{j+1}` is bad. The contact has posterior probability at most `a_p`
(`post_map_le_aPE_of_contact`); a hit without a contact has probability at most `ν` times the probability of no
contact (`post_map_le_nu_of_hit`), so `μ bad ≤ (1 − μ reach) ν` (`kernelRow_chainFrontier_of`).
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

/-- **The chain frontier row** (P1A L3.3, L3.2(a)): a frontier query reaches the chain with probability at most
`a_p` and goes bad with probability at most `ν` times the probability of not reaching it. -/
theorem kernelRow_chainFrontier_of (s : World) (a : Act) (ℓ : Key) (i : ChainIndex) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .chainFrontier ℓ i) :
    KernelRow s.ghost (.chainFrontier ℓ i) ((s.step a).map World.ghost) := by
  obtain ⟨h0, y, v, rfl, hL, hv, hv0, hask, hcls, hnt⟩ := classify_eq_hashClass (c := .chainFrontier ℓ i) hc
    (by simp [StepClass.Trivial, HashClass.toStep]) (by simp [HashClass.toStep])
  obtain ⟨key, i', j, d, x, hcase⟩ := exists_chain_of_classifyHash hcls (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  obtain ⟨rfl, rfl, hj, hdepth⟩ := classifyHash_frontier hcase hcls
  have hbad : s.ghost.bad = false := Bool.eq_false_iff.2 fun h => hb (Or.inl h)
  have hp' : s.ghost.probes < 2 ^ 144 := hp.trans (by norm_num)
  have hlt : j.val < (x i).val := by omega
  rw [step_hash_map_ghost s y h0 hL]
  simp only [ghostNext_hash s y v hv hnt]
  have hG := fun ω => ghostHash_frontier hcase hcls ω (ω.answerFn y)
  have hne1 : s.ghost.withProbe.setBad ≠ s.ghost.withProbe.setDepth ℓ i := HState.setBad_ne_of_bad hbad
  have hne2 : s.ghost.withProbe ≠ s.ghost.withProbe.setDepth ℓ i := HState.ne_setDepth_of_depth hdepth
  have hne3 : s.ghost.withProbe.setBad ≠ s.ghost.withProbe := HState.setBad_ne_of_bad hbad
  have hGdep : ∀ ω, ghostHash v s y ω (ω.answerFn y) = s.ghost.withProbe.setDepth ℓ i →
      d = ω.table (chainCell ℓ i j) := fun ω hω => by
    rw [hG] at hω
    by_contra hcon
    rw [ite_eq_right hcon] at hω
    split_ifs at hω
    · exact hne1 hω
    · exact hne2 hω
  have hGbad : ∀ ω, ghostHash v s y ω (ω.answerFn y) = s.ghost.withProbe.setBad →
      ¬ d = ω.table (chainCell ℓ i j) ∧ truncateHash (ω.answerFn y) = ω.table (chainCellSucc ℓ i j) :=
    fun ω hω => by
      rw [hG] at hω
      split_ifs at hω with h1 h2
      · exact absurd hω.symm hne1
      · exact ⟨h1, h2⟩
      · exact absurd hω.symm hne3
  refine ⟨hdepth, fun b hb' => ?_,
    post_map_le_aPE_of_contact s h0 hbad v hv hv0 y hask hcase hlt hp' _ _ hGdep, ?_⟩
  · rw [PMF.support_map] at hb'
    obtain ⟨ω, -, rfl⟩ := hb'
    beta_reduce
    rw [hG]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · refine (post_map_le_nu_of_hit s h0 v hv y hask hcase _ _ hGbad).trans ?_
    gcongr
    exact map_le_of_imp _ _ _ _ hGdep

end leanSphincs.V2
