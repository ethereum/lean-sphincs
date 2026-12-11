module

public import Proof.V2.Front.RowChainLaw

@[expose] public section

/-!
# The deep chain row (P1A L3.3, L3.4)

A deep query is an unasked hash query at step `j < x_i − 1` of chain `i` of a key whose depth is unset. Only its
contact with the hidden value `c_j` is bad; otherwise it stays, and at `j = x_i − 2` it adds a ticket for the chain
(P1A L3.4). The contact has posterior probability at most `a_p` (`post_map_le_aPE_of_contact`,
`kernelRow_chainDeep_of`).
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

/-- **The deep chain row** (P1A L3.3; a ticket at `x − 2`, L3.4): a deep query goes bad with probability at most
`a_p`. -/
theorem kernelRow_chainDeep_of (s : World) (a : Act) (ℓ : Key) (i : ChainIndex) (b : Bool) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .chainDeep ℓ i b) :
    KernelRow s.ghost (.chainDeep ℓ i b) ((s.step a).map World.ghost) := by
  obtain ⟨h0, y, v, rfl, hL, hv, hv0, hask, hcls, hnt⟩ := classify_eq_hashClass (c := .chainDeep ℓ i b) hc
    (by simp [StepClass.Trivial, HashClass.toStep]) (by simp [HashClass.toStep])
  obtain ⟨key, i', j, d, x, hcase⟩ := exists_chain_of_classifyHash hcls (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  obtain ⟨rfl, rfl, hj, hdepth, -⟩ := classifyHash_deep hcase hcls
  have hbad : s.ghost.bad = false := Bool.eq_false_iff.2 fun h => hb (Or.inl h)
  have hp' : s.ghost.probes < 2 ^ 144 := hp.trans (by norm_num)
  have hlt : j.val < (x i).val := by omega
  rw [step_hash_map_ghost s y h0 hL]
  simp only [ghostNext_hash s y v hv hnt]
  have hG := fun ω => ghostHash_deep hcase hcls ω (ω.answerFn y)
  have hGbad : ∀ ω, ghostHash v s y ω (ω.answerFn y) = s.ghost.withProbe.setBad →
      d = ω.table (chainCell ℓ i j) := fun ω hω => by
    rw [hG] at hω
    by_contra hcon
    rw [ite_eq_right hcon] at hω
    split_ifs at hω
    · exact HState.setBad_ne_of_bad (τ := s.ghost.withProbe.addTicket ℓ i) hbad hω.symm
    · exact HState.setBad_ne_of_bad (τ := s.ghost.withProbe) hbad hω.symm
  refine ⟨hdepth, fun b' hb' => ?_, post_map_le_aPE_of_contact s h0 hbad v hv hv0 y hask hcase hlt hp' _ _ hGbad⟩
  rw [PMF.support_map] at hb'
  obtain ⟨ω, -, rfl⟩ := hb'
  beta_reduce
  rw [hG]
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl

end leanSphincs.V2
