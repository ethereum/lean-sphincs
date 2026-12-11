module

public import Proof.V2.Front.RowChainLaw

@[expose] public section

/-!
# The chain ticket row (P1A L3.4)

A ticket query is an unasked hash query at step `j = x_i − 1` of chain `i` of a key whose depth is unset and that
holds a ticket for the chain (the query's input is the answer of an earlier query at step `x_i − 2`). It uses the
ticket, and it is bad on a contact with the hidden value `c_j` or on a hit on `c_{j+1}`. A contact has posterior
probability at most `a_p`, and a hit without a contact at most `ν` times the probability of no contact, so the bad
mass is at most `γ_p` (`post_map_le_gammaPE`, `kernelRow_chainTicket_of`).
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

/-- **The chain ticket row** (P1A L3.4): a ticket query goes bad with probability at most `γ_p`. -/
theorem kernelRow_chainTicket_of (s : World) (a : Act) (ℓ : Key) (i : ChainIndex) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .chainTicket ℓ i) :
    KernelRow s.ghost (.chainTicket ℓ i) ((s.step a).map World.ghost) := by
  obtain ⟨h0, y, v, rfl, hL, hv, hv0, hask, hcls, hnt⟩ := classify_eq_hashClass (c := .chainTicket ℓ i) hc
    (by simp [StepClass.Trivial, HashClass.toStep]) (by simp [HashClass.toStep])
  obtain ⟨key, i', j, d, x, hcase⟩ := exists_chain_of_classifyHash hcls (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  obtain ⟨rfl, rfl, hj, hdepth, htk⟩ := classifyHash_ticket hcase hcls
  have hbad : s.ghost.bad = false := Bool.eq_false_iff.2 fun h => hb (Or.inl h)
  have hp' : s.ghost.probes < 2 ^ 144 := hp.trans (by norm_num)
  have hlt : j.val < (x i).val := by omega
  rw [step_hash_map_ghost s y h0 hL]
  simp only [ghostNext_hash s y v hv hnt]
  have hG := fun ω => ghostHash_ticket hcase hcls ω (ω.answerFn y)
  have hGbad : ∀ ω, ghostHash v s y ω (ω.answerFn y) = s.ghost.withProbe.setBad →
      d = ω.table (chainCell ℓ i j) ∨ truncateHash (ω.answerFn y) = ω.table (chainCellSucc ℓ i j) :=
    fun ω hω => by
      rw [hG] at hω
      by_contra hcon
      rw [ite_eq_right hcon] at hω
      exact HState.setBad_ne_of_bad (τ := s.ghost.withProbe.useTicket ℓ i) hbad hω.symm
  refine ⟨hdepth, htk, fun b hb' => ?_, post_map_le_gammaPE s h0 hbad v hv hv0 y hask hcase hlt hp' _ _ hGbad⟩
  rw [PMF.support_map] at hb'
  obtain ⟨ω, -, rfl⟩ := hb'
  beta_reduce
  rw [hG]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end leanSphincs.V2
