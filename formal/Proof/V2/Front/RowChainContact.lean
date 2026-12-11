module

public import Proof.V2.Front.RowChainLaw

@[expose] public section

/-!
# The reached-key chain row (P1A L3.3, Erratum 4)

A reached-key query is an unasked hash query at step `j < x_i` of chain `i` of a key whose depth is set. It is bad
on a contact with the hidden value `c_j`, or, at the frontier `j = x_i − 1` or at the held cell's address below
the reached chain (`D_ℓ = e_i`, `j = x_i − 2`), on a hit on `c_{j+1}`. The held-cell hit is an answer read off an
unconditioned outside cell: a query that misses `c_j` is answered by the outside table
(`Sample.answerFn_of_parse_miss`), at a cell the history has not read (`outsideUnread_of`), so the outside law
prices it at `ν` (`post_chainHit_le`). The bad mass is at most `γ_p` (`post_map_le_gammaPE`,
`kernelRow_chainContact_of`).
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

/-- **The reached-key chain row** (P1A L3.3, Erratum 4): a reached-key query goes bad with probability at most
`γ_p`. -/
theorem kernelRow_chainContact_of (s : World) (a : Act) (ℓ : Key) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .chainContact ℓ) :
    KernelRow s.ghost (.chainContact ℓ) ((s.step a).map World.ghost) := by
  obtain ⟨h0, y, v, rfl, hL, hv, hv0, hask, hcls, hnt⟩ := classify_eq_hashClass (c := .chainContact ℓ) hc
    (by simp [StepClass.Trivial, HashClass.toStep]) (by simp [HashClass.toStep])
  obtain ⟨key, i, j, d, x, hcase⟩ := exists_chain_of_classifyHash hcls (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  obtain ⟨rfl, hlt, hdepth⟩ := classifyHash_contact hcase hcls
  have hbad : s.ghost.bad = false := Bool.eq_false_iff.2 fun h => hb (Or.inl h)
  have hp' : s.ghost.probes < 2 ^ 144 := hp.trans (by norm_num)
  rw [step_hash_map_ghost s y h0 hL]
  simp only [ghostNext_hash s y v hv hnt]
  have hG := fun ω => ghostHash_contact hcase hcls ω (ω.answerFn y)
  have hGbad : ∀ ω, ghostHash v s y ω (ω.answerFn y) = s.ghost.withProbe.setBad →
      d = ω.table (chainCell ℓ i j) ∨ truncateHash (ω.answerFn y) = ω.table (chainCellSucc ℓ i j) :=
    fun ω hω => by
      rw [hG] at hω
      split_ifs at hω with h1
      · exact h1.imp id And.right
      · exact absurd hω.symm (HState.setBad_ne_of_bad hbad)
  refine ⟨hdepth, fun b hb' => ?_, post_map_le_gammaPE s h0 hbad v hv hv0 y hask hcase hlt hp' _ _ hGbad⟩
  rw [PMF.support_map] at hb'
  obtain ⟨ω, -, rfl⟩ := hb'
  beta_reduce
  rw [hG]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end leanSphincs.V2
