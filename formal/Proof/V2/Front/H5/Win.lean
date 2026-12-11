module

public import Proof.V2.Front.H5.Cases
public import Proof.V2.Front.H5.Bridge

@[expose] public section

/-!
# H5: a win passes a bad hazard state (P1A Theorem 5.1 with Errata 2 and 5; PHASE1B-v2 §7)

`won_not_pathGood` is the pathwise statement: at a sample without counter failure, no won state of the
adversary's strategy ends a path whose ghosts are all good. It follows from the case analysis of `Cases.lean`:
the index is landed, every layer signs its key's honest message, and either the forgery reuses a signed message
with its selected randomizer (then it is the logged signature, which the win excludes) or its digest is a
pending element that the final ghost covers. `eagerWin_le_eagerBad_h5` is H5, by the pathwise reduction
`eagerReach_le_of_path`.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security

namespace H5

/-- **The pathwise statement** (P1A Theorem 5.1): a reached won state of the adversary's strategy at a sample
without counter failure, whose table extends the known coordinates, has a bad ghost on its path. -/
theorem won_not_pathGood (adversary : Adversary) (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) {σ : game.Strategy}
    {s : World} (h : Reached ω (toStrat adversary) World.init σ s) (hW : Won s) : ¬ PathGood s := by
  intro hg
  obtain ⟨F, log, W⟩ := won_witness adversary ω h hW
  have hl := case_unlanded ω ht hω s F log W hg
  have hmsg := layers_canonical ω ht hω s F log W hg hl
  rcases case_digest ω ht hω s F log W hg hl with ⟨R0, σl, hmem, hR⟩ | ⟨e, he, hv, hvf⟩
  · have hF := case_suf ω ht hω s F log W hg hl hmsg hmem hR
    exact W.notContains ⟨⟨F.message, some σl⟩, W.signed _ _ _ hmem, rfl, by rw [hF]⟩
  · refine hg.2 (Or.inr (Or.inl ⟨e, he, fun c => ?_⟩))
    rw [hvf, hv]
    exact case_fors ω hω s F log W hg hl (hmsg 0 Params.numLayers_pos) c

/-- **H5** (P1A Theorem 5.1 with Errata 2 and 5; PHASE1B-v2 §7): at a sample of `prior` without counter failure,
the eager probability that the adversary's strategy halts with a win is at most that of reaching a bad ghost. -/
theorem eagerWin_le_eagerBad_h5 (adversary : Adversary) (ω : Sample) (hsupp : ω ∈ prior.support)
    (hω : ¬ ω.virt.Bad₀) :
    eagerReach Won ω (toStrat adversary) World.init ≤
      eagerReach (fun s => s.ghost.IsBad) ω (toStrat adversary) World.init :=
  eagerReach_le_of_path Won ω _ _ (by simp [World.init])
    fun _ _ h hW => won_not_pathGood adversary ω (Sample.table_eq_of_mem_support hsupp) hω h hW

end H5

end leanSphincs.V2
