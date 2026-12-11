module

public import Proof.V2.Front.World
public import Proof.V2.Front.Bad0
public import Proof.V2.Front.Swap
public import Proof.V2.Front.Interface
public import Proof.Reduction.SeedElimination
public import Proof.V2.Front.RowHitOnly

@[expose] public section

/-!
# The front end, assembled (BLUEPRINT §5.1, hops H1–H6; P1A Theorems 4.1 and 5.1; PLAN-FRONTEND §1)

`frontEnd` is proved from the game `game` of `World.lean` and the following leaves.

- The kernel rows (P1A Theorem 4.1 as a kernel decomposition, Erratum 8), one leaf per class with a hazard
  (`kernelRow_hitOnly` … `kernelRow_sign`); the classes without one are proved (`kernelRow_trivial`).
- **H1** is `Det.forgeAdvantage_le_seedFree` at `q + 2^70` hash calls (proved, reused).
- **H2–H3 and the program-to-strategy step** (`seedFree_le_eagerWin`): the seed-free game's win probability is at
  most the eager world's probability that the strategy of the adversary (`toStrat`) halts with a win.
- **bad₀** (`prior_bad₀_le`, `Bad0.lean`): the counter failure has probability at most `ε_ctr` (PHASE1A-errata
  Erratum 2), from the per-key leaf `prior_prepared_none_le`.
- **H5** (`eagerWin_le_eagerBad`): at a sample without counter failure, a winning run passes a bad hazard state
  (P1A Theorem 5.1 with Errata 2 and 5; PHASE1B-v2 §7).
- **H4** (`badProb_eq_eager`): the bad probability of a strategy in `game` is the eager world's (the tower property
  of the posterior).
- **H6** (`toStrat_within`): the adversary's strategy makes at most `q + 812` paid steps and `N` signatures.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

/-! ## The adversary as a strategy -/

/-- The answer of the last step, if it was the action `a`. -/
noncomputable def lastAns (a : Act) (s : World) : Option a.Ans :=
  match s.hist.getLast? with
  | some ⟨a', x⟩ => if h : a' = a then some (h ▸ x) else none
  | none => none

/-- A hash computation as a strategy of hash queries, then `k` of its output. -/
noncomputable def hashStrat {α : Type} (k : α → game.Strategy) : OracleComp HashSpec α → game.Strategy :=
  OracleComp.construct (C := fun _ => game.Strategy) k fun y _ rec =>
    .move (Act.hash y) fun s => match lastAns (.hash y) s with
      | some h => rec h
      | none => .stop

/-- The adversary's interaction as a strategy, with the signing log so far: draws, hash queries and signing
queries are actions; a signing query beyond the `N`-th stops the run (such a run loses); the forgery is verified
by hash queries and the run halts with the game's outcome. -/
noncomputable def advStrat (pk : PublicKey) :
    OracleComp (OracleWorld + SigningSpec) SignedMessage → QueryLog SigningSpec → game.Strategy :=
  OracleComp.construct (C := fun _ => QueryLog SigningSpec → game.Strategy)
    (fun forgery log => hashStrat
      (fun verified => .move (Act.halt (decide (SigningTranscript.Valid log ∧
        ¬ SigningTranscript.Contains log forgery) && verified)) fun _ => .stop)
      (Concrete.verify pk forgery.message forgery.signature))
    fun t _ rec log =>
      match t, rec with
      | .inl (.inl n), rec => .move (Act.draw n) fun s => match lastAns (.draw n) s with
          | some u => rec u log
          | none => .stop
      | .inl (.inr y), rec => .move (Act.hash y) fun s => match lastAns (.hash y) s with
          | some h => rec h log
          | none => .stop
      | .inr m, rec =>
          if log.length < signatureLimit then
            .move (Act.sign m) fun s => match lastAns (.sign m) s with
              | some r => rec r.2 (log ++ [⟨m, r.2⟩])
              | none => .stop
          else .stop

/-- **The adversary's strategy**: key generation, then the adversary on the public key it answers. -/
noncomputable def toStrat (adversary : Adversary) : game.Strategy :=
  .move Act.keygen fun s => match lastAns .keygen s with
    | some v => advStrat v.pk (adversary.main v.pk) []
    | none => .stop

/-! ## The eager world's run -/

/-- The probability that the run of a strategy in the eager world at the sample `ω`, from `s`, reaches a state in
`E` (states in `E` absorb). As in `World.step`, an action that does not take effect leaves the state unchanged. -/
noncomputable def eagerReach (E : World → Prop) (ω : Sample) : game.Strategy → World → ℝ≥0∞
  | .stop, s => if E s then 1 else 0
  | .move a next, s => if E s then 1 else if s.Live a then
      expect (s.ansAt ω a) fun ans => eagerReach E ω (next (s.extend a ω ans)) (s.extend a ω ans)
    else eagerReach E ω (next s) s

/-- The run halted with a win. -/
def Won (s : World) : Prop := s.hist.getLast? = some ⟨Act.halt true, ()⟩

theorem eagerReach_le_one (E : World → Prop) (ω : Sample) :
    ∀ (σ : game.Strategy) (s : World), eagerReach E ω σ s ≤ 1 := by
  intro σ
  induction σ with
  | stop => intro s; unfold eagerReach; split_ifs <;> simp
  | move a next ih =>
      intro s
      unfold eagerReach
      split_ifs
      · exact le_rfl
      · exact expect_le_const _ fun ans => ih _ _
      · exact ih _ _

/-! ## The leaves of the reduction -/

/-- **H2–H3 and the program-to-strategy step** (BLUEPRINT §5.1; `HiddenBridge.evalDist_seedFree_completion`,
`HiddenBridge.hiddenRun_eq`). The seed-free game averages the capped hidden-row run over `prior`; at each sample
that run is the run of `toStrat` in the eager world (the oracle `Sample.answerFn`, the signer `Sample.signAns`),
except that the budget cap and the cut after `N` signatures only lose wins. -/
theorem seedFree_le_eagerWin (adversary : Adversary) (q : ℕ) :
    Pr{let x ← Reduce.seedFreeExperiment adversary q}[Reduce.Win x] ≤
      expect prior fun ω => eagerReach Won ω (toStrat adversary) World.init := by
  sorry

/-- **H5: a win passes a bad hazard state** (P1A Theorem 5.1 with Errata 2 and 5; PHASE1B-v2 §7). At a sample
whose counter searches all succeed, every run of the adversary's strategy that halts with a win reaches a state
whose ghost is bad (the verifier's queries are steps of the run). -/
theorem eagerWin_le_eagerBad (adversary : Adversary) (ω : Sample) (hω : ¬ ω.virt.Bad₀) :
    eagerReach Won ω (toStrat adversary) World.init ≤
      eagerReach (fun s => s.ghost.IsBad) ω (toStrat adversary) World.init := by
  sorry

/-! ## H4: the tower identity -/

/-- Regrouping a sum over samples and answers by the answer and the bookkeeping's next ghost. -/
theorem tsum_regroup {β : Type} (w : Sample → ℝ≥0∞) (p : Sample → β → ℝ≥0∞) (gN : Sample → β → HState)
    (H : Sample → β → HState → ℝ≥0∞) :
    ∑' ω, w ω * ∑' b, p ω b * H ω b (gN ω b) =
      ∑' b, ∑' g, ∑' ω, (if g = gN ω b then w ω * p ω b else 0) * H ω b g := by
  have h1 : ∀ ω b, p ω b * H ω b (gN ω b) =
      ∑' g, if g = gN ω b then p ω b * H ω b g else 0 := fun ω b =>
    (tsum_ite_eq (gN ω b) (fun g => p ω b * H ω b g)).symm
  simp_rw [h1, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun b => ?_
  rw [tsum_comm]
  refine tsum_congr fun g => tsum_congr fun ω => ?_
  split_ifs <;> simp [mul_assoc]

/-- The weight of the initial state is the prior. -/
theorem weight_init (ω : Sample) : weight World.init ω = prior ω := by
  simp [weight, replay, lik, runFrom, World.init]

theorem mass_init : mass World.init = 1 := by
  simp only [mass, weight_init]
  exact prior.tsum_coe

/-- **The tower identity**, from any state: the state's mass times the game's bad probability is the eager world's,
summed against the state's posterior weight. -/
theorem mass_mul_badProb (σ : game.Strategy) : ∀ s : World,
    mass s * σ.badProb s = ∑' ω, weight s ω * eagerReach (fun s => s.ghost.IsBad) ω σ s := by
  induction σ with
  | stop =>
      intro s
      simp only [Mdp.Strategy.badProb, eagerReach]
      by_cases hb : s.ghost.IsBad
      · have hb' : game.bad s := hb
        simp only [hb, hb', ite_true, mul_one, mass]
      · have hb' : ¬ game.bad s := hb
        simp only [hb, hb', ite_false, mul_zero, tsum_zero]
  | move a next ih =>
      intro s
      simp only [Mdp.Strategy.badProb, eagerReach]
      by_cases hb : s.ghost.IsBad
      · have hb' : game.bad s := hb
        simp only [hb, hb', ite_true, mul_one, mass]
      have hb' : ¬ game.bad s := hb
      simp only [hb, hb', ite_false]
      by_cases h0 : mass s = 0
      · have hw : ∀ ω, weight s ω = 0 := tsum_eq_zero_iff.1 h0
        simp [h0, hw]
      by_cases hL : s.Live a
      · have hstep : World.step s a = (s.post h0).bind fun ω => (s.ansAt ω a).map (s.extend a ω) := by
          unfold World.step
          rw [dite_eq_right h0, ite_eq_left hL]
        simp only [hL, ite_true]
        change mass s * expect (World.step s a) (fun s' : World => (next s').badProb s') = _
        rw [hstep, expect_bind]
        simp only [expect_map]
        -- the posterior's expectation times the mass is the weighted sum
        have hpost : ∀ G : Sample → ℝ≥0∞, mass s * expect (s.post h0) G = ∑' ω, weight s ω * G ω := by
          intro G
          have h : expect (s.post h0) G = ∑' ω, weight s ω * (mass s)⁻¹ * G ω := rfl
          rw [h, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun ω => ?_
          rw [mul_comm (weight s ω), mul_assoc, ← mul_assoc (mass s), ENNReal.mul_inv_cancel h0 (mass_ne_top s),
            one_mul]
        rw [hpost]
        unfold expect
        refine (tsum_regroup (weight s) (fun ω b => s.ansAt ω a b) (fun ω b => ghostNext s a ω b)
            (fun _ b g => (next (s.next a b g)).badProb (s.next a b g))).trans
          (Eq.trans ?_ (tsum_regroup (weight s) (fun ω b => s.ansAt ω a b) (fun ω b => ghostNext s a ω b)
            (fun ω b g => eagerReach (fun s => s.ghost.IsBad) ω (next (s.next a b g)) (s.next a b g))).symm)
        refine tsum_congr fun b => tsum_congr fun g => ?_
        have hw : ∀ ω, (if g = ghostNext s a ω b then weight s ω * s.ansAt ω a b else 0) =
            weight (s.next a b g) ω := fun ω => by
          have hn := weight_next s a b g ω
          simp only [hL, ite_true] at hn
          rw [hn]
          by_cases hg : ghostNext s a ω b = g
          · rw [ite_eq_left hg.symm, ite_eq_left hg]
          · rw [ite_eq_right (Ne.symm hg), ite_eq_right hg]
        simp only [hw]
        rw [← ih (s.next a b g) (s.next a b g), ENNReal.tsum_mul_right]
        rfl
      · have hstep : World.step s a = PMF.pure s := by
          unfold World.step
          rw [dite_eq_right h0, ite_eq_right hL]
        simp only [hL, ite_false]
        change mass s * expect (World.step s a) (fun s' : World => (next s').badProb s') = _
        rw [hstep, expect_pure]
        exact ih s s

/-- **H4: the game is the eager world** (PLAN-FRONTEND G16–G18). The kernel of `game` is the posterior predictive
of the eager world given the state (the state determines its path), so the bad probability of any strategy is the
eager world's, averaged over `prior`. -/
theorem badProb_eq_eager (σ : game.Strategy) :
    σ.badProb World.init = expect prior fun ω => eagerReach (fun s => s.ghost.IsBad) ω σ World.init := by
  have h := mass_mul_badProb σ World.init
  rw [mass_init, one_mul] at h
  rw [h]
  unfold expect
  simp only [weight_init]

/-- **H6: the strategy is within budget** (PLAN-FRONTEND G20; `Own.ownBound_draw/hash/sign`,
`Security.verify_hashBound`). Absorbing SHAKE256, memoizing the signer and internalizing long inputs leave at most
`q` own hash queries; the verifier makes `verifierHashCalls`; the cut keeps at most `N` signatures. -/
theorem toStrat_within (adversary : Game.Adversary) (q : ℕ) (hown : Game.HasOwnQueryBound adversary q)
    (gs : Absorb.STab) :
    (toStrat (Internalize.internalize (Memo.memoAdv (Absorb.absorb gs adversary)))).Within
      (q + Security.verifierHashCalls) signatureLimit := by
  sorry

/-! ## The kernel rows -/

/-- The rows of the classes without a hazard: the hazard state does not move. -/
theorem kernelRow_trivial (s : World) (a : Act) (h : (classify s a).Trivial) :
    KernelRow s.ghost (classify s a) ((s.step a).map World.ghost) := by
  rw [step_map_ghost_of_trivial s a h]
  rcases h with h | h | h <;> rw [h] <;> rfl

/-- **Hit-only row** (P1A L3.1, L3.2(b); Thm 4.1 hit row): a fresh answer equals a fixed target with
probability `ν`. -/
theorem kernelRow_hitOnly (s : World) (a : Act) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .hitOnly) :
    KernelRow s.ghost .hitOnly ((s.step a).map World.ghost) :=
  kernelRow_hitOnly_of s a hb hc

/-- **Chain frontier row** (P1A L3.3, L3.2(a)). -/
theorem kernelRow_chainFrontier (s : World) (a : Act) (ℓ : Key) (i : ChainIndex) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .chainFrontier ℓ i) :
    KernelRow s.ghost (.chainFrontier ℓ i) ((s.step a).map World.ghost) := by
  sorry

/-- **Chain ticket row** (P1A L3.4). -/
theorem kernelRow_chainTicket (s : World) (a : Act) (ℓ : Key) (i : ChainIndex) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .chainTicket ℓ i) :
    KernelRow s.ghost (.chainTicket ℓ i) ((s.step a).map World.ghost) := by
  sorry

/-- **Deep chain row** (P1A L3.3; a ticket at `x − 2`, L3.4). -/
theorem kernelRow_chainDeep (s : World) (a : Act) (ℓ : Key) (i : ChainIndex) (b : Bool) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .chainDeep ℓ i b) :
    KernelRow s.ghost (.chainDeep ℓ i b) ((s.step a).map World.ghost) := by
  sorry

/-- **Reached-key chain row** (P1A L3.3, Erratum 4). -/
theorem kernelRow_chainContact (s : World) (a : Act) (ℓ : Key) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .chainContact ℓ) :
    KernelRow s.ghost (.chainContact ℓ) ((s.step a).map World.ghost) := by
  sorry

/-- **Encoding row** (P1A L3.5, L3.5′; `Security.EncodingCode.allUnitNeighbors_card_le` for the `36ν`). -/
theorem kernelRow_encoding (s : World) (a : Act) (ℓ : Key) (x : Encoding) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .encoding ℓ x) :
    KernelRow s.ghost (.encoding ℓ x) ((s.step a).map World.ghost) := by
  sorry

/-- **FORS leaf row** (P1A L3.6, Erratum 6). -/
theorem kernelRow_leafProbe (s : World) (a : Act) (t : LeafAt) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .leafProbe t) :
    KernelRow s.ghost (.leafProbe t) ((s.step a).map World.ghost) := by
  sorry

/-- **FORS pair row** (P1A L3.6 with Erratum 3: the joint exclusion law, `pair² ≤ 2a_p²`). -/
theorem kernelRow_pairProbe (s : World) (a : Act) (t : LeafAt) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .pairProbe t) :
    KernelRow s.ghost (.pairProbe t) ((s.step a).map World.ghost) := by
  sorry

/-- **Fresh digest row** (P1A §3.7; `Scheme.evalDist_fullDigestView_uniform`): exactly `digestLaw`. -/
theorem kernelRow_digest (s : World) (a : Act) (m : Message) (R : Randomness) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .digest m R) :
    KernelRow s.ghost (.digest m R) ((s.step a).map World.ghost) := by
  sorry

/-- **Sign row** (P1A §3.7 with Errata 1 and 2): exactly `signLaw`. -/
theorem kernelRow_sign (s : World) (a : Act) (m : Message) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .sign m) :
    KernelRow s.ghost (.sign m) ((s.step a).map World.ghost) := by
  sorry

/-- **P1A Theorem 4.1** for the game: at a non-bad hazard state, each step's projected kernel is its class's
row. -/
theorem kernelRow_game (s : World) (a : Act) (hb : ¬ s.ghost.IsBad) (hp : s.ghost.probes < 2 ^ 143) :
    KernelRow s.ghost (classify s a) ((s.step a).map World.ghost) := by
  cases hc : classify s a with
  | noop => rw [← hc]; exact kernelRow_trivial s a (Or.inl hc)
  | free => rw [← hc]; exact kernelRow_trivial s a (Or.inr (Or.inl hc))
  | signRepeat => rw [← hc]; exact kernelRow_trivial s a (Or.inr (Or.inr hc))
  | hitOnly => exact kernelRow_hitOnly s a hb hp hc
  | chainFrontier ℓ i => exact kernelRow_chainFrontier s a ℓ i hb hp hc
  | chainTicket ℓ i => exact kernelRow_chainTicket s a ℓ i hb hp hc
  | chainDeep ℓ i b => exact kernelRow_chainDeep s a ℓ i b hb hp hc
  | chainContact ℓ => exact kernelRow_chainContact s a ℓ hb hp hc
  | encoding ℓ x => exact kernelRow_encoding s a ℓ x hb hp hc
  | leafProbe t => exact kernelRow_leafProbe s a t hb hp hc
  | pairProbe t => exact kernelRow_pairProbe s a t hb hp hc
  | digest m R => exact kernelRow_digest s a m R hb hp hc
  | sign m => exact kernelRow_sign s a m hb hp hc

/-! ## The reduction -/

/-- The seed-elimination term in `ℝ≥0∞`. -/
theorem seedTerm_eq (q : ℕ) :
    2 * (((q + 2 ^ 70 : ℕ) : ℝ≥0∞) / 2 ^ 256) = ENNReal.ofReal (2 * ((q : ℝ) + 2 ^ 70) / 2 ^ 256) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, mul_div_assoc]
  congr 2
  rw [show ((q : ℝ) + 2 ^ 70) = ((q + 2 ^ 70 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]

/-- The win probability of the seed-free game at one SHAKE256 table is at most `ε_ctr` plus the bad probability of
the adversary's strategy in `game` (bad₀, H2–H5). -/
theorem seedFree_le (hH : totalHeight = 28) (adversary : Adversary) (q : ℕ) :
    Pr{let x ← Reduce.seedFreeExperiment adversary q}[Reduce.Win x] ≤
      ENNReal.ofReal epsCtr + (toStrat adversary).badProb World.init := by
  refine (seedFree_le_eagerWin adversary q).trans ?_
  rw [badProb_eq_eager]
  calc expect prior (fun ω => eagerReach Won ω (toStrat adversary) World.init)
      ≤ expect prior (fun ω => (if ω.virt.Bad₀ then 1 else 0) +
          eagerReach (fun s => s.ghost.IsBad) ω (toStrat adversary) World.init) := by
        refine expect_mono _ fun ω => ?_
        split_ifs with h
        · exact (eagerReach_le_one _ _ _ _).trans le_self_add
        · rw [zero_add]; exact eagerWin_le_eagerBad adversary ω h
    _ = _ := by rw [expect_add]
    _ ≤ _ := add_le_add (prior_bad₀_le hH) le_rfl

/-- **The reduction** (hops H1–H6): the field `FrontEnd.reduction` for `game`. -/
theorem game_reduction (hH : totalHeight = 28) (q : ℕ) (adversary : Game.Adversary)
    (hown : Game.HasOwnQueryBound adversary q) (hbound : Game.HasHashQueryBound adversary (q + 2 ^ 70)) :
    ∃ σ : game.Strategy, σ.Within (q + Security.verifierHashCalls) signatureLimit ∧
      Game.forgeAdvantage adversary ≤
        ENNReal.ofReal (2 * ((q : ℝ) + 2 ^ 70) / 2 ^ 256 + epsCtr) + σ.badProb World.init := by
  let A' : Absorb.STab → Adversary := fun gs => Internalize.internalize (Memo.memoAdv (Absorb.absorb gs adversary))
  obtain ⟨gs, hgs⟩ := Finite.exists_max fun gs => (toStrat (A' gs)).badProb World.init
  refine ⟨toStrat (A' gs), toStrat_within adversary q hown gs, ?_⟩
  have h := Det.forgeAdvantage_le_seedFree adversary (q + 2 ^ 70) hbound
    (ENNReal.ofReal epsCtr + (toStrat (A' gs)).badProb World.init)
    fun gs' => (seedFree_le hH (A' gs') (q + 2 ^ 70)).trans (add_le_add le_rfl (hgs gs'))
  refine h.trans (le_of_eq ?_)
  rw [seedTerm_eq, ENNReal.ofReal_add (by positivity) epsCtr_nonneg]
  ring

/-- **The front end** (BLUEPRINT §5; P1A Theorems 4.1 and 5.1 as amended by Errata 1–8 and PHASE1B-v2 §7), built
from the game `game`. -/
noncomputable def frontEndOf (hH : totalHeight = 28) : FrontEnd where
  M := game
  proj := World.ghost
  init := World.init
  proj_init := rfl
  bad_proj _ h := h
  classify := classify
  cost_eq := classify_cost
  signs_eq := classify_signs
  kernel_row := kernelRow_game
  reduction := game_reduction hH

/-- **The front end exists** (BLUEPRINT §5, hops H1–H6; P1A Theorems 4.1 and 5.1 as amended by Errata 1–8 and
PHASE1B-v2 §7) for the two keys' shape: a 28-bit index and FORS of 16 trees of height 10. -/
theorem frontEnd (hH : totalHeight = 28) (_hk : forsTrees = 16) (_ha : forsHeight = 10) : Nonempty FrontEnd :=
  ⟨frontEndOf hH⟩

end leanSphincs.V2
