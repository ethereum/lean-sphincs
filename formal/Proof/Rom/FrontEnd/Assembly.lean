module

public import Proof.Rom.FrontEnd.World
public import Proof.Rom.FrontEnd.Strategy
public import Proof.Rom.FrontEnd.Forgery.Win
public import Proof.Rom.FrontEnd.Bad0
public import Proof.Rom.FrontEnd.Swap
public import Proof.Rom.FrontEnd.Interface
public import Proof.Reduction.SeedElimination
public import Proof.Rom.FrontEnd.Rows.HitOnly
public import Proof.Rom.FrontEnd.Rows.Encoding
public import Proof.Rom.FrontEnd.SeedFree.Within
public import Proof.Rom.FrontEnd.SeedFree.Prior
public import Proof.Rom.FrontEnd.Rows.Digest
public import Proof.Rom.FrontEnd.Rows.Sign
public import Proof.Rom.FrontEnd.Rows.ChainFrontier
public import Proof.Rom.FrontEnd.Rows.ChainTicket
public import Proof.Rom.FrontEnd.Rows.ChainDeep
public import Proof.Rom.FrontEnd.Rows.ChainContact
public import Proof.Rom.FrontEnd.Rows.LeafProbe
public import Proof.Rom.FrontEnd.Rows.PairProbe

@[expose] public section

/-!
# The front end, assembled

`frontEnd` is proved from the game `game` of `World.lean` and the following steps.

- **Seed elimination** is `Det.forgeAdvantage_le_seedFree` at `q + 2^70` hash calls.
- **The seed-free game as an eager run** (`seedFree_le_eagerWin`): the seed-free game's win probability is at
  most the eager world's probability that the strategy of the adversary (`toStrat`) halts with a win.
- **The counter failure** (`prior_bad₀_le`, `Bad0.lean`) has probability at most `ε_ctr`, from the per-key bound
  `prior_prepared_none_le`.
- **A win passes a bad state** (`eagerWin_le_eagerBad`): at a sample without counter failure, a winning run passes
  a bad hazard state.
- **The game is the eager world** (`badProb_eq_eager`): the bad probability of a strategy in `game` is the eager
  world's, by the tower property of the posterior.
- **The budget** (`toStrat_within`): the adversary's strategy makes at most `q + 812` paid steps and `N`
  signatures.
- **The kernel rows**, one per class with a hazard (`kernelRow_hitOnly` … `kernelRow_sign`); the classes without
  one leave the hazard state unchanged (`kernelRow_trivial`).
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.Rom

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

/-! ## The leaves of the reduction -/

/-- **The seed-free game as the eager world's run** (`HiddenBridge.evalDist_seedFree_completion`,
`HiddenBridge.hiddenRun_eq`). The seed-free game averages the capped hidden-row run over `prior`; at each sample
that run is the run of `toStrat` in the eager world (the oracle `Sample.answerFn`, the signer `Sample.signAns`),
except that the budget cap and the cut after `N` signatures only lose wins. The adversary never repeats a signing
query (`ForsPotential.NoRepeat`, as the memoizing adversary `Memo.memoAdv` of the reduction chain): the eager world
answers a repeat with the logged signature, the game with a fresh one. -/
theorem seedFree_le_eagerWin (adversary : Adversary) (q : ℕ) (hnr : adversary.NoRepeat) :
    Pr{let x ← Reduce.seedFreeExperiment adversary q}[Reduce.Win x] ≤
      expect prior fun ω => eagerReach Won ω (toStrat adversary) World.init :=
  SeedFree.seedFree_le_eagerWin_of_noRepeat adversary q hnr

/-- **A win passes a bad hazard state.** At a sample of `prior` whose counter searches all succeed, every run of
the adversary's strategy that halts with a win reaches a state whose ghost is bad (the verifier's queries are steps
of the run). The proof follows the verifier down from the public root: every forged component is canonical, or the
query that produced it set a bad event, or its flags make the forgery's pending element Covered; a forgery on a
signed pair whose inputs are all canonical is the logged signature, which the win excludes. -/
theorem eagerWin_le_eagerBad (adversary : Adversary) (ω : Sample) (hsupp : ω ∈ prior.support)
    (hω : ¬ ω.virt.Bad₀) :
    eagerReach Won ω (toStrat adversary) World.init ≤
      eagerReach (fun s => s.ghost.IsBad) ω (toStrat adversary) World.init :=
  Forgery.eagerWin_le_eagerBad_h5 adversary ω hsupp hω

/-! ## The game is the eager world: the tower identity -/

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

/-- **The game is the eager world.** The kernel of `game` is the posterior predictive
of the eager world given the state (the state determines its path), so the bad probability of any strategy is the
eager world's, averaged over `prior`. -/
theorem badProb_eq_eager (σ : game.Strategy) :
    σ.badProb World.init = expect prior fun ω => eagerReach (fun s => s.ghost.IsBad) ω σ World.init := by
  have h := mass_mul_badProb σ World.init
  rw [mass_init, one_mul] at h
  rw [h]
  unfold expect
  simp only [weight_init]

/-- **The strategy is within budget** (`Own.ownBound_draw/hash/sign`, `Security.verify_hashBound`). Absorbing
SHAKE256, memoizing the signer and internalizing long inputs leave at most `q` own hash queries; the verifier makes
`verifierHashCalls`; the cut keeps at most `N` signatures. -/
theorem toStrat_within (adversary : Game.Adversary) (q : ℕ) (hown : Game.HasOwnQueryBound adversary q)
    (gs : Absorb.STab) :
    (toStrat (Internalize.internalize (Memo.memoAdv (Absorb.absorb gs adversary)))).Within
      (q + Security.verifierHashCalls) signatureLimit :=
  SeedFree.toStrat_within_chain adversary q hown gs

/-! ## The kernel rows -/

/-- The rows of the classes without a hazard: the hazard state does not move. -/
theorem kernelRow_trivial (s : World) (a : Act) (h : (classify s a).Trivial) :
    KernelRow s.ghost (classify s a) ((s.step a).map World.ghost) := by
  rw [step_map_ghost_of_trivial s a h]
  rcases h with h | h | h <;> rw [h] <;> rfl

/-- **Hit-only row**: an input has at most one target, and a fresh answer equals it with probability `ν`. -/
theorem kernelRow_hitOnly (s : World) (a : Act) (hb : ¬ s.ghost.IsBad) (hc : classify s a = .hitOnly) :
    KernelRow s.ghost .hitOnly ((s.step a).map World.ghost) :=
  kernelRow_hitOnly_of s a hb hc

/-- **Chain frontier row**: a contact at the hidden frontier value `c_{x−1}` (at most `a_p`) reaches the chain;
otherwise a hit (at most `ν`) is bad. -/
theorem kernelRow_chainFrontier (s : World) (a : Act) (ℓ : Key) (i : ChainIndex) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .chainFrontier ℓ i) :
    KernelRow s.ghost (.chainFrontier ℓ i) ((s.step a).map World.ghost) :=
  kernelRow_chainFrontier_of s a ℓ i hb hp hc

/-- **Chain ticket row**: a frontier query on a ticket value is bad with probability at most `γ_p` (a contact or
a hit gives a chain value two below the codeword); otherwise the ticket is used. -/
theorem kernelRow_chainTicket (s : World) (a : Act) (ℓ : Key) (i : ChainIndex) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .chainTicket ℓ i) :
    KernelRow s.ghost (.chainTicket ℓ i) ((s.step a).map World.ghost) :=
  kernelRow_chainTicket_of s a ℓ i hb hp hc

/-- **Deep chain row**: a contact at a hidden value at least two below the codeword is bad (at most `a_p`);
otherwise a query at `x − 2` leaves a ticket. -/
theorem kernelRow_chainDeep (s : World) (a : Act) (ℓ : Key) (i : ChainIndex) (b : Bool) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .chainDeep ℓ i b) :
    KernelRow s.ghost (.chainDeep ℓ i b) ((s.step a).map World.ghost) :=
  kernelRow_chainDeep_of s a ℓ i b hb hp hc

/-- **Reached-key chain row**: at a key with a reached chain, a chain query that is not free is bad with
probability at most `γ_p`. -/
theorem kernelRow_chainContact (s : World) (a : Act) (ℓ : Key) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .chainContact ℓ) :
    KernelRow s.ghost (.chainContact ℓ) ((s.step a).map World.ghost) :=
  kernelRow_chainContact_of s a ℓ hb hp hc

/-- **Encoding row**: a fresh encoding answer decodes to the codeword with probability `ν` and to a unit
neighbour on chain `i` with probability `unitCount x i · ν` (`Security.EncodingCode.allUnitNeighbors_card_le`
gives the `36ν` at a reached key). -/
theorem kernelRow_encoding (s : World) (a : Act) (ℓ : Key) (x : Encoding) (hb : ¬ s.ghost.IsBad)
    (hc : classify s a = .encoding ℓ x) :
    KernelRow s.ghost (.encoding ℓ x) ((s.step a).map World.ghost) :=
  kernelRow_encoding_of s a ℓ x hb hc

/-- **FORS leaf row**: a contact at the hidden secret (at most `a_p`) holds it; a hit at the leaf's label is bad
if the label is known and holds a preimage otherwise. -/
theorem kernelRow_leafProbe (s : World) (a : Act) (t : LeafAt) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .leafProbe t) :
    KernelRow s.ghost (.leafProbe t) ((s.step a).map World.ghost) :=
  kernelRow_leafProbe_of s a t hb hp hc

/-- **FORS pair row**: with one label hidden, a contact (at most `a_p`) holds it; with both hidden, a joint match
has probability at most `2a_p²` under the pair's joint exclusion law; a hit at the node is bad. -/
theorem kernelRow_pairProbe (s : World) (a : Act) (t : LeafAt) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .pairProbe t) :
    KernelRow s.ghost (.pairProbe t) ((s.step a).map World.ghost) :=
  kernelRow_pairProbe_of s a t hb hp hc

/-- **Fresh digest row** (`Scheme.evalDist_fullDigestView_uniform`): exactly `digestLaw`. -/
theorem kernelRow_digest (s : World) (a : Act) (m : Message) (R : Randomness) (_hb : ¬ s.ghost.IsBad)
    (_hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .digest m R) :
    KernelRow s.ghost (.digest m R) ((s.step a).map World.ghost) :=
  kernelRow_digest_of s a m R hc

/-- **Sign row**: exactly `signLaw`. -/
theorem kernelRow_sign (s : World) (a : Act) (m : Message) (_hb : ¬ s.ghost.IsBad)
    (_hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .sign m) :
    KernelRow s.ghost (.sign m) ((s.step a).map World.ghost) :=
  kernelRow_sign_of s a m hc

/-- **The kernel rows of the game**: at a non-bad hazard state, each step's projected kernel is its class's
row. -/
theorem kernelRow_game (s : World) (a : Act) (hb : ¬ s.ghost.IsBad) (hp : s.ghost.probes < 2 ^ 143) :
    KernelRow s.ghost (classify s a) ((s.step a).map World.ghost) := by
  cases hc : classify s a with
  | noop => rw [← hc]; exact kernelRow_trivial s a (Or.inl hc)
  | free => rw [← hc]; exact kernelRow_trivial s a (Or.inr (Or.inl hc))
  | signRepeat => rw [← hc]; exact kernelRow_trivial s a (Or.inr (Or.inr hc))
  | hitOnly => exact kernelRow_hitOnly s a hb hc
  | chainFrontier ℓ i => exact kernelRow_chainFrontier s a ℓ i hb hp hc
  | chainTicket ℓ i => exact kernelRow_chainTicket s a ℓ i hb hp hc
  | chainDeep ℓ i b => exact kernelRow_chainDeep s a ℓ i b hb hp hc
  | chainContact ℓ => exact kernelRow_chainContact s a ℓ hb hp hc
  | encoding ℓ x => exact kernelRow_encoding s a ℓ x hb hc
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
the adversary's strategy in `game`: the counter failure, the eager run, a win passing a bad state, and the tower
identity. -/
theorem seedFree_le (hH : totalHeight = 28) (adversary : Adversary) (q : ℕ) (hnr : adversary.NoRepeat) :
    Pr{let x ← Reduce.seedFreeExperiment adversary q}[Reduce.Win x] ≤
      ENNReal.ofReal epsCtr + (toStrat adversary).badProb World.init := by
  refine (seedFree_le_eagerWin adversary q hnr).trans ?_
  rw [badProb_eq_eager]
  calc expect prior (fun ω => eagerReach Won ω (toStrat adversary) World.init)
      ≤ expect prior (fun ω => (if ω.virt.Bad₀ then 1 else 0) +
          eagerReach (fun s => s.ghost.IsBad) ω (toStrat adversary) World.init) := by
        refine expect_mono_support _ fun ω hsupp => ?_
        split_ifs with h
        · exact (eagerReach_le_one _ _ _ _).trans le_self_add
        · rw [zero_add]; exact eagerWin_le_eagerBad adversary ω hsupp h
    _ = _ := by rw [expect_add]
    _ ≤ _ := add_le_add (prior_bad₀_le hH) le_rfl

/-- **The reduction**: the field `FrontEnd.reduction` for `game`. -/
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
    fun gs' => (seedFree_le hH (A' gs') (q + 2 ^ 70)
      (ForsPotential.noRepeat_internalize_adversary _ (Memo.memoAdv_noRepeat _))).trans (add_le_add le_rfl (hgs gs'))
  refine h.trans (le_of_eq ?_)
  rw [seedTerm_eq, ENNReal.ofReal_add (by positivity) epsCtr_nonneg]
  ring

/-- **The front end**, built from the game `game`. -/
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

/-- **The front end exists** for a 28-bit index and FORS of 16 trees of height 10. -/
theorem frontEnd (hH : totalHeight = 28) (_hk : forsTrees = 16) (_ha : forsHeight = 10) : Nonempty FrontEnd :=
  ⟨frontEndOf hH⟩

end leanSphincs.Rom
