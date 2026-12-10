module

public import Proof.V2.Front.Rows
public import Proof.V2.Lib.Bellman
public import Proof.Rom.Game
public import Proof.Own.Verify

@[expose] public section

/-!
# The front end's interface to the core (BLUEPRINT §5.1–§5.2; PHASE1B-v2 §8.1; P1A Theorems 4.1, 5.1)

The front end turns the SUF-CMA game of `Proof/Rom/Game.lean` into an adaptive game on hazard states: an `Mdp`
whose states project to `HState`s, whose steps are classified into the P1A step classes, and whose kernel at a
non-bad state satisfies the kernel row of its class (P1A Theorem 4.1 as a kernel decomposition, Erratum 8). The
reduction (hops H1–H6 of BLUEPRINT §5.1, classification P1A Theorem 5.1 as amended by PHASE1B-v2 §7) bounds the
forging probability of an adversary with at most `q` own hash calls by

  `Adv ≤ q·2^-256 + P(bad₀) + P(the run reaches a bad hazard state within x = q + 812 paid steps)`,

with `P(bad₀) ≤ ε_ctr`, `bad₀` = some WOTS+C key's honest counter search fails (PHASE1B-v2 §8.1, P1A #2).

`FrontEnd` packages this. Its existence is one leaf (`frontEnd`): it is the whole front-end half of the proof
(BLUEPRINT §5), the subject of later slices.
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

/-- The counter-failure bound `ε_ctr = 2^29 (1 − 2^-10.7476)^(2^32)` (PHASE1B-v2 §8.1: `2^29` honest WOTS+C keys,
each counter search tries `2^32` counters). The exact per-counter success probability is `2^-10.7475045…`; the
exponent `10.7476` rounds it in the safe direction, so `ε_ctr` is an upper bound on `P(bad₀)` (≈ `2^-3,605,256.1`).
`ε_ctr ≈ 2^-3,605,017.4`. -/
noncomputable def epsCtr : ℝ := 2 ^ 29 * (1 - (2 : ℝ) ^ (-(107476 / 10000 : ℝ))) ^ (2 ^ 32 : ℕ)

/-- **`ε_ctr ≤ 2^-3,605,000`** (PHASE1B-v2 §8.1 [num]: `ε_ctr ≈ 2^-3,605,017.4`). -/
theorem epsCtr_le : epsCtr ≤ (1 / 2 : ℝ) ^ 3605000 := by
  sorry

theorem epsCtr_nonneg : 0 ≤ epsCtr := by
  unfold epsCtr
  have h1 : (2 : ℝ) ^ (-(107476 / 10000 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have h2 : 0 ≤ 1 - (2 : ℝ) ^ (-(107476 / 10000 : ℝ)) := by linarith
  positivity

/-- **The front end** (BLUEPRINT §5; P1A Theorems 4.1 and 5.1 with Errata 1–8; PHASE1B-v2 §7, §8.1).
- `M`, `proj`, `init`: the adaptive game on the front end's states and their hazard states; `init` projects to
  the empty hazard state.
- `bad_proj`: the game's bad states are bad hazard states (PHASE1B-v2 §7: `bad₂ ⊇` the classified failures).
- `classify`, `cost_eq`, `signs_eq`: each action at each state is a step of one P1A class, with that class's
  paid steps and signatures. A step whose named successors coincide must be routed to the class whose row matches
  its actual law: e.g. a leaf probe at a leaf whose secret is already held (`t ∈ skH`, so the contact successor
  `σ⁺.addSkH t` is `σ⁺` itself) is a `hitOnly` step, not a `leafProbe` whose contact mass would be misattributed.
- `kernel_row`: at a non-bad hazard state the projected kernel is a kernel row of its class (P1A Theorem 4.1).
- `reduction`: an adversary with at most `q` own hash calls (and `q + 2^70` in all) is a strategy within
  `x = q + 812` paid steps and `N` signatures, and forges with probability at most
  `q·2^-256 + ε_ctr + P(bad)` (hops H1–H6, BLUEPRINT §5.1; classification, P1A Theorem 5.1). -/
structure FrontEnd where
  M : Mdp
  proj : M.St → HState
  init : M.St
  proj_init : proj init = HState.init
  bad_proj : ∀ s, M.bad s → (proj s).IsBad
  classify : M.St → M.Act → StepClass
  cost_eq : ∀ s a, (classify s a).cost = M.cost a
  signs_eq : ∀ s a, (classify s a).signs = M.signs a
  kernel_row : ∀ s a, ¬ (proj s).IsBad → KernelRow (proj s) (classify s a) ((M.step s a).map proj)
  reduction : ∀ (q : ℕ) (adversary : Game.Adversary), Game.HasOwnQueryBound adversary q →
    Game.HasHashQueryBound adversary (q + 2 ^ 70) →
    ∃ σ : M.Strategy, σ.Within (q + Security.verifierHashCalls) signatureLimit ∧
      Game.forgeAdvantage adversary ≤
        ENNReal.ofReal ((q : ℝ) / 2 ^ 256 + epsCtr) + σ.badProb init

/-- **The front end exists** (BLUEPRINT §5, hops H1–H6; P1A Theorems 4.1 and 5.1 as amended by Errata 1–8 and
PHASE1B-v2 §7) for the two keys' shape: a 28-bit index and FORS of 16 trees of height 10 (digests are 144 bits and
the WOTS+C code has 36 chains for every key, `digestBits_eq`, `numChains_eq`, so `neighborBound + 1 = 1261`). The
one leaf for the whole front-end half. -/
theorem frontEnd (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) : Nonempty FrontEnd := by
  sorry

end leanSphincs.V2
