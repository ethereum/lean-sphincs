module

public import Proof.Rom.FrontEnd.Rows
public import Proof.Rom.Lib.Bellman
public import Proof.Rom.Game
public import Proof.Own.Verify

@[expose] public section

/-!
# The front end's interface to the core

The front end turns the SUF-CMA game of `Proof/Rom/Game.lean` into an adaptive game on hazard states: an `Mdp`
whose states project to `HState`s and whose steps are classified into `StepClass`es. At a non-bad state, the
kernel of a step, projected to hazard states, is the `KernelRow` of its class: a disjoint union of hazard events
with bounded rates and named successors. The reduction bounds the forging probability of an adversary with at most
`q` own hash calls by

  `Adv ≤ 2(q + 2^70)·2^-256 + P(bad₀) + P(the run reaches a bad hazard state within x = q + 812 paid steps)`,

with `P(bad₀) ≤ ε_ctr`, where `bad₀` is the event that some WOTS+C key's honest counter search fails. The first
term is the seed elimination over all `q + 2^70` hash calls of the game, the honest parties' included
(`Det.forgeAdvantage_le_seedFree`, `Proof/Reduction/SeedElimination.lean`): the probability of naming the hidden
seed or `SK.prf`. The last term rests on the classification of a win: an accepted forgery that is not in the
signing log makes the run pass a bad hazard state.

`FrontEnd` packages this. Its existence (`frontEnd`) is proved in `Proof/Rom/FrontEnd/Assembly.lean` from the game of
`Proof/Rom/FrontEnd/World.lean` and the front end's leaves.
-/

open ENNReal

namespace leanSphincs.Rom

variable [Params]

/-- The counter-failure bound `ε_ctr = 2^29 (1 − 2^-10.7476)^(2^32)` (at most `2^29` honest WOTS+C keys,
each counter search tries `2^32` counters). The exact per-counter success probability is `2^-10.7475045…`; the
exponent `10.7476` rounds it in the safe direction, so `ε_ctr` is an upper bound on `P(bad₀)` (≈ `2^-3,605,256.1`).
`ε_ctr ≈ 2^-3,605,016.5`. -/
noncomputable def epsCtr : ℝ := 2 ^ 29 * (1 - (2 : ℝ) ^ (-(107476 / 10000 : ℝ))) ^ (2 ^ 32 : ℕ)

omit [Params] in
/-- **`ε_ctr ≤ 2^-3,605,000`** (numerically, `ε_ctr ≈ 2^-3,605,016.5`). -/
theorem epsCtr_le : epsCtr ≤ (1 / 2 : ℝ) ^ 3605000 := by
  unfold epsCtr
  set y : ℝ := (2 : ℝ) ^ (-(107476 / 10000 : ℝ)) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg (by norm_num) _
  -- `y^2500 = 2^-26869` pins `y` between `1.191186·2^-11` and `2^-10`.
  have hpow : y ^ 2500 = (1 / 2 : ℝ) ^ 26869 := by
    rw [hy, ← Real.rpow_natCast ((2 : ℝ) ^ (-(107476 / 10000 : ℝ))) 2500, ← Real.rpow_mul (by norm_num),
      show -(107476 / 10000 : ℝ) * ((2500 : ℕ) : ℝ) = -((26869 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have hlo : 1191186 / 2048000000 ≤ y := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) hy0 (by norm_num : (2500 : ℕ) ≠ 0), hpow]
    simp only [div_pow, one_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (by decide +kernel : (1191186 : ℕ) ^ 2500 * 2 ^ 26869 ≤ 2048000000 ^ 2500)
  have hhi : y ≤ 1 / 1024 := by
    rw [← pow_le_pow_iff_left₀ hy0 (by norm_num) (by norm_num : (2500 : ℕ) ≠ 0), hpow]
    simp only [div_pow, one_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    exact_mod_cast (by decide +kernel : (1024 : ℕ) ^ 2500 ≤ 2 ^ 26869)
  have h1y : 0 < 1 - y := by linarith
  -- Second-order bound `log(1 − y) ≤ −y − y²/2 + y³/(1 − y)`, with `y³/(1 − y) ≤ y²/512`.
  have hlog : Real.log (1 - y) ≤ -(y + y ^ 2 / 2) + y ^ 2 / 512 := by
    have h := Real.abs_log_sub_add_sum_range_le (show |y| < 1 by rw [abs_of_nonneg hy0]; linarith) 2
    rw [abs_of_nonneg hy0] at h
    have h' := (abs_le.1 h).2
    norm_num [Finset.sum_range_succ] at h'
    have hr : y ^ 3 / (1 - y) ≤ y ^ 2 / 512 := by
      rw [div_le_div_iff₀ h1y (by norm_num)]
      nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 1 - 513 * y by linarith)]
    linarith
  have hexp : ((2 ^ 32 : ℕ) : ℝ) * Real.log (1 - y) ≤ ((29 + 3605000 : ℕ) : ℝ) * -Real.log 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num) hlo 2
    have := Real.log_two_lt_d9
    push_cast
    nlinarith
  have h1 : (1 - y) ^ (2 ^ 32 : ℕ) ≤ (1 / 2 : ℝ) ^ (29 + 3605000) := by
    rw [← Real.exp_log h1y, ← Real.exp_nat_mul,
      show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div],
      ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 hexp
  calc 2 ^ 29 * (1 - y) ^ (2 ^ 32 : ℕ) ≤ 2 ^ 29 * (1 / 2 : ℝ) ^ (29 + 3605000) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 / 2 : ℝ) ^ 3605000 := by
      rw [pow_add, ← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul]

omit [Params] in
theorem epsCtr_nonneg : 0 ≤ epsCtr := by
  unfold epsCtr
  have h1 : (2 : ℝ) ^ (-(107476 / 10000 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have h2 : 0 ≤ 1 - (2 : ℝ) ^ (-(107476 / 10000 : ℝ)) := by linarith
  positivity

/-- **The front end**: what the core's closing argument consumes.
- `M`, `proj`, `init`: the adaptive game on the front end's states and their hazard states; `init` projects to
  the empty hazard state.
- `bad_proj`: the game's bad states are bad hazard states.
- `classify`, `cost_eq`, `signs_eq`: each action at each state is a step of one `StepClass`, with that class's
  paid steps and signatures. A step whose named successors coincide must be routed to the class whose row matches
  its actual law: e.g. a leaf probe at a leaf whose secret is already held (`t ∈ skH`, so the contact successor
  `σ⁺.addSkH t` is `σ⁺` itself) is a `hitOnly` step, not a `leafProbe` whose contact mass would be misattributed.
- `kernel_row`: at a non-bad hazard state with fewer than `2^143` probes the projected kernel is a kernel row of its
  class. The core uses it only inside the invariant at a budget `x < 2^143`, which bounds the probes.
- `reduction`: an adversary with at most `q` own hash calls (and `q + 2^70` in all) is a strategy within
  `x = q + 812` paid steps and `N` signatures, and forges with probability at most
  `2(q + 2^70)·2^-256 + ε_ctr + P(bad)`: seed elimination over all `q + 2^70` hash calls, the counter failure,
  and the classification of a win as a run that passes a bad hazard state. -/
structure FrontEnd where
  M : Mdp
  proj : M.St → HState
  init : M.St
  proj_init : proj init = HState.init
  bad_proj : ∀ s, M.bad s → (proj s).IsBad
  classify : M.St → M.Act → StepClass
  cost_eq : ∀ s a, (classify s a).cost = M.cost a
  signs_eq : ∀ s a, (classify s a).signs = M.signs a
  kernel_row : ∀ s a, ¬ (proj s).IsBad → (proj s).probes < 2 ^ 143 →
    KernelRow (proj s) (classify s a) ((M.step s a).map proj)
  reduction : ∀ (q : ℕ) (adversary : Game.Adversary), Game.HasOwnQueryBound adversary q →
    Game.HasHashQueryBound adversary (q + 2 ^ 70) →
    ∃ σ : M.Strategy, σ.Within (q + Security.verifierHashCalls) signatureLimit ∧
      Game.forgeAdvantage adversary ≤
        ENNReal.ofReal (2 * ((q : ℝ) + 2 ^ 70) / 2 ^ 256 + epsCtr) + σ.badProb init

end leanSphincs.Rom
