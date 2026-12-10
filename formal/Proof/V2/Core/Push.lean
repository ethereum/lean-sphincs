module

public import Proof.V2.Core.Steps

@[expose] public section

/-!
# H_push: the hazard laws seen from a completed state (PHASE1B-v2 §5; SELECTION §4.5)

Fix a non-bad state `σ`, a local step (neither a sign step nor a fresh digest) with real kernel `μ` at `σ`
(`KernelRow`, P1A Theorem 4.1 as a kernel decomposition), and a completion `W` (uniform views, tagged
selections, phantoms; SELECTION §9: `W` may contain `T`'s `ph` outcomes). The *pushed law* at `τ = σ ⊕ W` is the
law of `σ' ⊕ W`, `σ' ∼ μ`. H_push: it satisfies (Row) at `τ`. Its proof is the row-by-row table of
PHASE1B-v2 §5.3, from the structural facts (P1)–(P5) (`KernelRow.local_frozen` is (P1); Lemma S is
`Proof/V2/Front/Sibling.lean`) and the §4 lemmas.

The base digest row (BD) of §5.4 is stated here too.
-/

open ENNReal

namespace leanSphincs.V2

variable [Params]

open Security.HiddenDebt (spaceReal)

/-- **H_push** (PHASE1B-v2 §5.1, proved row by row in §5.3): for a local step at a non-bad `σ` and any completion
`W`, the pushed law satisfies (Row) at `σ ⊕ W`. The budget hypothesis is `p + n + 1 ≤ S/2` (§1.1). The key's shape
(`H = 28`, `k = 16`, `a = 10`) enters through L-Δc (`LDc`: one flag raises `C` by at most `5ν`). -/
theorem hpush (hH : totalHeight = 28) (hk : forsTrees = 16) (ha : forsHeight = 10) (σ : HState) (s : StepClass) (μ : PMF HState) (hσ : ¬ σ.IsBad) (hs : s.IsLocal)
    (hK : KernelRow σ s μ) (W : Multiset Addition) (n : ℕ)
    (hb : (σ.probes + n + 1 : ℝ) ≤ spaceReal / 2) :
    psi0 (σ.complete W) (n + s.cost) ≤ expect (μ.map fun σ' => σ'.complete W) fun τ => psi0 τ n := by
  sorry

/-- **(BD)**, the base digest row (PHASE1B-v2 §5.4): at every completed state `Z` (phantoms allowed),
`λ E_v[g(Z + e_v, n)] + (1 − λ) g(Z, n) ≤ g(Z, n+1)` for a fresh digest `(m, R)`; `Z + e_v` is bad when `e_v` is
Covered at `Z`. Cases: L-I digest instance in class U with `m > 0`, L-AC digest otherwise (Lemma 1.2(a) at `Z`). -/
theorem base_digest_row (Z : HState) (m : Message) (R : Randomness) (n : ℕ)
    (hb : (Z.probes + n + 1 : ℝ) ≤ spaceReal / 2) :
    landE * expect (unif View) (fun v => gfun (Z.landDigest m R v) n) + (1 - landE) * gfun Z n ≤
      gfun Z (n + 1) := by
  sorry

end leanSphincs.V2
