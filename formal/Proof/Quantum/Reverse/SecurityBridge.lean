module

public import Model.Quantum.SufCma
public import Proof.Transfer.CountingModes
public import Proof.Transfer.OneUser
public import Proof.Spec.VerifyAccept
public import Proof.Quantum.Budget.Game

@[expose] public section

/-!
# From in-budget wins to the statement's advantage paying the verifier

A one-user adversary of the statement's `Model.forgeryGame` on `Spec.scheme p` that wins with at
most `q` calls of `π`/`π⁻¹` and at most `b` signing requests wins within work `q + 829` in the
counting mode `{direct, verifier}` and with at most `b` signing requests for the user of its forgery:
an accepting verification makes exactly 829 calls of `π` (`Spec.verify_accept_calls_eq`), the
adversary's phase never counts `signTarget` or `verifier`, and with one user `signTarget` is the
number of signing requests (`prEvent_le_advantage`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumGame.Reverse

open Model Spec Transfer

section Counted

variable {Seed' PK' SK M Sig : Type} (scheme : SignatureScheme Seed' PK' SK M Sig) (sk : SK)
  (σ : Equiv.Perm KeccakState)

/-- The adversary's counted phase at a fixed permutation leaves `signTarget` and `verifier`
unchanged and counts one `sign` for each transcript entry it appends. -/
theorem counts_of_mem_support_countedRun {α : Type}
    (oa : OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) α) :
    ∀ (L : QueryLog (M →ₒ Option Sig)) (C : QueryCounts) z,
      z ∈ support (simulateQ (permutationImpl σ)
        ((simulateQ (SingleUser.countedOracles scheme sk) oa).run (L, C))) →
      z.2.2 .signTarget = C .signTarget ∧ z.2.2 .verifier = C .verifier ∧
        z.2.2 .sign + L.length = C .sign + z.2.1.length := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro L C z hz
    simp at hz
    subst hz
    exact ⟨rfl, rfl, rfl⟩
  | query_bind t k ih =>
    intro L C z hz
    rcases t with t | m
    · rw [countedRun_query_bind_inl, simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨u, -, hz⟩ := hz
      obtain ⟨h1, h2, h3⟩ := ih u _ _ z hz
      simp only [QueryCounts.single, Pi.add_apply, ne_eq, reduceCtorEq, not_false_eq_true,
        Pi.single_eq_of_ne, add_zero] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    · rw [countedRun_query_bind_inr, simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨r, -, hz⟩ := hz
      obtain ⟨h1, h2, h3⟩ := ih r.1 _ _ z hz
      simp only [QueryCounts.single, Pi.add_apply, ne_eq, reduceCtorEq, not_false_eq_true,
        Pi.single_eq_of_ne, Pi.single_eq_same, add_zero, List.length_append,
        List.length_singleton] at h1 h2 h3
      exact ⟨h1, h2, by omega⟩

end Counted

/-- At a fixed permutation, the one-key game of `Spec.scheme p` counts `signTarget` as `sign`, and
a winning run counts exactly 829 calls of the verifier. -/
theorem singleUser_counts_of_mem_support (p : Profile) (σ : Equiv.Perm KeccakState)
    (a : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) (Req × Bytes))
    (r : Bool × QueryCounts)
    (hr : r ∈ support (simulateQ (permutationImpl σ) (SingleUser.forgeryGame (scheme p) a))) :
    r.2 .signTarget = r.2 .sign ∧ (r.1 = true → r.2 .verifier = 829) := by
  rw [forgeryGame_eq] at hr
  simp only [countedTail, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hr
  obtain ⟨seed, -, keys, -, z, hz, v, hv, rfl⟩ := hr
  obtain ⟨h1, h2, h3⟩ := counts_of_mem_support_countedRun (scheme p) keys.1.2 σ (a keys.1.1)
    [] 0 z hz
  simp only [Pi.zero_apply, List.length_nil, add_zero, zero_add] at h1 h2 h3
  simp only [QueryCounts.single, Pi.add_apply, ne_eq, reduceCtorEq, not_false_eq_true,
    Pi.single_eq_of_ne, Pi.single_eq_same, add_zero, zero_add, h1, h2, h3]
  refine ⟨trivial, fun hw ↦ ?_⟩
  exact verify_accept_calls_eq p σ _ _ _ v hv (Bool.and_eq_true_iff.mp hw).1

/-- **Paying the verifier.** With one user, winning the statement's game with at most `q` calls of
`π`/`π⁻¹` and at most `b` signing requests is within the statement's advantage in the counting mode
`{direct, verifier}` at `q + 829`, under the bound `b` on the signing requests for the user of the
forgery. -/
theorem prEvent_le_advantage (p : Profile) (adv : Model.Adversary 1 PK Req Bytes) (q b : ℕ) :
    Pr{let r ← runWithRandomPermutation (forgeryGame (scheme p) adv)}[
        r.won = true ∧ r.counts .direct ≤ q ∧ r.counts .sign ≤ b] ≤
      advantage (scheme p) [({.signTarget}, b)] {.direct, .verifier} (q + 829) adv := by
  rw [advantage]
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦
    prEvent_mono_of_support _ _ _ fun r hr hw ↦ ?_
  have hr' : (r.won, r.counts) ∈ support (simulateQ (permutationImpl σ)
      (SingleUser.forgeryGame (scheme p) (oneKeyAdversary adv))) := by
    rw [← forgeryGame_one, simulateQ_map, support_map]
    exact Set.mem_image_of_mem _ hr
  obtain ⟨hT, hV⟩ := singleUser_counts_of_mem_support p σ _ _ hr'
  have hv : r.counts .verifier = 829 := hV hw.1
  refine ⟨hw.1, ?_, ?_⟩
  · rw [QueryCounts.work, Finset.sum_pair (by decide)]
    omega
  · intro bound hb
    rw [List.mem_singleton] at hb
    subst hb
    rw [QueryCounts.work, Finset.sum_singleton]
    exact hT.trans_le hw.2.2

/-- **Composition with the statement.** If every adversary of a quantum game with `q` direct calls
and `limit` signing requests wins at most as often as some one-user adversary of the statement's
game on `Spec.scheme p` wins within `q` calls of `π`/`π⁻¹` and `limit` signing requests, then
security of the statement in the counting mode `{direct, verifier}` with 143 bits makes the
quantum game secure with the bound `(q + 829) · 2^-143`. -/
theorem secure_of_forgeryGame {I Ω : Type} {R : I → _root_.Quantum.QReg} {μ : Distribution Ω}
    {O : Ω → _root_.Quantum.QuantumRuntime (directSpec R)} {h : Ω → Honest} (p : Profile)
    {limit : ℕ}
    (hS : StronglyUnforgeable (scheme p) 1 [({.signTarget}, limit)] {.direct, .verifier} 143)
    (hR : ∀ (q : ℕ) (a : QuantumGame.Adversary R), Bounded a q limit →
      ∃ adv : Model.Adversary 1 PK Req Bytes, sampledWin μ O h a ≤
        Pr{let r ← runWithRandomPermutation (forgeryGame (scheme p) adv)}[
          r.won = true ∧ r.counts .direct ≤ q ∧ r.counts .sign ≤ limit]) :
    Secure μ O h limit fun q ↦ ((q + 829 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 143 := by
  apply QuantumGame.Secure.of_bounded
  intro q a ha
  obtain ⟨adv, hle⟩ := hR q a ha
  exact hle.trans ((prEvent_le_advantage p adv q limit).trans
    (hS 1 le_rfl le_rfl (q + 829) (by omega) adv))

end leanSphincs.QuantumGame.Reverse

end
