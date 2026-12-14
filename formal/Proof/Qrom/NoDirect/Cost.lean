module

public import Proof.Qrom.NoDirect.Compile
public import Proof.Rom.Security
public import Proof.Rpm.Bridge
public import Proof.Rpm.Cost

@[expose] public section

/-!
# The classical bound for a signing-only strategy

An adversary of the game of `Proof/Rom/Game.lean` that itself makes at most `q` hash calls and at
most `n` signing requests on every path runs an experiment of at most
`q + (keygenCost + n · signCost + verifierCost)` hash calls (`hashQueryBound`): every hash query of
the honest parties costs at least one of the permutation calls bounded in `Proof/Rpm/Cost.lean`.
For a profile, `keygenCost + p.limit · signCost + verifierCost ≤ 2^70` (`honest_le`).

So the compiled adversary `adv p t` of a strategy family without direct calls and at most `p.limit`
signing requests falls under the classical theorem of `Proof/Rom/Security.lean` at `q = 0`, and
forges with probability at most `902 / 2^159` (`cost`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrom.NoDirect

open Model Transfer Rpm Rpm.Cost

section Generic

variable [Params]

/-- A hash call of the scheme is one call of the two random oracles, at most its permutation calls. -/
theorem hashW_calls (t : TwoHash.Domain) :
    QueryCostAtMost (hashW shakePrefix t : OracleComp (World HashOutput ShakeOutput) _) hashCalls
      (hashPermutationCost ShakeRead.bytes t) := by
  rcases t with m | ⟨m, k⟩
  · exact (isWeightBound_query _ _).mono (by simp only [hashCalls, hashPermutationCost]; omega)
  · exact isWeightBound_map _
      ((isWeightBound_query _ _).mono (by simp only [hashCalls, hashPermutationCost]; omega))

theorem simulateQ_hashW_calls {β : Type} {X : OracleComp TwoHash β} {C : ℕ}
    (h : QueryCostAtMost X (hashPermutationCost ShakeRead.bytes) C) :
    QueryCostAtMost (simulateQ (hashW shakePrefix) X) hashCalls C :=
  isWeightBound_simulateQ _ _ _ hashW_calls h

/-- **The hash calls of the ROM game**, the honest parties' included. -/
theorem romGame_calls
    (main : PublicKey → OracleComp (World HashOutput ShakeOutput + SigningSpec) SignedMessage)
    {q n : ℕ} (hq : ∀ pk, QueryCostAtMost (main pk) advHashCalls q)
    (hn : ∀ pk, QueryCostAtMost (main pk) requestCalls n) :
    QueryCostAtMost (romGame shakePrefix scheme main) hashCalls
      (q + (keygenCost + n * signCost + verifierCost)) := by
  unfold romGame
  have h0 := isWeightBound_liftM_probComp (hs := RoSpec HashOutput ShakeOutput) hashCalls (fun _ ↦ rfl) scheme.sample
  have hK : ∀ seed, QueryCostAtMost (simulateQ (hashW shakePrefix) (scheme.keygen seed))
      hashCalls keygenCost := fun seed ↦ simulateQ_hashW_calls (CostAtMost.keygenFromSeed seed)
  have hs : ∀ sk r, QueryCostAtMost (simulateQ (hashW shakePrefix) (scheme.sign sk r))
      hashCalls signCost := fun sk r ↦ simulateQ_hashW_calls (CostAtMost.sign sk r)
  have hV : ∀ pk f, QueryCostAtMost (simulateQ (hashW shakePrefix) (scheme.verify pk f))
      hashCalls verifierCost := fun pk f ↦
    simulateQ_hashW_calls (simulateQ_keccakOnly_cost (CostAtMost.verify pk f.message f.signature))
  have hrest : ∀ keys : PublicKey × Seeded.SecretKey, QueryCostAtMost (do
      let ((forgery, log) : SignedMessage × QueryLog SigningSpec) ←
        (simulateQ (QueryImpl.ofLift (World HashOutput ShakeOutput)
          (WriterT (QueryLog SigningSpec) (OracleComp (World HashOutput ShakeOutput))) +
          signingOracle shakePrefix scheme keys.2) (main keys.1)).run
      let verified ← simulateQ (hashW shakePrefix) (scheme.verify keys.1 forgery)
      return scheme.win log forgery && verified) hashCalls
        ((q + signCost * n) + verifierCost) := by
    rintro ⟨pk, sk⟩
    have hw : QueryCostAtMost (main pk)
        (fun t ↦ advHashCalls t + signCost * requestCalls t) (q + signCost * n) :=
      (hq pk).add_weight ((hn pk).mul_weight signCost)
    have hphase := isWeightBound_run_simulateQ_writer
      (QueryImpl.ofLift (World HashOutput ShakeOutput)
        (WriterT (QueryLog SigningSpec) (OracleComp (World HashOutput ShakeOutput))) +
        signingOracle shakePrefix scheme sk)
      (fun t ↦ advHashCalls t + signCost * requestCalls t) hashCalls
      (fun t ↦ by
        rcases t with t | r
        · show QueryCostAtMost ((fun u ↦ (u, (∅ : QueryLog SigningSpec))) <$>
            (liftM ((World HashOutput ShakeOutput).query t) : OracleComp _ _)) _ _
          exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
            rcases t with _ | _ <;> simp [hashCalls, advHashCalls, requestCalls]))
        · have h := isWeightBound_map (fun u ↦ (u, [(⟨r, u⟩ : (_ : Message) × Option Signature)]))
            (hs sk r)
          simpa [signingOracle, advHashCalls, requestCalls] using h) hw
    exact hphase.bind fun z ↦ (hV pk z.1).bind fun _ ↦ isWeightBound_pure _ _ 0
  have := h0.bind fun seed ↦ (hK seed).bind hrest
  refine this.mono ?_
  rw [Nat.mul_comm n signCost]
  omega

/-- Project the counted run before specializing to the large SHAKE output type. -/
private theorem counted_bound {A B K S P T M R F : Type} [SampleableType A] [SampleableType B]
    {cut : K → B → B} {sch : SchemeWithTwoHashes A B K S P T M R F}
    {main : P → OracleComp (World A B + (M →ₒ R)) F} {C : ℕ}
    (h : QueryCostAtMost (romGame cut sch main) hashCalls C) :
    ∀ r ∈ support (romExperiment cut sch main), r.2 ≤ C := by
  have h3 := count_le_of_isWeightBound h ∅
  intro r hr
  rw [romExperiment, StateT.run'_eq] at hr
  erw [support_map] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  exact h3 z hz

/-- **The experiment's hash calls** of an adversary that itself makes at most `q` hash calls and at
most `n` signing requests on every path. -/
theorem hashQueryBound (adv : Game.Adversary) {q n : ℕ} (hq : Game.HasOwnQueryBound adv q)
    (hn : ∀ pk, QueryCostAtMost (adv.main pk) requestCalls n) :
    Game.HasHashQueryBound adv (q + (keygenCost + n * signCost + verifierCost)) := by
  obtain ⟨main⟩ := adv
  unfold Game.HasHashQueryBound
  rw [experiment_eq]
  exact counted_bound (romGame_calls main (fun pk ↦ by rw [← ownHashCost_eq]; exact hq pk) hn)

end Generic

/-- **The honest parties' permutation calls** at a profile: key generation, `p.limit` signatures and
one verification, at most `2^70`. -/
theorem honest_le (p : Spec.Profile) :
    @keygenCost p.params + p.limit * @signCost p.params + @verifierCost p.params ≤ 2 ^ 70 := by
  cases p <;> decide +kernel

theorem signW_eq (p : Spec.Profile) : signW p = requestCalls := by
  funext t
  rcases t with _ | _ <;> rfl

/-- **The classical bound for a signing-only strategy family**: the compiled adversary of trees
without direct calls and with at most `p.limit` signing requests forges with probability at most
`902 / 2^159`. -/
theorem cost (p : Spec.Profile) (t : PK → Reverse.Tree) (hf : ∀ pk, (t pk).Fits 0 p.limit) :
    @Game.forgeAdvantage p.params (adv p t) ≤ (902 : ℝ≥0∞) / 2 ^ 159 := by
  have hsec : SecurityBits p.params 159 902 := by
    cases p
    exacts [standardUsers_rom, automatedUsers_rom]
  have hb : @Game.HasHashQueryBound p.params (adv p t) (0 + 2 ^ 70) := by
    intro r hr
    refine (@hashQueryBound p.params (adv p t) 0 p.limit (adv_own p t)
      (fun pk ↦ signW_eq p ▸ adv_sign p t hf pk) r hr).trans ?_
    have := honest_le p
    omega
  have h := hsec 0 (adv p t) (adv_own p t) hb
  refine h.trans (le_of_eq ?_)
  simp only [Nat.cast_zero, zero_add, Nat.cast_pow, Nat.cast_ofNat]

end leanSphincs.QuantumGame.Qrom.NoDirect
