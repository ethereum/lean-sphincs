module

public import Proof.Quantum.RpmClassical.Classical
public import Proof.Quantum.Embedding.Adversary

@[expose] public section

/-!
# The QRPM game on classical adversaries is the statement's one-user game

A classical one-key adversary asks `π x` at the forward port and `π⁻¹ y` at the inverse port of the
QRPM game (`calls`): the basis input `(e x, 0)` through the Keccak register equivalence
`e = keccakStateEquiv`, the answer read back from the response register through `e⁻¹`. Coins stay
coins and signing requests are calls of the signing port (`Embedding.Calls.embed`).

At a fixed permutation `σ` and seed `s`, against `rpmAction σ` and `rpmHonest p s σ`, the law of
forgery and transcript of the embedded adversary is the law of the fixed run `joint p σ s`
(`law_embed_fixed`), so it wins with the probability of `joint` (`win_embed_fixed`). Averaged, the
embedded one-key adversary of a one-user adversary `adv` of the statement's `Model.forgeryGame`
wins the QRPM game with exactly the probability that `adv` wins the statement's game against the
lazily sampled random permutation (`rpmWin_embed`). All-path budgets of `adv` give `Bounded`
(`bounded_embed_oneKey`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumGame.RpmClassical

open Model Spec Transfer _root_.leanSphincs.QuantumGame.Embedding QuantumBridge _root_.Quantum

/-- The classical calls of `π` and `π⁻¹` at the forward (`false`) and inverse (`true`) ports. -/
def calls : Calls (rpmReg (X × Z)) (permutationOracleSpec KeccakState) where
  port
    | .forward _ => false
    | .inverse _ => true
  enc
    | .forward x => ((keccakStateEquiv x, 0) : (X × Z) × (X × Z))
    | .inverse y => ((keccakStateEquiv y, 0) : (X × Z) × (X × Z))
  dec
    | .forward _ => fun o ↦ keccakStateEquiv.symm (o : (X × Z) × (X × Z)).2
    | .inverse _ => fun o ↦ keccakStateEquiv.symm (o : (X × Z) × (X × Z)).2

/-- The answers of a fixed permutation: `σ x` to `π x`, `σ⁻¹ y` to `π⁻¹ y`. -/
def answers (σ : Equiv.Perm KeccakState) :
    (t : PermutationQuery KeccakState) → (permutationOracleSpec KeccakState).Range t
  | .forward x => σ x
  | .inverse y => σ.symm y

theorem answerImpl_answers (σ : Equiv.Perm KeccakState) :
    answerImpl (answers σ) = permutationImpl σ := by
  funext t
  rcases t with n | x | y <;> rfl

/-- The ports of `rpmAction σ` answer the classical calls with `σ` and `σ⁻¹`. -/
theorem calls_answers (σ : Equiv.Perm KeccakState) (t : PermutationQuery KeccakState) :
    calls.dec t (rpmAction σ (calls.port t) (calls.enc t)) = answers σ t := by
  rcases t with x | y
  · change keccakStateEquiv.symm (0 + keccakStateEquiv (σ (keccakStateEquiv.symm
      (keccakStateEquiv x)))) = σ x
    simp
  · change keccakStateEquiv.symm (0 + keccakStateEquiv (σ.symm (keccakStateEquiv.symm
      (keccakStateEquiv y)))) = σ.symm y
    simp

section Fixed

variable (p : Profile) (σ : Equiv.Perm KeccakState) (s : Seed) (a : OneKey)

/-- **Transcript, forgery and counts at a fixed permutation and seed.** The embedded one-key
adversary's joint law of forgery, signing transcript, direct calls and signing requests in the QRPM
game against `rpmAction σ` and `rpmHonest p s σ` is the law of the fixed classical run
`joint p σ s a`. -/
theorem countLaw_embed_fixed :
    letI : MeasurableSpace (Output × ℕ × ℕ) := ⊤
    countLaw (rpmAction σ) (rpmHonest p s σ) (calls.embed a) = 𝒟[joint p σ s a] := by
  let : MeasurableSpace (Output × ℕ × ℕ) := ⊤
  rw [countLaw_embed (rpmAction σ) calls (calls_answers σ), answerImpl_answers]
  rfl

theorem countLaw_embed_fixed_apply (S : Set (Output × ℕ × ℕ)) :
    countLaw (rpmAction σ) (rpmHonest p s σ) (calls.embed a) S =
      Pr{let o ← joint p σ s a}[o ∈ S] := by
  rw [countLaw_embed_apply (rpmAction σ) calls (calls_answers σ), answerImpl_answers]
  rfl

/-- **Transcript and forgery at a fixed permutation and seed.** The law of forgery and signing
transcript of the embedded adversary is the first marginal of `joint p σ s a`. -/
theorem law_embed_fixed :
    letI : MeasurableSpace Output := ⊤
    law (rpmAction σ) (rpmHonest p s σ) (calls.embed a) = 𝒟[Prod.fst <$> joint p σ s a] := by
  let : MeasurableSpace Output := ⊤
  rw [law_embed (rpmAction σ) calls (calls_answers σ), answerImpl_answers, joint, ← simulateQ_map,
    map_fst_countRun]

/-- The law of every set of outputs at a fixed permutation and seed. -/
theorem law_embed_fixed_apply (S : Set Output) :
    law (rpmAction σ) (rpmHonest p s σ) (calls.embed a) S =
      Pr{let o ← joint p σ s a}[o.1 ∈ S] := by
  rw [law_embed_apply (rpmAction σ) calls (calls_answers σ), answerImpl_answers, joint,
    ← map_fst_countRun, simulateQ_map, prEvent_map]

/-- **Win at a fixed permutation and seed**: the probability that the fixed run wins. -/
theorem win_embed_fixed :
    win (rpmAction σ) (rpmHonest p s σ) (calls.embed a) =
      Pr{let o ← joint p σ s a}[wins (rpmHonest p s σ) o.1] :=
  law_embed_fixed_apply p σ s a _

/-- The stopped embedded adversary at a fixed permutation and seed wins exactly on the winning
fixed runs within `q` direct calls and `b` signing requests. -/
theorem win_stop_embed_fixed (q b : ℕ) :
    win (rpmAction σ) (rpmHonest p s σ) (stop q b (calls.embed a)) =
      Pr{let o ← joint p σ s a}[wins (rpmHonest p s σ) o.1 ∧ o.2.1 ≤ q ∧ o.2.2 ≤ b] :=
  (winOf_stop _ _ q b _).trans (countLaw_embed_fixed_apply p σ s a _)

end Fixed

/-! ## The statement's one-user game -/

/-- **Every event of the winning bit and the counts.** For each predicate `P`, the probability that
the statement's `Model.forgeryGame` on `Spec.scheme p` with one user returns a bit and counts
`direct` and `sign` satisfying `P` is the average over the permutation and the seed of the
embedded adversary's counted QRPM law of the outputs satisfying `P`. -/
theorem prEvent_forgeryGame_countLaw (p : Profile) (adv : Model.Adversary 1 PK Req Bytes)
    (P : Bool → ℕ → ℕ → Prop) :
    Pr{let r ← runWithRandomPermutation (forgeryGame (scheme p) adv)}[
        P r.won (r.counts .direct) (r.counts .sign)] =
      avg fun σ : Equiv.Perm KeccakState ↦ avg fun s : Seed ↦
        countLaw (rpmAction σ) (rpmHonest p s σ) (calls.embed (oneKeyAdversary adv))
          {o | P (won (rpmHonest p s σ) o.1) o.2.1 o.2.2} := by
  rw [prEvent_forgeryGame]
  refine avg_congr fun σ ↦ avg_congr fun s ↦ ?_
  rw [countLaw_embed_fixed_apply]
  rfl

/-- **The QRPM game on an embedded classical adversary is the statement's one-user game.** The
embedded one-key adversary of a one-user adversary `adv` wins the QRPM game (`rpmWin`) with the
probability that `adv` wins the statement's `Model.forgeryGame` on `Spec.scheme p` against the
lazily sampled random permutation. -/
theorem rpmWin_embed (p : Profile) (adv : Model.Adversary 1 PK Req Bytes) :
    rpmWin p (calls.embed (oneKeyAdversary adv)) =
      Pr{let r ← runWithRandomPermutation (forgeryGame (scheme p) adv)}[r.won = true] := by
  rw [prEvent_forgeryGame_won, rpmWin]
  simp only [schemeAt_eq]
  exact avg_congr fun σ ↦ avg_congr fun s ↦ win_embed_fixed p σ s _

/-- **In-budget wins.** The statement's one-user game won with at most `q` calls of `π`/`π⁻¹` and
at most `b` signing requests has exactly the QRPM winning probability of the stopped embedded
adversary, which is `Bounded _ q b` on every path (`bounded_stop`). -/
theorem rpmWin_stop_embed (p : Profile) (adv : Model.Adversary 1 PK Req Bytes) (q b : ℕ) :
    rpmWin p (stop q b (calls.embed (oneKeyAdversary adv))) =
      Pr{let r ← runWithRandomPermutation (forgeryGame (scheme p) adv)}[
        r.won = true ∧ r.counts .direct ≤ q ∧ r.counts .sign ≤ b] := by
  rw [prEvent_forgeryGame p adv fun w d s ↦ w = true ∧ d ≤ q ∧ s ≤ b, rpmWin]
  refine avg_congr fun σ ↦ avg_congr fun s ↦ ?_
  rw [schemeAt_eq, win_stop_embed_fixed]
  simp only [won_eq_true]

/-- **Counting modes.** With one user, the statement's advantage in any counting mode containing
`direct`, under a list of bounds bounding `sign` or `signTarget` by `b`, is at most the QRPM winning
probability of the stopped embedded adversary, an adversary with all-path budgets `q` and `b`. -/
theorem advantage_le_rpmWin_stop (p : Profile) (adv : Model.Adversary 1 PK Req Bytes)
    {bounds : List (Finset QueryKind × ℕ)} {mode : Finset QueryKind} {q b : ℕ}
    {m : Finset QueryKind} (hd : QueryKind.direct ∈ mode) (hb : (m, b) ∈ bounds)
    (hm : QueryKind.sign ∈ m ∨ QueryKind.signTarget ∈ m) :
    advantage (scheme p) bounds mode q adv ≤
      rpmWin p (stop q b (calls.embed (oneKeyAdversary adv))) :=
  (advantage_le p adv hd hb hm).trans_eq (rpmWin_stop_embed p adv q b).symm

/-! ## Budgets -/

theorem ownCalls_eq_directCost :
    (ownCalls : (RandomPermutationOracles + (Req →ₒ Resp)).Domain → ℕ) =
      directCost (ι := PermutationQuery KeccakState) := by
  funext t
  rcases t with (_ | _) | _ <;> rfl

theorem signingRequests_eq_signCost :
    (signingRequests : (RandomPermutationOracles + (Req →ₒ Resp)).Domain → ℕ) =
      signCost (ι := PermutationQuery KeccakState) := by
  funext t
  rcases t with (_ | _) | _ <;> rfl

/-- **All-path budgets.** A one-user adversary of the statement that, for every list of public
keys and on every path, makes at most `q` calls of `π`/`π⁻¹` and at most `s` signing requests
embeds as a QRPM adversary with `Bounded _ q s`. -/
theorem bounded_embed_oneKey (adv : Model.Adversary 1 PK Req Bytes) {q s : ℕ}
    (hq : ∀ pks, QueryCostAtMost (adv pks) ownCalls q)
    (hs : ∀ pks, QueryCostAtMost (adv pks) signingRequests s) :
    Bounded (calls.embed (oneKeyAdversary adv)) q s :=
  bounded_embed calls
    (fun pk ↦ ownCalls_eq_directCost ▸ ownCalls_oneKeyAdversary adv hq pk)
    (fun pk ↦ signingRequests_eq_signCost ▸ signingRequests_oneKeyAdversary adv hs pk)

end leanSphincs.QuantumGame.RpmClassical

end
