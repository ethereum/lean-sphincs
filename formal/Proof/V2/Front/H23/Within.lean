module

public import Proof.V2.Front.Strategy
public import Proof.Own.Adversary
public import Proof.Own.Verify

@[expose] public section

/-!
# The adversary's strategy is within budget (BLUEPRINT §5.1, hop H6; PLAN-FRONTEND G20)

`toStrat_within_of_ownBound`: when the adversary itself makes at most `q` hash queries on every path
(`Adversary.OwnBound`), its strategy `toStrat` makes at most `q + verifierHashCalls` paid steps and `N` signatures
on every path. Draws, key generation and the final `halt` are free; a hash query of the adversary is one paid step
(`Security.ownBound_hash`); a signing query is one signature, and `advStrat` stops before the `N + 1`-st; the
verifier's hash queries are bounded by `Security.verify_hashBound`.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security

attribute [local instance] Classical.propDecidable

namespace H23

/-! ## Monotonicity of `Within` -/

omit [Params] in
/-- A strategy within a budget is within every larger budget. -/
theorem within_mono {M : Mdp} : ∀ (σ : M.Strategy) {n k n' k' : ℕ}, σ.Within n k → n ≤ n' → k ≤ k' →
    σ.Within n' k'
  | .stop, _, _, _, _, _, _, _ => trivial
  | .move _ next, _, _, _, _, h, hn, hk =>
      ⟨h.1.trans hn, h.2.1.trans hk, fun s => within_mono (next s) (h.2.2 s) (by omega) (by omega)⟩

/-! ## Hash computations -/

/-- A hash computation of at most `n` queries, followed by strategies within `m` paid steps, is within `n + m`. -/
theorem hashStrat_within {α : Type} (k : α → game.Strategy) {m j : ℕ} (hk : ∀ x, (k x).Within m j) :
    ∀ (c : OracleComp HashSpec α) (n : ℕ), HashBound c n → (hashStrat k c).Within (n + m) j := by
  intro c
  induction c using OracleComp.inductionOn with
  | pure x =>
      intro n _
      exact within_mono (k x) (hk x) (Nat.le_add_left _ _) le_rfl
  | query_bind y cont ih =>
      intro n hc
      rw [hashBound_query_bind] at hc
      refine ⟨?_, Nat.zero_le _, fun s => ?_⟩
      · change 1 ≤ n + m
        omega
      · change (match lastAns (.hash y) s with
          | some h => hashStrat k (cont h)
          | none => .stop).Within (n + m - 1) (j - 0)
        split
        · exact within_mono _ (ih _ (n - 1) (hc.2 _)) (by omega) (by omega)
        · trivial

/-! ## The adversary's interaction -/

/-- The halt step of the verifier is free. -/
theorem halt_within (log : QueryLog SigningSpec) (F : SignedMessage) (j : ℕ) (verified : Bool) :
    (Mdp.Strategy.move (M := game) (Act.halt (decide (SigningTranscript.Valid log ∧
      ¬ SigningTranscript.Contains log F) && verified)) fun _ => .stop).Within 0 j :=
  ⟨le_rfl, Nat.zero_le _, fun _ => trivial⟩

/-- **`advStrat` within budget**: an interaction of at most `a` own hash queries, with `log` signatures so far,
is within `a + verifierHashCalls` paid steps and the remaining `N − |log|` signatures. -/
theorem advStrat_within (pk : PublicKey) :
    ∀ (oa : OracleComp (OracleWorld + SigningSpec) SignedMessage) (a : ℕ) (log : QueryLog SigningSpec),
      Security.OwnBound oa a → (advStrat pk oa log).Within (a + verifierHashCalls) (signatureLimit - log.length) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure F =>
      intro a log _
      have h := hashStrat_within _ (fun verified => halt_within log F (signatureLimit - log.length) verified)
        (Concrete.verify pk F.message F.signature) verifierHashCalls (verify_hashBound pk F.message F.signature)
      exact within_mono _ h (by omega) le_rfl
  | query_bind t cont ih =>
      intro a log h
      rcases t with (n | y) | m
      · rw [ownBound_draw] at h
        refine ⟨Nat.zero_le _, Nat.zero_le _, fun s => ?_⟩
        change (match lastAns (.draw n) s with
          | some u => advStrat pk (cont u) log
          | none => .stop).Within (a + verifierHashCalls - 0) (signatureLimit - log.length - 0)
        split
        · exact within_mono _ (ih _ a log (h _)) le_rfl le_rfl
        · trivial
      · rw [ownBound_hash] at h
        refine ⟨?_, Nat.zero_le _, fun s => ?_⟩
        · change 1 ≤ a + verifierHashCalls
          omega
        · change (match lastAns (.hash y) s with
            | some u => advStrat pk (cont u) log
            | none => .stop).Within (a + verifierHashCalls - 1) (signatureLimit - log.length - 0)
          split
          · exact within_mono _ (ih _ (a - 1) log (h.2 _)) (by omega) le_rfl
          · trivial
      · rw [ownBound_sign] at h
        by_cases hlen : log.length < signatureLimit
        · have e : advStrat pk ((liftM ((OracleWorld + SigningSpec).query (Sum.inr m)) :
              OracleComp (OracleWorld + SigningSpec) _) >>= cont) log =
              .move (Act.sign m) fun s => match lastAns (.sign m) s with
                | some r => advStrat pk (cont r.2) (log ++ [⟨m, r.2⟩])
                | none => .stop := by
            simp only [advStrat, OracleComp.construct_query_bind, hlen, ↓reduceIte]
            rfl
          rw [e]
          refine ⟨Nat.zero_le _, ?_, fun s => ?_⟩
          · change 1 ≤ signatureLimit - log.length
            omega
          · beta_reduce
            split
            · refine within_mono _ (ih _ a _ (h _)) (by simp [game, Act.cost]) ?_
              simp only [List.length_append, List.length_singleton, game, Act.signs]
              omega
            · trivial
        · have e : advStrat pk ((liftM ((OracleWorld + SigningSpec).query (Sum.inr m)) :
              OracleComp (OracleWorld + SigningSpec) _) >>= cont) log = .stop := by
            simp only [advStrat, OracleComp.construct_query_bind, hlen, ↓reduceIte]
          rw [e]
          trivial

/-- **H6** (PLAN-FRONTEND G20): an adversary of at most `q` own hash queries on every path has a strategy within
`q + verifierHashCalls` paid steps and `N` signatures. -/
theorem toStrat_within_of_ownBound (adversary : Adversary) (q : ℕ) (h : adversary.OwnBound q) :
    (toStrat adversary).Within (q + verifierHashCalls) signatureLimit := by
  refine ⟨Nat.zero_le _, Nat.zero_le _, fun s => ?_⟩
  change (match lastAns .keygen s with
    | some v => advStrat v.pk (adversary.main v.pk) []
    | none => .stop).Within (q + verifierHashCalls - 0) (signatureLimit - 0)
  split
  · exact advStrat_within _ _ q [] (h _)
  · trivial

/-- **H6 for the reduction chain's adversary**: absorbing SHAKE256, memoizing the signer and internalizing long
inputs keep the own-query bound (`Security.ownBound_memo_absorb`, `Security.internalize_ownBound`). -/
theorem toStrat_within_chain (adversary : Game.Adversary) (q : ℕ) (hown : Game.HasOwnQueryBound adversary q)
    (gs : Absorb.STab) :
    (toStrat (Internalize.internalize (Memo.memoAdv (Absorb.absorb gs adversary)))).Within
      (q + Security.verifierHashCalls) signatureLimit :=
  toStrat_within_of_ownBound _ q (internalize_ownBound _ q (ownBound_memo_absorb gs adversary q hown))

end H23

end leanSphincs.V2
