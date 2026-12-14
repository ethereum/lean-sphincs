module

public import Proof.Quantum.Games.Public
public import Proof.Quantum.Games.Average
public import Proof.Quantum.Embedding.Counted
public import Proof.Transfer.OneUser
public import Proof.Transfer.QueryCost
public import Proof.Signing.Costed
public import Proof.Spec.LiftCount
public import Proof.Spec.Transport
public import Statements.RandomPermutationModel

@[expose] public section

/-!
# The statement's one-user game at a fixed permutation and seed

The statement's `Model.forgeryGame` with one user (`Fin 1`) on `Spec.scheme p` returns its winning
bit and the counts `direct` and `sign` with the law of `joint`, averaged over a uniform permutation
`σ` and a uniform seed `s`. `joint p σ s a` runs the one-key adversary `a`
(`Transfer.oneKeyAdversary`) on the honest public key of `rpmHonest p s σ` with fixed answers:
coins as coins, `π` and `π⁻¹` by `σ` and `σ.symm` (`permutationImpl σ`), each signing request by
the honest deterministic signer, appended to the transcript `(m, answer)`, and counts its `π`/`π⁻¹`
calls and its signing requests. Its output is the forgery and transcript (`Output`) with the two
counts; the statement's bit is `won` of that output under `rpmHonest p s σ`.

The averaging over `σ` uses the eager/lazy equivalence `randomPermutationModelEquiv_prEvent`;
nothing about the concrete permutation sampler is unfolded beyond its uniformity.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumGame.RpmClassical

open Model Spec Transfer Signing _root_.leanSphincs.QuantumGame.Embedding

/-- A classical one-key adversary: coins, `π`, `π⁻¹` and the signing oracle, then a forgery. -/
abbrev OneKey := ClassicalAdversary (permutationOracleSpec KeccakState)

/-- A statement transcript as a game transcript. -/
def toLog (L : QueryLog (Req →ₒ Resp)) : Log := L.map fun e ↦ (e.1, e.2)

@[simp] theorem toLog_nil : toLog [] = [] := rfl

@[simp] theorem toLog_append (L L' : QueryLog (Req →ₒ Resp)) :
    toLog (L ++ L') = toLog L ++ toLog L' := List.map_append

/-- The winning bit of an output under honest algorithms. -/
def won (h : Honest) (o : Output) : Bool :=
  h.verify o.1 && decide ((o.1.1, some o.1.2) ∉ o.2)

theorem won_eq_true (h : Honest) (o : Output) : won h o = true ↔ wins h o := by
  simp [won, wins, fresh]

/-- The run of a one-key adversary at the permutation `σ` and the seed `s`: the embedding's counted
classical run (`Embedding.countRun`) with `π`/`π⁻¹` answered by `σ` and signing requests by the
honest signer of `rpmHonest p s σ`; it returns the forgery, the transcript, the number of
`π`/`π⁻¹` calls and the number of signing requests. -/
noncomputable def joint (p : Profile) (σ : Equiv.Perm KeccakState) (s : Seed) (a : OneKey) :
    ProbComp (Output × ℕ × ℕ) :=
  simulateQ (permutationImpl σ) (countRun (rpmHonest p s σ).sign (a (rpmHonest p s σ).pk))

/-! ## The adversary's phase at a fixed permutation -/

section Phase

variable (p : Profile) (sk : SecretKey)

theorem countedRun_inl_bind {α : Type} (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t →
      OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α)
    (L : QueryLog (Req →ₒ Resp)) (C : QueryCounts) :
    (simulateQ (SingleUser.countedOracles (scheme p) sk)
      (liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl t)) >>= k)).run (L, C) =
      liftM (RandomPermutationOracles.query t) >>= fun u ↦
        (simulateQ (SingleUser.countedOracles (scheme p) sk) (k u)).run
          (L, C + QueryCounts.single .direct (permutationCallCost t)) := by
  simp [SingleUser.countedOracles]

theorem countedRun_inr_bind {α : Type} (m : Req)
    (k : Resp → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α)
    (L : QueryLog (Req →ₒ Resp)) (C : QueryCounts) :
    (simulateQ (SingleUser.countedOracles (scheme p) sk)
      (liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inr m)) >>= k)).run (L, C) =
      withQueryCost permutationCallCost ((scheme p).sign sk m) >>= fun r ↦
        (simulateQ (SingleUser.countedOracles (scheme p) sk) (k r.1)).run
          (L ++ [⟨m, r.1⟩], C + QueryCounts.single .sign 1 + QueryCounts.single .signer r.2) := by
  simp [SingleUser.countedOracles]

/-- A counted honest computation that is deterministic at `σ`, read through its value only. -/
theorem bind_withQueryCost_fst (σ : Equiv.Perm KeccakState) {α β : Type} {x : Perm α} {y : α}
    (hx : simulateQ (permutationImpl σ) x = pure y) (G : α → ProbComp β) :
    (simulateQ (permutationImpl σ) (withQueryCost permutationCallCost x) >>= fun r ↦ G r.1) =
      G y := by
  rw [← bind_map_left Prod.fst, ← simulateQ_map, fst_map_withQueryCost, hx, pure_bind]

/-- **The counted phase at a fixed permutation.** The statement's counted oracles, run at `σ` and
read through the transcript and the counts `direct` and `sign`, are the embedding's counted run with
the honest signer at `σ`. -/
theorem phase_fixed (σ : Equiv.Perm KeccakState) {α : Type}
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α)
    (L : QueryLog (Req →ₒ Resp)) (C : QueryCounts) :
    (fun z ↦ ((z.1, toLog z.2.1), z.2.2 .direct, z.2.2 .sign)) <$>
        simulateQ (permutationImpl σ)
          ((simulateQ (SingleUser.countedOracles (scheme p) sk) oa).run (L, C)) =
      simulateQ (permutationImpl σ)
        (countRunFrom (fun m ↦ (Gen.sign (hashesOf σ) sk m.toList).run)
          (toLog L, C .direct, C .sign) oa) := by
  induction oa using OracleComp.inductionOn generalizing L C with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with (n | t) | m
    · rw [countedRun_inl_bind, countRunFrom_query_bind_coin, simulateQ_bind, simulateQ_bind,
        simulateQ_spec_query, map_bind]
      refine bind_congr fun u ↦ ?_
      rw [ih]
      simp [QueryCounts.single, permutationCallCost]
    · rw [countedRun_inl_bind, countRunFrom_query_bind_direct, simulateQ_bind, simulateQ_bind,
        simulateQ_spec_query, map_bind]
      refine bind_congr fun u ↦ ?_
      rw [ih]
      simp [QueryCounts.single, permutationCallCost]
    · rw [countedRun_inr_bind, countRunFrom_query_bind_sign, simulateQ_bind, map_bind]
      have hG : ∀ r : Resp × ℕ,
          (fun z ↦ ((z.1, toLog z.2.1), z.2.2 .direct, z.2.2 .sign)) <$>
              simulateQ (permutationImpl σ)
                ((simulateQ (SingleUser.countedOracles (scheme p) sk) (k r.1)).run
                  (L ++ [⟨m, r.1⟩],
                    C + QueryCounts.single .sign 1 + QueryCounts.single .signer r.2)) =
            simulateQ (permutationImpl σ)
              (countRunFrom (fun m ↦ (Gen.sign (hashesOf σ) sk m.toList).run)
                (toLog L ++ [(m, r.1)], C .direct, C .sign + 1) (k r.1)) := by
        intro r
        rw [ih]
        simp [QueryCounts.single, toLog]
      simp only [hG]
      exact bind_withQueryCost_fst σ (simulateQ_sign σ sk m.toList)
        (fun b ↦ simulateQ (permutationImpl σ)
          (countRunFrom (fun m ↦ (Gen.sign (hashesOf σ) sk m.toList).run)
            (toLog L ++ [(m, b)], C .direct, C .sign + 1) (k b)))

end Phase

/-! ## The one-key game at a fixed permutation -/

theorem singleUser_forgeryGame_eq [DecidableEq Req] (p : Profile) (a : OneKey) :
    SingleUser.forgeryGame (scheme p) a =
      liftM (scheme p).sampleSeed >>= fun seed ↦
        withQueryCost permutationCallCost ((scheme p).generateKeys seed) >>= fun r ↦
          (simulateQ (SingleUser.countedOracles (scheme p) r.1.2) (a r.1.1)).run ([], 0) >>=
            fun z ↦ withQueryCost permutationCallCost ((scheme p).verify r.1.1 z.1.1 z.1.2) >>=
              fun v ↦ pure (v.1 && decide (¬∃ entry ∈ z.2.1, entry.1 = z.1.1 ∧
                  entry.2 = some z.1.2),
                z.2.2 + QueryCounts.single .keygen r.2 +
                  QueryCounts.single .signTarget z.2.1.length +
                  QueryCounts.single .verifier v.2) := rfl

theorem decide_fresh (L : QueryLog (Req →ₒ Resp)) (m : Req) (sig : Bytes) :
    decide (¬∃ entry ∈ L, entry.1 = m ∧ entry.2 = some sig) =
      decide ((m, some sig) ∉ toLog L) := by
  refine decide_eq_decide.mpr (not_congr ⟨fun ⟨e, he, h1, h2⟩ ↦ ?_, fun he ↦ ?_⟩)
  · exact List.mem_map.mpr ⟨e, he, by rw [h1, h2]⟩
  · obtain ⟨e, he, hm⟩ := List.mem_map.mp he
    exact ⟨e, he, congrArg Prod.fst hm, congrArg Prod.snd hm⟩

/-- A counted honest computation whose value at `σ` is `y` is, at `σ`, `y` with some count. -/
theorem simulateQ_withQueryCost_eq (σ : Equiv.Perm KeccakState) {α : Type} {x : Perm α} {y : α}
    {w : α × ℕ} (hx : simulateQ (permutationImpl σ) x = pure y)
    (hc : simulateQ (permutationImpl σ) (withQueryCost permutationCallCost x) = pure w) :
    simulateQ (permutationImpl σ) (withQueryCost permutationCallCost x) = pure (y, w.2) := by
  have h := congrArg (fun z ↦ Prod.fst <$> z) hc
  simp only [← simulateQ_map, fst_map_withQueryCost, hx, map_pure, OracleComp.pure_inj] at h
  rw [hc, h]

theorem keygen_cost (p : Profile) (σ : Equiv.Perm KeccakState) (s : Seed) :
    simulateQ (permutationImpl σ) (withQueryCost permutationCallCost ((scheme p).generateKeys s)) =
      pure ((Gen.keygen (hashesOf σ) s.toList p.b).run,
        (Gen.keygen (Spec.counted (hashesOf σ)) s.toList p.b).run.2) :=
  simulateQ_withQueryCost_eq σ (simulateQ_keygen σ s.toList p.b)
    (simulateQ_keygen_cost σ s.toList p.b)

theorem verify_cost (p : Profile) (σ : Equiv.Perm KeccakState) (pk : PK) (m : Req) (sig : Bytes) :
    simulateQ (permutationImpl σ)
        (withQueryCost permutationCallCost ((scheme p).verify pk m sig)) =
      pure ((Gen.verify (hashesOf σ) pk m.toList sig).run,
        (Gen.verify (Spec.counted (hashesOf σ)) pk m.toList sig).run.2) :=
  simulateQ_withQueryCost_eq σ (simulateQ_verify σ pk m.toList sig)
    (simulateQ_verify_cost σ pk m.toList sig)

theorem counts_tail_direct (C : QueryCounts) (a t b : ℕ) :
    (C + QueryCounts.single .keygen a + QueryCounts.single .signTarget t +
      QueryCounts.single .verifier b) .direct = C .direct := by
  simp [QueryCounts.single]

theorem counts_tail_sign (C : QueryCounts) (a t b : ℕ) :
    (C + QueryCounts.single .keygen a + QueryCounts.single .signTarget t +
      QueryCounts.single .verifier b) .sign = C .sign := by
  simp [QueryCounts.single]

/-- **The one-key game at a fixed permutation**: a uniform seed, then the fixed-answer run `joint`,
its output judged by `won` under `rpmHonest`. -/
theorem forgeryGame_fixed (p : Profile) (σ : Equiv.Perm KeccakState) (a : OneKey) :
    (fun r : Bool × QueryCounts ↦ (r.1, r.2 .direct, r.2 .sign)) <$>
        simulateQ (permutationImpl σ) (SingleUser.forgeryGame (scheme p) a) =
      ($ᵗ Seed) >>= fun s ↦ (fun o ↦ (won (rpmHonest p s σ) o.1, o.2)) <$> joint p σ s a := by
  rw [singleUser_forgeryGame_eq]
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_permutationImpl_liftM, map_bind]
  refine bind_congr fun s ↦ ?_
  simp only [keygen_cost, verify_cost, pure_bind, map_pure, counts_tail_direct, counts_tail_sign,
    decide_fresh]
  have hp := phase_fixed p (Gen.keygen (hashesOf σ) s.toList p.b).run.2 σ
    (a (Gen.keygen (hashesOf σ) s.toList p.b).run.1) [] 0
  rw [joint]
  refine Eq.trans ?_ (congrArg (fun x ↦ (fun o ↦ (won (rpmHonest p s σ) o.1, o.2)) <$> x) hp)
  rw [Functor.map_map, map_eq_bind_pure_comp]
  refine bind_congr fun z ↦ ?_
  simp only [Function.comp_apply, won, rpmHonest, honest]

/-! ## Averaging over the permutation and the seed -/

/-- An event after a uniform draw is the average of the events after each value. -/
theorem prEvent_uniform_bind {α β : Type} [SampleableType α] [Fintype α] (g : α → ProbComp β)
    (P : β → Prop) :
    Pr{let y ← ($ᵗ α) >>= g}[P y] = avg fun a ↦ Pr{let y ← g a}[P y] := by
  rw [prEvent_bind_eq_tsum, tsum_fintype, avg, Finset.mul_sum]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton]

/-- **The statement's one-user game as averaged fixed runs.** For every event of the winning bit
and the counts `direct` and `sign`, the statement's `forgeryGame` on `Spec.scheme p` with one user,
against the lazily sampled random permutation, has the probability averaged over a uniform
permutation `σ` and a uniform seed `s` of the fixed run `joint` of the one-key adversary. -/
theorem prEvent_forgeryGame (p : Profile) (adv : Model.Adversary 1 PK Req Bytes)
    (P : Bool → ℕ → ℕ → Prop) :
    Pr{let r ← runWithRandomPermutation (forgeryGame (scheme p) adv)}[
        P r.won (r.counts .direct) (r.counts .sign)] =
      avg fun σ : Equiv.Perm KeccakState ↦ avg fun s : Seed ↦
        Pr{let o ← joint p σ s (oneKeyAdversary adv)}[
          P (won (rpmHonest p s σ) o.1) o.2.1 o.2.2] := by
  have h1 := congrArg (fun x ↦ Pr{let r ← runWithRandomPermutation x}[
    P r.1 (r.2 .direct) (r.2 .sign)]) (forgeryGame_one (scheme p) adv)
  simp only [runWithRandomPermutation_map, prEvent_map] at h1
  refine h1.trans ?_
  rw [randomPermutationModelEquiv_prEvent, uniformPermutation,
    @prEvent_uniform_bind _ _ (SampleableType.ofFintype _) _]
  refine avg_congr fun σ ↦ ?_
  have h2 := congrArg (fun x ↦ Pr{let r ← x}[P r.1 r.2.1 r.2.2])
    (forgeryGame_fixed p σ (oneKeyAdversary adv))
  simp only [prEvent_map] at h2
  rw [h2, prEvent_uniform_bind]
  simp only [prEvent_map]

/-- The statement's winning probability with one user, as averaged fixed runs. -/
theorem prEvent_forgeryGame_won (p : Profile) (adv : Model.Adversary 1 PK Req Bytes) :
    Pr{let r ← runWithRandomPermutation (forgeryGame (scheme p) adv)}[r.won = true] =
      avg fun σ : Equiv.Perm KeccakState ↦ avg fun s : Seed ↦
        Pr{let o ← joint p σ s (oneKeyAdversary adv)}[wins (rpmHonest p s σ) o.1] := by
  rw [prEvent_forgeryGame p adv fun b _ _ ↦ b = true]
  simp only [won_eq_true]

/-! ## Counting modes with one user -/

theorem direct_sign_le (game : ProbComp Model.GameResult)
    (hs : ∀ r ∈ support game, r.counts .sign ≤ r.counts .signTarget)
    {bounds : List (Finset QueryKind × ℕ)} {mode : Finset QueryKind} {q b : ℕ}
    {m : Finset QueryKind} (hd : QueryKind.direct ∈ mode) (hb : (m, b) ∈ bounds)
    (hm : QueryKind.sign ∈ m ∨ QueryKind.signTarget ∈ m) :
    Pr{let r ← game}[r.won = true ∧ r.counts.work mode ≤ q ∧
      ∀ bound ∈ bounds, r.counts.work bound.1 ≤ bound.2] ≤
    Pr{let r ← game}[r.won = true ∧ r.counts .direct ≤ q ∧ r.counts .sign ≤ b] := by
  refine prEvent_mono_of_support _ _ _ fun r hr hwin ↦ ?_
  obtain ⟨hw, hwork, hbounds⟩ := hwin
  have hmb := hbounds _ hb
  refine ⟨hw, (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hd).trans hwork, ?_⟩
  rcases hm with hm | hm
  · exact (Finset.single_le_sum (f := r.counts) (fun _ _ ↦ Nat.zero_le _) hm).trans hmb
  · exact (hs r hr).trans ((Finset.single_le_sum (f := r.counts) (fun _ _ ↦ Nat.zero_le _) hm).trans hmb)

theorem support_run (g : OracleComp RandomPermutationOracles Model.GameResult) :
    support (runWithRandomPermutation g) ⊆ support g :=
  fun _ hr ↦ support_simulateQ_run'_subset _ _ _ hr
/-- With one user, the statement's advantage in any counting mode containing `direct`, under a list
of bounds that bounds `sign` or `signTarget` by `b`, is at most the probability of winning with at
most `q` calls of `π`/`π⁻¹` and at most `b` signing requests. -/
theorem advantage_le (p : Profile) (adv : Model.Adversary 1 PK Req Bytes)
    {bounds : List (Finset QueryKind × ℕ)} {mode : Finset QueryKind} {q b : ℕ}
    {m : Finset QueryKind} (hd : QueryKind.direct ∈ mode) (hb : (m, b) ∈ bounds)
    (hm : QueryKind.sign ∈ m ∨ QueryKind.signTarget ∈ m) :
    advantage (scheme p) bounds mode q adv ≤
      Pr{let r ← runWithRandomPermutation (forgeryGame (scheme p) adv)}[
        r.won = true ∧ r.counts .direct ≤ q ∧ r.counts .sign ≤ b] := by
  exact direct_sign_le (runWithRandomPermutation (forgeryGame (scheme p) adv))
    (fun r hr ↦ sign_le_signTarget_of_mem_support (scheme p) adv r (support_run _ hr)) hd hb hm

/-- **The statement's one-user advantage as averaged fixed runs**, for counting modes containing
`direct` and a bound `b` on `sign` or `signTarget`. -/
theorem advantage_le_avg (p : Profile) (adv : Model.Adversary 1 PK Req Bytes)
    {bounds : List (Finset QueryKind × ℕ)} {mode : Finset QueryKind} {q b : ℕ}
    {m : Finset QueryKind} (hd : QueryKind.direct ∈ mode) (hb : (m, b) ∈ bounds)
    (hm : QueryKind.sign ∈ m ∨ QueryKind.signTarget ∈ m) :
    advantage (scheme p) bounds mode q adv ≤
      avg fun σ : Equiv.Perm KeccakState ↦ avg fun s : Seed ↦
        Pr{let o ← joint p σ s (oneKeyAdversary adv)}[
          wins (rpmHonest p s σ) o.1 ∧ o.2.1 ≤ q ∧ o.2.2 ≤ b] := by
  refine (advantage_le p adv hd hb hm).trans_eq ?_
  rw [prEvent_forgeryGame p adv fun w d s ↦ w = true ∧ d ≤ q ∧ s ≤ b]
  simp only [won_eq_true]

/-! ## Budgets through the one-key adversary -/

/-- A query cost bound transfers through `toOneKey` to any weight dominated query by query. -/
theorem queryCostAtMost_simulateQ_toOneKey {α : Type}
    (w₁ : RandomPermutationOracles.Domain ⊕ (Fin 1 × Req) → ℕ)
    (w : RandomPermutationOracles.Domain ⊕ Req → ℕ) (hl : ∀ t, w (.inl t) ≤ w₁ (.inl t))
    (hr : ∀ u m, w (.inr m) ≤ w₁ (.inr (u, m)))
    {oa : OracleComp (RandomPermutationOracles + SigningOracle 1 Req Bytes) α} {Q : ℕ}
    (h : QueryCostAtMost oa w₁ Q) :
    QueryCostAtMost (simulateQ (toOneKey (M := Req) (Sig := Bytes)) oa) w Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases t with t | ⟨u, m⟩
    · exact (isWeightBound_query_bind_iff _ _ _ _).mpr
        ⟨(hl t).trans h.1, fun v ↦ (ih v (h.2 v)).mono (by have := hl t; omega)⟩
    · exact (isWeightBound_query_bind_iff _ _ _ _).mpr
        ⟨(hr u m).trans h.1, fun v ↦ (ih v (h.2 v)).mono (by have := hr u m; omega)⟩

/-- All-path budgets of a one-user adversary, for every list of public keys, are those of its
one-key adversary for every public key: `q` calls of `π`/`π⁻¹` and `s` signing requests. -/
theorem queryCostAtMost_oneKeyAdversary (adv : Model.Adversary 1 PK Req Bytes)
    (w₁ : RandomPermutationOracles.Domain ⊕ (Fin 1 × Req) → ℕ)
    (w : RandomPermutationOracles.Domain ⊕ Req → ℕ) (hl : ∀ t, w (.inl t) ≤ w₁ (.inl t))
    (hr : ∀ u m, w (.inr m) ≤ w₁ (.inr (u, m))) {Q : ℕ}
    (h : ∀ pks, QueryCostAtMost (adv pks) w₁ Q) (pk : PK) :
    QueryCostAtMost (oneKeyAdversary adv pk) w Q :=
  (isQueryBound_map_iff _ _ _ _ _).mpr
    (queryCostAtMost_simulateQ_toOneKey w₁ w hl hr (h fun _ ↦ pk))

theorem ownCalls_oneKeyAdversary (adv : Model.Adversary 1 PK Req Bytes) {q : ℕ}
    (h : ∀ pks, QueryCostAtMost (adv pks) ownCalls q) (pk : PK) :
    QueryCostAtMost (oneKeyAdversary adv pk) ownCalls q :=
  queryCostAtMost_oneKeyAdversary adv ownCalls ownCalls (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) h pk

theorem signingRequests_oneKeyAdversary (adv : Model.Adversary 1 PK Req Bytes) {s : ℕ}
    (h : ∀ pks, QueryCostAtMost (adv pks) signingRequests s) (pk : PK) :
    QueryCostAtMost (oneKeyAdversary adv pk) signingRequests s :=
  queryCostAtMost_oneKeyAdversary adv signingRequests signingRequests (fun _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl) h pk

end leanSphincs.QuantumGame.RpmClassical

end
