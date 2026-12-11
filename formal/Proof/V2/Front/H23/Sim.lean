module

public import Proof.V2.Front.Strategy
public import Proof.Reduction.SeedElimination

@[expose] public section

/-!
# The seed-free run at one sample is the strategy's eager run (BLUEPRINT §5.1, hops H2–H3)

At one sample `ω`, the seed-free game's capped run (`HiddenBridge.hiddenRun`, read through `DetValue.val`) wins at
most as often as the run of the adversary's strategy `toStrat` in the eager world at `ω` halts with a win
(`hiddenRun_win_le`). The two runs answer alike: draws are uniform, hash queries read the sample's oracle
`Sample.answerFn`, and a signing query on a new message is the graph-reveal signer from a uniform start
(`Sample.signAns`). The adversary never repeats a signing query (`ForsPotential.NoRepeat`), so the eager world's
logged answer for a repeat is never used. The budget cap and the cut after `N` signatures only lose wins.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

namespace H23

/-! ## The eager run, from below -/

/-- A live step of the eager run is at most the run from it. -/
theorem eagerReach_move_ge (E : World → Prop) (ω : Sample) (a : Act) (next : World → game.Strategy) (s : World)
    (hL : s.Live a) :
    expect (s.ansAt ω a) (fun ans => eagerReach E ω (next (s.extend a ω ans)) (s.extend a ω ans)) ≤
      eagerReach E ω (.move a next) s := by
  simp only [eagerReach]
  split_ifs
  · exact expect_le_const _ fun _ => eagerReach_le_one _ _ _ _
  · exact le_rfl

/-- The strategy reads back the answer of the step it just took. -/
theorem lastAns_extend' (s : World) (a : Act) (ω : Sample) (ans : a.Ans) :
    lastAns a (s.extend a ω ans) = some ans := by
  simp [lastAns, World.extend]

/-- A live step of the eager run is at most the run from it, its continuation at each answer being `k`. -/
theorem eagerReach_move_ge_k (E : World → Prop) (ω : Sample) (a : Act) (next : World → game.Strategy)
    (k : a.Ans → game.Strategy) (s : World) (hL : s.Live a) (hk : ∀ ans, next (s.extend a ω ans) = k ans) :
    expect (s.ansAt ω a) (fun ans => eagerReach E ω (k ans) (s.extend a ω ans)) ≤
      eagerReach E ω (.move a next) s := by
  have h := eagerReach_move_ge E ω a next s hL
  simp only [hk] at h
  exact h

/-- A deterministic live step of the eager run is at most the run from it. -/
theorem eagerReach_move_ge_pure_k (E : World → Prop) (ω : Sample) (a : Act) (next : World → game.Strategy)
    (k : a.Ans → game.Strategy) (s : World) (hL : s.Live a) (x : a.Ans) (hx : s.ansAt ω a = PMF.pure x)
    (hk : ∀ ans, next (s.extend a ω ans) = k ans) :
    eagerReach E ω (k x) (s.extend a ω x) ≤ eagerReach E ω (.move a next) s := by
  have h := eagerReach_move_ge_k E ω a next k s hL hk
  rw [hx, expect_pure] at h
  exact h

/-- Key generation's answer stays the first one. -/
theorem virtOf_append' : ∀ (l l' : List Entry) {v : Virt}, virtOf l = some v → virtOf (l ++ l') = some v
  | [], _, _, h => by simp [virtOf] at h
  | ⟨.keygen, _⟩ :: _, _, _, h => h
  | ⟨.draw _, _⟩ :: rest, l', _, h => virtOf_append' rest l' h
  | ⟨.hash _, _⟩ :: rest, l', _, h => virtOf_append' rest l' h
  | ⟨.sign _, _⟩ :: rest, l', _, h => virtOf_append' rest l' h
  | ⟨.halt _, _⟩ :: rest, l', _, h => virtOf_append' rest l' h

/-- A history without a signing query on `m` keeps none after one more entry that is not one. -/
theorem prevSign_append_of_ne (m : Message) (e : Entry) (he : ∀ r, e ≠ ⟨.sign m, r⟩) :
    ∀ l : List Entry, prevSign m l = none → prevSign m (l ++ [e]) = none
  | [], _ => by
      rcases e with ⟨a, x⟩
      cases a with
      | sign m' =>
          simp only [List.nil_append, prevSign]
          split_ifs with h
          · subst h; exact absurd rfl (he x)
          · rfl
      | _ => rfl
  | ⟨a, x⟩ :: rest, h => by
      cases a with
      | sign m' =>
          by_cases hm : m' = m
          · simp [prevSign, hm] at h
          · simp only [List.cons_append, prevSign, hm, ↓reduceIte] at h ⊢
            exact prevSign_append_of_ne m e he rest h
      | _ => simpa only [List.cons_append, prevSign] using prevSign_append_of_ne m e he rest h

/-! ## The invariant of the simulation -/

/-- Inside the adversary: key generation has been answered, and no message outside `S` has been signed. -/
structure Inv (s : World) (S : List Message) : Prop where
  virt : (virtOf s.hist).isSome
  fresh : ∀ m, m ∉ S → prevSign m s.hist = none

theorem Inv.live {s : World} {S : List Message} (h : Inv s S) (a : Act) : s.Live a := Or.inr h.virt

theorem Inv.extend {s : World} {S : List Message} (h : Inv s S) (a : Act) (ω : Sample) (ans : a.Ans)
    (ha : ∀ m, a ≠ .sign m) : Inv (s.extend a ω ans) S := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h.virt
  refine ⟨?_, fun m hm => ?_⟩
  · simp [World.extend, virtOf_append' _ _ hv]
  · exact prevSign_append_of_ne m _ (fun r hr => ha m (congrArg Sigma.fst hr)) _ (h.fresh m hm)

theorem Inv.extend_sign {s : World} {S : List Message} (h : Inv s S) (m : Message) (ω : Sample)
    (ans : (Act.sign m).Ans) : Inv (s.extend (.sign m) ω ans) (S ++ [m]) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h.virt
  refine ⟨?_, fun m' hm' => ?_⟩
  · simp [World.extend, virtOf_append' _ _ hv]
  · have h1 : m' ∉ S := fun h' => hm' (List.mem_append_left _ h')
    have h2 : m' ≠ m := fun h' => hm' (List.mem_append_right _ (List.mem_singleton.2 h'))
    refine prevSign_append_of_ne m' _ (fun r hr => h2 ?_) _ (h.fresh m' h1)
    have := congrArg Sigma.fst hr
    injection this with h3
    exact h3.symm

/-! ## The capped win value of a cost program -/

section Val

open DetValue Stop HiddenCost GraphView

variable (g : HashInput → HashOutput) (c : HiddenGraph.Table)

/-- Each query of the probabilistic handler has the law of the PMF handler's. -/
theorem fixedCostP_evalDistEq (i : CostSpec.Domain) : fixedCostP g c i =ᵈ Stop.fixedCostPMF g c i := by
  rcases i with (draw | (bytes | coordinate)) | amount
  · exact Assembly.evalDistEq_unifQuery_pmf draw
  · exact (evalDist_liftM_id (g bytes)).symm
  · exact (evalDist_liftM_id (c coordinate)).symm
  · exact (Assembly.evalDistEq_pure ()).symm

/-- The output law of a cost program under the probabilistic handler is its law under the PMF handler. -/
theorem prEvent_simulateQ_eq {α : Type} (X : OracleComp CostSpec α) (x : α) :
    Pr{let y ← simulateQ (fixedCostP g c) X}[y = x] = simulateQ (Stop.fixedCostPMF g c) X x := by
  rw [(Assembly.evalDist_simulateQ_congr _ _ (fixedCostP_evalDistEq g c) X).prEvent_eq _, PMF.probOutput_eq_apply]

/-- The capped win value of `P >>= k` is at most the average, over `P`'s uncapped outputs, of a bound on each
continuation's win value at every budget. -/
theorem val_bind_le_expect {α β : Type} (E : β → Prop) (V : α → ℝ≥0∞) (k : α → OracleComp CostSpec β)
    (hk : ∀ x b, val g c E (k x) b ≤ V x) :
    ∀ (P : OracleComp CostSpec α) (b : ℕ),
      val g c E (P >>= k) b ≤ ∑' x, Pr{let y ← simulateQ (fixedCostP g c) P}[y = x] * V x := by
  intro P
  induction P using OracleComp.inductionOn with
  | pure x =>
      intro b
      rw [pure_bind, simulateQ_pure, OracleComp.tsum_prEvent_pure_mul]
      exact hk x b
  | query_bind i p ih =>
      intro b
      rw [bind_assoc, val_query_bind, simulateQ_bind, simulateQ_spec_query, OracleComp.tsum_prEvent_bind_mul]
      split
      · exact tsum_le_tsum fun a => mul_le_mul' le_rfl (ih a _)
      · exact bot_le

end Val

/-! ## Small facts about the two runs -/

omit [Params] in
/-- A uniform sample has the uniform law. -/
theorem prEvent_uniformSample_unif (α : Type) [SampleableType α] [Fintype α] [Nonempty α] (a : α) :
    Pr{let x ← $ᵗ α}[x = a] = unif α a :=
  SampleableType.prEvent_uniformSample_eq_singleton a

/-- A draw of the probabilistic handler is uniform. -/
theorem prEvent_fixedCostP_draw (g : HashInput → HashOutput) (c : HiddenGraph.Table) (n : ℕ) (u : Fin (n + 1)) :
    Pr{let x ← Stop.fixedCostP g c (.inl (.inl n))}[x = u] = unif (Fin (n + 1)) u := by
  rw [(fixedCostP_evalDistEq g c _).prEvent_eq _, PMF.probOutput_eq_apply]
  change Cslib.Probability.PMF.uniformOfFintype (Fin (n + 1)) u = _
  rw [Cslib.Probability.PMF.uniformOfFintype_apply]
  rfl

theorem virt_extend {s : World} (hs : (virtOf s.hist).isSome) (a : Act) (ω : Sample) (ans : a.Ans) :
    (virtOf (s.extend a ω ans).hist).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
  simp [World.extend, virtOf_append' _ _ hv]

/-- A signing query on a message not signed before is answered by the sample's signer. -/
theorem ansAt_sign_fresh (s : World) (ω : Sample) (m : Message) (h : prevSign m s.hist = none) :
    s.ansAt ω (.sign m) = (ω.signAns m : PMF (Act.sign m).Ans) := by
  change (match prevSign m s.hist with
    | some r => PMF.pure r
    | none => ω.signAns m) = _
  rw [h]

/-- The run halts with a win exactly when the outcome is `true`. -/
theorem won_extend_halt (s : World) (ω : Sample) (w : Bool) : Won (s.extend (.halt w) ω ()) ↔ w = true := by
  cases w
  · simp only [Won, World.extend, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq, Bool.false_eq_true, iff_false]
    intro h
    have := congrArg Sigma.fst h
    injection this with h'
    exact Bool.false_ne_true h'
  · simp [Won, World.extend]

/-- `hashStrat` at a query. -/
theorem hashStrat_query' {α : Type} (K : α → game.Strategy) (y : HashInput)
    (cont : HashSpec.Range y → OracleComp HashSpec α) :
    hashStrat K ((liftM (HashSpec.query y) : OracleComp HashSpec (HashSpec.Range y)) >>= cont) =
      .move (Act.hash y) fun s => match lastAns (.hash y) s with
        | some h => hashStrat K (cont h)
        | none => .stop := rfl

/-- A fresh signing step of the eager run is at most the run from it: the start is uniform and the signature is
the signer's from it. -/
theorem eagerReach_sign_ge (E : World → Prop) (ω : Sample) (m : Message) (next : World → game.Strategy)
    (k : (Act.sign m).Ans → game.Strategy) (s : World) (hL : s.Live (.sign m)) (h : prevSign m s.hist = none)
    (hk : ∀ ans, next (s.extend (.sign m) ω ans) = k ans) :
    expect (unif Randomness) (fun R0 => expect (ω.signAt m R0) fun r =>
        eagerReach E ω (k (R0, r)) (s.extend (.sign m) ω (R0, r))) ≤
      eagerReach E ω (.move (.sign m) next) s := by
  have h1 := eagerReach_move_ge_k E ω (.sign m) next k s hL hk
  rw [ansAt_sign_fresh s ω m h] at h1
  refine le_trans (le_of_eq ?_) h1
  show _ = expect ((unif Randomness).bind fun R0 => (ω.signAt m R0).map fun sg => (R0, sg))
    (fun ans : Randomness × Option Signature => eagerReach E ω (k ans) (s.extend (.sign m) ω ans))
  rw [expect_bind]
  simp only [expect_map]

/-! ## The verifier -/

section Verifier

open DetValue Stop HiddenCost GraphView

variable (ω : Sample)

/-- A hash computation answered by the sample's oracle, then a continuation, wins at most as often as its run as
hash steps of the strategy. -/
theorem hashStrat_ge {α : Type} (K : α → game.Strategy) (k : α → OracleComp CostSpec Bool)
    (hk : ∀ x (s' : World), (virtOf s'.hist).isSome → ∀ b,
      val ω.answerFn ω.table (fun v => v = true) (k x) b ≤ eagerReach Won ω (K x) s') :
    ∀ (comp : OracleComp HashSpec α) (s : World), (virtOf s.hist).isSome → ∀ b,
      val ω.answerFn ω.table (fun v => v = true) ((liftM comp : OracleComp CostSpec α) >>= k) b ≤
        eagerReach Won ω (hashStrat K comp) s := by
  intro comp
  induction comp using OracleComp.inductionOn with
  | pure x =>
      intro s hs b
      rw [liftM_pure, pure_bind]
      exact hk x s hs b
  | query_bind y cont ih =>
      intro s hs b
      rw [liftM_bind, bind_assoc]
      change val ω.answerFn ω.table (fun v => v = true) (liftM (CostSpec.query (.inl (.inr (.inl y)))) >>=
        fun a => (liftM (cont a) : OracleComp CostSpec α) >>= k) b ≤ _
      rw [val_query_bind, hashStrat_query']
      split
      · rw [show fixedCostP ω.answerFn ω.table (.inl (.inr (.inl y))) =
          (pure (ω.answerFn y) : ProbComp HashOutput) from rfl, OracleComp.tsum_prEvent_pure_mul]
        exact (ih (ω.answerFn y) _ (virt_extend hs (.hash y) ω (ω.answerFn y)) _).trans
          (eagerReach_move_ge_pure_k Won ω (.hash y) _ (fun h => hashStrat K (cont h)) s (Or.inr hs)
            (ω.answerFn y) rfl fun ans => by rw [lastAns_extend'])
      · exact bot_le

/-- **The verifier** (P1A Theorem 5.1, step 0): verifying the forgery and halting with the game's outcome. -/
theorem finish_ge (L : QueryLog SigningSpec) (F : SignedMessage) (s : World) (hs : (virtOf s.hist).isSome)
    (b : ℕ) :
    val ω.answerFn ω.table (fun v => v = true) (finishBool ω.parameter ω.data L F) b ≤
      eagerReach Won ω (hashStrat (fun verified => .move (Act.halt (decide (SigningTranscript.Valid L ∧
        ¬ SigningTranscript.Contains L F) && verified)) fun _ => .stop)
        (Concrete.verify ω.virt.pk F.message F.signature)) s := by
  rw [finishBool]
  refine hashStrat_ge ω (fun verified => .move (Act.halt (decide (SigningTranscript.Valid L ∧
      ¬ SigningTranscript.Contains L F) && verified)) fun _ => .stop)
    (fun verified => pure (decide (SigningTranscript.Valid L ∧ ¬ SigningTranscript.Contains L F) && verified))
    (fun x s' hs' b' => ?_) _ s hs b
  rw [val_pure]
  have h := eagerReach_move_ge_pure_k Won ω (.halt (decide (SigningTranscript.Valid L ∧
    ¬ SigningTranscript.Contains L F) && x)) (fun _ => .stop) (fun _ => .stop) s' (Or.inr hs') () rfl
    fun _ => rfl
  refine le_trans (le_of_eq ?_) h
  simp only [eagerReach, won_extend_halt]
  congr 1

end Verifier

/-! ## The adversary's interaction -/

section Interaction

open DetValue Stop HiddenCost GraphView ForsPotential

variable (ω : Sample)

/-- A run whose log is already past `N` signatures never wins. -/
theorem val_advRand_long : ∀ (oa : OracleComp (OracleWorld + SigningSpec) SignedMessage) (L : QueryLog SigningSpec),
    signatureLimit < L.length → ∀ b,
      val ω.answerFn ω.table (fun v => v = true) (advRand ω.parameter ω.data oa L) b ≤ 0 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure F =>
      intro L hL b
      rw [advRand_pure, finishBool]
      refine val_bind_le_of _ _ _ _ _ 0 b fun x _ b' _ => ?_
      rw [val_pure]
      have hv : ¬ SigningTranscript.Valid L := fun h => absurd h (Nat.not_le.2 hL)
      simp [hv]
  | query_bind t cont ih =>
      intro L hL b
      rcases t with t | m
      · rw [advRand_world]
        exact val_bind_le_of _ _ _ _ _ 0 b fun x _ b' _ => ih x L hL b'
      · rw [advRand_sign]
        refine val_bind_le_of _ _ _ _ _ 0 b fun r _ b' _ => ih r _ ?_ b'
        simp only [List.length_append, List.length_singleton]
        omega

/-- `advStrat` at a signing query within `N` signatures. -/
theorem advStrat_sign_lt (pk : PublicKey) (m : Message)
    (cont : Option Signature → OracleComp (OracleWorld + SigningSpec) SignedMessage) (log : QueryLog SigningSpec)
    (hlen : log.length < signatureLimit) :
    advStrat pk ((liftM ((OracleWorld + SigningSpec).query (Sum.inr m)) :
      OracleComp (OracleWorld + SigningSpec) _) >>= cont) log =
      .move (Act.sign m) fun s => match lastAns (.sign m) s with
        | some r => advStrat pk (cont r.2) (log ++ [⟨m, r.2⟩])
        | none => .stop := by
  simp only [advStrat, OracleComp.construct_query_bind, hlen, ↓reduceIte]
  rfl

/-- `advStrat` at a signing query past `N` signatures stops. -/
theorem advStrat_sign_ge (pk : PublicKey) (m : Message)
    (cont : Option Signature → OracleComp (OracleWorld + SigningSpec) SignedMessage) (log : QueryLog SigningSpec)
    (hlen : ¬ log.length < signatureLimit) :
    advStrat pk ((liftM ((OracleWorld + SigningSpec).query (Sum.inr m)) :
      OracleComp (OracleWorld + SigningSpec) _) >>= cont) log = .stop := by
  simp only [advStrat, OracleComp.construct_query_bind, hlen, ↓reduceIte]

/-- `advStrat` at a draw. -/
theorem advStrat_draw' (pk : PublicKey) (n : ℕ)
    (cont : (OracleWorld + SigningSpec).Range (Sum.inl (Sum.inl n)) → OracleComp (OracleWorld + SigningSpec)
      SignedMessage) (log : QueryLog SigningSpec) :
    advStrat pk ((liftM ((OracleWorld + SigningSpec).query (Sum.inl (Sum.inl n))) :
      OracleComp (OracleWorld + SigningSpec) _) >>= cont) log =
      .move (Act.draw n) fun s => match lastAns (.draw n) s with
        | some u => advStrat pk (cont u) log
        | none => .stop := rfl

/-- `advStrat` at a hash query. -/
theorem advStrat_hash' (pk : PublicKey) (y : HashInput)
    (cont : (OracleWorld + SigningSpec).Range (Sum.inl (Sum.inr y)) → OracleComp (OracleWorld + SigningSpec)
      SignedMessage) (log : QueryLog SigningSpec) :
    advStrat pk ((liftM ((OracleWorld + SigningSpec).query (Sum.inl (Sum.inr y))) :
      OracleComp (OracleWorld + SigningSpec) _) >>= cont) log =
      .move (Act.hash y) fun s => match lastAns (.hash y) s with
        | some h => advStrat pk (cont h) log
        | none => .stop := rfl

/-- **The simulation** (BLUEPRINT §5.1, H2–H3): the capped win value of the rest of the adversary's interaction
in the seed-free game at `ω` is at most the probability that its strategy's eager run at `ω` halts with a win. -/
theorem sim : ∀ (oa : OracleComp (OracleWorld + SigningSpec) SignedMessage) (S : List Message)
    (log : QueryLog SigningSpec) (s : World), NoRepeat oa S → Inv s S → ∀ b,
      val ω.answerFn ω.table (fun v => v = true) (advRand ω.parameter ω.data oa log) b ≤
        eagerReach Won ω (advStrat ω.virt.pk oa log) s := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure F =>
      intro S log s _ hI b
      rw [advRand_pure]
      exact finish_ge ω log F s hI.virt b
  | query_bind t cont ih =>
      intro S log s hnr hI b
      rcases t with (n | y) | m
      · rw [advRand_world, advStrat_draw']
        change val ω.answerFn ω.table (fun v => v = true) (liftM (CostSpec.query (.inl (.inl n))) >>=
          fun v => advRand ω.parameter ω.data (cont v) log) b ≤ _
        rw [val_query_bind]
        split
        · refine le_trans ?_ (eagerReach_move_ge_k Won ω (.draw n) _ (fun u => advStrat ω.virt.pk (cont u) log) s
            (hI.live _) fun ans => by rw [lastAns_extend'])
          refine tsum_le_tsum fun u => mul_le_mul' (le_of_eq (prEvent_fixedCostP_draw _ _ n u)) ?_
          exact ih u S log _ (hnr u) (hI.extend (.draw n) ω u fun _ h => Act.noConfusion h) _
        · exact bot_le
      · rw [advRand_world, advStrat_hash']
        change val ω.answerFn ω.table (fun v => v = true) (liftM (CostSpec.query (.inl (.inr (.inl y)))) >>=
          fun v => advRand ω.parameter ω.data (cont v) log) b ≤ _
        rw [val_query_bind]
        split
        · rw [show fixedCostP ω.answerFn ω.table (.inl (.inr (.inl y))) =
            (pure (ω.answerFn y) : ProbComp HashOutput) from rfl, OracleComp.tsum_prEvent_pure_mul]
          exact (ih (ω.answerFn y) S log (s.extend (.hash y) ω (ω.answerFn y)) (hnr _)
            (hI.extend _ ω _ fun _ h => Act.noConfusion h) _).trans
            (eagerReach_move_ge_pure_k Won ω (.hash y) _ (fun h => advStrat ω.virt.pk (cont h) log) s
              (hI.live _) (ω.answerFn y) rfl fun ans => by rw [lastAns_extend'])
        · exact bot_le
      · obtain ⟨hm, hnext⟩ := (noRepeat_sign m cont S).1 hnr
        rw [advRand_sign]
        by_cases hlen : log.length < signatureLimit
        · rw [advStrat_sign_lt _ m cont log hlen]
          refine le_trans ?_ (eagerReach_sign_ge Won ω m _
            (fun r => advStrat ω.virt.pk (cont r.2) (log ++ [⟨m, r.2⟩])) s (hI.live _) (hI.fresh m hm)
            fun ans => by rw [lastAns_extend'])
          rw [show signCostSource ω.parameter ω.data m =
            (liftM ($ᵗ Randomness : ProbComp Randomness) : OracleComp CostSpec Randomness) >>=
              fun start => signCostSourceLoop ω.parameter ω.data m digestAttemptLimit start from rfl,
            bind_assoc, val_liftProb_bind]
          refine tsum_le_tsum fun R0 => ?_
          rw [prEvent_uniformSample_unif]
          refine mul_le_mul' le_rfl ?_
          refine (val_bind_le_expect _ _ _ (fun r => eagerReach Won ω (advStrat ω.virt.pk (cont r)
            (log ++ [⟨m, r⟩])) (s.extend (.sign m) ω (R0, r))) _ (fun r b' => ?_) _ b).trans (le_of_eq ?_)
          · exact ih r _ _ _ (hnext r) (hI.extend_sign m ω (R0, r)) b'
          · refine tsum_congr fun r => ?_
            rw [prEvent_simulateQ_eq]
            rfl
        · rw [advStrat_sign_ge _ m cont log hlen]
          refine le_trans ?_ zero_le
          refine val_bind_le_of _ _ _ _ _ 0 b fun r _ b' _ => val_advRand_long ω _ _ ?_ b'
          simp only [List.length_append, List.length_singleton]
          omega

/-- **H2–H3 at one sample**: the seed-free game's capped hidden-row run at `ω` wins at most as often as the
adversary's strategy halts with a win in the eager world at `ω`. -/
theorem hiddenRun_win_le (adversary : Adversary) (hnr : adversary.NoRepeat) (q : ℕ) (ω : Sample) :
    Pr{let x ← hiddenRun adversary q ω.keyOutput ω.fixed ω.highs ω.remaining ω.outside ω.table}[Reduce.Win x] ≤
      eagerReach Won ω (toStrat adversary) World.init := by
  change val ω.answerFn ω.table (fun v => v = true) (costGame ω.parameter ω.data adversary) q ≤ _
  refine (val_tick_le _ _ _ _ (fun _ => costRest ω.parameter ω.data adversary) q).trans ?_
  rw [costRest_eq]
  unfold toStrat
  refine le_trans ?_ (eagerReach_move_ge_pure_k Won ω .keygen _
    (fun v => advStrat (Virt.pk v) (adversary.main (Virt.pk v)) []) World.init (Or.inl rfl) ω.virt rfl
    fun ans => by rw [lastAns_extend'])
  refine sim ω _ [] [] _ (hnr _) ⟨by simp [World.extend, World.init, virtOf], fun m _ => ?_⟩ q
  simp [World.extend, World.init, prevSign]

end Interaction

end H23

end leanSphincs.V2
