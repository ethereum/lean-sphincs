module

public import Proof.V2.Front.H5.Witness

@[expose] public section

/-!
# H5, the run-to-forgery bridge (P1A Theorem 5.1, step 0)

`won_witness`: a reached won state of `toStrat adversary` carries a forgery and a log with the facts of
`WinWitness`. The proof follows the strategy along the path with an invariant `BInv`, one case per phase of
`toStrat`:
- before key generation (the initial state);
- inside the adversary (`advStrat` on the rest of its computation, with the log so far: `Pre`);
- inside the verifier (`hashStrat` on the rest of `Concrete.verify`, with the queries so far: `VerProg`);
- halted (the outcome's facts, `Halted`, when it is a win);
- stopped without a halt (a signing query past `N`).
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security

attribute [local instance] Classical.propDecidable

namespace H5

/-! ## Small facts about runs -/

/-- A computation is a return or a query followed by a continuation. -/
theorem comp_cases {ι : Type} {spec : OracleSpec ι} {α : Type} (oa : OracleComp spec α) :
    (∃ x, oa = pure x) ∨
      ∃ (t : spec.Domain) (cont : spec.Range t → OracleComp spec α),
        oa = (liftM (spec.query t) : OracleComp spec (spec.Range t)) >>= cont := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact Or.inl ⟨x, rfl⟩
  | query_bind t cont _ => exact Or.inr ⟨t, cont, rfl⟩

/-- Key generation's answer stays the first one. -/
theorem virtOf_append : ∀ (l l' : List Entry) {v : Virt}, virtOf l = some v → virtOf (l ++ l') = some v
  | [], _, _, h => by simp [virtOf] at h
  | ⟨.keygen, _⟩ :: _, _, _, h => h
  | ⟨.draw _, _⟩ :: rest, l', _, h => virtOf_append rest l' h
  | ⟨.hash _, _⟩ :: rest, l', _, h => virtOf_append rest l' h
  | ⟨.sign _, _⟩ :: rest, l', _, h => virtOf_append rest l' h
  | ⟨.halt _, _⟩ :: rest, l', _, h => virtOf_append rest l' h

/-- The strategy reads back the answer of the step it just took. -/
theorem lastAns_extend (s : World) (a : Act) (ω : Sample) (ans : a.Ans) :
    lastAns a (s.extend a ω ans) = some ans := by
  simp [lastAns, World.extend]

/-- After key generation every action takes effect. -/
theorem live_of_virt {s : World} {v : Virt} (h : virtOf s.hist = some v) (a : Act) : s.Live a :=
  Or.inr (by simp [h])

/-- A hash step's answer is the sample's oracle. -/
theorem hash_ans {s : World} {ω : Sample} {y : HashInput} {ans : HashOutput}
    (h : ans ∈ (s.ansAt ω (.hash y)).support) : ans = ω.answerFn y := by
  change ans ∈ (PMF.pure (ω.answerFn y) : PMF HashOutput).support at h
  rwa [PMF.mem_support_pure_iff] at h

/-- `hashStrat` at a return. -/
theorem hashStrat_pure {α : Type} (k : α → game.Strategy) (x : α) : hashStrat k (pure x) = k x := rfl

/-- `hashStrat` at a query. -/
theorem hashStrat_query {α : Type} (k : α → game.Strategy) (y : HashInput)
    (cont : HashSpec.Range y → OracleComp HashSpec α) :
    hashStrat k ((liftM (HashSpec.query y) : OracleComp HashSpec (HashSpec.Range y)) >>= cont) =
      .move (Act.hash y) fun s => match lastAns (.hash y) s with
        | some h => hashStrat k (cont h)
        | none => .stop := rfl

/-- `advStrat` at a draw. -/
theorem advStrat_draw (pk : PublicKey) (n : ℕ)
    (cont : (OracleWorld + SigningSpec).Range (Sum.inl (Sum.inl n)) → OracleComp (OracleWorld + SigningSpec)
      SignedMessage) (log : QueryLog SigningSpec) :
    advStrat pk ((liftM ((OracleWorld + SigningSpec).query (Sum.inl (Sum.inl n))) :
      OracleComp (OracleWorld + SigningSpec) _) >>= cont) log =
      .move (Act.draw n) fun s => match lastAns (.draw n) s with
        | some u => advStrat pk (cont u) log
        | none => .stop := rfl

/-- `advStrat` at a hash query. -/
theorem advStrat_hash (pk : PublicKey) (y : HashInput)
    (cont : (OracleWorld + SigningSpec).Range (Sum.inl (Sum.inr y)) → OracleComp (OracleWorld + SigningSpec)
      SignedMessage) (log : QueryLog SigningSpec) :
    advStrat pk ((liftM ((OracleWorld + SigningSpec).query (Sum.inl (Sum.inr y))) :
      OracleComp (OracleWorld + SigningSpec) _) >>= cont) log =
      .move (Act.hash y) fun s => match lastAns (.hash y) s with
        | some h => advStrat pk (cont h) log
        | none => .stop := rfl

/-! ## The invariant -/

/-- What a run carries inside the adversary: key generation answered `ω.virt`, the log is within `N` and agrees
with the signing steps, and nothing halted. -/
structure Pre (ω : Sample) (s : World) (log : QueryLog SigningSpec) : Prop where
  virt : virtOf s.hist = some ω.virt
  valid : SigningTranscript.Valid log
  logged : ∀ e ∈ log, ∃ R0, (⟨.sign e.1, (R0, e.2)⟩ : Entry) ∈ s.hist
  signed : ∀ (m : Message) (R0 : Randomness) (sig : Option Signature),
    (⟨.sign m, (R0, sig)⟩ : Entry) ∈ s.hist → (⟨m, sig⟩ : (_ : Message) × Option Signature) ∈ log
  noHalt : ∀ b, (⟨.halt b, ()⟩ : Entry) ∉ s.hist

/-- A step that is neither a signing query nor a halt keeps `Pre`. -/
theorem Pre.extend_other {ω : Sample} {s : World} {log : QueryLog SigningSpec} (hP : Pre ω s log) (a : Act)
    (ans : a.Ans) (hs : ∀ m, a ≠ .sign m) (hh : ∀ b, a ≠ .halt b) : Pre ω (s.extend a ω ans) log where
  virt := virtOf_append _ _ hP.virt
  valid := hP.valid
  logged e he := by
    obtain ⟨R0, h⟩ := hP.logged e he
    exact ⟨R0, List.mem_append_left _ h⟩
  signed m R0 sig h := by
    rcases List.mem_append.1 h with h | h
    · exact hP.signed m R0 sig h
    · exact absurd (congrArg Sigma.fst (List.mem_singleton.1 h)).symm (hs m)
  noHalt b h := by
    rcases List.mem_append.1 h with h | h
    · exact hP.noHalt b h
    · exact hh b (congrArg Sigma.fst (List.mem_singleton.1 h)).symm

/-- A signing step within `N` keeps `Pre` with its answer logged. -/
theorem Pre.extend_sign {ω : Sample} {s : World} {log : QueryLog SigningSpec} (hP : Pre ω s log) (m : Message)
    (ans : Randomness × Option Signature) (hlen : log.length < signatureLimit) :
    Pre ω (s.extend (.sign m) ω ans) (log ++ [⟨m, ans.2⟩]) where
  virt := virtOf_append _ _ hP.virt
  valid := by
    have h := hP.valid
    unfold SigningTranscript.Valid at h ⊢
    simp only [List.length_append, List.length_singleton]
    omega
  logged e he := by
    rcases List.mem_append.1 he with he | he
    · obtain ⟨R0, h⟩ := hP.logged e he
      exact ⟨R0, List.mem_append_left _ h⟩
    · rw [List.mem_singleton.1 he]
      exact ⟨ans.1, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
  signed m' R0 sig h := by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ (hP.signed m' R0 sig h)
    · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (List.mem_singleton.1 h)
      injection h1 with hm
      subst hm
      have h3 := eq_of_heq h2
      refine List.mem_append_right _ (List.mem_singleton.2 ?_)
      rw [← h3]
  noHalt b h := by
    rcases List.mem_append.1 h with h | h
    · exact hP.noHalt b h
    · exact Act.noConfusion (congrArg Sigma.fst (List.mem_singleton.1 h))

/-- The continuation of the verifier: the halt with the game's outcome. -/
noncomputable def haltK (log : QueryLog SigningSpec) (F : SignedMessage) : Bool → game.Strategy :=
  fun verified => .move (Act.halt (decide (SigningTranscript.Valid log ∧ ¬ SigningTranscript.Contains log F) &&
    verified)) fun _ => .stop

/-- The verifier's progress: the rest `rest` of its run has the run's verdict, and the queries asked so far are
hash steps of the history. -/
def VerProg (ω : Sample) (s : World) (F : SignedMessage) (rest : OracleComp HashSpec Bool) : Prop :=
  evalWithAnswerFn (impl ω) (verifyRun ω F) = evalWithAnswerFn (impl ω) rest ∧
  ∃ done : List HashInput, (∀ y ∈ done, (⟨.hash y, ω.answerFn y⟩ : Entry) ∈ s.hist) ∧
    queriedInputs (impl ω) (verifyRun ω F) = done ++ queriedInputs (impl ω) rest

/-- The facts of a won halt, short of the run's (replay, likelihood). -/
def Halted (ω : Sample) (s : World) (F : SignedMessage) (log : QueryLog SigningSpec) : Prop :=
  virtOf s.hist = some ω.virt ∧ SigningTranscript.Valid log ∧ ¬ SigningTranscript.Contains log F ∧
    evalWithAnswerFn (impl ω) (verifyRun ω F) = true ∧
    (∀ y ∈ queriedInputs (impl ω) (verifyRun ω F), (⟨.hash y, ω.answerFn y⟩ : Entry) ∈ s.hist) ∧
    (∀ e ∈ log, ∃ R0, (⟨.sign e.1, (R0, e.2)⟩ : Entry) ∈ s.hist) ∧
    (∀ (m : Message) (R0 : Randomness) (sig : Option Signature),
      (⟨.sign m, (R0, sig)⟩ : Entry) ∈ s.hist → (⟨m, sig⟩ : (_ : Message) × Option Signature) ∈ log)

/-- **The bridge's invariant**: the phases of `toStrat`. -/
def BInv (adversary : Adversary) (ω : Sample) (σ : game.Strategy) (s : World) : Prop :=
  (σ = toStrat adversary ∧ s = World.init) ∨
  (∃ oa log, σ = advStrat ω.virt.pk oa log ∧ Pre ω s log) ∨
  (∃ F log rest, σ = hashStrat (haltK log F) rest ∧ Pre ω s log ∧ VerProg ω s F rest) ∨
  (∃ F log b, s.hist.getLast? = some ⟨.halt b, ()⟩ ∧ σ = .stop ∧ (b = true → Halted ω s F log)) ∨
  (σ = .stop ∧ ¬ Won s)

/-! ## One step -/

/-- A step inside the verifier. -/
theorem BInv.step_verifier (adversary : Adversary) {ω : Sample} {s : World} {log : QueryLog SigningSpec}
    {F : SignedMessage} {rest : OracleComp HashSpec Bool} (hP : Pre ω s log) (hV : VerProg ω s F rest)
    {a : Act} {next : World → game.Strategy} (h1 : Mdp.Strategy.move a next = hashStrat (haltK log F) rest)
    {ans : a.Ans} (hans : ans ∈ (s.ansAt ω a).support) :
    BInv adversary ω (next (s.extend a ω ans)) (s.extend a ω ans) := by
  obtain ⟨hev, done, hdone, hq⟩ := hV
  rcases comp_cases rest with ⟨b, rfl⟩ | ⟨y, cont, rfl⟩
  · rw [hashStrat_pure, haltK] at h1
    injection h1 with ha hn
    subst ha hn
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨F, log,
      decide (SigningTranscript.Valid log ∧ ¬ SigningTranscript.Contains log F) && b, ?_, rfl, fun hc => ?_⟩)))
    · simp [World.extend]
      rfl
    rw [Bool.and_eq_true, decide_eq_true_iff] at hc
    obtain ⟨⟨hval, hnc⟩, hb⟩ := hc
    refine ⟨virtOf_append _ _ hP.virt, hval, hnc, ?_, ?_, fun e he => ?_, fun m R0 sig h => ?_⟩
    · rw [hev, evalWithAnswerFn_pure, hb]
    · intro y hy
      rw [hq, queriedInputs_pure, List.append_nil] at hy
      exact List.mem_append_left _ (hdone y hy)
    · obtain ⟨R0, h⟩ := hP.logged e he
      exact ⟨R0, List.mem_append_left _ h⟩
    · rcases List.mem_append.1 h with h | h
      · exact hP.signed m R0 sig h
      · exact Act.noConfusion (congrArg Sigma.fst (List.mem_singleton.1 h))
  · rw [hashStrat_query] at h1
    injection h1 with ha hn
    subst ha hn
    have hy := hash_ans hans
    subst hy
    dsimp only
    rw [lastAns_extend s (.hash y) ω (ω.answerFn y)]
    refine Or.inr (Or.inr (Or.inl ⟨F, log, cont (ω.answerFn y), rfl,
      hP.extend_other _ _ (fun _ h => Act.noConfusion h) (fun _ h => Act.noConfusion h), ?_, done ++ [y], ?_, ?_⟩))
    · rw [hev, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query]
      rfl
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact List.mem_append_left _ (hdone z hz)
      · rw [List.mem_singleton.1 hz]
        exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    · rw [hq, queriedInputs_query_bind, List.append_assoc, List.singleton_append]
      rfl

/-- A live step keeps the invariant. -/
theorem BInv.live (adversary : Adversary) {ω : Sample} {s : World} {a : Act} {next : World → game.Strategy}
    (h : BInv adversary ω (.move a next) s) (hL : s.Live a) {ans : a.Ans} (hans : ans ∈ (s.ansAt ω a).support) :
    BInv adversary ω (next (s.extend a ω ans)) (s.extend a ω ans) := by
  rcases h with ⟨h1, rfl⟩ | ⟨oa, log, h1, hP⟩ | ⟨F, log, rest, h1, hP, hV⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨h1, _⟩
  · injection h1 with ha hn
    subst ha hn
    have hv : (ans : Virt) = ω.virt := (PMF.mem_support_pure_iff ω.virt (ans : Virt)).1 hans
    subst hv
    dsimp only
    rw [lastAns_extend World.init .keygen ω ω.virt]
    refine Or.inr (Or.inl ⟨adversary.main ω.virt.pk, [], rfl, ?_⟩)
    refine ⟨rfl, Nat.zero_le _, fun e he => absurd he List.not_mem_nil, fun m R0 sig h => ?_, fun b h => ?_⟩
    · exact Act.noConfusion (congrArg Sigma.fst (List.mem_singleton.1 h))
    · exact Act.noConfusion (congrArg Sigma.fst (List.mem_singleton.1 h))
  · rcases comp_cases oa with ⟨F, rfl⟩ | ⟨t, cont, rfl⟩
    · exact BInv.step_verifier adversary hP ⟨rfl, [], fun _ h => absurd h List.not_mem_nil, rfl⟩ h1 hans
    · rcases t with (n | y) | m
      · rw [advStrat_draw] at h1
        injection h1 with ha hn
        subst ha hn
        dsimp only
        rw [lastAns_extend s (.draw n) ω ans]
        exact Or.inr (Or.inl ⟨cont ans, log, rfl,
          hP.extend_other _ _ (fun _ h => Act.noConfusion h) (fun _ h => Act.noConfusion h)⟩)
      · rw [advStrat_hash] at h1
        injection h1 with ha hn
        subst ha hn
        dsimp only
        rw [lastAns_extend s (.hash y) ω ans]
        exact Or.inr (Or.inl ⟨cont ans, log, rfl,
          hP.extend_other _ _ (fun _ h => Act.noConfusion h) (fun _ h => Act.noConfusion h)⟩)
      · by_cases hlen : log.length < signatureLimit
        · have e : advStrat ω.virt.pk ((liftM ((OracleWorld + SigningSpec).query (Sum.inr m)) :
              OracleComp (OracleWorld + SigningSpec) _) >>= cont) log =
              .move (Act.sign m) fun s => match lastAns (.sign m) s with
                | some r => advStrat ω.virt.pk (cont r.2) (log ++ [⟨m, r.2⟩])
                | none => .stop := by
            simp only [advStrat, OracleComp.construct_query_bind, hlen, ↓reduceIte]
            rfl
          rw [e] at h1
          injection h1 with ha hn
          subst ha hn
          dsimp only
          rw [lastAns_extend s (.sign m) ω ans]
          exact Or.inr (Or.inl ⟨cont ans.2, log ++ [⟨m, ans.2⟩], rfl, hP.extend_sign m ans hlen⟩)
        · have e : advStrat ω.virt.pk ((liftM ((OracleWorld + SigningSpec).query (Sum.inr m)) :
              OracleComp (OracleWorld + SigningSpec) _) >>= cont) log = .stop := by
            simp only [advStrat, OracleComp.construct_query_bind, hlen, ↓reduceIte]
          rw [e] at h1
          cases h1
  · exact BInv.step_verifier adversary hP hV h1 hans
  · cases h1
  · cases h1

/-- No step of the run is dead (key generation comes first and is always live). -/
theorem BInv.not_dead (adversary : Adversary) {ω : Sample} {s : World} {a : Act} {next : World → game.Strategy}
    (h : BInv adversary ω (.move a next) s) (hL : ¬ s.Live a) : False := by
  rcases h with ⟨h1, rfl⟩ | ⟨_, _, _, hP⟩ | ⟨_, _, _, _, hP, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨h1, _⟩
  · injection h1 with ha
    exact hL (Or.inl ha)
  · exact hL (live_of_virt hP.virt a)
  · exact hL (live_of_virt hP.virt a)
  · cases h1
  · cases h1

/-- The invariant holds along every path of the adversary's strategy. -/
theorem BInv.of_reached (adversary : Adversary) {ω : Sample} {σ : game.Strategy} {s : World}
    (h : Reached ω (toStrat adversary) World.init σ s) : BInv adversary ω σ s := by
  induction h with
  | start => exact Or.inl ⟨rfl, rfl⟩
  | live _ hL ans hans ih => exact BInv.live adversary ih hL hans
  | dead _ hL ih => exact (BInv.not_dead adversary ih hL).elim

/-! ## The bridge -/

/-- **The run-to-forgery bridge** (P1A Theorem 5.1, step 0; `hashStrat`, `advStrat`, `toStrat`): a reached won
state of the adversary's strategy carries a forgery and a log with the facts of `WinWitness`. -/
theorem won_witness (adversary : Adversary) (ω : Sample) {σ : game.Strategy} {s : World}
    (h : Reached ω (toStrat adversary) World.init σ s) (hW : Won s) :
    ∃ F log, WinWitness ω s F log := by
  obtain ⟨hrep, hlik⟩ := h.run
  have hmem : (⟨.halt true, ()⟩ : Entry) ∈ s.hist := List.mem_of_getLast? hW
  rcases BInv.of_reached adversary h with ⟨-, rfl⟩ | ⟨_, _, -, hP⟩ | ⟨_, _, _, -, hP, -⟩ |
      ⟨F, log, b, hlast, -, hH⟩ | ⟨-, hn⟩
  · exact absurd hmem List.not_mem_nil
  · exact absurd hmem (hP.noHalt true)
  · exact absurd hmem (hP.noHalt true)
  · have hb : b = true := by
      rw [Won, hlast] at hW
      have := congrArg Sigma.fst (Option.some.inj hW)
      injection this
    obtain ⟨hv, hval, hnc, hver, htr, hlog, hsig⟩ := hH hb
    exact ⟨F, log, hrep, hlik, hv, hval, hnc, hver, htr, hlog, hsig⟩
  · exact absurd hW hn

end H5

end leanSphincs.V2
