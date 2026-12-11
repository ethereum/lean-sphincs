module

public import Proof.V2.Front.TableSwap

@[expose] public section

/-!
# The FORS leaf row

A FORS leaf probe (`classifyHash v s y = .leafProbe t`) queries the leaf row of a kept leaf `t` that is neither
opened nor held, on a value `d`. Its successor is a contact (`d` is the leaf's secret: `skH t`), or, off contact, a
hit of the leaf's label (`setBad` at a known label, `pre t` at a hidden one), or nothing (P1A L3.6, Erratum 6).

- The contact has posterior probability at most `a_p` (P1A L3.2(a)). The secret cell is a hidden coordinate that
  only the leaf's own row queries test, each against its value, and only the signer reads, at opened leaves. A swap
  of two values that no recorded query tested keeps the posterior weight (`weight_swap`), and the tested values
  number at most `p` (`FrontInv.count`).
- Off contact the answer is the outside table's, an unread cell: the hit has probability `ν` given no contact
  (P1A L3.2(b), `post_outside_event_le`).

The invariants of the states of positive weight that the argument uses (`FrontInv`): the distinct probe inputs of
the history number at most `p`, a cached view is the view of its digest's answer, a signed message was signed in the
history, the ghosts of the trail lie below the current one, and a held secret is a held label.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

set_option maxRecDepth 10000

/-! ## Histories -/

/-- The hash input of an entry. -/
def Entry.hashIn : Entry → Option HashInput
  | ⟨.hash y, _⟩ => some y
  | _ => none

/-- A site whose query is one probe: a chain step, a FORS leaf, a FORS pair or a structural input. -/
def ProbeSite : HashCase → Prop
  | .chain _ _ _ _ _ => True
  | .leaf _ _ _ => True
  | .pair _ _ _ _ _ => True
  | .structural => True
  | _ => False

/-- The distinct probe inputs of a history. -/
noncomputable def probeInputs (v : Virt) (l : List Entry) : Finset HashInput :=
  (l.filterMap Entry.hashIn).toFinset.filter fun y => ProbeSite (hashCase v y)

theorem mem_filterMap_hashIn {l : List Entry} {y : HashInput} :
    y ∈ l.filterMap Entry.hashIn ↔ ∃ a, (⟨.hash y, a⟩ : Entry) ∈ l := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨act, a⟩, he, hy⟩
    cases act with
    | hash z =>
        simp only [Entry.hashIn, Option.some.injEq] at hy
        subst hy
        exact ⟨a, he⟩
    | _ => simp [Entry.hashIn] at hy
  · rintro ⟨a, he⟩
    exact ⟨_, he, rfl⟩

theorem virtOf_append_of_some : ∀ {l : List Entry} {v : Virt} (e : Entry), virtOf l = some v →
    virtOf (l ++ [e]) = some v
  | [], _, _, h => by cases h
  | ⟨a, x⟩ :: rest, v, e, h => by
      cases a with
      | keygen => simpa [virtOf] using h
      | _ => simpa [virtOf] using virtOf_append_of_some e (by simpa [virtOf] using h)

theorem prevSign_append_of_isSome : ∀ {l : List Entry} {m : Message} (e : Entry),
    (prevSign m l).isSome → (prevSign m (l ++ [e])).isSome
  | [], _, _, h => by cases h
  | ⟨a, x⟩ :: rest, m, e, h => by
      cases a with
      | sign m' =>
          simp only [prevSign, List.cons_append] at h ⊢
          split_ifs at h ⊢
          · rfl
          · exact prevSign_append_of_isSome e h
      | _ => simpa [prevSign] using prevSign_append_of_isSome e (by simpa [prevSign] using h)

theorem prevSign_append_sign : ∀ (l : List Entry) (m : Message) (r : Randomness × Option Signature),
    (prevSign m (l ++ [⟨.sign m, r⟩])).isSome
  | [], m, r => by simp [prevSign]
  | ⟨a, x⟩ :: rest, m, r => by
      cases a with
      | sign m' =>
          simp only [prevSign, List.cons_append]
          split_ifs
          · rfl
          · exact prevSign_append_sign rest m r
      | _ => simpa [prevSign] using prevSign_append_sign rest m r

theorem mem_probeInputs {v : Virt} {l : List Entry} {y : HashInput} :
    y ∈ probeInputs v l ↔ (∃ a, (⟨.hash y, a⟩ : Entry) ∈ l) ∧ ProbeSite (hashCase v y) := by
  unfold probeInputs
  rw [Finset.mem_filter, List.mem_toFinset, mem_filterMap_hashIn]

/-- An entry that adds no new probe input keeps the probe inputs. -/
theorem probeInputs_append_eq {v : Virt} {l : List Entry} {e : Entry}
    (h : ∀ y, e.hashIn = some y → ProbeSite (hashCase v y) → ∃ a, (⟨.hash y, a⟩ : Entry) ∈ l) :
    probeInputs v (l ++ [e]) = probeInputs v l := by
  ext z
  rw [mem_probeInputs, mem_probeInputs]
  constructor
  · rintro ⟨⟨a, ha⟩, hP⟩
    rw [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ⟨⟨a, ha⟩, hP⟩
    · exact ⟨h z rfl hP, hP⟩
  · rintro ⟨⟨a, ha⟩, hP⟩
    exact ⟨⟨a, List.mem_append_left _ ha⟩, hP⟩

/-- One more entry adds at most one probe input. -/
theorem probeInputs_append_card_le (v : Virt) (l : List Entry) (e : Entry) :
    (probeInputs v (l ++ [e])).card ≤ (probeInputs v l).card + 1 := by
  obtain ⟨a, x⟩ := e
  cases a with
  | hash y =>
      have hsub : probeInputs v (l ++ [⟨.hash y, x⟩]) ⊆ insert y (probeInputs v l) := by
        intro z hz
        rw [mem_probeInputs] at hz
        obtain ⟨⟨a, ha⟩, hP⟩ := hz
        rw [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | ha
        · exact Finset.mem_insert_of_mem (mem_probeInputs.2 ⟨⟨a, ha⟩, hP⟩)
        · have := congrArg (fun e : Entry => e.1) ha
          simp only [Act.hash.injEq] at this
          rw [this]
          exact Finset.mem_insert_self _ _
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  | _ =>
      rw [probeInputs_append_eq (fun y hy => by simp [Entry.hashIn] at hy)]
      exact Nat.le_succ _

/-! ## What the ghost updates touch -/

theorem encodingNext_frame (σ : HState) (key : Key) (x w : Encoding) :
    (encodingNext σ key x w).cache = σ.cache ∧ (encodingNext σ key x w).signed = σ.signed ∧
      (encodingNext σ key x w).views = σ.views ∧ (encodingNext σ key x w).skH = σ.skH ∧
      (encodingNext σ key x w).labH = σ.labH := by
  unfold encodingNext
  split_ifs
  · simp [HState.setBad]
  · split <;> (try split_ifs) <;> simp [HState.addMark, HState.setBad]
  · simp

/-- A hash query keeps the signed messages and the disclosures, and only adds held flags. -/
theorem ghostHash_frame (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput) :
    (ghostHash v s y ω ans).signed = s.ghost.signed ∧ (ghostHash v s y ω ans).views = s.ghost.views ∧
      s.ghost.skH ⊆ (ghostHash v s y ω ans).skH ∧ s.ghost.labH ⊆ (ghostHash v s y ω ans).labH ∧
      (s.ghost.skH ⊆ s.ghost.labH → (ghostHash v s y ω ans).skH ⊆ (ghostHash v s y ω ans).labH) := by
  unfold ghostHash
  split
  · exact ⟨rfl, rfl, subset_rfl, subset_rfl, id⟩
  all_goals dsimp only
  all_goals (repeat' split) <;>
    simp [HState.withProbe, HState.setBad, HState.setDepth, HState.useTicket, HState.addTicket, HState.addSkH,
      HState.addPre, HState.addLabH, HState.landDigest, HState.missDigest, encodingNext_frame,
      Finset.subset_insert]
  all_goals intro h
  all_goals first
    | exact Finset.insert_subset_insert _ h
    | exact h.trans (Finset.subset_insert _ _)

theorem ghostHash_cache_of_not_digest (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput)
    (h : ∀ m R, hashCase v y ≠ .digest m R) : (ghostHash v s y ω ans).cache = s.ghost.cache := by
  unfold ghostHash
  split
  · rfl
  all_goals dsimp only
  all_goals first
    | (exfalso; exact h _ _ (by assumption))
    | ((repeat' split) <;>
        simp [HState.withProbe, HState.setBad, HState.setDepth, HState.useTicket, HState.addTicket, HState.addSkH,
          HState.addPre, HState.addLabH, encodingNext_frame])

/-- A cached view after a hash query was cached before, or is the view of the answer of this digest query. -/
theorem ghostHash_cache_hit (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput)
    {m' : Message} {R' : Randomness} {w : View} (h : (ghostHash v s y ω ans).cache m' R' = .hit w) :
    s.ghost.cache m' R' = .hit w ∨ (hashCase v y = .digest m' R' ∧ viewOf ans = some w) := by
  by_cases hd : ∃ m R, hashCase v y = .digest m R
  · obtain ⟨m, R, hcase⟩ := hd
    rw [ghostHash, hcase] at h
    dsimp only at h
    by_cases hmR : (m', R') = (m, R)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmR
      refine Or.inr ⟨hcase, ?_⟩
      cases hv : viewOf ans with
      | none =>
          rw [hv] at h
          change (s.ghost.missDigest m' R').cache m' R' = _ at h
          rw [HState.missDigest_cache_self] at h
          cases h
      | some w0 =>
          rw [hv] at h
          change (s.ghost.landDigest m' R' w0).cache m' R' = _ at h
          rw [HState.landDigest_cache_self] at h
          cases h
          rfl
    · left
      cases hv : viewOf ans with
      | none =>
          rw [hv] at h
          change (s.ghost.missDigest m R).cache m' R' = _ at h
          rwa [HState.missDigest_cache_of_ne _ hmR] at h
      | some w0 =>
          rw [hv] at h
          change (s.ghost.landDigest m R w0).cache m' R' = _ at h
          rwa [HState.landDigest_cache_of_ne _ _ hmR] at h
  · push Not at hd
    left
    rwa [ghostHash_cache_of_not_digest v s y ω ans hd] at h

theorem ghostSign_frame (s : World) (m : Message) (ω : Sample) (R0 : Randomness) :
    (ghostSign s m ω R0).cache = s.ghost.cache ∧ (ghostSign s m ω R0).signed = insert m s.ghost.signed ∧
      s.ghost.views ≤ (ghostSign s m ω R0).views ∧ (ghostSign s m ω R0).skH = s.ghost.skH ∧
      (ghostSign s m ω R0).labH = s.ghost.labH := by
  unfold ghostSign
  dsimp only
  (repeat' split) <;> simp [HState.disclose, HState.markSigned, Multiset.le_cons_self]

/-- A probe site's query is one more probe. -/
theorem ghostHash_probes_of_probeSite (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput)
    (h : ProbeSite (hashCase v y)) : (ghostHash v s y ω ans).probes = s.ghost.probes + 1 := by
  rcases hashCase_cases v y with hcase | ⟨key, i, j, d, x, -, -, hcase⟩ | ⟨I, t, d, -, -, hcase⟩ |
      ⟨I, nd, t, a, b, hcase⟩ | ⟨m, R, hcase⟩ | ⟨key, x, hcase⟩ | ⟨-, -, -, -, -, hcase⟩
  · rw [hcase] at h; exact h.elim
  · exact ghostHash_probes_of_chain v s y ω ans hcase
  · rw [ghostHash, hcase]
    dsimp only
    (repeat' split) <;> simp [HState.withProbe, HState.setBad, HState.addSkH, HState.addPre]
  · rw [ghostHash, hcase]
    dsimp only
    (repeat' split) <;> simp [HState.withProbe, HState.setBad, HState.addLabH]
  · rw [hcase] at h; exact h.elim
  · rw [hcase] at h; exact h.elim
  · exact ghostHash_probes_of_structural v s y ω ans hcase

/-- A probe site is never free. -/
theorem classifyHash_ne_free_of_probeSite (v : Virt) (s : World) (y : HashInput) (h : ProbeSite (hashCase v y)) :
    classifyHash v s y ≠ .free := by
  intro hc
  cases hh : hashCase v y with
  | free => rw [hh] at h; exact h
  | chain key i j d x =>
      rw [classifyHash, hh] at hc
      dsimp only at hc
      split_ifs at hc
  | leaf I t d =>
      rw [classifyHash, hh] at hc
      dsimp only at hc
      split_ifs at hc
  | pair I nd t a b => rw [classifyHash, hh] at hc; cases hc
  | digest m R => rw [hh] at h; exact h
  | encoding key x => rw [hh] at h; exact h
  | structural => rw [classifyHash, hh] at hc; cases hc

/-! ## The sites of a query, with their parse facts -/

/-- The parse facts of the leaf, pair and digest sites. -/
theorem hashCase_spec (v : Virt) (y : HashInput) :
    (∀ I t d, hashCase v y = .leaf I t d →
      Short.IsShort y ∧ parse v.parameter candidateActive y = some (.fleaf I t.2.1 t.2.2, d) ∧
        instOpt I = some t.1) ∧
    (∀ I nd t a b, hashCase v y = .pair I nd t a b →
      Short.IsShort y ∧ parse v.parameter candidateActive y = none ∧ pairOf v y = some (I, t.2.1, nd, a, b) ∧
        instOpt I = some t.1 ∧ t.2.2 = pairLeft nd) ∧
    (∀ m R, hashCase v y = .digest m R → digestQ v y = some (m, R)) := by
  by_cases hs : Short.IsShort y
  swap
  · have h : hashCase v y = .free := by rw [hashCase, ite_eq_left hs]
    refine ⟨fun _ _ _ h' => ?_, fun _ _ _ _ _ h' => ?_, fun _ _ h' => ?_⟩ <;> rw [h] at h' <;> cases h'
  rcases hp : parse v.parameter candidateActive y with _ | ⟨addr, d⟩
  · rcases hq : pairOf v y with _ | ⟨I, κ, nd, a, b⟩
    · rcases hd : digestQ v y with _ | ⟨m, R⟩
      · rcases he : encQ v y with _ | ⟨key', payload⟩
        · have h' : hashCase v y =
              if TargetAssignment.parseFields v.parameter y = none then .free else .structural := by
            rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq, hd, he]
          refine ⟨fun _ _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ _ h => ?_⟩ <;> rw [h'] at h <;> split_ifs at h
        · have h' : hashCase v y = match v.prepared key' with
              | some (c, x) => if HonestEnc v key' c payload then .free else .encoding key' x
              | none => .free := by
            rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq, hd, he]
            rfl
          have hfe : hashCase v y = .free ∨ ∃ k x, hashCase v y = .encoding k x := by
            rw [h']
            rcases v.prepared key' with _ | ⟨c', x'⟩
            · exact Or.inl rfl
            · dsimp only
              split_ifs
              · exact Or.inl rfl
              · exact Or.inr ⟨_, _, rfl⟩
          refine ⟨fun _ _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ _ h => ?_⟩ <;>
            rcases hfe with hf | ⟨k, x, hf⟩ <;> rw [hf] at h <;> cases h
      · have h' : hashCase v y = .digest m R := by
          rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq, hd]
        refine ⟨fun _ _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ _ h => ?_⟩ <;> rw [h'] at h <;> cases h
        rfl
    · have h' : hashCase v y = match instOpt I with
          | some inst => .pair I nd (inst, κ, pairLeft nd) a b
          | none => .free := by
        rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq]
        rfl
      rcases hi : instOpt I with _ | inst
      · rw [hi] at h'
        refine ⟨fun _ _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ _ h => ?_⟩ <;> rw [h'] at h <;> cases h
      · rw [hi] at h'
        refine ⟨fun _ _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ _ h => ?_⟩ <;> rw [h'] at h <;> cases h
        exact ⟨hs, rfl, rfl, hi, rfl⟩
  · cases addr with
    | chain lay tree leaf i j =>
        have h' : hashCase v y = match v.word (lay, tree, leaf) with
            | some x => .chain (lay, tree, leaf) i j d x
            | none => .free := by
          rw [hashCase, ite_eq_right (not_not.2 hs), hp]
          rfl
        rcases hw : v.word (lay, tree, leaf) with _ | x'
        · rw [hw] at h'
          refine ⟨fun _ _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ _ h => ?_⟩ <;> rw [h'] at h <;> cases h
        · rw [hw] at h'
          refine ⟨fun _ _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ _ h => ?_⟩ <;> rw [h'] at h <;> cases h
    | fleaf I κ t =>
        have h' : hashCase v y = match instOpt I with
            | some inst => .leaf I (inst, κ, t) d
            | none => .free := by
          rw [hashCase, ite_eq_right (not_not.2 hs), hp]
          rfl
        rcases hi : instOpt I with _ | inst
        · rw [hi] at h'
          refine ⟨fun _ _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ _ h => ?_⟩ <;> rw [h'] at h <;> cases h
        · rw [hi] at h'
          refine ⟨fun _ _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ _ h => ?_⟩ <;> rw [h'] at h <;> cases h
          exact ⟨hs, rfl, hi⟩

theorem digestQ_spec {v : Virt} {y : HashInput} {m : Message} {R : Randomness} (h : digestQ v y = some (m, R)) :
    messageDigestInput v.parameter v.data.root m R = y := by
  unfold digestQ at h
  split_ifs at h with hex
  have hs := hex.choose_spec
  rw [Option.some.inj h] at hs
  exact hs

theorem pairOf_spec {v : Virt} {y : HashInput} {I : Index} {κ : FTree} {nd : PairIndex} {a b : Digest}
    (h : pairOf v y = some (I, κ, nd, a, b)) : pairInput v.parameter I κ nd a b = y := by
  unfold pairOf at h
  split_ifs at h with hex
  have hs := hex.choose_spec
  rw [Option.some.inj h] at hs
  exact hs

/-! ## The invariants of the states of positive weight -/

/-- The facts that hold at every state of positive weight at the sample `ω`. -/
structure FrontInv (ω : Sample) (s : World) : Prop where
  /-- Before key generation nothing is recorded. -/
  start : virtOf s.hist = none → s.hist = []
  /-- Every distinct probe input of the history was paid with one probe. -/
  count : ∀ v, virtOf s.hist = some v → ¬ v.Bad₀ → (probeInputs v s.hist).card ≤ s.ghost.probes
  /-- A cached view is the view of its digest's answer. -/
  cache : ∀ m R w, s.ghost.cache m R = .hit w →
    viewOf (ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)) = some w
  /-- A signed message was signed in the history. -/
  signed : ∀ m ∈ s.ghost.signed, (prevSign m s.hist).isSome
  /-- The ghosts of the trail lie below the current one. -/
  trail : ∀ g ∈ s.trail, g.views ≤ s.ghost.views ∧ g.skH ⊆ s.ghost.skH ∧ g.labH ⊆ s.ghost.labH
  /-- A held secret is a held label. -/
  held : s.ghost.skH ⊆ s.ghost.labH

theorem frontInv_init (ω : Sample) : FrontInv ω World.init where
  start _ := rfl
  count _ h := by simp [World.init, virtOf] at h
  cache _ _ _ h := by simp [World.init, HState.init] at h
  signed _ h := by simp [World.init, HState.init] at h
  trail _ h := by simp [World.init] at h
  held := by simp [World.init, HState.init]

/-- The ghost after a hash query: the same, or the hazard successor. -/
theorem ghostNext_hash_cases (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput) :
    ghostNext s (.hash y) ω ans = s.ghost ∨
    ∃ v, virtOf s.hist = some v ∧ ¬ (classifyCore s (.hash y)).Trivial ∧
      ghostNext s (.hash y) ω ans = ghostHash v s y ω ans := by
  by_cases ht : (classifyCore s (.hash y)).Trivial
  · exact Or.inl (ghostNext_of_trivial s (.hash y) ω ans ht)
  cases hv : virtOf s.hist with
  | none =>
      left
      unfold ghostNext
      rw [ite_eq_right ht]
      simp only [hv]
  | some v => exact Or.inr ⟨v, rfl, ht, ghostNext_hash s y v hv ht ω ans⟩

/-- The ghost after a signing query: the same, or the signature's successor. -/
theorem ghostNext_sign_cases (s : World) (m : Message) (ω : Sample) (r : Randomness × Option Signature) :
    ghostNext s (.sign m) ω r = s.ghost ∨
    (¬ (classifyCore s (.sign m)).Trivial ∧ ghostNext s (.sign m) ω r = ghostSign s m ω r.1) := by
  by_cases ht : (classifyCore s (.sign m)).Trivial
  · exact Or.inl (ghostNext_of_trivial s (.sign m) ω r ht)
  · refine Or.inr ⟨ht, ?_⟩
    unfold ghostNext
    rw [ite_eq_right ht]

theorem ghostNext_mono (s : World) (a : Act) (ω : Sample) (ans : a.Ans) :
    s.ghost.views ≤ (ghostNext s a ω ans).views ∧ s.ghost.skH ⊆ (ghostNext s a ω ans).skH ∧
      s.ghost.labH ⊆ (ghostNext s a ω ans).labH ∧
      (s.ghost.skH ⊆ s.ghost.labH → (ghostNext s a ω ans).skH ⊆ (ghostNext s a ω ans).labH) := by
  have hrefl : ∀ g : HState, g = s.ghost → s.ghost.views ≤ g.views ∧ s.ghost.skH ⊆ g.skH ∧
      s.ghost.labH ⊆ g.labH ∧ (s.ghost.skH ⊆ s.ghost.labH → g.skH ⊆ g.labH) := by
    rintro _ rfl; exact ⟨le_rfl, subset_rfl, subset_rfl, id⟩
  cases a with
  | hash y =>
      rcases ghostNext_hash_cases s y ω ans with h | ⟨v, -, -, h⟩
      · exact hrefl _ h
      · rw [h]
        obtain ⟨-, h1, h2, h3, h4⟩ := ghostHash_frame v s y ω ans
        exact ⟨h1.ge, h2, h3, h4⟩
  | sign m =>
      rcases ghostNext_sign_cases s m ω ans with h | ⟨-, h⟩
      · exact hrefl _ h
      · rw [h]
        obtain ⟨-, -, h1, h2, h3⟩ := ghostSign_frame s m ω ans.1
        rw [h2, h3]
        exact ⟨h1, subset_rfl, subset_rfl, id⟩
  | keygen => exact hrefl _ (ghostNext_of_trivial s _ ω ans (Or.inl rfl))
  | draw n => exact hrefl _ (ghostNext_of_trivial s _ ω ans (Or.inl rfl))
  | halt b => exact hrefl _ (ghostNext_of_trivial s _ ω ans (Or.inl rfl))

/-- The classification of a hash query at a state with key generation behind it. -/
theorem classifyCore_hash_eq (s : World) (y : HashInput) (v : Virt) (hv : virtOf s.hist = some v) :
    classifyCore s (.hash y) = if v.Bad₀ ∨ s.Asked y then .free else (classifyHash v s y).toStep := by
  simp only [classifyCore, hv]

theorem asked_iff_mem (s : World) (y : HashInput) : s.Asked y ↔ ∃ a, (⟨.hash y, a⟩ : Entry) ∈ s.hist := by
  constructor
  · rintro ⟨⟨act, a⟩, he, hy⟩
    simp only at hy
    subst hy
    exact ⟨a, he⟩
  · rintro ⟨a, he⟩
    exact ⟨_, he, rfl⟩

/-- **The invariants hold at every state of positive weight.** -/
theorem frontInv_of_weight {s : World} {ω : Sample} (hw : weight s ω ≠ 0) : FrontInv ω s := by
  refine weight_induction ω (FrontInv ω) (frontInv_init ω) ?_ s hw
  intro s a ans hws hI hL hA
  have hvirt : ∀ v, virtOf (s.hist ++ [⟨a, ans⟩]) = some v →
      virtOf s.hist = some v ∨ (s.hist = [] ∧ a = .keygen) := by
    intro v hv
    cases hv0 : virtOf s.hist with
    | some v' =>
        rw [virtOf_append_of_some _ hv0] at hv
        exact Or.inl hv
    | none =>
        have h0 := hI.start hv0
        rcases hL with hk | hk
        · exact Or.inr ⟨h0, hk⟩
        · rw [hv0] at hk; cases hk
  obtain ⟨hmv, hmsk, hmlab, hmheld⟩ := ghostNext_mono s a ω ans
  refine ⟨fun hv => ?_, fun v hv hb => ?_, fun m R w hc => ?_, fun m hm => ?_, fun g hg => ?_, hmheld hI.held⟩
  · -- start
    change virtOf (s.hist ++ [⟨a, ans⟩]) = none at hv
    exfalso
    cases hv0 : virtOf s.hist with
    | some v' => rw [virtOf_append_of_some _ hv0] at hv; cases hv
    | none =>
        rw [hI.start hv0] at hv
        rcases hL with rfl | hk
        · simp [virtOf] at hv
        · rw [hv0] at hk; cases hk
  · -- count
    change (probeInputs v (s.hist ++ [⟨a, ans⟩])).card ≤ (ghostNext s a ω ans).probes
    rcases hvirt v hv with hv0 | ⟨h0, rfl⟩
    · have hold := hI.count v hv0 hb
      have hge := ghostNext_probes_ge s a ω ans
      by_cases hnew : ∃ y, a = .hash y ∧ ProbeSite (hashCase v y) ∧ ¬ s.Asked y
      · obtain ⟨y, rfl, hP, hask⟩ := hnew
        have hnt : ¬ (classifyCore s (.hash y)).Trivial := by
          rw [classifyCore_hash_eq s y v hv0, ite_eq_right (by tauto)]
          have := classifyHash_ne_free_of_probeSite v s y hP
          cases hk : classifyHash v s y <;> simp_all [HashClass.toStep, StepClass.Trivial]
        have hg := ghostNext_hash s y v hv0 hnt ω ans
        rw [hg, ghostHash_probes_of_probeSite v s y ω ans hP]
        exact (probeInputs_append_card_le v s.hist _).trans (by omega)
      · rw [probeInputs_append_eq]
        · exact hold.trans hge
        · intro y hy hP
          obtain ⟨act, x⟩ := (⟨a, ans⟩ : Entry)
          cases a with
          | hash z =>
              simp only [Entry.hashIn, Option.some.injEq] at hy
              subst hy
              by_contra hn
              exact hnew ⟨_, rfl, hP, fun h => hn ((asked_iff_mem s _).1 h)⟩
          | _ => simp [Entry.hashIn] at hy
    · simp only [h0, List.nil_append]
      rw [show probeInputs v [⟨.keygen, ans⟩] = ∅ by
        ext z; simp [mem_probeInputs]]
      exact Nat.zero_le _
  · -- cache
    change (ghostNext s a ω ans).cache m R = _ at hc
    cases a with
    | hash y =>
        rcases ghostNext_hash_cases s y ω ans with h | ⟨v, hv, -, h⟩ <;> rw [h] at hc
        · exact hI.cache m R w hc
        · rcases ghostHash_cache_hit v s y ω ans hc with hc' | ⟨hd, hview⟩
          · exact hI.cache m R w hc'
          · have hans : ans = ω.answerFn y := by
              change PMF.pure (ω.answerFn y) ans ≠ 0 at hA
              exact (PMF.mem_support_pure_iff _ _).1 hA
            have hy := digestQ_spec ((hashCase_spec v y).2.2 m R hd)
            have hω := virt_eq_of_weight_ne_zero hv hws
            have hP : ω.parameter = v.parameter := by rw [← hω]; rfl
            have hD : ω.data = v.data := by rw [← hω]; rfl
            rw [hP, hD, hy, ← hans]
            exact hview
    | sign m' =>
        rcases ghostNext_sign_cases s m' ω ans with h | ⟨-, h⟩ <;> rw [h] at hc
        · exact hI.cache m R w hc
        · rw [(ghostSign_frame s m' ω _).1] at hc
          exact hI.cache m R w hc
    | keygen => rw [ghostNext_of_trivial s _ ω ans (Or.inl rfl)] at hc; exact hI.cache m R w hc
    | draw n => rw [ghostNext_of_trivial s _ ω ans (Or.inl rfl)] at hc; exact hI.cache m R w hc
    | halt b => rw [ghostNext_of_trivial s _ ω ans (Or.inl rfl)] at hc; exact hI.cache m R w hc
  · -- signed
    change m ∈ (ghostNext s a ω ans).signed at hm
    change (prevSign m (s.hist ++ [⟨a, ans⟩])).isSome
    have hsame : ∀ g : HState, g = s.ghost → m ∈ g.signed → (prevSign m (s.hist ++ [⟨a, ans⟩])).isSome := by
      rintro _ rfl hm
      exact prevSign_append_of_isSome _ (hI.signed m hm)
    cases a with
    | hash y =>
        rcases ghostNext_hash_cases s y ω ans with h | ⟨v, -, -, h⟩
        · exact hsame _ h hm
        · rw [h, (ghostHash_frame v s y ω ans).1] at hm
          exact prevSign_append_of_isSome _ (hI.signed m hm)
    | sign m' =>
        rcases ghostNext_sign_cases s m' ω ans with h | ⟨-, h⟩
        · exact hsame _ h hm
        · rw [h, (ghostSign_frame s m' ω _).2.1, Finset.mem_insert] at hm
          rcases hm with rfl | hm
          · exact prevSign_append_sign _ _ _
          · exact prevSign_append_of_isSome _ (hI.signed m hm)
    | keygen => exact hsame _ (ghostNext_of_trivial s _ ω ans (Or.inl rfl)) hm
    | draw n => exact hsame _ (ghostNext_of_trivial s _ ω ans (Or.inl rfl)) hm
    | halt b => exact hsame _ (ghostNext_of_trivial s _ ω ans (Or.inl rfl)) hm
  · -- trail
    change g ∈ s.trail ++ [s.ghost] at hg
    change g.views ≤ (ghostNext s a ω ans).views ∧ g.skH ⊆ (ghostNext s a ω ans).skH ∧
      g.labH ⊆ (ghostNext s a ω ans).labH
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · obtain ⟨h1, h2, h3⟩ := hI.trail g hg
      exact ⟨h1.trans hmv, h2.trans hmsk, h3.trans hmlab⟩
    · exact ⟨hmv, hmsk, hmlab⟩

/-! ## The swap of a FORS secret cell

The secret cell `fors I κ lf 0` of a FORS leaf is read by the oracle only at the leaf's own row inputs, each
testing its value against the cell (P1A L3.2(a)), and by the structural targets only through the leaf's canonical
input, which is a row input. -/

section SecretSwap

variable (I : Index) (κ : FTree) (lf : FLeaf)

theorem fors0_not_known : ¬ KnownCoordinate (.fors I κ lf 0) := fun h => h

theorem outputCoordinate_ne_fors0 (q : Address) : q.outputCoordinate ≠ .fors I κ lf 0 := by
  cases q <;> simp [Address.outputCoordinate]

theorem eq_fleaf_of_inputCoordinate {q : Address} (h : q.inputCoordinate = .fors I κ lf 0) :
    q = .fleaf I κ lf := by
  cases q with
  | chain => simp [Address.inputCoordinate] at h
  | fleaf I' κ' lf' =>
      simp only [Address.inputCoordinate, Coordinate.fors.injEq] at h
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      rfl

/-- The oracle after a swap of a FORS secret cell, at an input whose own test value is not swapped. -/
theorem Sample.answerFn_swapFors0 (ω : Sample) (y : HashInput) (u u' : Digest)
    (hz : ∀ z, parse ω.parameter candidateActive y = some (.fleaf I κ lf, z) → z ≠ u ∧ z ≠ u') :
    (ω.swapTable (.fors I κ lf 0) u u').answerFn y = ω.answerFn y := by
  refine Sample.answerFn_mapTable _ ω y (fun q hq => ⟨?_, fun _ => ?_⟩) (fun p hp => ?_)
  · by_cases hc : q.1.inputCoordinate = .fors I κ lf 0
    · obtain ⟨a, z⟩ := q
      have ha := eq_fleaf_of_inputCoordinate I κ lf hc
      simp only at ha hc
      subst ha
      rw [hc]
      exact Sample.swapTable_eq_iff_of_ne _ u u' ω (hz z hq).1 (hz z hq).2
    · exact Iff.of_eq (congrArg _ (Sample.swapTable_table_ne _ u u' ω hc))
  · exact Sample.swapTable_table_ne _ u u' ω (outputCoordinate_ne_fors0 I κ lf _)
  · obtain ⟨I', κ', nd, a, b, -, rfl⟩ := pairRow_some hp
    have h1 : (ω.swapTable (.fors I κ lf 0) u u').table (.fors I' κ' (pairLeft nd) 1) =
        ω.table (.fors I' κ' (pairLeft nd) 1) := Sample.swapTable_table_ne _ u u' ω (by simp)
    have h2 : (ω.swapTable (.fors I κ lf 0) u u').table (.fors I' κ' (pairRight nd) 1) =
        ω.table (.fors I' κ' (pairRight nd) 1) := Sample.swapTable_table_ne _ u u' ω (by simp)
    unfold HiddenRows.PairCanon
    exact Iff.of_eq (by rw [← h1, ← h2]; rfl)

/-- The canonical input of a FORS leaf is its row input at the secret cell's value. -/
theorem canonicalGraphInput_fleaf (K : HashOutput) (F : HiddenGraph.Table) (H : CoordinateHighs)
    (R : RemainingOutputs) (T : HiddenGraph.Table) :
    Graph.canonicalGraphInput (truncateHash K) (GraphCorrectness.materialOts (materialT K F H R T))
        (GraphCorrectness.materialFts (materialT K F H R T)) (.fleaf I κ lf)
        (Assembly.labelsOf (materialT K F H R T) (answersT F H R T)) =
      HiddenGraph.input (truncateHash K) (.fleaf I κ lf, T (.fors I κ lf 0)) := by
  have h := HiddenGraph.coordinates_input (truncateHash K) (GraphCorrectness.materialOts (materialT K F H R T))
    (GraphCorrectness.materialFts (materialT K F H R T))
    (Assembly.labelsOf (materialT K F H R T) (answersT F H R T)) (.fleaf I κ lf)
  refine h.symm.trans ?_
  have hc : Reduce.graphCoordinates (materialT K F H R T) (answersT F H R T) = tableExtending (knownOf F) T := by
    unfold materialT answersT
    rw [graphCoordinates_split, masked_mix]
  have hc' := congrFun hc (.fors I κ lf 0)
  unfold Reduce.graphCoordinates at hc'
  rw [tableExtending_unknown F T (fors0_not_known I κ lf)] at hc'
  change HiddenGraph.input _ (.fleaf I κ lf, HiddenGraph.coordinates _ _ _ (.fors I κ lf 0)) = _
  rw [hc']

/-- **The structural targets after a change of a FORS secret cell**, at an input that is no row input of the
leaf. -/
theorem targets_update_fors0 (K : HashOutput) (F : HiddenGraph.Table) (H : CoordinateHighs)
    (R : RemainingOutputs) (T : HiddenGraph.Table) (res : Concrete.OtsKey → Option (Counter × Encoding))
    (w : Digest) (y : HashInput) (hact : candidateActive (.fleaf I κ lf))
    (hy : ∀ z, y ≠ HiddenGraph.input (truncateHash K) (.fleaf I κ lf, z)) :
    TargetAssignment.targets (truncateHash K) (compTable K F H R (Function.update T (.fors I κ lf 0) w) res) y =
      TargetAssignment.targets (truncateHash K) (compTable K F H R T res) y := by
  unfold TargetAssignment.targets
  cases hf : TargetAssignment.parseFields (truncateHash K) y with
  | none => rfl
  | some fields =>
      dsimp only
      by_cases hpos : Graph.positionAt fields = some (.fleaf I κ lf)
      · have hfe := (Graph.positionAt_some_iff fields _).1 hpos
        subst hfe
        rw [compTable_active K F H R _ res (.fleaf I κ lf) hact, compTable_active K F H R _ res (.fleaf I κ lf) hact]
        dsimp only
        rw [canonicalGraphInput_fleaf, canonicalGraphInput_fleaf]
        rw [ite_eq_right (fun h => hy _ (Option.some.inj h).symm),
          ite_eq_right (fun h => hy _ (Option.some.inj h).symm)]
        unfold materialT answersT
        rw [mix_update_unknown F T (fors0_not_known I κ lf) w,
          labelsOf_update K H R _ _ w (by simp [coordinateCell])]
      · rw [compTable_update_eq K F H R T res (fors0_not_known I κ lf) w fields fun p hp => ⟨by
            simp [coordinateCell], fun hr => ?_⟩]
        refine hpos ?_
        rw [hp]
        cases p with
        | fleaf I' κ' lf' =>
            simp only [CanonReads, coordinateCell] at hr
            simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq,
              Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl, rfl⟩ := hr
            rfl
        | chain lay tree leaf chain step =>
            simp only [CanonReads] at hr
            split_ifs at hr <;> simp [coordinateCell] at hr
        | _ =>
            simp only [CanonReads] at hr
            obtain ⟨child, -, hch⟩ := hr
            simp [coordinateCell] at hch

/-- **The hazard successor of a hash query does not see the swap of a FORS secret cell** whose own row tests, if
any, are on a value outside the swapped pair. -/
theorem ghostHash_swapFors0 (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput) (u u' : Digest)
    (hP : ω.parameter = v.parameter) (hact : candidateActive (.fleaf I κ lf))
    (hz : ∀ z, parse v.parameter candidateActive y = some (.fleaf I κ lf, z) → z ≠ u ∧ z ≠ u') :
    ghostHash v s y (ω.swapTable (.fors I κ lf 0) u u') ans = ghostHash v s y ω ans := by
  have hne : ∀ {c : Coordinate}, c ≠ .fors I κ lf 0 →
      (ω.swapTable (.fors I κ lf 0) u u').table c = ω.table c :=
    fun h => Sample.swapTable_table_ne _ u u' ω h
  rcases hashCase_cases v y with hcase | ⟨key, i, j, d, x, -, -, hcase⟩ | ⟨I', t', d', -, hp, hcase⟩ |
      ⟨I', nd, t', a, b, hcase⟩ | ⟨m, R, hcase⟩ | ⟨key, x, hcase⟩ | ⟨hs, hp, -, -, -, hcase⟩
  · unfold ghostHash; rw [hcase]
  · unfold ghostHash
    rw [hcase]
    dsimp only
    rw [hne (by simp), hne (by simp)]
  · have hc : (d' = (ω.swapTable (.fors I κ lf 0) u u').table (.fors I' t'.2.1 t'.2.2 0)) =
        (d' = ω.table (.fors I' t'.2.1 t'.2.2 0)) := by
      by_cases heq : (Coordinate.fors I' t'.2.1 t'.2.2 0) = .fors I κ lf 0
      · simp only [Coordinate.fors.injEq] at heq
        obtain ⟨rfl, h2, h3, -⟩ := heq
        rw [h2, h3] at hp ⊢
        exact propext (Sample.swapTable_eq_iff_of_ne _ u u' ω (hz d' hp).1 (hz d' hp).2)
      · rw [hne heq]
    unfold ghostHash
    rw [hcase]
    dsimp only
    simp only [hc, hne (c := .fors I' t'.2.1 t'.2.2 1) (by simp)]
  · unfold ghostHash
    rw [hcase]
    dsimp only
    rw [hne (by simp), hne (by simp)]
    rfl
  · unfold ghostHash; rw [hcase]
  · unfold ghostHash; rw [hcase]
  · have hy : ∀ z, y ≠ HiddenGraph.input (truncateHash ω.keyOutput) (.fleaf I κ lf, z) := by
      rintro z rfl
      have h := (parse_some_iff (truncateHash ω.keyOutput) candidateActive _ (.fleaf I κ lf, z)).2 ⟨rfl, hact⟩
      change parse ω.parameter candidateActive _ = _ at h
      rw [hP, hp] at h
      cases h
    have ht : TargetAssignment.targets v.parameter (compTable (ω.swapTable (.fors I κ lf 0) u u').keyOutput
        (ω.swapTable (.fors I κ lf 0) u u').fixed (ω.swapTable (.fors I κ lf 0) u u').highs
        (ω.swapTable (.fors I κ lf 0) u u').remaining (ω.swapTable (.fors I κ lf 0) u u').table
        (ω.swapTable (.fors I κ lf 0) u u').prepared) y =
        TargetAssignment.targets v.parameter
          (compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared) y := by
      rw [show (ω.swapTable (.fors I κ lf 0) u u').prepared = ω.prepared from Sample.prepared_mapTable _ ω, ← hP]
      exact targets_update_fors0 I κ lf ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared _ y hact hy
    unfold ghostHash
    rw [hcase]
    dsimp only
    rw [ht]

end SecretSwap

/-! ## The signer and a FORS secret cell -/

/-- The digest of a signature attempt is the digest cut from its one call. -/
theorem eval_messageDigest (f : HashInput → HashOutput) (P : PublicParameter) (root : Digest) (m : Message)
    (R : Randomness) :
    evalWithAnswerFn f (Concrete.messageDigest P root m R : OracleComp HashSpec MessageDigest) =
      digestOfOutput (f (messageDigestInput P root m R)) := by
  have hev : evalWithAnswerFn f (Concrete.messageDigestCall P root m R : OracleComp HashSpec HashOutput) =
      f (messageDigestInput P root m R) := rfl
  simp only [Concrete.messageDigest, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Completeness.eval_sequenceFin,
    hev]
  have h1 := Concrete.digestValue_mod (fun _ : DigestCall => f (messageDigestInput P root m R))
  have h2 := Concrete.digestValue_lt (fun _ : DigestCall => f (messageDigestInput P root m R))
  rw [digestCalls_eq_one, Nat.mul_one] at h2
  rw [Nat.mod_eq_of_lt h2] at h1
  unfold truncateMessageDigest digestOfOutput
  rw [h1]

/-- The first landing of a scan is the only landing randomizer it visits. -/
theorem scanFirst_of_visited (lands : Randomness → Prop) [DecidablePred lands] :
    ∀ (n : ℕ) (R0 R : Randomness), Visited lands n R0 R → lands R → scanFirst lands n R0 = some R
  | 0, _, _, h, _ => h.elim
  | n + 1, R0, R, h, hl => by
      unfold scanFirst
      rcases h with rfl | ⟨hl0, h⟩
      · rw [ite_eq_left hl]
      · rw [ite_eq_right hl0, succRand_apply]
        exact scanFirst_of_visited lands n (R0 + 1) R h hl

theorem landed_of_instOpt {I : Index} {inst : Inst} (h : instOpt I = some inst) : Landed I := by
  unfold instOpt at h
  split_ifs at h with hl
  exact hl

theorem viewOf_of_blockIndex {h : HashOutput} {I : Index} {inst : Inst} (hb : Concrete.blockIndex h = I)
    (hi : instOpt I = some inst) : viewOf h = some (inst, Concrete.digestLeaves (digestOfOutput h)) := by
  unfold viewOf
  rw [hb, hi]
  rfl

/-- A signature discloses the view of its scan's first landing. -/
theorem ghostSign_discloses (s : World) (m : Message) (ω : Sample) (R0 R : Randomness) (w : View)
    (hcache : ∀ m R w, s.ghost.cache m R = .hit w →
      viewOf (ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)) = some w)
    (hscan : scanFirst (fun R => LandsOut (ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)))
      digestAttemptLimit R0 = some R)
    (hw : viewOf (ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)) = some w) :
    ∃ d ∈ (ghostSign s m ω R0).views, d.view = w := by
  unfold ghostSign
  dsimp only
  rw [hscan]
  dsimp only
  cases hc : s.ghost.cache m R with
  | hit w' =>
      have := hcache m R w' hc
      rw [hw] at this
      cases this
      exact ⟨_, Multiset.mem_cons_self _ _, rfl⟩
  | fresh =>
      dsimp only
      rw [hw]
      exact ⟨_, Multiset.mem_cons_self _ _, rfl⟩
  | miss =>
      dsimp only
      rw [hw]
      exact ⟨_, Multiset.mem_cons_self _ _, rfl⟩

/-- The honest signature reads a FORS secret cell only at a digest that opens the leaf. -/
theorem assembledReads_fors0 {f : HashInput → HashOutput} {P : PublicParameter} {data : GraphView.PublicData}
    {m : Message} {R : Randomness} {I : Index} {κ : FTree} {lf : FLeaf}
    (h : AssembledReads f P data m R (.fors I κ lf 0)) :
    Concrete.blockIndex (f (messageDigestInput P data.root m R)) = I ∧
      Concrete.digestLeaves (digestOfOutput (f (messageDigestInput P data.root m R))) κ = lf := by
  unfold AssembledReads at h
  rw [eval_messageDigest] at h
  rcases h with ⟨κ', h | h⟩ | ⟨found, -, lay, chain, h⟩
  · simp only [Coordinate.fors.injEq] at h
    obtain ⟨h1, h2, h3, -⟩ := h
    subst h2
    exact ⟨h1.symm, h3.symm⟩
  · simp at h
  · cases h

/-! ## The posterior weight under the swap of a FORS secret cell -/

/-- The facts of a state that the swap of the values `u`, `u'` of the secret cell of the leaf `lf` of tree `κ` of
instance `I` (kept instance `inst`) needs: the key is `v`, no recorded row query of the leaf tested `u` or `u'`,
and no ghost so far opened the leaf. -/
def SecretClear (v : Virt) (I : Index) (κ : FTree) (lf : FLeaf) (inst : Inst) (u u' : Digest) (s : World) : Prop :=
  (∀ v', virtOf s.hist = some v' → v' = v) ∧
  (∀ y a, (⟨.hash y, a⟩ : Entry) ∈ s.hist → ∀ z,
    parse v.parameter candidateActive y = some (.fleaf I κ lf, z) → z ≠ u ∧ z ≠ u') ∧
  (∀ g ∈ s.trail ++ [s.ghost], lf ∉ HState.openedIn g.views inst κ)

theorem secretClear_prev {v : Virt} {I : Index} {κ : FTree} {lf : FLeaf} {inst : Inst} {u u' : Digest}
    {s : World} {a : Act} {ans : a.Ans} {g : HState}
    (h : SecretClear v I κ lf inst u u' (World.next s a ans g)) : SecretClear v I κ lf inst u u' s := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun v' hv' => h1 v' (virtOf_append_of_some _ hv'), fun y a' he => h2 y a' (List.mem_append_left _ he),
    fun g' hg' => h3 g' (List.mem_append_left _ ?_)⟩
  exact hg'

/-- The obligation of `weight_swap` at a signing query: the signer reads the secret cell only at a digest that
opens the leaf, and the step's ghost does not open it. -/
theorem step_swapFors0_sign (v : Virt) (I : Index) (κ : FTree) (lf : FLeaf) (inst : Inst) (hbad0 : ¬ v.Bad₀)
    (hinst : instOpt I = some inst) (u u' : Digest) (s : World) (m : Message) (ans : Randomness × Option Signature)
    (ω : Sample) (hv : virtOf s.hist = some v) (hw : weight s ω ≠ 0)
    (hopen : lf ∉ HState.openedIn (ghostNext s (.sign m) ω ans).views inst κ) :
    ghostNext s (.sign m) (ω.swapTable (.fors I κ lf 0) u u') ans = ghostNext s (.sign m) ω ans ∧
      s.ansAt (ω.swapTable (.fors I κ lf 0) u u') (.sign m) ans = s.ansAt ω (.sign m) ans := by
  have hI := frontInv_of_weight hw
  refine ⟨?_, ?_⟩
  · unfold ghostNext
    split_ifs
    · rfl
    · exact ghostSign_mapTable _ s m ω ans.1
  · obtain ⟨R0, sig⟩ := ans
    dsimp only [World.ansAt]
    split
    · rfl
    · rename_i hps
      have hm : m ∉ s.ghost.signed := fun hm => by
        have h := hI.signed m hm
        rw [hps] at h
        cases h
      have hnt : ¬ (classifyCore s (.sign m)).Trivial := by
        simp only [classifyCore, hv]
        rw [ite_eq_right (fun h => by
          rcases h with h | h | h
          · exact hbad0 h
          · exact hm h
          · rw [hps] at h; cases h)]
        simp [StepClass.Trivial]
      have hg : ghostNext s (.sign m) ω (R0, sig) = ghostSign s m ω R0 := by
        unfold ghostNext
        rw [ite_eq_right hnt]
      rw [hg] at hopen
      have key : ∀ R, Visited (landsAt ω.answerFn ω.parameter ω.data m) digestAttemptLimit R0 R →
          GraphView.assembled ω.answerFn ω.parameter ω.data (tableSwapT (.fors I κ lf 0) u u' ω.table) m R =
            GraphView.assembled ω.answerFn ω.parameter ω.data ω.table m R := fun R hR =>
        assembled_table_congr _ _ _ _ _ m R fun c hc => by
          by_cases hc0 : c = .fors I κ lf 0
          · subst hc0
            exfalso
            obtain ⟨hbI, hleaf⟩ := assembledReads_fors0 hc
            have hland : landsAt ω.answerFn ω.parameter ω.data m R := by
              unfold landsAt
              rw [hbI]
              exact landed_of_instOpt hinst
            have hfun : landsAt ω.answerFn ω.parameter ω.data m =
                fun R => LandsOut (ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)) := rfl
            rw [hfun] at hR hland
            have hscan := scanFirst_of_visited
              (fun R => LandsOut (ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)))
              digestAttemptLimit R0 R hR hland
            obtain ⟨d, hd, hdv⟩ := ghostSign_discloses s m ω R0 R _ hI.cache hscan (viewOf_of_blockIndex hbI hinst)
            exact hopen ⟨d, hd, by rw [hdv], by rw [hdv]; exact hleaf⟩
          · exact Sample.swapTable_table_ne _ u u' ω hc0
      rw [show ω.swapTable (.fors I κ lf 0) u u' = ω.mapTable (tableSwapT (.fors I κ lf 0) u u') from rfl]
      exact Sample.signAns_mapTable (tableSwapT (.fors I κ lf 0) u u') ω m R0 sig key

/-- **The swap of two untested values of a FORS secret cell keeps the posterior weight** (P1A L3.2(a)): the
oracle reads the cell only at the leaf's row inputs, the hazard successors only through these tests and the leaf's
canonical input, and the signer only at a digest that opens the leaf. -/
theorem weight_swapFors0 (v : Virt) (I : Index) (κ : FTree) (lf : FLeaf) (inst : Inst) (hbad0 : ¬ v.Bad₀)
    (hinst : instOpt I = some inst) (hact : candidateActive (.fleaf I κ lf)) (u u' : Digest) (s : World)
    (hs : SecretClear v I κ lf inst u u' s) (hb : s.ghost.bad = false) (ω : Sample) :
    weight s (ω.swapTable (.fors I κ lf 0) u u') = weight s ω := by
  refine weight_swap _ (Sample.swapTable_involutive _ u u') (prior_swapTable (fors0_not_known I κ lf) u u')
    (SecretClear v I κ lf inst u u') (fun s a ans g h => secretClear_prev h) ?_ s hs hb ω
  intro s a ans ω hP _ hw _ hL hA
  have hI := frontInv_of_weight hw
  have hvirt : ∀ v', virtOf s.hist = some v' → v' = v := fun v' hv' => hP.1 v' (virtOf_append_of_some _ hv')
  cases a with
  | hash y =>
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 (hL.resolve_left (fun h => by cases h))
      obtain rfl := hvirt v' hv'
      have hω := virt_eq_of_weight_ne_zero hv' hw
      have hPar : ω.parameter = v'.parameter := by rw [← hω]; rfl
      have hz : ∀ z, parse v'.parameter candidateActive y = some (.fleaf I κ lf, z) → z ≠ u ∧ z ≠ u' :=
        hP.2.1 y ans (List.mem_append_right _ (List.mem_singleton_self _))
      refine ⟨?_, ?_⟩
      · by_cases ht : (classifyCore s (.hash y)).Trivial
        · rw [ghostNext_of_trivial s (.hash y) _ ans ht, ghostNext_of_trivial s (.hash y) _ ans ht]
        · refine (ghostNext_hash s y v' hv' ht _ ans).trans (Eq.trans ?_ (ghostNext_hash s y v' hv' ht ω ans).symm)
          exact ghostHash_swapFors0 I κ lf v' s y ω ans u u' hPar hact hz
      · change PMF.pure ((ω.swapTable _ u u').answerFn y) ans = PMF.pure (ω.answerFn y) ans
        rw [Sample.answerFn_swapFors0 I κ lf ω y u u' (by rw [hPar]; exact hz)]
  | sign m =>
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 (hL.resolve_left (fun h => by cases h))
      obtain rfl := hvirt v' hv'
      exact step_swapFors0_sign v' I κ lf inst hbad0 hinst u u' s m ans ω hv' hw
        (hP.2.2 _ (List.mem_append_right _ (List.mem_singleton_self _)))
  | keygen =>
      exact step_mapTable_of_not_hash _ s .keygen ans ω (fun y h => by cases h) (fun m h => by cases h)
  | draw n =>
      exact step_mapTable_of_not_hash _ s (.draw n) ans ω (fun y h => by cases h) (fun m h => by cases h)
  | halt b =>
      exact step_mapTable_of_not_hash _ s (.halt b) ans ω (fun y h => by cases h) (fun m h => by cases h)

/-! ## The class of a paid hash query -/

/-- A step of a paid hash class is a live, unasked hash query at a key without counter failure. -/
theorem classify_eq_hashClass {s : World} {a : Act} {c : HashClass} (hc : classify s a = c.toStep)
    (hnt : ¬ c.toStep.Trivial) :
    mass s ≠ 0 ∧ ∃ (y : HashInput) (v : Virt), a = .hash y ∧ s.Live (.hash y) ∧ virtOf s.hist = some v ∧
      ¬ v.Bad₀ ∧ ¬ s.Asked y ∧ (classifyHash v s y).toStep = c.toStep := by
  unfold classify at hc
  by_cases h : mass s = 0 ∨ ¬ s.Live a
  · rw [ite_eq_left h] at hc
    exact absurd (hc ▸ byCost_trivial a) hnt
  rw [ite_eq_right h] at hc
  push Not at h
  obtain ⟨h0, hL⟩ := h
  have htriv : ∀ c' : StepClass, c'.Trivial → classifyCore s a = c' → False := fun c' ht he =>
    hnt (by rw [← hc, he]; exact ht)
  cases a with
  | hash y =>
      cases hv : virtOf s.hist with
      | none => exact (htriv .free (Or.inr (Or.inl rfl)) (by simp only [classifyCore, hv])).elim
      | some v =>
          by_cases hbad : v.Bad₀ ∨ s.Asked y
          · exact (htriv .free (Or.inr (Or.inl rfl)) (by
              rw [classifyCore_hash_eq s y v hv]; exact ite_eq_left hbad)).elim
          · rw [classifyCore_hash_eq s y v hv, ite_eq_right hbad] at hc
            push Not at hbad
            exact ⟨h0, y, v, rfl, hL, rfl, hbad.1, hbad.2, hc⟩
  | sign m =>
      cases hv : virtOf s.hist with
      | none => exact (htriv .signRepeat (Or.inr (Or.inr rfl)) (by simp only [classifyCore, hv])).elim
      | some v =>
          by_cases hbad : v.Bad₀ ∨ m ∈ s.ghost.signed ∨ (prevSign m s.hist).isSome
          · exact (htriv .signRepeat (Or.inr (Or.inr rfl)) (by
              simp only [classifyCore, hv]; exact ite_eq_left hbad)).elim
          · have h' : classifyCore s (.sign m) = .sign m := by
              simp only [classifyCore, hv]; exact ite_eq_right hbad
            rw [h'] at hc
            cases c <;> cases hc
  | keygen => exact (htriv .noop (Or.inl rfl) rfl).elim
  | draw n => exact (htriv .noop (Or.inl rfl) rfl).elim
  | halt b => exact (htriv .noop (Or.inl rfl) rfl).elim

/-- An input that parses as a hidden row is short. -/
theorem isShort_of_parse {P : PublicParameter} {act : Address → Prop} {y : HashInput} {q : Address × Digest}
    (h : HiddenGraph.parse P act y = some q) : Short.IsShort y := by
  obtain ⟨rfl, -⟩ := (parse_some_iff P act y q).1 h
  obtain ⟨-, -, hc, -⟩ := Params.code
  have hl : (bytesLE hashBytes q.2).length = hashBytes := bytesLE_length hashBytes q.2
  simp only [Short.IsShort, Short.bound, HiddenGraph.input, tweakableHashInput_length', hl, hc]
  omega

/-- The site of a row input of a kept FORS leaf. -/
theorem hashCase_of_parse_fleaf {v : Virt} {y : HashInput} {I : Index} {κ : FTree} {lf : FLeaf} {d : Digest}
    {inst : Inst} (hp : parse v.parameter candidateActive y = some (.fleaf I κ lf, d)) (hi : instOpt I = some inst) :
    hashCase v y = .leaf I (inst, κ, lf) d := by
  have hs := isShort_of_parse hp
  have h : hashCase v y = match instOpt I with
      | some inst => .leaf I (inst, κ, lf) d
      | none => .free := by
    rw [hashCase, ite_eq_right (not_not.2 hs), hp]
    rfl
  rw [h, hi]

/-- The site and the state facts of a leaf probe: the leaf is neither opened nor held. -/
theorem classifyHash_leafProbe {v : Virt} {s : World} {y : HashInput} {t : LeafAt}
    (h : classifyHash v s y = .leafProbe t) :
    ∃ I d, parse v.parameter candidateActive y = some (.fleaf I t.2.1 t.2.2, d) ∧ instOpt I = some t.1 ∧
      hashCase v y = .leaf I t d ∧ t.2.2 ∉ HState.openedIn s.ghost.views t.1 t.2.1 ∧ t ∉ s.ghost.skH := by
  rcases hashCase_cases v y with hcase | ⟨key, i, j, d, x, -, -, hcase⟩ | ⟨I, t', d, -, hp, hcase⟩ |
      ⟨I, nd, t', a, b, hcase⟩ | ⟨m, R, hcase⟩ | ⟨key, x, hcase⟩ | ⟨-, -, -, -, -, hcase⟩
  · rw [classifyHash, hcase] at h; cases h
  · rw [classifyHash, hcase] at h
    dsimp only at h
    split_ifs at h
  · have hi := ((hashCase_spec v y).1 I t' d hcase).2.2
    rw [classifyHash, hcase] at h
    dsimp only at h
    split_ifs at h with hh
    cases h
    push Not at hh
    exact ⟨I, d, hp, hi, hcase, hh.1, hh.2⟩
  · rw [classifyHash, hcase] at h; cases h
  · rw [classifyHash, hcase] at h
    dsimp only at h
    split_ifs at h
  · rw [classifyHash, hcase] at h; cases h
  · rw [classifyHash, hcase] at h; cases h

/-! ## Posterior events -/

theorem exists_weight_ne_zero {s : World} (h0 : mass s ≠ 0) : ∃ ω, weight s ω ≠ 0 := by
  by_contra h
  push Not at h
  exact h0 (tsum_eq_zero_iff.2 h)

/-! ## The leaf row -/

/-- **FORS leaf row** (P1A L3.2, L3.6; Theorem 4.1 leaf row). A probe of the row of a kept leaf that is neither
opened nor held is a contact (`skH t`) with probability at most `a_p`: the secret cell is uniform on the values that
no recorded row query of the leaf tested, at most `p` of them (`weight_swapFors0`). Off contact the answer is an
unread outside cell, so the label is hit with probability `ν` given no contact. -/
theorem kernelRow_leafProbe_of (s : World) (a : Act) (t : LeafAt) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .leafProbe t) :
    KernelRow s.ghost (.leafProbe t) ((s.step a).map World.ghost) := by
  obtain ⟨h0, y, v, rfl, hL, hv, hbad0, hask, hcls'⟩ :=
    classify_eq_hashClass (c := .leafProbe t) hc (by simp [HashClass.toStep, StepClass.Trivial])
  have hcls : classifyHash v s y = .leafProbe t := by
    cases hk : classifyHash v s y <;> rw [hk] at hcls' <;> cases hcls'
    rfl
  obtain ⟨I, d, hpar, hinst, hcase, hnopen, hnsk⟩ := classifyHash_leafProbe hcls
  have hs : Short.IsShort y := isShort_of_parse hpar
  obtain ⟨hyin, hact⟩ := (parse_some_iff _ _ _ _).1 hpar
  have hnt : ¬ (classifyCore s (.hash y)).Trivial := by
    rw [classifyCore_hash_of_classify h0 hL hc]
    simp [StepClass.Trivial]
  rw [step_hash_map_ghost s y h0 hL]
  simp only [ghostNext_hash s y v hv hnt]
  have hbf : s.ghost.bad = false := by
    cases h : s.ghost.bad
    · rfl
    · exact absurd (Or.inl h) hb
  have hPv : ∀ ω, weight s ω ≠ 0 → ω.parameter = v.parameter := fun ω hw => by
    rw [← virt_eq_of_weight_ne_zero hv hw]; rfl
  have hG : ∀ ω, ghostHash v s y ω (ω.answerFn y) =
      if d = ω.table (.fors I t.2.1 t.2.2 0) then s.ghost.withProbe.addSkH t
      else if s.ghost.labIn s.ghost.views t.1 t.2.1 t.2.2 then
        (if truncateHash (ω.answerFn y) = ω.table (.fors I t.2.1 t.2.2 1) then s.ghost.withProbe.setBad
          else s.ghost.withProbe)
      else if truncateHash (ω.answerFn y) = ω.table (.fors I t.2.1 t.2.2 1) then s.ghost.withProbe.addPre t
      else s.ghost.withProbe := fun ω => by
    rw [ghostHash, hcase, hcls]
  have hneSk : ∀ σ' : HState, σ'.skH = s.ghost.skH → s.ghost.withProbe.addSkH t ≠ σ' := fun σ' h' h => by
    have h2 := congrArg HState.skH h
    rw [h'] at h2
    exact hnsk (by rw [← h2]; exact Finset.mem_insert_self t _)
  have hskH : ∀ ω, ghostHash v s y ω (ω.answerFn y) = s.ghost.withProbe.addSkH t ↔
      d = ω.table (.fors I t.2.1 t.2.2 0) := by
    intro ω
    rw [hG ω]
    constructor
    · intro h
      by_contra hc0
      rw [ite_eq_right hc0] at h
      split_ifs at h <;>
        exact hneSk _ (by simp [HState.withProbe, HState.setBad, HState.addPre]) h.symm
    · intro h
      rw [ite_eq_left h]
  -- the contact
  let Ex : Finset Digest := Finset.univ.filter fun z => ∃ y' a', (⟨.hash y', a'⟩ : Entry) ∈ s.hist ∧
      parse v.parameter candidateActive y' = some (.fleaf I t.2.1 t.2.2, z)
  obtain ⟨ω0, hw0⟩ := exists_weight_ne_zero h0
  have hI0 := frontInv_of_weight hw0
  have hEx : Ex.card ≤ s.ghost.probes := by
    refine le_trans ?_ (hI0.count v hv hbad0)
    refine Finset.card_le_card_of_injOn (fun z => HiddenGraph.input v.parameter (.fleaf I t.2.1 t.2.2, z))
      (fun z hz => ?_) (fun z _ z' _ hzz => ?_)
    · obtain ⟨y', a', he, hp'⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
      have hy' := ((parse_some_iff _ _ _ _).1 hp').1
      refine Finset.mem_coe.2 (mem_probeInputs.2 ⟨⟨a', by dsimp only; rw [← hy']; exact he⟩, ?_⟩)
      dsimp only
      rw [← hy', hashCase_of_parse_fleaf hp' hinst]
      exact trivial
    · have h1 := (parse_some_iff v.parameter candidateActive _ (.fleaf I t.2.1 t.2.2, z)).2 ⟨rfl, hact⟩
      have h2 := (parse_some_iff v.parameter candidateActive _ (.fleaf I t.2.1 t.2.2, z')).2 ⟨rfl, hact⟩
      simp only at hzz
      rw [hzz] at h1
      exact (Prod.mk.inj (Option.some.inj (h1.symm.trans h2))).2
  have hdEx : d ∉ Ex := by
    intro hd
    obtain ⟨y', a', he, hp'⟩ := (Finset.mem_filter.1 hd).2
    have hyy : y' = y := ((parse_some_iff _ _ _ _).1 hp').1.trans hyin.symm
    exact hask ⟨_, he, congrArg Act.hash hyy⟩
  have hA : ∀ u ∈ Finset.univ \ Ex, ∀ u' ∈ Finset.univ \ Ex, ∀ ω,
      weight s (ω.swapTable (.fors I t.2.1 t.2.2 0) u u') = weight s ω := by
    intro u hu u' hu' ω
    refine weight_swapFors0 v I t.2.1 t.2.2 t.1 hbad0 hinst hact u u' s
      ⟨fun v' hv' => ?_, fun y' a' he z hz => ⟨?_, ?_⟩, fun g hg => ?_⟩ hbf ω
    · rw [hv] at hv'
      exact (Option.some.inj hv').symm
    · rintro rfl
      exact (Finset.mem_sdiff.1 hu).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, y', a', he, hz⟩)
    · rintro rfl
      exact (Finset.mem_sdiff.1 hu').2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, y', a', he, hz⟩)
    · rw [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact fun h => hnopen (HState.openedIn_mono (hI0.trail g hg).1 _ _ h)
      · exact hnopen
  have hp1 : s.ghost.probes < 2 ^ 144 := by
    have : (2 : ℕ) ^ 143 < 2 ^ 144 := by norm_num
    omega
  have hmu : (s.post h0).map (fun ω => ghostHash v s y ω (ω.answerFn y)) (s.ghost.withProbe.addSkH t) ≤
      aPE s.ghost.probes := by
    rw [post_map_apply]
    exact (post_le_of_table_eq s h0 _ (.fors I t.2.1 t.2.2 0) (Finset.univ \ Ex) hA
      (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hdEx⟩) fun ω _ hE => ((hskH ω).1 hE).symm).trans
      (inv_card_compl_le_aPE Ex _ hp1 hEx)
  -- off contact
  have hoff : ∀ b, (∀ ω, weight s ω ≠ 0 → ghostHash v s y ω (ω.answerFn y) = b →
      ¬ d = ω.table (.fors I t.2.1 t.2.2 0) ∧
        truncateHash (ω.answerFn y) = ω.table (.fors I t.2.1 t.2.2 1)) →
      (s.post h0).map (fun ω => ghostHash v s y ω (ω.answerFn y)) b ≤
        (1 - (s.post h0).map (fun ω => ghostHash v s y ω (ω.answerFn y)) (s.ghost.withProbe.addSkH t)) * nuE := by
    intro b himp
    have h := post_outside_event_le s h0 (fun ω => ghostHash v s y ω (ω.answerFn y)) b
      (fun ω => ¬ d = ω.table (.fors I t.2.1 t.2.2 0)) ⟨y, hs⟩
      (fun _ _ _ _ => Iff.rfl) (fun ω => {ω.table (.fors I t.2.1 t.2.2 1)}) (fun _ _ _ _ => rfl) 1
      (fun _ => (Finset.card_singleton _).le) (fun ω hw hg => ?_)
    · rw [Nat.cast_one, one_mul, mul_comm] at h
      refine h.trans (le_of_eq (congrArg (· * nuE) ?_))
      rw [post_map_apply]
      refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top one_ne_top
        ((tsum_le_tsum fun ω => by split_ifs <;> simp).trans (PMF.tsum_coe (s.post h0)).le)) ?_
      rw [← tsum_add, ← PMF.tsum_coe (s.post h0)]
      refine tsum_congr fun ω => ?_
      by_cases hc0 : d = ω.table (.fors I t.2.1 t.2.2 0)
      · simp [hc0, (hskH ω).2 hc0]
      · simp [hc0, mt (hskH ω).1 hc0]
    · obtain ⟨hnc, hhit⟩ := himp ω hw hg
      refine ⟨hnc, outsideUnread_of s ω y hask (fun m R heq => ?_) (fun key payload heq => ?_), ?_⟩
      · have hp' := hpar
        rw [← heq, parse_digest_none] at hp'
        cases hp'
      · have hp' := hpar
        rw [← heq, parse_tweakable_none _ _ _ _ _ (fun address => by
          cases address <;> simp [Address.position, Position.domain]) (by trivial)] at hp'
        cases hp'
      · rw [Finset.mem_singleton, ← hhit,
          Sample.answerFn_of_parse_miss ω y (.fleaf I t.2.1 t.2.2) d (by rw [hPv ω hw]; exact hpar) hnc]
        unfold outsideAt
        rw [dite_eq_left hs]
  dsimp only [KernelRow]
  rw [ite_eq_right hnopen]
  by_cases hlab : s.ghost.labIn s.ghost.views t.1 t.2.1 t.2.2
  · rw [ite_eq_left hlab]
    refine ⟨fun b hb' => ?_, hmu, hoff _ fun ω _ hg => ?_⟩
    · rw [PMF.support_map] at hb'
      obtain ⟨ω, -, rfl⟩ := hb'
      dsimp only
      rw [hG ω]
      split_ifs <;> simp
    · rw [hG ω] at hg
      by_cases hc0 : d = ω.table (.fors I t.2.1 t.2.2 0)
      · rw [ite_eq_left hc0] at hg
        exact (hneSk _ (by simp [HState.withProbe, HState.setBad]) hg).elim
      · rw [ite_eq_right hc0, ite_eq_left hlab] at hg
        refine ⟨hc0, by_contra fun hh => ?_⟩
        rw [ite_eq_right hh] at hg
        have h2 := congrArg HState.bad hg
        simp [HState.withProbe, HState.setBad, hbf] at h2
  · rw [ite_eq_right hlab]
    refine ⟨fun b hb' => ?_, hmu, hoff _ fun ω _ hg => ?_⟩
    · rw [PMF.support_map] at hb'
      obtain ⟨ω, -, rfl⟩ := hb'
      dsimp only
      rw [hG ω]
      split_ifs <;> simp
    · rw [hG ω] at hg
      by_cases hc0 : d = ω.table (.fors I t.2.1 t.2.2 0)
      · rw [ite_eq_left hc0] at hg
        exact (hneSk _ (by simp [HState.withProbe, HState.addPre]) hg).elim
      · rw [ite_eq_right hc0, ite_eq_right hlab] at hg
        refine ⟨hc0, by_contra fun hh => ?_⟩
        rw [ite_eq_right hh] at hg
        have h2 := congrArg (fun σ' : HState => t ∈ σ'.labH) hg
        simp only [HState.withProbe, HState.addPre, Finset.mem_insert, true_or, eq_iff_iff, iff_true] at h2
        exact hlab (Or.inr (Or.inr h2))

end leanSphincs.V2
