module

public import Proof.V2.Front.H5.Fors

@[expose] public section

/-!
# H5, the digest of a forgery (P1A Theorem 5.1, step 6, Erratum 1; REVIEW-H5 §1.5)

The verifier's digest input `(m, R)` of a forgery with a landed index is classified at its first query:

- **Signed and scanned** (`classifyHash`'s free digest case): `m` was signed and its scan visited `R`. The scan stops
  at its first landing (`scanFirst_of_lands`) and `R` lands, so the signature's randomizer is `R`: the SUF case.
- **Cached** (`DigestInv`, item 3): a cached `(m, R)` was asked, against the first query.
- **Fresh**: the digest lands (`viewOf_digest`), so `landDigest` adds the pending element `e = (real m R, view)`.
  Pending elements are never removed (`PMono`). The shield of `e` is a disclosure tagged `sel e`, made only by a
  signature on `m` whose scan stops at `R` (`DigestInv`, item 2): the SUF case again. Otherwise `views_e = views`.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge Concrete

attribute [local instance] Classical.propDecidable

namespace H5

/-! ## The digest site -/

/-- The verifier's digest input of a message and randomizer under a sample part. -/
noncomputable def digestInput (v : Virt) (m : Message) (R : Randomness) : HashInput :=
  messageDigestInput v.parameter v.data.root m R

/-- A message-digest input is a digest site (`hashCase`'s digest branch). -/
theorem hashCase_digest (v : Virt) (m : Message) (R : Randomness) : hashCase v (digestInput v m R) = .digest m R := by
  have hs : Short.IsShort (digestInput v m R) := by
    have := Short.bound_ge; have := hashBytes_eq
    simp only [digestInput, Short.IsShort, messageDigestInput_length']
    omega
  have hp : HiddenGraph.parse v.parameter candidateActive (digestInput v m R) = none := by
    rcases hq : HiddenGraph.parse v.parameter candidateActive (digestInput v m R) with _ | q
    · rfl
    · obtain ⟨h, -⟩ := (parse_some_iff _ _ _ _).1 hq
      have hl : (bytesLE hashBytes q.2).length = hashBytes := bytesLE_length hashBytes q.2
      exact absurd h (messageDigestInput_ne_tweakable _ _ _ _ _ _ _ (by omega))
  have hq : V2.pairOf v (digestInput v m R) = none := by
    unfold V2.pairOf
    refine dite_eq_right_of_eq_false (eq_false fun ⟨x, hx⟩ => messageDigestInput_ne_tweakable _ _ _ _ _ _ _ ?_ hx.symm)
    have h1 : (bytesLE hashBytes x.2.2.2.1).length = hashBytes := bytesLE_length hashBytes _
    have h2 : (bytesLE hashBytes x.2.2.2.2).length = hashBytes := bytesLE_length hashBytes _
    simp only [List.length_append, h1, h2]
    omega
  have hd : digestQ v (digestInput v m R) = some (m, R) := by
    have hex : ∃ x : Message × Randomness, messageDigestInput v.parameter v.data.root x.1 x.2 = digestInput v m R :=
      ⟨(m, R), rfl⟩
    unfold digestQ
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    obtain ⟨-, -, h1, h2⟩ := messageDigestInput_injective hex.choose_spec
    exact Prod.ext h1 h2
  generalize digestInput v m R = y at *
  unfold hashCase
  simp only [hs, not_true_eq_false, ↓reduceIte]
  generalize HiddenGraph.parse v.parameter candidateActive y = pp at hp ⊢
  subst hp
  generalize V2.pairOf v y = po at hq ⊢
  subst hq
  generalize digestQ v y = dq at hd ⊢
  subst hd
  rfl

/-- A digest site is read from a message-digest input. -/
theorem digestInput_of_hashCase {v : Virt} {y : HashInput} {m : Message} {R : Randomness}
    (h : hashCase v y = .digest m R) : y = digestInput v m R := by
  have hd : digestQ v y = some (m, R) := by
    unfold hashCase at h
    by_cases hs : Short.IsShort y
    swap
    · simp only [hs, not_false_eq_true, ↓reduceIte, reduceCtorEq] at h
    simp only [hs, not_true_eq_false, ↓reduceIte] at h
    generalize HiddenGraph.parse v.parameter candidateActive y = pp at h
    generalize V2.pairOf v y = po at h
    generalize digestQ v y = dq at h ⊢
    generalize encQ v y = eq at h
    generalize v.prepared = pr at h
    generalize HonestEnc v = P at h
    generalize TargetAssignment.parseFields v.parameter y = pf at h
    generalize instOpt = io at h
    generalize v.word = wd at h
    rcases pp with _ | ⟨⟨lay, tree, leaf, i', j'⟩ | ⟨I, κ, t⟩, d'⟩
    · rcases po with _ | ⟨I, κ, nd, a, b⟩
      · rcases dq with _ | ⟨m', R'⟩
        · rcases eq with _ | ⟨key, payload⟩
          · dsimp only at h
            rw [ite_eq_iff] at h
            rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
          · dsimp only at h
            generalize pr key = q at h
            rcases q with _ | ⟨c, x'⟩
            · cases h
            · dsimp only at h
              rw [ite_eq_iff] at h
              rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
        · dsimp only at h
          cases h
          rfl
      · dsimp only at h
        generalize io I = q at h
        rcases q with _ | inst <;> cases h
    · dsimp only at h
      generalize wd (lay, tree, leaf) = q at h
      rcases q with _ | x' <;> cases h
    · dsimp only at h
      generalize io I = q at h
      rcases q with _ | inst <;> cases h
  unfold digestQ at hd
  split at hd
  · rename_i hex
    have hc := hex.choose_spec
    rw [Option.some.inj hd] at hc
    exact hc.symm
  · cases hd

/-! ## The verifier's digest -/

/-- The verifier's digest is the truncated output of its digest input. -/
theorem vDigest_eq (ω : Sample) (F : SignedMessage) :
    vDigest ω F = digestOfOutput (ω.answerFn (digestInput ω.virt F.message F.signature.randomness)) := by
  have he : vDigest ω F = truncateMessageDigest fun _ => ω.answerFn (digestInput ω.virt F.message
      F.signature.randomness) := by
    simp only [vDigest, verificationDigest, messageDigest, evalWithAnswerFn_bind, Completeness.eval_sequenceFin,
      evalWithAnswerFn_pure]
    rfl
  rw [he]
  apply BitVec.eq_of_toNat_eq
  simp only [truncateMessageDigest, digestOfOutput, BitVec.toNat_ofNat]
  have hle : messageDigestBits ≤ hashOutputBits := by
    have := messageDigestBits_le; rw [digestCalls_eq_one, mul_one] at this; exact this
  have hdvd : 2 ^ messageDigestBits ∣ 2 ^ hashOutputBits := Nat.pow_dvd_pow 2 hle
  rw [← Nat.mod_mod_of_dvd _ hdvd, digestValue_mod]

/-- The verifier's index is the block index of its digest output. -/
theorem vIndex_eq (ω : Sample) (F : SignedMessage) :
    vIndex ω F = blockIndex (ω.answerFn (digestInput ω.virt F.message F.signature.randomness)) := by
  change digestIndex (vDigest ω F) = _
  rw [vDigest_eq]
  rfl

/-- The kept view of the forgery's landed digest output. -/
theorem viewOf_digest (ω : Sample) (F : SignedMessage) (hl : Landed (vIndex ω F)) :
    viewOf (ω.answerFn (digestInput ω.virt F.message F.signature.randomness)) =
      some (instOf (vIndex ω F) hl, digestLeaves (vDigest ω F)) := by
  have hl' := hl
  rw [vIndex_eq] at hl'
  simp only [viewOf, instOpt_of_landed hl', Option.map_some, Option.some.injEq, Prod.mk.injEq]
  refine ⟨?_, by rw [vDigest_eq]⟩
  simp only [instOf, vIndex_eq]

/-- The verifier queries its digest input. -/
theorem digestInput_mem (ω : Sample) (F : SignedMessage) :
    digestInput ω.virt F.message F.signature.randomness ∈ queriedInputs (impl ω) (verifyRun ω F) :=
  digestInputs_mem (impl ω) ω.virt.pk F.message F.signature firstCall

/-! ## The ghost's digest bookkeeping -/

theorem encodingNext_cache (σ : HState) (key : Key) (x w : Encoding) : (encodingNext σ key x w).cache = σ.cache := by
  unfold encodingNext
  split_ifs
  · rfl
  · split
    · rfl
    · split_ifs <;> rfl
  · rfl

theorem encodingNext_views (σ : HState) (key : Key) (x w : Encoding) : (encodingNext σ key x w).views = σ.views := by
  unfold encodingNext
  split_ifs
  · rfl
  · split
    · rfl
    · split_ifs <;> rfl
  · rfl

theorem encodingNext_pending (σ : HState) (key : Key) (x w : Encoding) :
    (encodingNext σ key x w).pending = σ.pending := by
  unfold encodingNext
  split_ifs
  · rfl
  · split
    · rfl
    · split_ifs <;> rfl
  · rfl

/-- A hash step changes no disclosure. -/
theorem ghostHash_views (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput) :
    (ghostHash v s y ω ans).views = s.ghost.views := by
  unfold ghostHash
  dsimp only
  repeat' split
  all_goals first
    | exact encodingNext_views _ _ _ _
    | rfl

/-- A hash step removes no pending element. -/
theorem ghostHash_pending (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput) :
    s.ghost.pending ≤ (ghostHash v s y ω ans).pending := by
  unfold ghostHash
  dsimp only
  repeat' split
  all_goals first
    | exact (encodingNext_pending _ _ _ _).ge
    | exact le_rfl
    | exact Multiset.le_cons_self _ _

/-- A hash step changes the cache only at its own digest site. -/
theorem ghostHash_cache (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput) (m : Message)
    (R : Randomness) : (ghostHash v s y ω ans).cache m R = s.ghost.cache m R ∨ hashCase v y = .digest m R := by
  by_cases hd : hashCase v y = .digest m R
  · exact Or.inr hd
  left
  unfold ghostHash
  dsimp only
  split
  case h_5 m' R' hc =>
    have hne : (m, R) ≠ (m', R') := fun h => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hd hc
    split
    · exact HState.landDigest_cache_of_ne _ _ hne
    · exact HState.missDigest_cache_of_ne _ hne
  all_goals
    repeat' split
    all_goals first
      | rw [encodingNext_cache]
      | rfl

theorem ghostSign_cache (s : World) (m : Message) (ω : Sample) (R0 : Randomness) :
    (ghostSign s m ω R0).cache = s.ghost.cache := by
  unfold ghostSign
  dsimp only
  repeat' split
  all_goals rfl

theorem ghostSign_pending (s : World) (m : Message) (ω : Sample) (R0 : Randomness) :
    (ghostSign s m ω R0).pending = s.ghost.pending := by
  unfold ghostSign
  dsimp only
  repeat' split
  all_goals rfl

/-- A signature on `m` from `R0` adds at most one disclosure: a uniform one, or the selection of `(m, R)` at the
scan's stop `R`. -/
theorem ghostSign_views (s : World) (m : Message) (ω : Sample) (R0 : Randomness) {d : Disclosure}
    (hd : d ∈ (ghostSign s m ω R0).views) :
    d ∈ s.ghost.views ∨ d.tag = .uniform ∨
      ∃ R w, scanFirst (fun R => LandsOut (digestOut ω m R)) digestAttemptLimit R0 = some R ∧
        d = ⟨w, .sel ⟨.real m R, w⟩⟩ := by
  unfold ghostSign at hd
  dsimp only at hd
  split at hd
  · exact Or.inl hd
  rename_i R hR
  split at hd
  · rename_i w _
    simp only [HState.markSigned, HState.disclose, Multiset.mem_cons] at hd
    rcases hd with rfl | hd
    · exact Or.inr (Or.inr ⟨R, w, hR, rfl⟩)
    · exact Or.inl hd
  · split at hd
    · simp only [HState.markSigned, HState.disclose, Multiset.mem_cons] at hd
      rcases hd with rfl | hd
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hd
    · exact Or.inl hd

/-- No step removes a pending element. -/
theorem ghostNext_pending (t : World) (a : Act) (ω : Sample) (ans : a.Ans) :
    t.ghost.pending ≤ (ghostNext t a ω ans).pending := by
  unfold ghostNext
  split_ifs
  · exact le_rfl
  · cases a with
    | hash y =>
        dsimp only
        split
        · exact ghostHash_pending _ _ _ _ _
        · exact le_rfl
    | sign m => exact (ghostSign_pending _ _ _ _).ge
    | _ => exact le_rfl

theorem runFrom_pending (ω : Sample) :
    ∀ (s : World) (l : List Entry), s.ghost.pending ≤ (runFrom ω s l).1.ghost.pending
  | _, [] => le_rfl
  | s, e :: l => (ghostNext_pending s e.1 ω e.2).trans (runFrom_pending ω (s.extend e.1 ω e.2) l)

/-- The pending elements after a first query stay pending in the final ghost. -/
theorem FirstAsk.pending_final {ω : Sample} {s : World} {y : HashInput} {t : World} (h : FirstAsk ω s y t)
    (hs : V2.replay ω s.hist = s) : (t.extend (.hash y) ω (ω.answerFn y)).ghost.pending ≤ s.ghost.pending := by
  obtain ⟨l, hl⟩ := h.pre
  have e := replay_append h.replay (⟨.hash y, ω.answerFn y⟩ :: l)
  rw [← hl, hs] at e
  rw [e]
  exact runFrom_pending ω _ l

/-! ## The signer's scan (P1A §3.7; `signAt_eq_scan`) -/

/-- A scan that reaches a landing within its budget stops at a landing no later. -/
theorem scanFirst_of_lands {lands : Randomness → Prop} [DecidablePred lands] :
    ∀ (A i : ℕ) (R0 : Randomness), i < A → lands (succRand^[i] R0) →
      ∃ j ≤ i, scanFirst lands A R0 = some (succRand^[j] R0)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | A + 1, i, R0, hi, hl => by
      rw [scanFirst]
      by_cases h0 : lands R0
      · exact ⟨0, Nat.zero_le _, by simp only [h0, ↓reduceIte, Function.iterate_zero, id]⟩
      · simp only [h0, ↓reduceIte]
        cases i with
        | zero => exact absurd hl h0
        | succ i =>
            rw [Function.iterate_succ_apply] at hl
            obtain ⟨j, hj, h⟩ := scanFirst_of_lands A i (succRand R0) (by omega) hl
            exact ⟨j + 1, by omega, by rw [h, Function.iterate_succ_apply]⟩

/-- The honest signature at a randomizer carries it. -/
theorem assembled_randomness {f : QueryImpl HashSpec Id} {P : PublicParameter} {data : GraphView.PublicData}
    {table : HiddenGraph.Table} {m : Message} {R : Randomness} {σ : Signature}
    (h : GraphView.assembled f P data table m R = some σ) : σ.randomness = R := by
  unfold GraphView.assembled at h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

/-- The signer's answer on `m` from the start `R0` at the sample (`signAt_eq_scan`). -/
noncomputable def scanSig (ω : Sample) (m : Message) (R0 : Randomness) : Option Signature :=
  (scanFirst (fun R => LandsOut (digestOut ω m R)) digestAttemptLimit R0).bind
    fun R => GraphView.assembled (impl ω) ω.parameter ω.data ω.table m R

/-- A signature whose scan visited a landing `R` is a signature with randomizer `R` (the scan stops at its first
landing, and the honest signature exists without `Bad₀`, `assembled_isSome`). -/
theorem sign_stop (ω : Sample) (hω : ¬ ω.virt.Bad₀) {m : Message} {R0 R : Randomness} {sig : Option Signature}
    (hsig : sig = scanSig ω m R0) (hscan : InScan R0 (sig.map Signature.randomness) R)
    (hl : LandsOut (digestOut ω m R)) : ∃ σl, sig = some σl ∧ σl.randomness = R := by
  obtain ⟨i, hi, hiR, hbefore⟩ := hscan
  subst hiR
  obtain ⟨j, hj, hs⟩ := scanFirst_of_lands (lands := fun R => LandsOut (digestOut ω m R)) _ i R0 hi hl
  rw [scanSig, hs, Option.bind_some] at hsig
  obtain ⟨σl, hσ⟩ := Option.isSome_iff_exists.1 (assembled_isSome ω hω m (succRand^[j] R0))
  rw [hσ] at hsig
  subst hsig
  have hr := assembled_randomness hσ
  refine ⟨σl, rfl, ?_⟩
  rcases Nat.lt_or_ge j i with hlt | hge
  · exact absurd (by rw [Option.map_some, hr]) (hbefore j hlt)
  · rw [hr, show j = i by omega]

theorem prevSign_mem {m : Message} {r : Randomness × Option Signature} :
    ∀ {l : List Entry}, prevSign m l = some r → (⟨.sign m, r⟩ : Entry) ∈ l
  | [], h => by simp [prevSign] at h
  | ⟨a, r'⟩ :: rest, h => by
      cases a with
      | sign m' =>
          simp only [prevSign] at h
          split_ifs at h with hm
          · subst hm
            cases h
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (prevSign_mem h)
      | _ => exact List.mem_cons_of_mem _ (prevSign_mem (by simpa [prevSign] using h))

/-! ## The digest invariant -/

/-- The digest invariant along a path: every signing answer is the scan's signature (`signAt_eq_scan`); a
disclosure tagged with a real `(m, R)` comes from a signature on `m` whose scan stops at `R` (`ghostSign`); a cached
`(m, R)` was asked (`ghostHash`'s digest branch). -/
def DigestInv (ω : Sample) (s : World) : Prop :=
  (∀ m R0 sig, (⟨.sign m, (R0, sig)⟩ : Entry) ∈ s.hist → sig = scanSig ω m R0) ∧
  (∀ m R w, (⟨w, .sel ⟨.real m R, w⟩⟩ : Disclosure) ∈ s.ghost.views →
    ∃ R0 sig, (⟨.sign m, (R0, sig)⟩ : Entry) ∈ s.hist ∧
      scanFirst (fun R => LandsOut (digestOut ω m R)) digestAttemptLimit R0 = some R) ∧
  (∀ m R, s.ghost.cache m R ≠ .fresh → ∃ v, virtOf s.hist = some v ∧ s.Asked (digestInput v m R))

theorem digestInv_init (ω : Sample) : DigestInv ω World.init :=
  ⟨fun _ _ _ h => by simp [World.init] at h, fun _ _ _ h => by simp [World.init, HState.init] at h,
    fun _ _ h => absurd rfl h⟩

theorem DigestInv.extend {ω : Sample} {t : World} (hI : DigestInv ω t) {a : Act} {ans : a.Ans}
    (hans : ans ∈ (t.ansAt ω a).support) : DigestInv ω (t.extend a ω ans) := by
  obtain ⟨h1, h2, h3⟩ := hI
  have hh : (t.extend a ω ans).hist = t.hist ++ [⟨a, ans⟩] := rfl
  have hsub : ∀ e ∈ t.hist, e ∈ (t.extend a ω ans).hist := fun e he => by
    rw [hh]; exact List.mem_append_left _ he
  have hnew : (⟨a, ans⟩ : Entry) ∈ (t.extend a ω ans).hist := by
    rw [hh]; exact List.mem_append_right _ (List.mem_singleton_self _)
  refine ⟨?_, ?_, ?_⟩
  · intro m R0 sig hm
    rw [hh, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact h1 m R0 sig hm
    · cases hm
      simp only [World.ansAt] at hans
      split at hans
      · rename_i r hr
        have hr' : (R0, sig) = r := (PMF.mem_support_pure_iff _ _).1 hans
        rw [← hr'] at hr
        exact h1 m R0 sig (prevSign_mem hr)
      · have hans' : (R0, sig) ∈ ((unif Randomness).bind fun R0 => (ω.signAt m R0).map fun s => (R0, s)).support :=
          hans
        rw [PMF.mem_support_bind_iff] at hans'
        obtain ⟨R0', -, hm'⟩ := hans'
        rw [PMF.support_map, signAt_eq_scan, PMF.support_pure, Set.image_singleton, Set.mem_singleton_iff] at hm'
        cases hm'
        rfl
  · intro m R w hd
    have old : (⟨w, .sel ⟨.real m R, w⟩⟩ : Disclosure) ∈ t.ghost.views → ∃ R0 sig,
        (⟨.sign m, (R0, sig)⟩ : Entry) ∈ (t.extend a ω ans).hist ∧
          scanFirst (fun R => LandsOut (digestOut ω m R)) digestAttemptLimit R0 = some R := fun hd => by
      obtain ⟨R0, sig, hm, hs⟩ := h2 m R w hd
      exact ⟨R0, sig, hsub _ hm, hs⟩
    change _ ∈ (ghostNext t a ω ans).views at hd
    unfold ghostNext at hd
    split_ifs at hd
    · exact old hd
    · cases a with
      | hash y =>
          dsimp only at hd
          split at hd
          · erw [ghostHash_views] at hd
            exact old hd
          · exact old hd
      | sign m' =>
          rcases ghostSign_views t m' ω ans.1 hd with hd | hd | ⟨R', w', hs, he⟩
          · exact old hd
          · cases hd
          · simp only [Disclosure.mk.injEq, Tag.sel.injEq, PendingElt.mk.injEq, PendingId.real.injEq] at he
            obtain ⟨-, ⟨rfl, rfl⟩, -⟩ := he
            exact ⟨ans.1, ans.2, hnew, hs⟩
      | _ => exact old hd
  · intro m R hc
    have old : t.ghost.cache m R ≠ .fresh → ∃ v, virtOf (t.extend a ω ans).hist = some v ∧
        (t.extend a ω ans).Asked (digestInput v m R) := fun hc => by
      obtain ⟨v, hv, e, he, hA⟩ := h3 m R hc
      exact ⟨v, by rw [hh]; exact virtOf_append _ _ hv, e, hsub e he, hA⟩
    change (ghostNext t a ω ans).cache m R ≠ _ at hc
    unfold ghostNext at hc
    split_ifs at hc
    · exact old hc
    · cases a with
      | hash y =>
          dsimp only at hc
          split at hc
          next v hv =>
            rcases ghostHash_cache v t y ω ans m R with he | he
            · rw [he] at hc
              exact old hc
            · exact ⟨v, by rw [hh]; exact virtOf_append _ _ hv, _, hnew,
                congrArg Act.hash (digestInput_of_hashCase he)⟩
          · exact old hc
      | sign m' =>
          rw [ghostSign_cache] at hc
          exact old hc
      | _ => exact old hc

/-- The digest invariant holds at every state of positive likelihood. -/
theorem digestInv_replay (ω : Sample) (l : List Entry) (hl : lik ω l ≠ 0) : DigestInv ω (replay ω l) := by
  induction l using List.reverseRecOn with
  | nil => simpa [replay, runFrom] using digestInv_init ω
  | append_singleton l e ih =>
      have h := runFrom_append_single ω World.init l e
      simp only [lik, replay] at hl ⊢
      rw [h] at hl ⊢
      have h1 : lik ω l ≠ 0 := left_ne_zero_of_mul hl
      have h2 := right_ne_zero_of_mul hl
      split_ifs at h2 with hL
      · exact (ih h1).extend ((PMF.mem_support_iff _ _).2 h2)
      · exact absurd rfl h2

/-! ## The digest case -/

/-- **§1.5, the digest** (P1A Theorem 5.1, step 6, Erratum 1; `signAt_eq_scan`, `assembled_isSome`): the
forgery's landed digest is a pending element whose shield is absent, unless the forgery reuses a signed message
with its selected randomizer. -/
theorem digest_pending (ω : Sample) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F)) :
    (∃ R0 σl, (⟨.sign F.message, (R0, some σl)⟩ : Entry) ∈ s.hist ∧ σl.randomness = F.signature.randomness) ∨
      ∃ e ∈ s.ghost.pending, e.view = (instOf (vIndex ω F) hl, digestLeaves (vDigest ω F)) ∧
        s.ghost.viewsFor e = s.ghost.views := by
  have hyD := W.trace _ (digestInput_mem ω F)
  obtain ⟨t, hfa, hv, -, -⟩ := ask_good W hg hω hyD
  have hIt : DigestInv ω t := by
    have := digestInv_replay ω t.hist hfa.lik
    rwa [hfa.replay] at this
  have hIs : DigestInv ω s := by
    have := digestInv_replay ω s.hist W.lik
    rwa [W.replay] at this
  obtain ⟨l, hl'⟩ := hfa.pre
  have hsub : ∀ e ∈ t.hist, e ∈ s.hist := fun e he => by
    rw [hl']; exact List.mem_append_left _ he
  have hland : LandsOut (digestOut ω F.message F.signature.randomness) := by
    have h := hl
    rw [vIndex_eq] at h
    exact h
  by_cases hA : F.message ∈ t.ghost.signed ∧ t.InSignedScan F.message F.signature.randomness
  · obtain ⟨R0, sig, hm, hscan⟩ := hA.2
    obtain ⟨σl, rfl, hr⟩ := sign_stop ω hω (hIt.1 _ R0 sig hm) hscan hland
    exact Or.inl ⟨R0, σl, hsub _ hm, hr⟩
  by_cases hc : t.ghost.cache F.message F.signature.randomness = .fresh
  swap
  · obtain ⟨v, hv', hask⟩ := hIt.2.2 _ _ hc
    rw [hv, Option.some.injEq] at hv'
    subst hv'
    exact absurd hask hfa.notAsked
  have hcls : classifyHash ω.virt t (digestInput ω.virt F.message F.signature.randomness) =
      .digest F.message F.signature.randomness := by
    unfold classifyHash
    rw [hashCase_digest]
    simp only [hA, hc, ↓reduceIte]
  have hnext : (t.extend (.hash (digestInput ω.virt F.message F.signature.randomness)) ω
      (ω.answerFn (digestInput ω.virt F.message F.signature.randomness))).ghost =
      t.ghost.landDigest F.message F.signature.randomness (instOf (vIndex ω F) hl, digestLeaves (vDigest ω F)) := by
    change ghostNext t _ ω _ = _
    rw [ghostNext_hash hv hω]
    simp only [hfa.notAsked, hcls, reduceCtorEq, or_self, ↓reduceIte]
    unfold ghostHash
    simp only [hashCase_digest, viewOf_digest ω F hl]
  have hep : (⟨.real F.message F.signature.randomness, (instOf (vIndex ω F) hl, digestLeaves (vDigest ω F))⟩ :
      PendingElt) ∈ s.ghost.pending := by
    refine Multiset.mem_of_le (hfa.pending_final W.replay) ?_
    rw [hnext]
    exact Multiset.mem_cons_self _ _
  by_cases hd : (⟨(instOf (vIndex ω F) hl, digestLeaves (vDigest ω F)), .sel ⟨.real F.message
      F.signature.randomness, (instOf (vIndex ω F) hl, digestLeaves (vDigest ω F))⟩⟩ : Disclosure) ∈ s.ghost.views
  · obtain ⟨R0, sig, hm, hs⟩ := hIs.2.1 _ _ _ hd
    have hsig := hIs.1 _ R0 sig hm
    rw [scanSig, hs, Option.bind_some] at hsig
    obtain ⟨σl, hσ⟩ := Option.isSome_iff_exists.1 (assembled_isSome ω hω F.message F.signature.randomness)
    rw [hσ] at hsig
    subst hsig
    exact Or.inl ⟨R0, σl, hm, assembled_randomness hσ⟩
  · exact Or.inr ⟨_, hep, rfl, Multiset.erase_of_notMem hd⟩

end H5

end leanSphincs.V2
