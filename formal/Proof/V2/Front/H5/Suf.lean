module

public import Proof.V2.Front.H5.Digest

@[expose] public section

/-!
# H5, the SUF case of a forgery (P1A Theorem 5.1, step 6; REVIEW-H5 §1.5)

A forgery on a signed message `m` with the randomizer `R` that its signature selected is the logged signature
when all its verifier inputs are canonical on a good path:

- **The disclosure** (`SignInv`): the first signature on `m` discloses the kept view of its landed digest (tagged
  `sel` or `uniform`, `ghostSign`), so the forged FORS leaves are opened in the final ghost.
- **The FORS opening** (`fors_opening`): walking down each tree as in `fors_available`, the forged path is the
  canonical one, and the forged secret is the canonical secret unless the leaf query held a preimage (`pre`); a
  preimage at an opened leaf is `Revealed`, so bad.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge Concrete

attribute [local instance] Classical.propDecidable

namespace H5

/-! ## Histories -/

theorem virtOf_append_single : ∀ (l : List Entry) (e : Entry) {v : Virt}, virtOf (l ++ [e]) = some v →
    virtOf l = some v ∨ (⟨.keygen, v⟩ : Entry) = e
  | [], ⟨a, x⟩, v, h => by
      cases a <;> simp only [List.nil_append, virtOf, reduceCtorEq] at h
      obtain rfl := Option.some.inj h
      exact Or.inr rfl
  | ⟨a, x⟩ :: l, e, v, h => by
      cases a with
      | keygen =>
          simp only [List.cons_append, virtOf] at h
          exact Or.inl (by simp only [virtOf, h])
      | _ =>
          simp only [List.cons_append, virtOf] at h
          simpa only [virtOf] using virtOf_append_single l e h

theorem prevSign_isSome_of_mem {m : Message} {r : Randomness × Option Signature} :
    ∀ {l : List Entry}, (⟨.sign m, r⟩ : Entry) ∈ l → (prevSign m l).isSome
  | [], h => by simp at h
  | ⟨a, r'⟩ :: rest, h => by
      rw [List.mem_cons] at h
      cases a with
      | sign m' =>
          simp only [prevSign]
          split_ifs with hm
          · rfl
          · rcases h with h | h
            · cases h
              exact absurd rfl hm
            · exact prevSign_isSome_of_mem h
      | _ =>
          rcases h with h | h
          · cases h
          · simpa only [prevSign] using prevSign_isSome_of_mem h

/-! ## The ghost's signed messages and cache -/

theorem encodingNext_signed (σ : HState) (key : Key) (x w : Encoding) :
    (encodingNext σ key x w).signed = σ.signed := by
  unfold encodingNext
  split_ifs
  · rfl
  · split
    · rfl
    · split_ifs <;> rfl
  · rfl

theorem ghostHash_signed (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput) :
    (ghostHash v s y ω ans).signed = s.ghost.signed := by
  unfold ghostHash
  dsimp only
  repeat' split
  all_goals first
    | exact encodingNext_signed _ _ _ _
    | rfl

theorem ghostSign_signed (s : World) (m : Message) (ω : Sample) (R0 : Randomness) :
    (ghostSign s m ω R0).signed = insert m s.ghost.signed := by
  unfold ghostSign
  dsimp only
  repeat' split
  all_goals rfl

/-- A hash step at a digest site caches the view of its answer. -/
theorem ghostHash_cache_hit {v : Virt} {s : World} {y : HashInput} {ω : Sample} {ans : HashOutput} {m : Message}
    {R : Randomness} (h : hashCase v y = .digest m R) {w : View} (hw : (ghostHash v s y ω ans).cache m R = .hit w) :
    viewOf ans = some w := by
  unfold ghostHash at hw
  rw [h] at hw
  dsimp only at hw
  split at hw
  · rename_i w' hw'
    rw [HState.landDigest_cache_self] at hw
    cases hw
    exact hw'
  · rw [HState.missDigest_cache_self] at hw
    cases hw

/-! ## The signature invariant -/

/-- The signature invariant along a path: hash answers are the oracle's, key generation answered `ω.virt`, a
signed message has a signing step, a cached hit is the view of its digest output, and a signing step whose scan
stops at `R` disclosed the view of `R`'s digest output (`ghostSign`). -/
def SignInv (ω : Sample) (s : World) : Prop :=
  HashDet ω s ∧ (∀ v, virtOf s.hist = some v → v = ω.virt) ∧
  (∀ m ∈ s.ghost.signed, ∃ r, (⟨.sign m, r⟩ : Entry) ∈ s.hist) ∧
  (∀ m R w, s.ghost.cache m R = .hit w → viewOf (digestOut ω m R) = some w) ∧
  (∀ m R0 sig R w, (⟨.sign m, (R0, sig)⟩ : Entry) ∈ s.hist →
    scanFirst (fun R => LandsOut (digestOut ω m R)) digestAttemptLimit R0 = some R →
    viewOf (digestOut ω m R) = some w → ∃ d ∈ s.ghost.views, d.view = w)

theorem signInv_init (ω : Sample) : SignInv ω World.init :=
  ⟨fun _ _ h => by simp [World.init] at h, fun _ h => by simp [World.init, virtOf] at h,
    fun _ h => by simp [World.init, HState.init] at h, fun _ _ _ h => by simp [World.init, HState.init] at h,
    fun _ _ _ _ _ h => by simp [World.init] at h⟩

theorem SignInv.extend {ω : Sample} (hω : ¬ ω.virt.Bad₀) {t : World} (hI : SignInv ω t) {a : Act}
    (hL : t.Live a) {ans : a.Ans} (hans : ans ∈ (t.ansAt ω a).support) : SignInv ω (t.extend a ω ans) := by
  obtain ⟨hdet, hvirt, hsig, hcache, hdisc⟩ := hI
  have hh : (t.extend a ω ans).hist = t.hist ++ [⟨a, ans⟩] := rfl
  have hsub : ∀ e ∈ t.hist, e ∈ (t.extend a ω ans).hist := fun e he => by
    rw [hh]; exact List.mem_append_left _ he
  have hnew : (⟨a, ans⟩ : Entry) ∈ (t.extend a ω ans).hist := by
    rw [hh]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hfm : FMono t.ghost (ghostNext t a ω ans) := ghostNext_fmono t a ω ans
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y a' hm
    rw [hh, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact hdet y a' hm
    · cases hm
      exact H5.hash_ans hans
  · intro v hv
    rw [hh] at hv
    rcases virtOf_append_single _ _ hv with hv | he
    · exact hvirt v hv
    · cases he
      exact (PMF.mem_support_pure_iff _ _).1 hans
  · intro m hm
    change m ∈ (ghostNext t a ω ans).signed at hm
    unfold ghostNext at hm
    split_ifs at hm
    · obtain ⟨r, hr⟩ := hsig m hm
      exact ⟨r, hsub _ hr⟩
    · cases a with
      | hash y =>
          dsimp only at hm
          split at hm
          · erw [ghostHash_signed] at hm
            obtain ⟨r, hr⟩ := hsig m hm
            exact ⟨r, hsub _ hr⟩
          · obtain ⟨r, hr⟩ := hsig m hm
            exact ⟨r, hsub _ hr⟩
      | sign m' =>
          rw [ghostSign_signed, Finset.mem_insert] at hm
          rcases hm with rfl | hm
          · exact ⟨ans, hnew⟩
          · obtain ⟨r, hr⟩ := hsig m hm
            exact ⟨r, hsub _ hr⟩
      | _ =>
          obtain ⟨r, hr⟩ := hsig m hm
          exact ⟨r, hsub _ hr⟩
  · intro m R w hw
    change (ghostNext t a ω ans).cache m R = _ at hw
    unfold ghostNext at hw
    split_ifs at hw
    · exact hcache m R w hw
    · cases a with
      | hash y =>
          dsimp only at hw
          split at hw
          next v hv =>
            rcases ghostHash_cache v t y ω ans m R with he | he
            · rw [he] at hw
              exact hcache m R w hw
            · have hy := digestInput_of_hashCase he
              have hans' : ans = ω.answerFn y := H5.hash_ans hans
              have hv' := hvirt v hv
              subst hv' hy hans'
              exact ghostHash_cache_hit he hw
          · exact hcache m R w hw
      | sign m' =>
          rw [ghostSign_cache] at hw
          exact hcache m R w hw
      | _ => exact hcache m R w hw
  · intro m R0 sig R w hm hscan hview
    rw [hh, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · obtain ⟨d, hd, hdv⟩ := hdisc m R0 sig R w hm hscan hview
      exact ⟨d, hfm.1 d hd, hdv⟩
    cases hm
    cases hp : prevSign m t.hist with
    | some r =>
        have hr : (R0, sig) = r := by
          have h' := hans
          simp only [World.ansAt, hp] at h'
          exact (PMF.mem_support_pure_iff _ _).1 h'
        subst hr
        obtain ⟨d, hd, hdv⟩ := hdisc m R0 sig R w (prevSign_mem hp) hscan hview
        exact ⟨d, hfm.1 d hd, hdv⟩
    | none =>
        obtain ⟨v, hv⟩ : ∃ v, virtOf t.hist = some v := by
          rcases hL with h | h
          · cases h
          · exact Option.isSome_iff_exists.1 h
        have hv' := hvirt v hv
        subst hv'
        have hns : m ∉ t.ghost.signed := fun hm => by
          obtain ⟨r, hr⟩ := hsig m hm
          have := prevSign_isSome_of_mem hr
          rw [hp] at this
          cases this
        have hcore : classifyCore t (.sign m) = .sign m := by
          simp only [classifyCore, hv, hω, hns, hp, Option.isSome_none, Bool.false_eq_true, or_self,
            ↓reduceIte]
        have hnext : ghostNext t (.sign m) ω (R0, sig) = ghostSign t m ω R0 := by
          unfold ghostNext
          rw [hcore]
          simp only [StepClass.Trivial, reduceCtorEq, or_self, ↓reduceIte]
        change ∃ d ∈ (ghostNext t (.sign m) ω (R0, sig)).views, d.view = w
        rw [hnext]
        unfold ghostSign
        dsimp only
        have hscan' : scanFirst (fun R => LandsOut (ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)))
            digestAttemptLimit R0 = some R := hscan
        rw [hscan']
        dsimp only
        split
        · rename_i w' hw'
          have := hcache m R w' hw'
          rw [hview, Option.some.injEq] at this
          subst this
          exact ⟨⟨w, .sel ⟨.real m R, w⟩⟩, by simp [HState.markSigned, HState.disclose], rfl⟩
        · have hview' : viewOf (ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)) = some w := hview
          rw [hview']
          exact ⟨⟨w, .uniform⟩, by simp [HState.markSigned, HState.disclose], rfl⟩

/-- The signature invariant holds at every state of positive likelihood. -/
theorem signInv_replay (ω : Sample) (hω : ¬ ω.virt.Bad₀) (l : List Entry) (hl : lik ω l ≠ 0) :
    SignInv ω (replay ω l) := by
  induction l using List.reverseRecOn with
  | nil => simpa [replay, runFrom] using signInv_init ω
  | append_singleton l e ih =>
      have h := runFrom_append_single ω World.init l e
      simp only [lik, replay] at hl ⊢
      rw [h] at hl ⊢
      have h1 : lik ω l ≠ 0 := left_ne_zero_of_mul hl
      have h2 := right_ne_zero_of_mul hl
      split_ifs at h2 with hL
      · exact (ih h1).extend hω hL ((PMF.mem_support_iff _ _).2 h2)
      · exact absurd rfl h2

/-! ## The FORS opening (P1A Theorem 5.1, step 5) -/

/-- **A leaf hit's secret** (`ghostHash`'s leaf branch): a good leaf step whose answer is the leaf's label read the
canonical secret, or held a preimage afterwards. -/
theorem fors_leaf_secret {v : Virt} {s : World} {y : HashInput} {ω : Sample} {ans : HashOutput} {I : Index}
    {t : LeafAt} {d : Digest} (h : hashCase v y = .leaf I t d) (hb : ¬ (ghostHash v s y ω ans).IsBad)
    (hhit : truncateHash ans = ω.table (.fors I t.2.1 t.2.2 1)) :
    d = ω.table (.fors I t.2.1 t.2.2 0) ∨ t ∈ (ghostHash v s y ω ans).pre := by
  have hcl : classifyHash v s y =
      if t.2.2 ∈ HState.openedIn s.ghost.views t.1 t.2.1 ∨ t ∈ s.ghost.skH then .hitOnly else .leafProbe t := by
    unfold classifyHash
    rw [h]
  by_cases hc : d = ω.table (.fors I t.2.1 t.2.2 0)
  · exact Or.inl hc
  unfold ghostHash at hb ⊢
  rw [h] at hb ⊢
  dsimp only at hb ⊢
  rw [hcl] at hb ⊢
  by_cases ho : t.2.2 ∈ HState.openedIn s.ghost.views t.1 t.2.1 ∨ t ∈ s.ghost.skH
  · simp only [ho, ↓reduceIte, hc, hhit, not_false_eq_true, and_self] at hb
    exact absurd (Or.inl rfl) hb
  · simp only [ho, ↓reduceIte, hc, hhit] at hb ⊢
    by_cases hl : s.ghost.labIn s.ghost.views t.1 t.2.1 t.2.2
    · simp only [hl, ↓reduceIte] at hb
      exact absurd (Or.inl rfl) hb
    · simp only [hl, ↓reduceIte]
      exact Or.inr (Finset.mem_insert_self _ _)

/-- **The FORS opening** (P1A Theorem 5.1, step 5; as `fors_available`). On a good path, an opening of a kept
instance whose recovery reaches the canonical FORS key, with all its queries in the history, has the canonical
path, and the canonical secret unless the final ghost holds a preimage of the leaf. -/
theorem fors_opening {ω : Sample} (hω : ¬ ω.virt.Bad₀) {s : World} {F : SignedMessage}
    {log : QueryLog SigningSpec} (W : WinWitness ω s F log) (hg : PathGood s) (I : Index) (hl : Landed I)
    (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (hrun : ∀ y ∈ queriedInputs (impl ω)
      (forsRecover ω.virt.parameter I leaves opening : OracleComp HashSpec ForsKey),
      (⟨.hash y, ω.answerFn y⟩ : Entry) ∈ s.hist)
    (hkey : evalWithAnswerFn (impl ω) (forsRecover ω.virt.parameter I leaves opening : OracleComp HashSpec ForsKey) =
      truncateHash (labels ω (.froots I)))
    (κ : FTree) :
    (∀ ℓ (h : ℓ < forsHeight), (opening κ).path ⟨ℓ, h⟩ =
      GraphView.treePathOf ω.data I κ (leaves κ) (ω.table (.fors I κ (sib (leaves κ)) 1)) ⟨ℓ, h⟩) ∧
    ((opening κ).secret = ω.table (.fors I κ (leaves κ) 0) ∨ (instOf I hl, κ, leaves κ) ∈ s.ghost.pre) := by
  obtain ⟨hc0, -, hc, -⟩ := Params.code
  have ha := Params.forsHeight_ge
  have hkn := Params.forsTrees_le
  set P := ω.virt.parameter with hP
  set f := impl ω with hf
  set t := leaves κ with htdef
  set sec := (opening κ).secret with hsec
  set path := (opening κ).path with hpath
  set v0 := Fors.leafValue f P I κ t sec with hv0
  set mv : ℕ → Digest := merkleValue f P (Fors.forsDomain I κ) t.val (Fors.extendPath path) v0 with hmv
  -- The roots.
  have hroots : Fors.roots f P I leaves opening = fun κ' => truncateHash (labels ω (Position.froot I κ')) := by
    have hmem := hrun _ (@Fors.rootsInput_mem _ ⟨fun _ => 0⟩ f P I leaves opening)
    rw [Fors.eval_forsRecover] at hkey
    by_contra hne
    have hne' : tweakableHashInput ω.parameter (Position.froots I).domain
        (rootsPayload (Fors.roots f P I leaves opening)) ≠ canonInput ω (.froots I) := by
      rw [canonInput_froots]
      intro h
      exact hne (rootsPayload_injective (tweakableInput_injective h).2.2)
    have hlen0 : (rootsPayload (Fors.roots f P I leaves opening)).length = hashBytes * forsTrees := by
      simp [rootsPayload, Graph.flatMap_digests_length]
    have hlen : (rootsPayload (Fors.roots f P I leaves opening)).length ≠ 2 * hashBytes + 56 := by
      rw [hlen0, hc0]; omega
    have htarget := target_of_noncanonical ω (.froots I) trivial _ hlen hne'
    have hcase : hashCase ω.virt (Fors.rootsInput f P I leaves opening) = .structural :=
      hashCase_forsStruct ω.virt _ (Or.inl ⟨I, rfl⟩) (Position.domain_inRange (.froots I)) _
        (by rw [hlen0]; exact Nat.mul_le_mul_left _ hkn) hlen
    refine structural_miss W hg hω hmem hcase ?_
    have hk' : truncateHash (ω.answerFn (Fors.rootsInput f P I leaves opening)) =
        truncateHash (labels ω (.froots I)) := hkey
    rw [hk']
    exact htarget
  have htop : mv forsHeight = truncateHash (labels ω (forsPos I κ forsHeight le_rfl
      ⟨t.val / 2 ^ forsHeight, (Nat.div_le_self _ _).trans_lt t.isLt⟩)) := by
    rw [forsPos_top I κ _ le_rfl rfl _ (Nat.div_eq_of_lt t.isLt)]
    have h := congrFun hroots κ
    simp only [Fors.roots, Fors.rootReached] at h
    rw [← Fors.merkleFold_forsFold _ _ _ _ _ _ le_rfl] at h
    exact h
  -- One step down: a node input reaching its label reads the canonical child and sibling.
  have hstep : ∀ ℓ (hlt : ℓ < forsHeight), 1 ≤ ℓ →
      mv (ℓ + 1) = truncateHash (labels ω (forsPos I κ (ℓ + 1) hlt
        ⟨t.val / 2 ^ (ℓ + 1), (Nat.div_le_self _ _).trans_lt t.isLt⟩)) →
      mv ℓ = truncateHash (labels ω (forsPos I κ ℓ hlt.le ⟨t.val / 2 ^ ℓ, (Nat.div_le_self _ _).trans_lt t.isLt⟩)) ∧
      Fors.extendPath path ℓ = truncateHash (labels ω (forsPos I κ ℓ hlt.le
        ⟨Nat.xor (t.val / 2 ^ ℓ) 1, Nat.xor_lt_two_pow ((Nat.div_le_self _ _).trans_lt t.isLt)
          (Nat.one_lt_two_pow (by have := Params.forsHeight_ge; omega))⟩)) := by
    intro ℓ hlt hℓ h1
    set p := forsPos I κ (ℓ + 1) hlt ⟨t.val / 2 ^ (ℓ + 1), (Nat.div_le_self _ _).trans_lt t.isLt⟩ with hp
    set payload := orderedPayload (t.val.testBit ℓ) (mv ℓ) (Fors.extendPath path ℓ) with hpay
    have hmem := hrun _ (@Fors.nodeInput_mem _ ⟨fun _ => 0⟩ f P I leaves opening κ ℓ hlt)
    have hyp : merkleInput f P (Fors.forsDomain I κ) t.val (Fors.extendPath path) v0 ℓ =
        tweakableHashInput ω.parameter p.domain payload := by
      rw [hp, GraphCorrectness.fors_path_domain I κ t ℓ hlt]
      rfl
    rw [hyp] at hmem
    have hans : truncateHash (ω.answerFn (tweakableHashInput ω.parameter p.domain payload)) =
        truncateHash (labels ω p) := by
      rw [← hyp, ← h1]
      exact (merkleValue_succ f P _ _ _ _ ℓ).symm
    have hlen : payload.length ≠ 2 * hashBytes + 56 := by rw [hpay, orderedPayload_length]; omega
    by_cases hcan : tweakableHashInput ω.parameter p.domain payload = canonInput ω p
    · have hcur : t.val / 2 ^ ℓ < 2 ^ (forsHeight - ℓ) :=
        GraphCorrectness.quotient_range forsHeight ℓ t.val (by omega) t.isLt
      have hpe : p = forsPos I κ (ℓ + 1) hlt ⟨(t.val / 2 ^ ℓ) / 2,
          (Nat.div_le_self _ _).trans_lt ((Nat.div_le_self _ _).trans_lt t.isLt)⟩ :=
        forsPos_congr (by simp only [Nat.div_div_eq_div_mul, pow_succ])
      rw [hpe, canonInput_forsOrdered ω I κ ℓ hlt ⟨t.val / 2 ^ ℓ, (Nat.div_le_self _ _).trans_lt t.isLt⟩ hcur]
        at hcan
      have hpl := (tweakableInput_injective hcan).2.2
      have hbit : (t.val / 2 ^ ℓ).testBit 0 = t.val.testBit ℓ := by
        simp only [Nat.testBit_div_two_pow, Nat.zero_add]
      rw [hbit] at hpl
      exact orderedPayload_injective _ hpl
    · exfalso
      have htarget := target_of_noncanonical ω p trivial payload hlen hcan
      have hcase : hashCase ω.virt (tweakableHashInput ω.parameter p.domain payload) = .structural := by
        refine hashCase_forsStruct ω.virt _ (Or.inr ⟨I, κ, ⟨ℓ, hlt⟩, _, by simp only; omega, rfl⟩)
          (Position.domain_inRange p) payload ?_ hlen
        rw [hpay, orderedPayload_length, hc]
        omega
      refine structural_miss W hg hω hmem hcase ?_
      rw [hans]
      exact htarget
  -- Down the tree to height one.
  have hdown : ∀ r ℓ (h : ℓ ≤ forsHeight), ℓ + r = forsHeight → 1 ≤ ℓ →
      mv ℓ = truncateHash (labels ω (forsPos I κ ℓ h ⟨t.val / 2 ^ ℓ, (Nat.div_le_self _ _).trans_lt t.isLt⟩)) := by
    intro r
    induction r with
    | zero =>
        intro ℓ h hr _
        have e : ℓ = forsHeight := by omega
        subst e
        exact htop
    | succ r ih =>
        intro ℓ h hr hℓ
        have hlt : ℓ < forsHeight := by omega
        exact (hstep ℓ hlt hℓ (ih (ℓ + 1) hlt (by omega) (by omega))).1
  -- The pair.
  set nd := HiddenGraph.pairOf t with hnd
  have hmv1 : mv 1 = truncateHash (pairLabel ω.remaining I κ nd) := by
    rw [hdown (forsHeight - 1) 1 (by omega) (by omega) le_rfl, forsPos_one I κ (by omega) t, labels_pair]
  set p0 := Fors.extendPath path 0 with hp0
  set A : Digest := if t.val.testBit 0 then p0 else v0 with hA
  set B : Digest := if t.val.testBit 0 then v0 else p0 with hB
  have hyP : merkleInput f P (Fors.forsDomain I κ) t.val (Fors.extendPath path) v0 0 =
      pairInput ω.virt.parameter I κ nd A B := by
    unfold merkleInput pairInput
    rw [← GraphCorrectness.fors_path_domain I κ t 0 (by omega),
      show GraphCorrectness.forsPosition I κ (0 + 1) _ ⟨t.val / 2 ^ (0 + 1), _⟩ = pairPosition I κ nd from
        forsPos_one I κ _ t]
    congr 1
    simp only [merkleValue_zero, hA, hB]
    cases t.val.testBit 0 <;> rfl
  have hcaseP := hashCase_pair ω.virt hl κ nd A B
  have hmemP := hrun _ (@Fors.nodeInput_mem _ ⟨fun _ => 0⟩ f P I leaves opening κ 0 (by omega))
  rw [hyP] at hmemP
  obtain ⟨tP, -, hbP, -⟩ := site_ask W hg hω hmemP fun t' => by
    unfold classifyHash
    rw [hcaseP]
    simp
  have hhitP : truncateHash (ω.answerFn (pairInput ω.virt.parameter I κ nd A B)) =
      truncateHash (pairLabel ω.remaining I κ nd) := by
    rw [← hyP, ← hmv1]
    exact (merkleValue_succ f P _ _ _ _ 0).symm
  obtain ⟨hcanon, -, -⟩ := fors_pair_step hcaseP hbP hhitP
  -- The leaf.
  have hv0t : v0 = ω.table (.fors I κ t 1) := by
    rcases pair_cases t with ⟨hL, -⟩ | ⟨hR, -⟩
    · have h2 : t.val = 2 * nd.val := congrArg Fin.val hL
      have hb : t.val.testBit 0 = false := Nat.mod_two_eq_zero_iff_testBit_zero.mp (by omega)
      have h1 := hcanon.1
      simp only [hA, hb, Bool.false_eq_true, ↓reduceIte] at h1
      rw [h1, ← hL]
    · have h2 : t.val = 2 * nd.val + 1 := congrArg Fin.val hR
      have hb : t.val.testBit 0 = true := Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega)
      have h1 := hcanon.2
      simp only [hB, hb, ↓reduceIte] at h1
      rw [h1, ← hR]
  have hcaseL := hashCase_fleaf ω.virt hl κ t sec
  have hmemL := hrun _ (@Fors.leafInput_mem _ ⟨fun _ => 0⟩ f P I leaves opening κ)
  obtain ⟨tL, hL1, hbL, heL⟩ := site_ask W hg hω hmemL fun t' => by
    unfold classifyHash
    rw [hcaseL]
    dsimp only
    split_ifs <;> simp
  have hhitL : truncateHash (ω.answerFn (tweakableHashInput ω.virt.parameter (.forsLeaf I κ t)
      (bytesLE hashBytes sec))) = ω.table (.fors I κ t 1) := by
    rw [← hv0t]
    simp only [hv0, Fors.leafValue, forsLeafHash, Completeness.eval_tweakableHash]
    rfl
  have hleaf := fors_leaf_step hcaseL hbL hhitL
  have hsec := fors_leaf_secret hcaseL hbL hhitL
  have hfmL := hL1.fmono_final W.replay
  rw [heL] at hfmL
  -- The path at height zero: the pair's other leaf value.
  have hp0 : p0 = ω.table (.fors I κ (sib t) 1) := by
    rcases pair_cases t with ⟨hL, hsL⟩ | ⟨hR, hsR⟩
    · have h2 : t.val = 2 * nd.val := congrArg Fin.val hL
      have hb : t.val.testBit 0 = false := Nat.mod_two_eq_zero_iff_testBit_zero.mp (by omega)
      have h1 := hcanon.2
      simp only [hB, hb, Bool.false_eq_true, ↓reduceIte] at h1
      rw [h1]
      exact (congrArg (fun x => ω.table (Coordinate.fors I κ x 1)) hsL).symm
    · have h2 : t.val = 2 * nd.val + 1 := congrArg Fin.val hR
      have hb : t.val.testBit 0 = true := Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega)
      have h1 := hcanon.1
      simp only [hA, hb, ↓reduceIte] at h1
      rw [h1]
      exact (congrArg (fun x => ω.table (Coordinate.fors I κ x 1)) hsR).symm
  refine ⟨fun ℓ hℓ => ?_, ?_⟩
  · have hext : Fors.extendPath path ℓ = path ⟨ℓ, hℓ⟩ := by simp only [Fors.extendPath, hℓ, ↓reduceDIte]
    unfold GraphView.treePathOf
    by_cases h0 : ℓ = 0
    · subst h0
      simp only [↓reduceIte]
      rw [← hext]
      exact hp0
    · simp only [h0, ↓reduceIte]
      have h := (hstep ℓ hℓ (by omega) (hdown (forsHeight - (ℓ + 1)) (ℓ + 1) hℓ (by omega) (by omega))).2
      rw [hext] at h
      rw [h, data_eq_publicData]
      simp only [GraphView.publicData, h0, ↓reduceIte]
  · rcases hsec with hs | hs
    · exact Or.inl hs
    · exact Or.inr (hfmL.2.2.1 hs)

end H5

end leanSphincs.V2
