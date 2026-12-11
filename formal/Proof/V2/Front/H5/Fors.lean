module

public import Proof.V2.Front.H5.Chains

@[expose] public section

/-!
# H5, the FORS opening of a forgery (P1A Theorem 5.1, step 5, Erratum 5; REVIEW-H5 §1.4)

When the bottom layer signs the canonical FORS key of the forgery's instance, every leaf of the forged view is
available at the end of a good path:

- **The roots** (`fors_canonical`): the `T_k` input reaching the canonical FORS key is canonical (a non-canonical
  one is a structural hit, `structural_miss`), so every tree reaches its canonical root.
- **The nodes of height two and more**: walking down a tree, a node input reaching the canonical label is the
  canonical input (`target_of_noncanonical`), so the fold's value at height `1` is the pair label.
- **The pair** (`fors_pair_step`, `ghostHash`'s pair branch): the pair input hitting its label is canonical, so the
  forged leaf value is the leaf's label, and both leaves below the pair are labelled afterwards.
- **The leaf** (`fors_leaf_step`, `ghostHash`'s leaf branch): the leaf input hitting the leaf's label leaves the leaf
  opened, held (`skH`) or preimaged (`pre`).

The FORS part of the ghost only grows (`FMono`), so the leaf is available in the final ghost.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge Concrete

attribute [local instance] Classical.propDecidable

namespace H5

/-! ## The FORS part of the ghost grows -/

/-- `g'` has the disclosures and held FORS flags of `g`. -/
def FMono (g g' : HState) : Prop :=
  (∀ d ∈ g.views, d ∈ g'.views) ∧ g.skH ⊆ g'.skH ∧ g.pre ⊆ g'.pre ∧ g.labH ⊆ g'.labH

theorem FMono.refl (g : HState) : FMono g g := ⟨fun _ h => h, subset_rfl, subset_rfl, subset_rfl⟩

theorem FMono.trans {g g' g'' : HState} (h : FMono g g') (h' : FMono g' g'') : FMono g g'' :=
  ⟨fun d hd => h'.1 d (h.1 d hd), h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

theorem FMono.opened {g g' : HState} (h : FMono g g') {I : Inst} {c : FTree} {t : FLeaf}
    (ht : t ∈ HState.openedIn g.views I c) : t ∈ HState.openedIn g'.views I c := by
  obtain ⟨d, hd, h1, h2⟩ := ht
  exact ⟨d, h.1 d hd, h1, h2⟩

theorem FMono.labIn {g g' : HState} (h : FMono g g') {I : Inst} {c : FTree} {t : FLeaf}
    (ht : g.labIn g.views I c t) : g'.labIn g'.views I c t := by
  rcases ht with ht | ht | ht
  · exact Or.inl (h.opened ht)
  · exact Or.inr (Or.inl (h.opened ht))
  · exact Or.inr (Or.inr (h.2.2.2 ht))

theorem encodingNext_fmono (σ : HState) (key : Key) (x w : Encoding) : FMono σ (encodingNext σ key x w) := by
  unfold encodingNext
  split_ifs
  · exact FMono.refl _
  · split
    · exact FMono.refl _
    · split_ifs <;> exact FMono.refl _
  · exact FMono.refl _

theorem ghostHash_fmono (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput) :
    FMono s.ghost (ghostHash v s y ω ans) := by
  unfold ghostHash
  dsimp only
  repeat' split
  all_goals first
    | exact encodingNext_fmono _ _ _ _
    | (refine ⟨fun d hd => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
        simp_all [HState.setBad, HState.withProbe, HState.setDepth, HState.addTicket, HState.useTicket,
          HState.addSkH, HState.addPre, HState.addLabH, HState.landDigest, HState.missDigest])

theorem ghostSign_fmono (s : World) (m : Message) (ω : Sample) (R0 : Randomness) :
    FMono s.ghost (ghostSign s m ω R0) := by
  unfold ghostSign
  dsimp only
  repeat' split
  all_goals
    refine ⟨fun d hd => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
      simp_all [HState.disclose, HState.markSigned]

theorem ghostNext_fmono (t : World) (a : Act) (ω : Sample) (ans : a.Ans) : FMono t.ghost (ghostNext t a ω ans) := by
  unfold ghostNext
  split_ifs
  · exact FMono.refl _
  · cases a with
    | hash y =>
        dsimp only
        split
        · exact ghostHash_fmono _ _ _ _ _
        · exact FMono.refl _
    | sign m => exact ghostSign_fmono _ _ _ _
    | _ => exact FMono.refl _

theorem runFrom_fmono (ω : Sample) : ∀ (s : World) (l : List Entry), FMono s.ghost (runFrom ω s l).1.ghost
  | _, [] => FMono.refl _
  | s, e :: l => (ghostNext_fmono s e.1 ω e.2).trans (runFrom_fmono ω (s.extend e.1 ω e.2) l)

/-- The ghost after a first query is `FMono`-below the final ghost. -/
theorem FirstAsk.fmono_final {ω : Sample} {s : World} {y : HashInput} {t : World} (h : FirstAsk ω s y t)
    (hs : V2.replay ω s.hist = s) : FMono (t.extend (.hash y) ω (ω.answerFn y)).ghost s.ghost := by
  obtain ⟨l, hl⟩ := h.pre
  have e := replay_append h.replay (⟨.hash y, ω.answerFn y⟩ :: l)
  rw [← hl, hs] at e
  rw [e]
  exact runFrom_fmono ω _ l

/-- A site of the history that is never free is first asked at a state after key generation, and the ghost after
it is its `ghostHash` successor, not bad. -/
theorem site_ask {ω : Sample} {s : World} {F : SignedMessage} {log : QueryLog SigningSpec}
    (W : WinWitness ω s F log) (hg : PathGood s) (hω : ¬ ω.virt.Bad₀) {y : HashInput}
    (hy : (⟨.hash y, ω.answerFn y⟩ : Entry) ∈ s.hist) (hne : ∀ t, classifyHash ω.virt t y ≠ .free) :
    ∃ t, FirstAsk ω s y t ∧ ¬ (ghostHash ω.virt t y ω (ω.answerFn y)).IsBad ∧
      (t.extend (.hash y) ω (ω.answerFn y)).ghost = ghostHash ω.virt t y ω (ω.answerFn y) := by
  obtain ⟨t, ht, hv, -, hgood⟩ := ask_good W hg hω hy
  simp only [hne t, ↓reduceIte] at hgood
  refine ⟨t, ht, hgood, ?_⟩
  change ghostNext t (.hash y) ω (ω.answerFn y) = _
  rw [ghostNext_hash hv hω y ω]
  simp only [ht.notAsked, hne t, or_self, ↓reduceIte]

/-! ## FORS sites -/

theorem instOpt_of_landed {I : Index} (hl : Landed I) : instOpt I = some (instOf I hl) := by
  simp only [instOpt, hl, ↓reduceDIte]

/-- The site of a FORS leaf input of a kept instance. -/
theorem hashCase_fleaf (v : Virt) {I : Index} (hl : Landed I) (κ : FTree) (t : FLeaf) (d : Digest) :
    hashCase v (tweakableHashInput v.parameter (.forsLeaf I κ t) (bytesLE hashBytes d)) =
      .leaf I (instOf I hl, κ, t) d := by
  have hp : HiddenGraph.parse v.parameter candidateActive
      (tweakableHashInput v.parameter (.forsLeaf I κ t) (bytesLE hashBytes d)) = some (.fleaf I κ t, d) :=
    (parse_some_iff _ _ _ _).2 ⟨rfl, trivial⟩
  have hs := H5.parse_isShort hp
  have hi := instOpt_of_landed hl
  unfold hashCase
  simp only [hs, not_true_eq_false, ↓reduceIte, hp, hi]

/-- The site of a pair input of a kept instance. -/
theorem hashCase_pair (v : Virt) {I : Index} (hl : Landed I) (κ : FTree) (nd : PairIndex) (a b : Digest) :
    hashCase v (pairInput v.parameter I κ nd a b) = .pair I nd (instOf I hl, κ, pairLeft nd) a b := by
  obtain ⟨hc0, -, hc, -⟩ := Params.code
  have hshort : Short.IsShort (pairInput v.parameter I κ nd a b) := by
    simp only [pairInput, Short.IsShort, Short.bound, tweakableHashInput_length', List.length_append,
      bytesLE_length hashBytes a, bytesLE_length hashBytes b, hc0, hc]
    omega
  have hp : HiddenGraph.parse v.parameter candidateActive (pairInput v.parameter I κ nd a b) = none := by
    refine parse_tweakable_none _ _ _ _ _ (fun address => ?_) (Position.domain_inRange _)
    cases address <;> simp [Address.position, Position.domain, pairPosition]
  have hq : V2.pairOf v (pairInput v.parameter I κ nd a b) = some (I, κ, nd, a, b) := by
    unfold V2.pairOf
    have hex : ∃ x : Index × FTree × PairIndex × Digest × Digest,
        pairInput v.parameter x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = pairInput v.parameter I κ nd a b :=
      ⟨(I, κ, nd, a, b), rfl⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    obtain ⟨h1, h2, h3, h4, h5⟩ := pairInput_injective hex.choose_spec
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5)))
  have hi := instOpt_of_landed hl
  generalize pairInput v.parameter I κ nd a b = y at hshort hp hq
  unfold hashCase
  simp only [hshort, not_true_eq_false, ↓reduceIte]
  generalize HiddenGraph.parse v.parameter candidateActive y = pp at hp ⊢
  subst hp
  generalize V2.pairOf v y = po at hq ⊢
  subst hq
  dsimp only
  rw [hi]

/-- A tweakable input at the FORS roots or at a FORS node above height one, with a payload of whole digests below
the hidden rows' length, is structural. -/
theorem hashCase_forsStruct (v : Virt) (dom : HashDomain)
    (hdom : (∃ I, dom = .forsRoots I) ∨ ∃ I κ lvl nd, lvl.val ≠ 0 ∧ dom = .forsNode I κ lvl nd)
    (hrange : dom.InRange) (payload : HashInput) (hlen : payload.length ≤ hashBytes * numChains)
    (hlen' : payload.length ≠ 2 * hashBytes + 56) :
    hashCase v (tweakableHashInput v.parameter dom payload) = .structural := by
  obtain ⟨-, -, hc, -⟩ := Params.code
  refine hashCase_tweakable v dom payload ?_ hrange ?_ ?_ ?_ hlen'
  · simp only [Short.IsShort, Short.bound, tweakableHashInput_length']
    omega
  · intro a
    rcases hdom with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> cases a <;> simp [Address.position, Position.domain]
  · intro I κ nd
    rcases hdom with ⟨_, rfl⟩ | ⟨_, _, lvl, _, hl0, rfl⟩
    · simp [pairPosition, Position.domain]
    · intro h
      simp only [pairPosition, Position.domain, HashDomain.forsNode.injEq] at h
      exact hl0 (by rw [← h.2.2.1]; rfl)
  · intro _ _ _
    rcases hdom with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> simp

/-! ## The ghost at FORS sites -/

/-- **A pair hit** (P1A Theorem 5.1, step 5; `ghostHash`'s pair branch): a good pair step whose answer is the pair's
label read canonical leaf values, and both leaves below the pair are labelled afterwards. -/
theorem fors_pair_step {v : Virt} {s : World} {y : HashInput} {ω : Sample} {ans : HashOutput} {I : Index}
    {nd : PairIndex} {t : LeafAt} {a b : Digest} (h : hashCase v y = .pair I nd t a b)
    (hb : ¬ (ghostHash v s y ω ans).IsBad)
    (hhit : truncateHash ans = truncateHash (pairLabel ω.remaining I t.2.1 nd)) :
    (a = ω.table (.fors I t.2.1 (pairLeft nd) 1) ∧ b = ω.table (.fors I t.2.1 (pairRight nd) 1)) ∧
      (ghostHash v s y ω ans).labIn (ghostHash v s y ω ans).views t.1 t.2.1 t.2.2 ∧
      (ghostHash v s y ω ans).labIn (ghostHash v s y ω ans).views t.1 t.2.1 (sib t.2.2) := by
  have hfm := ghostHash_fmono v s y ω ans
  unfold ghostHash at hb hfm ⊢
  rw [h] at hb hfm ⊢
  dsimp only at hb hfm ⊢
  by_cases hkt : s.ghost.labIn s.ghost.views t.1 t.2.1 t.2.2 <;>
    by_cases hku : s.ghost.labIn s.ghost.views t.1 t.2.1 (sib t.2.2) <;>
    by_cases hc : a = ω.table (.fors I t.2.1 (pairLeft nd) 1) ∧ b = ω.table (.fors I t.2.1 (pairRight nd) 1)
  all_goals simp only [hkt, hku, hc, hhit, and_self, and_true, true_and, not_true_eq_false, not_false_eq_true,
    or_self, or_true, true_or, ↓reduceIte] at hb hfm ⊢
  all_goals first
    | exact absurd (Or.inl rfl) hb
    | exact ⟨hfm.labIn hkt, hfm.labIn hku⟩
    | exact ⟨hfm.labIn hkt, Or.inr (Or.inr (Finset.mem_insert_self _ _))⟩
    | exact ⟨Or.inr (Or.inr (Finset.mem_insert_self _ _)), hfm.labIn hku⟩

/-- **A leaf hit** (P1A Theorem 5.1, step 5; `ghostHash`'s leaf branch): after a good leaf step whose answer is the
leaf's label, the leaf is opened, held, or preimaged. -/
theorem fors_leaf_step {v : Virt} {s : World} {y : HashInput} {ω : Sample} {ans : HashOutput} {I : Index}
    {t : LeafAt} {d : Digest} (h : hashCase v y = .leaf I t d) (hb : ¬ (ghostHash v s y ω ans).IsBad)
    (hhit : truncateHash ans = ω.table (.fors I t.2.1 t.2.2 1)) :
    t.2.2 ∈ HState.openedIn (ghostHash v s y ω ans).views t.1 t.2.1 ∨ t ∈ (ghostHash v s y ω ans).skH ∨
      t ∈ (ghostHash v s y ω ans).pre := by
  have hfm := ghostHash_fmono v s y ω ans
  have hcl : classifyHash v s y =
      if t.2.2 ∈ HState.openedIn s.ghost.views t.1 t.2.1 ∨ t ∈ s.ghost.skH then .hitOnly else .leafProbe t := by
    unfold classifyHash
    rw [h]
  unfold ghostHash at hb hfm ⊢
  rw [h] at hb hfm ⊢
  dsimp only at hb hfm ⊢
  rw [hcl] at hb hfm ⊢
  by_cases ho : t.2.2 ∈ HState.openedIn s.ghost.views t.1 t.2.1 ∨ t ∈ s.ghost.skH
  · simp only [ho, ↓reduceIte] at hb hfm ⊢
    rcases ho with ho | ho
    · exact Or.inl (hfm.opened ho)
    · exact Or.inr (Or.inl (hfm.2.1 ho))
  · simp only [ho, ↓reduceIte] at hb hfm ⊢
    by_cases hc : d = ω.table (.fors I t.2.1 t.2.2 0)
    · simp only [hc, ↓reduceIte]
      exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
    · simp only [hc, ↓reduceIte, hhit] at hb ⊢
      by_cases hl : s.ghost.labIn s.ghost.views t.1 t.2.1 t.2.2
      · simp only [hl, ↓reduceIte] at hb
        exact absurd (Or.inl rfl) hb
      · simp only [hl, ↓reduceIte]
        exact Or.inr (Or.inr (Finset.mem_insert_self _ _))

/-! ## Canonical FORS labels -/

/-- A FORS position at `level` above the leaves of a tree (V1 `GraphCorrectness.forsPosition`). -/
abbrev forsPos (I : Index) (κ : FTree) (level : ℕ) (hlevel : level ≤ forsHeight) (x : FLeaf) : Position :=
  GraphCorrectness.forsPosition I κ level hlevel x

theorem forsPos_congr {I : Index} {κ : FTree} {level : ℕ} {h h' : level ≤ forsHeight} {x x' : FLeaf}
    (hx : x.val = x'.val) : forsPos I κ level h x = forsPos I κ level h' x' := by
  rw [Fin.ext hx]

/-- The canonical input of `T_k`: the labels of the tree roots. -/
theorem canonInput_froots (ω : Sample) (I : Index) :
    canonInput ω (.froots I) = tweakableHashInput ω.parameter (.forsRoots I)
      (rootsPayload fun κ => truncateHash (labels ω (Position.froot I κ))) :=
  -- V1's `froots_input`, at an arbitrary oracle, seed and SHAKE table: the roots' slots read only the labels.
  @GraphCorrectness.froots_input _ ⟨fun _ => 0⟩ (fun _ => 0) ω.parameter 0 (labels ω) I

/-- The canonical input of a FORS node, ordered by the bit of a child. -/
theorem canonInput_forsOrdered (ω : Sample) (I : Index) (κ : FTree) (level : ℕ) (hlevel : level + 1 ≤ forsHeight)
    (current : FLeaf) (hcur : current.val < 2 ^ (forsHeight - level)) :
    canonInput ω (forsPos I κ (level + 1) hlevel ⟨current.val / 2, (Nat.div_le_self _ _).trans_lt current.isLt⟩) =
      tweakableHashInput ω.parameter (.forsNode I κ ⟨level, by omega⟩
          ⟨current.val / 2, (Nat.div_le_self _ _).trans_lt current.isLt⟩)
        (orderedPayload (current.val.testBit 0)
          (truncateHash (labels ω (forsPos I κ level (by omega) current)))
          (truncateHash (labels ω (forsPos I κ level (by omega)
            ⟨Nat.xor current.val 1, Nat.xor_lt_two_pow current.isLt
              (Nat.one_lt_two_pow (by have := Params.forsHeight_ge; omega))⟩)))) :=
  @GraphCorrectness.fors_input_ordered _ ⟨fun _ => 0⟩ (fun _ => 0) ω.parameter 0 (labels ω) I κ level hlevel current
    hcur

/-- The label of a pair is the sampled pair label (`HiddenBridge.labelsOf_pair`). -/
theorem labels_pair (ω : Sample) (I : Index) (κ : FTree) (nd : PairIndex) :
    labels ω (pairPosition I κ nd) = pairLabel ω.remaining I κ nd :=
  labelsOf_pair ω.keyOutput ω.highs ω.remaining (mix ω.fixed ω.table) I κ nd

/-- The position at the top of a tree is its root. -/
theorem forsPos_top (I : Index) (κ : FTree) (level : ℕ) (h : level ≤ forsHeight) (hl : level = forsHeight)
    (x : FLeaf) (hx : x.val = 0) : forsPos I κ level h x = Position.froot I κ := by
  have ha := Params.forsHeight_ge
  cases level with
  | zero => omega
  | succ n =>
      have hn : n = forsHeight - 1 := by omega
      subst hn
      simp [GraphCorrectness.forsPosition, Position.froot, rootLevel, hx]

/-- The position at height one above a leaf is the leaf's pair. -/
theorem forsPos_one (I : Index) (κ : FTree) (h : 1 ≤ forsHeight) (t : FLeaf) :
    forsPos I κ 1 h ⟨t.val / 2 ^ 1, (Nat.div_le_self _ _).trans_lt t.isLt⟩ =
      pairPosition I κ (HiddenGraph.pairOf t) := by
  have hlt := (HiddenGraph.pairOf t).isLt
  simp only [GraphCorrectness.forsPosition, pairPosition, HiddenGraph.pairOf, pow_one]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hlt)

/-! ## The FORS opening -/

/-- **The FORS opening** (P1A Theorem 5.1, step 5, Erratum 5). On a good path, an opening of a kept instance whose
recovery reaches the canonical FORS key, with all its queries in the history, has every leaf available in the
final ghost. -/
theorem fors_available {ω : Sample} (hω : ¬ ω.virt.Bad₀) {s : World} {F : SignedMessage}
    {log : QueryLog SigningSpec} (W : WinWitness ω s F log) (hg : PathGood s) (I : Index) (hl : Landed I)
    (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (hrun : ∀ y ∈ queriedInputs (impl ω)
      (forsRecover ω.virt.parameter I leaves opening : OracleComp HashSpec ForsKey),
      (⟨.hash y, ω.answerFn y⟩ : Entry) ∈ s.hist)
    (hkey : evalWithAnswerFn (impl ω) (forsRecover ω.virt.parameter I leaves opening : OracleComp HashSpec ForsKey) =
      truncateHash (labels ω (.froots I)))
    (κ : FTree) : leaves κ ∈ s.ghost.availIn s.ghost.views (instOf I hl) κ := by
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
        have h1 := ih (ℓ + 1) hlt (by omega) (by omega)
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
          exact (orderedPayload_injective _ hpl).1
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
  obtain ⟨tP, hP1, hbP, heP⟩ := site_ask W hg hω hmemP fun t' => by
    unfold classifyHash
    rw [hcaseP]
    simp
  have hhitP : truncateHash (ω.answerFn (pairInput ω.virt.parameter I κ nd A B)) =
      truncateHash (pairLabel ω.remaining I κ nd) := by
    rw [← hyP, ← hmv1]
    exact (merkleValue_succ f P _ _ _ _ 0).symm
  obtain ⟨hcanon, hlabL, hlabR⟩ := fors_pair_step hcaseP hbP hhitP
  have hfmP := hP1.fmono_final W.replay
  rw [heP] at hfmP
  have hfinL := hfmP.labIn hlabL
  have hfinR := hfmP.labIn hlabR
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
  have hfmL := hL1.fmono_final W.replay
  rw [heL] at hfmL
  have hsib : s.ghost.labIn s.ghost.views (instOf I hl) κ (sib t) := by
    rcases pair_cases t with ⟨hL, -⟩ | ⟨hR, -⟩
    · rw [hL]
      exact hfinR
    · rw [hR]
      have e : sib (pairRight nd) = pairLeft nd := sib_pairRight nd
      rw [e]
      exact hfinL
  rcases hleaf with ho | hs | hp
  · exact Or.inl (hfmL.opened ho)
  · exact Or.inr ⟨Or.inl (hfmL.2.1 hs), hsib⟩
  · exact Or.inr ⟨Or.inr (hfmL.2.2.1 hp), hsib⟩

end H5

end leanSphincs.V2
