module

public import Proof.V2.Front.RowHitOnly

@[expose] public section

/-!
# Swapping hidden table cells (the posterior "cell swap" library, hidden-table part; P1A L3.2)

The eager world's sample draws its coordinate table `ω.table` as `tableExtending (knownOf fixed) fresh`: the known
coordinates (chain tops, keys off the pruned graph) come from `fixed`, every other coordinate (chain values below the
top, FORS secrets and leaf values) is uniform and independent of the rest of the sample. A hidden cell `X` is such
an unknown coordinate. This file shows that under the posterior of the front-end game, `X` is uniform on the values
that no recorded test of the history excludes (P1A L3.2(a): `P(X ∈ T | state) ≤ |T| / (S − e)`).

The argument is a symmetry. A *table map* `Sample.mapTable e` changes only the table; the swap of two values `u`,
`u'` of one cell (`Sample.swapTable`) and the swap of two value pairs of two cells (`Sample.swapTable₂`, for the
joint exclusions of a FORS pair, PHASE1A-errata Erratum 3) are involutive table maps that act on unknown
coordinates only.

- `prior_mapTable`: such maps keep the prior (`HiddenMap`).
- `Sample.answerFn_table_congr`, `Sample.prepared_mapTable`, `Sample.virt_mapTable`: the oracle reads the table only
  through the row tests of its input (`answer_table_congr`); the prepared counter searches and the bookkeeping part
  of the sample never read it.
- `Sample.signAns_mapTable`, `ghostSign_mapTable`: the signer reads the table only where `GraphView.assembled`
  reveals it (`assembled_table_congr`), its scan and its ghost never.
- `weight_induction`: an induction principle along the replay of a state of positive weight.
- `weight_swap`: a table map that preserves each recorded step (its answer and its ghost) on the samples of positive
  weight preserves the posterior weight. The step obligation is local: the step's state, entry and ghost are fixed,
  and the successor ghost is not bad (`ghostNext_bad`: bad states only stay bad).
- `answerFn_of_mem_hist`: a repeated hash query of a state of positive weight has its logged answer.
- `cellMass_le_div_card`, `tsum_table_eq_le`, `post_table_mem_le`: exchangeable allowed values share the mass, so
  an allowed value of the cell has posterior probability at most `1/|A|` (`inv_card_le_aPE`: `≤ a_p` when the
  excluded values number at most `p`).
- `tsum_outside_event_le`, `post_outside_event_le`: the outside-cell law of `OutsideSwap.lean` relative to an event
  that the outside swaps leave alone (a hit given no contact, P1A L3.2(b)).
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

set_option maxRecDepth 10000

/-! ## Table maps and the prior -/

/-- The sample with its coordinate table mapped by `e`. -/
noncomputable def Sample.mapTable (e : HiddenGraph.Table → HiddenGraph.Table) (ω : Sample) : Sample :=
  { ω with table := e ω.table }

section MapFields

variable (e : HiddenGraph.Table → HiddenGraph.Table) (ω : Sample)

@[simp] theorem Sample.mapTable_keyOutput : (ω.mapTable e).keyOutput = ω.keyOutput := rfl
@[simp] theorem Sample.mapTable_fixed : (ω.mapTable e).fixed = ω.fixed := rfl
@[simp] theorem Sample.mapTable_highs : (ω.mapTable e).highs = ω.highs := rfl
@[simp] theorem Sample.mapTable_remaining : (ω.mapTable e).remaining = ω.remaining := rfl
@[simp] theorem Sample.mapTable_outside : (ω.mapTable e).outside = ω.outside := rfl
@[simp] theorem Sample.mapTable_table : (ω.mapTable e).table = e ω.table := rfl
@[simp] theorem Sample.mapTable_parameter : (ω.mapTable e).parameter = ω.parameter := rfl
@[simp] theorem Sample.mapTable_data : (ω.mapTable e).data = ω.data := rfl

end MapFields

theorem Sample.mapTable_involutive {e : HiddenGraph.Table → HiddenGraph.Table} (he : Function.Involutive e) :
    Function.Involutive (Sample.mapTable e) := fun ω => by
  cases ω
  simp only [Sample.mapTable, he _]

/-- A table map that acts on the unknown coordinates only: it commutes with completing a known part. -/
def HiddenMap (e : HiddenGraph.Table → HiddenGraph.Table) : Prop :=
  ∀ fixed fresh, e (tableExtending (knownOf fixed) fresh) = tableExtending (knownOf fixed) (e fresh)

/-- **The prior is invariant** under a bijective table map on the unknown coordinates (H2: they are uniform and
independent of the rest of the sample). -/
theorem prior_map_mapTable (e : HiddenGraph.Table ≃ HiddenGraph.Table) (he : HiddenMap e) :
    prior.map (Sample.mapTable e) = prior := by
  unfold prior
  rw [PMF.map_bind]; refine congrArg _ (funext fun k => ?_)
  rw [PMF.map_bind]; refine congrArg _ (funext fun fx => ?_)
  rw [PMF.map_bind]; refine congrArg _ (funext fun h => ?_)
  rw [PMF.map_bind]; refine congrArg _ (funext fun r => ?_)
  rw [PMF.map_bind]; refine congrArg _ (funext fun o => ?_)
  conv_rhs => rw [← unif_map_equiv e, PMF.map_comp]
  rw [PMF.map_comp]
  congr 1
  funext fresh
  simp only [Function.comp, Sample.mapTable, he fx fresh]

theorem prior_mapTable (e : HiddenGraph.Table ≃ HiddenGraph.Table) (he : HiddenMap e) (ω : Sample) :
    prior (Sample.mapTable e ω) = prior ω := by
  conv_lhs => rw [← prior_map_mapTable e he]
  rw [PMF.map_apply]
  have hinj : Function.Injective (Sample.mapTable e) := fun a b h => by
    cases a; cases b
    simp only [Sample.mapTable, Sample.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, e.injective h.2.2.2.2.2⟩
  simp only [hinj.eq_iff]
  exact (tsum_eq_single ω (fun b hb => ite_eq_right (Ne.symm hb))).trans (ite_eq_left rfl)

/-- An unknown coordinate is never fixed by the known part. -/
theorem tableExtending_unknown (fixed fresh : HiddenGraph.Table) {c : Coordinate} (hc : ¬ KnownCoordinate c) :
    tableExtending (knownOf fixed) fresh c = fresh c := by
  have h : knownOf fixed c = none := by
    by_contra h'
    exact hc ((knownOf_ne_none_iff fixed c).1 h')
  simp [tableExtending, h]

/-! ## The swap of one cell -/

/-- The table with the values `u` and `u'` of the cell `c` swapped. -/
noncomputable def tableSwapT (c : Coordinate) (u u' : Digest) (T : HiddenGraph.Table) : HiddenGraph.Table :=
  Function.update T c (Equiv.swap u u' (T c))

theorem tableSwapT_involutive (c : Coordinate) (u u' : Digest) : Function.Involutive (tableSwapT c u u') :=
  fun T => by simp [tableSwapT]

/-- The swap as a permutation of tables. -/
noncomputable def tableSwapE (c : Coordinate) (u u' : Digest) : HiddenGraph.Table ≃ HiddenGraph.Table :=
  (tableSwapT_involutive c u u').toPerm _

theorem hiddenMap_tableSwapT {c : Coordinate} (hc : ¬ KnownCoordinate c) (u u' : Digest) :
    HiddenMap (tableSwapT c u u') := fun fixed fresh => by
  funext c'
  by_cases h : c' = c
  · subst h
    simp only [tableSwapT, Function.update_self, tableExtending_unknown fixed _ hc]
  · have hk : tableExtending (knownOf fixed) (tableSwapT c u u' fresh) c' =
        ((knownOf fixed).toFn c').getD (tableSwapT c u u' fresh c') := rfl
    rw [tableSwapT, Function.update_of_ne h, hk, tableSwapT, Function.update_of_ne h]

/-- The sample with the values `u` and `u'` of the hidden cell `c` swapped. -/
noncomputable def Sample.swapTable (c : Coordinate) (u u' : Digest) (ω : Sample) : Sample :=
  ω.mapTable (tableSwapT c u u')

theorem Sample.swapTable_involutive (c : Coordinate) (u u' : Digest) :
    Function.Involutive (Sample.swapTable c u u') :=
  Sample.mapTable_involutive (tableSwapT_involutive c u u')

theorem prior_swapTable {c : Coordinate} (hc : ¬ KnownCoordinate c) (u u' : Digest) (ω : Sample) :
    prior (ω.swapTable c u u') = prior ω :=
  prior_mapTable (tableSwapE c u u') (hiddenMap_tableSwapT hc u u') ω

section SwapFields

variable (c : Coordinate) (u u' : Digest) (ω : Sample)

theorem Sample.swapTable_table_self : (ω.swapTable c u u').table c = Equiv.swap u u' (ω.table c) :=
  Function.update_self _ _ _

theorem Sample.swapTable_table_ne {c' : Coordinate} (h : c' ≠ c) : (ω.swapTable c u u').table c' = ω.table c' :=
  Function.update_of_ne h _ _

theorem Sample.swapTable_table_eq_iff : (ω.swapTable c u u').table c = u' ↔ ω.table c = u := by
  rw [Sample.swapTable_table_self, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

/-- A sample whose cell holds neither swapped value is fixed by the swap. -/
theorem Sample.swapTable_of_not_mem (h1 : ω.table c ≠ u) (h2 : ω.table c ≠ u') : ω.swapTable c u u' = ω := by
  cases ω
  simp only [Sample.swapTable, Sample.mapTable, tableSwapT, Sample.mk.injEq, true_and]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Function.update_eq_self]

/-- A test value outside the swapped pair sees the same comparison. -/
theorem Sample.swapTable_eq_iff_of_ne {d : Digest} (h1 : d ≠ u) (h2 : d ≠ u') :
    d = (ω.swapTable c u u').table c ↔ d = ω.table c := by
  rw [Sample.swapTable_table_self]
  constructor
  · intro h
    by_contra h'
    have hx : ω.table c = u ∨ ω.table c = u' := by
      by_contra hx
      push Not at hx
      rw [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2] at h
      exact h' h
    rcases hx with hx | hx
    · rw [hx, Equiv.swap_apply_left] at h; exact h2 h
    · rw [hx, Equiv.swap_apply_right] at h; exact h1 h
  · intro h
    rw [← h, Equiv.swap_apply_of_ne_of_ne h1 h2]

end SwapFields

/-! ## The joint swap of two cells (Erratum 3) -/

/-- The table with the value pairs `p` and `p'` of the cells `(cL, cR)` swapped. -/
noncomputable def tableSwapT₂ (cL cR : Coordinate) (p p' : Digest × Digest) (T : HiddenGraph.Table) :
    HiddenGraph.Table :=
  Function.update (Function.update T cL (Equiv.swap p p' (T cL, T cR)).1) cR (Equiv.swap p p' (T cL, T cR)).2

theorem tableSwapT₂_apply_L {cL cR : Coordinate} (hne : cL ≠ cR) (p p' : Digest × Digest) (T : HiddenGraph.Table) :
    tableSwapT₂ cL cR p p' T cL = (Equiv.swap p p' (T cL, T cR)).1 := by
  rw [tableSwapT₂, Function.update_of_ne hne, Function.update_self]

theorem tableSwapT₂_apply_R (cL cR : Coordinate) (p p' : Digest × Digest) (T : HiddenGraph.Table) :
    tableSwapT₂ cL cR p p' T cR = (Equiv.swap p p' (T cL, T cR)).2 := by
  rw [tableSwapT₂, Function.update_self]

theorem tableSwapT₂_apply_ne {cL cR c : Coordinate} (hL : c ≠ cL) (hR : c ≠ cR) (p p' : Digest × Digest)
    (T : HiddenGraph.Table) : tableSwapT₂ cL cR p p' T c = T c := by
  rw [tableSwapT₂, Function.update_of_ne hR, Function.update_of_ne hL]

theorem tableSwapT₂_pair {cL cR : Coordinate} (hne : cL ≠ cR) (p p' : Digest × Digest) (T : HiddenGraph.Table) :
    (tableSwapT₂ cL cR p p' T cL, tableSwapT₂ cL cR p p' T cR) = Equiv.swap p p' (T cL, T cR) := by
  rw [tableSwapT₂_apply_L hne, tableSwapT₂_apply_R]

theorem tableSwapT₂_involutive {cL cR : Coordinate} (hne : cL ≠ cR) (p p' : Digest × Digest) :
    Function.Involutive (tableSwapT₂ cL cR p p') := fun T => by
  funext c
  by_cases hL : c = cL
  · subst hL
    rw [tableSwapT₂_apply_L hne, tableSwapT₂_pair hne, Equiv.swap_apply_self]
  by_cases hR : c = cR
  · subst hR
    rw [tableSwapT₂_apply_R, tableSwapT₂_pair hne, Equiv.swap_apply_self]
  rw [tableSwapT₂_apply_ne hL hR, tableSwapT₂_apply_ne hL hR]

theorem hiddenMap_tableSwapT₂ {cL cR : Coordinate} (hL : ¬ KnownCoordinate cL) (hR : ¬ KnownCoordinate cR)
    (p p' : Digest × Digest) : HiddenMap (tableSwapT₂ cL cR p p') := fun fixed fresh => by
  funext c
  have hext : ∀ T : HiddenGraph.Table, tableExtending (knownOf fixed) T c =
      ((knownOf fixed).toFn c).getD (T c) := fun _ => rfl
  by_cases h1 : c = cR
  · subst h1
    simp only [tableSwapT₂, Function.update_self, tableExtending_unknown fixed _ hL,
      tableExtending_unknown fixed _ hR]
  by_cases h2 : c = cL
  · subst h2
    simp only [tableSwapT₂, Function.update_of_ne h1, Function.update_self, tableExtending_unknown fixed _ hL,
      tableExtending_unknown fixed _ hR]
  rw [tableSwapT₂, Function.update_of_ne h1, Function.update_of_ne h2, hext, hext, tableSwapT₂,
    Function.update_of_ne h1, Function.update_of_ne h2]

/-- The sample with the value pairs `p`, `p'` of the hidden cells `(cL, cR)` swapped. -/
noncomputable def Sample.swapTable₂ (cL cR : Coordinate) (p p' : Digest × Digest) (ω : Sample) : Sample :=
  ω.mapTable (tableSwapT₂ cL cR p p')

theorem Sample.swapTable₂_involutive {cL cR : Coordinate} (hne : cL ≠ cR) (p p' : Digest × Digest) :
    Function.Involutive (Sample.swapTable₂ cL cR p p') :=
  Sample.mapTable_involutive (tableSwapT₂_involutive hne p p')

theorem prior_swapTable₂ {cL cR : Coordinate} (hne : cL ≠ cR) (hL : ¬ KnownCoordinate cL)
    (hR : ¬ KnownCoordinate cR) (p p' : Digest × Digest) (ω : Sample) :
    prior (ω.swapTable₂ cL cR p p') = prior ω :=
  prior_mapTable ((tableSwapT₂_involutive hne p p').toPerm _) (hiddenMap_tableSwapT₂ hL hR p p') ω

/-! ## The oracle under a table map -/

/-- **The programmed oracle reads the table only through the row tests of its input**: the comparison of a row
input's value with its input coordinate (and, on a match, the output coordinate), and the canonicity of a pair
input. -/
theorem answer_table_congr (P : PublicParameter) (active : Address → Prop) (T T' : HiddenGraph.Table)
    (high : Address → Prefix.High) (label : Index → FTree → PairIndex → HashOutput)
    (outside : HashInput → HashOutput) (y : HashInput)
    (hrow : ∀ q, parse P active y = some q → (q.2 = T q.1.inputCoordinate ↔ q.2 = T' q.1.inputCoordinate) ∧
      (q.2 = T q.1.inputCoordinate → T q.1.outputCoordinate = T' q.1.outputCoordinate))
    (hpair : ∀ p, pairRow P label y = some p → (HiddenRows.PairCanon T p ↔ HiddenRows.PairCanon T' p)) :
    HiddenGraph.answer P active T high label outside y = HiddenGraph.answer P active T' high label outside y := by
  unfold HiddenGraph.answer
  cases hp : parse P active y with
  | none =>
      simp only [Option.elim]
      congr 1
      unfold HiddenRows.pairAnswer
      change (pairRow P label y).bind _ = (pairRow P label y).bind _
      cases hq : pairRow P label y with
      | none => rfl
      | some p =>
          simp only [Option.bind_some]
          by_cases hc : HiddenRows.PairCanon T p
          · rw [ite_eq_left hc, ite_eq_left ((hpair p hq).1 hc)]
          · rw [ite_eq_right hc, ite_eq_right (fun h => hc ((hpair p hq).2 h))]
  | some q =>
      simp only [Option.elim]
      obtain ⟨h1, h2⟩ := hrow q hp
      by_cases hc : q.2 = T q.1.inputCoordinate
      · rw [ite_eq_left hc, ite_eq_left (h1.1 hc), h2 hc]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (h1.2 h))]

/-- The sample's oracle after a table map, by the row tests of the input (`answer_table_congr`). -/
theorem Sample.answerFn_mapTable (e : HiddenGraph.Table → HiddenGraph.Table) (ω : Sample) (y : HashInput)
    (hrow : ∀ q, parse ω.parameter candidateActive y = some q →
      (q.2 = e ω.table q.1.inputCoordinate ↔ q.2 = ω.table q.1.inputCoordinate) ∧
      (q.2 = e ω.table q.1.inputCoordinate → e ω.table q.1.outputCoordinate = ω.table q.1.outputCoordinate))
    (hpair : ∀ p, pairRow ω.parameter (pairLabel ω.remaining) y = some p →
      (HiddenRows.PairCanon (e ω.table) p ↔ HiddenRows.PairCanon ω.table p)) :
    (ω.mapTable e).answerFn y = ω.answerFn y :=
  answer_table_congr _ _ _ _ _ _ _ y hrow hpair

/-- An input of no row and no pair row is answered off the table. -/
theorem Sample.answerFn_mapTable_of_plain (e : HiddenGraph.Table → HiddenGraph.Table) (ω : Sample) (y : HashInput)
    (hp : parse ω.parameter candidateActive y = none) (hq : pairRow ω.parameter (pairLabel ω.remaining) y = none) :
    (ω.mapTable e).answerFn y = ω.answerFn y :=
  Sample.answerFn_mapTable e ω y (fun q h => by rw [hp] at h; cases h) (fun p h => by rw [hq] at h; cases h)

/-- A tweakable input at an encoding address is no pair input. -/
theorem pairRow_encoding_none (P P' : PublicParameter) (label : Index → FTree → PairIndex → HashOutput)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (payload : HashInput) :
    pairRow P label (tweakableHashInput P' (.encoding lay tree leaf) payload) = none := by
  unfold pairRow
  refine dite_eq_right fun ⟨x, hx⟩ => ?_
  have hf := (tweakableInput_injective hx).1
  have hd := hashFields_injective (Position.domain_inRange _)
    (show HashDomain.InRange (HashDomain.encoding lay tree leaf) from trivial) hf
  simp [pairPosition, Position.domain] at hd

/-- A tweakable input at an encoding address is no row input. -/
theorem parse_encoding_none (P P' : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (payload : HashInput) : parse P candidateActive (tweakableHashInput P' (.encoding lay tree leaf) payload) = none :=
  parse_tweakable_none _ _ _ _ _ (fun address => by cases address <;> simp [Address.position, Position.domain])
    (by trivial)

/-- A message-digest input is no pair input. -/
theorem pairRow_digest_none (P P' : PublicParameter) (label : Index → FTree → PairIndex → HashOutput)
    (root : Digest) (m : Message) (R : Randomness) :
    pairRow P label (messageDigestInput P' root m R) = none := by
  unfold pairRow
  refine dite_eq_right fun ⟨x, hx⟩ => ?_
  refine messageDigestInput_ne_tweakable _ _ _ _ _ _ _ ?_ hx.symm
  have h1 := bytesLE_length hashBytes x.2.2.2.1
  have h2 := bytesLE_length hashBytes x.2.2.2.2
  rw [List.length_append]
  omega

/-- The sample's oracle at a message-digest input does not read the table. -/
theorem Sample.answerFn_mapTable_digest (e : HiddenGraph.Table → HiddenGraph.Table) (ω : Sample)
    (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness) :
    (ω.mapTable e).answerFn (messageDigestInput P root m R) = ω.answerFn (messageDigestInput P root m R) :=
  Sample.answerFn_mapTable_of_plain e ω _ (parse_digest_none _ _ _ _ _ _) (pairRow_digest_none _ _ _ _ _ _)

/-- The sample's oracle at an encoding input does not read the table. -/
theorem Sample.answerFn_mapTable_encoding (e : HiddenGraph.Table → HiddenGraph.Table) (ω : Sample)
    (P : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (payload : HashInput) :
    (ω.mapTable e).answerFn (tweakableHashInput P (.encoding lay tree leaf) payload) =
      ω.answerFn (tweakableHashInput P (.encoding lay tree leaf) payload) :=
  Sample.answerFn_mapTable_of_plain e ω _ (parse_encoding_none _ _ _ _ _ _) (pairRow_encoding_none _ _ _ _ _ _ _)

/-- The prepared counter searches read the oracle at encoding inputs only, so no table map changes them. -/
theorem Sample.prepared_mapTable (e : HiddenGraph.Table → HiddenGraph.Table) (ω : Sample) :
    (ω.mapTable e).prepared = ω.prepared := by
  funext key
  have h : ∀ c, (ω.mapTable e).answerFn (Completeness.encodeInput ω.parameter key.1 key.2.1 key.2.2
      (keyMessages ω.data key) c) = ω.answerFn (Completeness.encodeInput ω.parameter key.1 key.2.1 key.2.2
      (keyMessages ω.data key) c) := fun c => Sample.answerFn_mapTable_encoding e ω _ _ _ _ _
  unfold Sample.prepared
  simp only [Sample.mapTable_parameter, Sample.mapTable_data, h]

/-- The bookkeeping's part of the sample does not see a table map. -/
theorem Sample.virt_mapTable (e : HiddenGraph.Table → HiddenGraph.Table) (ω : Sample) :
    (ω.mapTable e).virt = ω.virt := by
  unfold Sample.virt
  rw [Sample.prepared_mapTable]
  rfl

/-! ## The signer under a table map -/

/-- The coordinates that the honest signature at `(m, R)` reads from the table (`GraphView.assembled`): the secret
of each opened leaf, the value of its sibling, and the chain values at each layer's codeword. -/
def AssembledReads (f : HashInput → HashOutput) (P : PublicParameter) (data : GraphView.PublicData) (m : Message)
    (R : Randomness) (c : Coordinate) : Prop :=
  let dg := evalWithAnswerFn f (Concrete.messageDigest P data.root m R : OracleComp HashSpec MessageDigest)
  (∃ κ, c = .fors (Concrete.digestIndex dg) κ (Concrete.digestLeaves dg κ) 0 ∨
      c = .fors (Concrete.digestIndex dg) κ (Concrete.sib (Concrete.digestLeaves dg κ)) 1) ∨
    ∃ found, GraphView.assembledEncodings f P data (Concrete.digestIndex dg) = some found ∧ ∃ lay chain,
      c = .chain lay (Concrete.treeIndexAt (Concrete.digestIndex dg) lay)
        (Concrete.leafIndexAt (Concrete.digestIndex dg) lay) chain ((found lay).2 chain)

/-- **The honest signature reads the table only where it reveals it** (`AssembledReads`). -/
theorem assembled_table_congr (f : HashInput → HashOutput) (P : PublicParameter) (data : GraphView.PublicData)
    (T T' : HiddenGraph.Table) (m : Message) (R : Randomness)
    (h : ∀ c, AssembledReads f P data m R c → T c = T' c) :
    GraphView.assembled f P data T m R = GraphView.assembled f P data T' m R := by
  unfold GraphView.assembled
  dsimp only
  cases hE : GraphView.assembledEncodings f P data (Concrete.digestIndex (evalWithAnswerFn f
      (Concrete.messageDigest P data.root m R : OracleComp HashSpec MessageDigest))) with
  | none => rfl
  | some found =>
      have hF : ∀ leaves, leaves = Concrete.digestLeaves (evalWithAnswerFn f
          (Concrete.messageDigest P data.root m R : OracleComp HashSpec MessageDigest)) →
          GraphView.assembledFors data T (Concrete.digestIndex (evalWithAnswerFn f
            (Concrete.messageDigest P data.root m R : OracleComp HashSpec MessageDigest))) leaves =
          GraphView.assembledFors data T' (Concrete.digestIndex (evalWithAnswerFn f
            (Concrete.messageDigest P data.root m R : OracleComp HashSpec MessageDigest))) leaves := by
        rintro _ rfl
        funext κ
        unfold GraphView.assembledFors
        rw [h _ (Or.inl ⟨κ, Or.inl rfl⟩), h _ (Or.inl ⟨κ, Or.inr rfl⟩)]
      have hV : GraphView.assembledValues T (Concrete.digestIndex (evalWithAnswerFn f
            (Concrete.messageDigest P data.root m R : OracleComp HashSpec MessageDigest))) found =
          GraphView.assembledValues T' (Concrete.digestIndex (evalWithAnswerFn f
            (Concrete.messageDigest P data.root m R : OracleComp HashSpec MessageDigest))) found := by
        funext lay chain
        exact h _ (Or.inr ⟨found, hE, lay, chain, rfl⟩)
      simp only [Option.map_some, hF _ rfl, hV]

/-- The signer's scan on a fixed oracle is the honest signature at its first landing. -/
theorem signLoopOut_table_congr (f : HashInput → HashOutput) (P : PublicParameter) (data : GraphView.PublicData)
    (T T' : HiddenGraph.Table) (m : Message) : ∀ (n : ℕ) (R0 : Randomness),
    (∀ R, Visited (landsAt f P data m) n R0 R → GraphView.assembled f P data T m R =
      GraphView.assembled f P data T' m R) →
    signLoopOut f P data T m n R0 = signLoopOut f P data T' m n R0
  | 0, _, _ => rfl
  | n + 1, R0, hV => by
      unfold signLoopOut
      split_ifs with hl
      · exact hV R0 (Or.inl rfl)
      · exact signLoopOut_table_congr f P data T T' m n (R0 + 1) fun R hR => hV R (Or.inr ⟨hl, hR⟩)

/-- **A table map that the honest signatures of a scan do not see keeps the signer's answer law.** -/
theorem Sample.signAns_mapTable (e : HiddenGraph.Table → HiddenGraph.Table) (ω : Sample) (m : Message)
    (R0 : Randomness) (sig : Option Signature)
    (hA : ∀ R, Visited (landsAt ω.answerFn ω.parameter ω.data m) digestAttemptLimit R0 R →
      GraphView.assembled ω.answerFn ω.parameter ω.data (e ω.table) m R =
        GraphView.assembled ω.answerFn ω.parameter ω.data ω.table m R) :
    (ω.mapTable e).signAns m (R0, sig) = ω.signAns m (R0, sig) := by
  rw [Sample.signAns_apply, Sample.signAns_apply]
  have h1 : signLoopOut (ω.mapTable e).answerFn ω.parameter ω.data (e ω.table) m digestAttemptLimit R0 =
      signLoopOut ω.answerFn ω.parameter ω.data (e ω.table) m digestAttemptLimit R0 :=
    signLoopOut_congr _ _ _ _ _ _ (fun key c => Sample.answerFn_mapTable_encoding e ω _ _ _ _ _) _ _
      fun R _ => Sample.answerFn_mapTable_digest e ω _ _ _ _
  have h2 := signLoopOut_table_congr ω.answerFn ω.parameter ω.data (e ω.table) ω.table m digestAttemptLimit R0 hA
  change unif Randomness R0 * (if sig = signLoopOut (ω.mapTable e).answerFn ω.parameter ω.data (e ω.table) m
    digestAttemptLimit R0 then 1 else 0) = _
  rw [h1, h2]

/-- The ghost of a signature reads only the scan's digests: no table map changes it. -/
theorem ghostSign_mapTable (e : HiddenGraph.Table → HiddenGraph.Table) (s : World) (m : Message) (ω : Sample)
    (R0 : Randomness) : ghostSign s m (ω.mapTable e) R0 = ghostSign s m ω R0 :=
  ghostSign_congr s m ω _ R0 rfl rfl fun _ _ => Sample.answerFn_mapTable_digest e ω _ _ _ _

/-! ## Ghost facts: bad states stay bad, probes only grow -/

theorem encodingNext_bad (σ : HState) (key : Key) (x w : Encoding) (h : σ.bad = true) :
    (encodingNext σ key x w).bad = true := by
  unfold encodingNext
  split_ifs
  · rfl
  · split <;> (try split_ifs) <;> simp [HState.addMark, HState.setBad, h]
  · exact h

theorem encodingNext_probes (σ : HState) (key : Key) (x w : Encoding) :
    (encodingNext σ key x w).probes = σ.probes := by
  unfold encodingNext
  split_ifs
  · rfl
  · split <;> (try split_ifs) <;> simp [HState.addMark, HState.setBad]
  · rfl

/-- A bad ghost stays bad after a hash query. -/
theorem ghostHash_bad (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput)
    (h : s.ghost.bad = true) : (ghostHash v s y ω ans).bad = true := by
  unfold ghostHash
  split
  · exact h
  all_goals dsimp only
  all_goals (repeat' split) <;>
    simp [HState.withProbe, HState.setBad, HState.setDepth, HState.useTicket, HState.addTicket, HState.addSkH,
      HState.addPre, HState.addLabH, HState.landDigest, HState.missDigest, encodingNext_bad, h]

/-- A hash query never removes a probe. -/
theorem ghostHash_probes_ge (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput) :
    s.ghost.probes ≤ (ghostHash v s y ω ans).probes := by
  unfold ghostHash
  split
  · exact le_rfl
  all_goals dsimp only
  all_goals (repeat' split) <;>
    simp [HState.withProbe, HState.setBad, HState.setDepth, HState.useTicket, HState.addTicket, HState.addSkH,
      HState.addPre, HState.addLabH, HState.landDigest, HState.missDigest, encodingNext_probes]

/-- A hash query at a chain or structural site is one more probe. -/
theorem ghostHash_probes_of_chain (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput)
    {key : Key} {i : ChainIndex} {j : ChainStep} {d : Digest} {x : Encoding}
    (hcase : hashCase v y = .chain key i j d x) : (ghostHash v s y ω ans).probes = s.ghost.probes + 1 := by
  rw [ghostHash, hcase]
  dsimp only
  (repeat' split) <;> simp [HState.withProbe, HState.setBad, HState.setDepth,
    HState.useTicket, HState.addTicket]

theorem ghostHash_probes_of_structural (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput)
    (hcase : hashCase v y = .structural) : (ghostHash v s y ω ans).probes = s.ghost.probes + 1 := by
  rw [ghostHash, hcase]
  dsimp only
  split_ifs <;> simp [HState.withProbe, HState.setBad]

theorem ghostSign_bad (s : World) (m : Message) (ω : Sample) (R0 : Randomness) (h : s.ghost.bad = true) :
    (ghostSign s m ω R0).bad = true := by
  unfold ghostSign
  dsimp only
  (repeat' split) <;> simp [HState.disclose, HState.markSigned, h]

theorem ghostSign_probes (s : World) (m : Message) (ω : Sample) (R0 : Randomness) :
    (ghostSign s m ω R0).probes = s.ghost.probes := by
  unfold ghostSign
  dsimp only
  (repeat' split) <;> simp [HState.disclose, HState.markSigned]

/-- **Bad states only stay bad** along the game. -/
theorem ghostNext_bad (s : World) (a : Act) (ω : Sample) (ans : a.Ans) (h : s.ghost.bad = true) :
    (ghostNext s a ω ans).bad = true := by
  unfold ghostNext
  split_ifs
  · exact h
  · split
    · split
      · exact ghostHash_bad _ _ _ _ _ h
      · exact h
    · exact ghostSign_bad _ _ _ _ h
    · exact h

/-- Probes only grow along the game. -/
theorem ghostNext_probes_ge (s : World) (a : Act) (ω : Sample) (ans : a.Ans) :
    s.ghost.probes ≤ (ghostNext s a ω ans).probes := by
  unfold ghostNext
  split_ifs
  · exact le_rfl
  · split
    · split
      · exact ghostHash_probes_ge _ _ _ _ _
      · exact le_rfl
    · exact (ghostSign_probes _ _ _ _).ge
    · exact le_rfl

/-- The ghost after a step of a trivial class. -/
theorem ghostNext_of_trivial (s : World) (a : Act) (ω : Sample) (ans : a.Ans) (h : (classifyCore s a).Trivial) :
    ghostNext s a ω ans = s.ghost := by
  unfold ghostNext
  rw [ite_eq_left h]

/-- A repeated hash query is free. -/
theorem classifyCore_hash_trivial_of_asked (s : World) (y : HashInput) (h : s.Asked y) :
    (classifyCore s (.hash y)).Trivial := by
  rw [classifyCore.eq_1]
  split
  · exact Or.inr (Or.inl rfl)
  · rw [ite_eq_left (Or.inr h)]
    exact Or.inr (Or.inl rfl)

/-! ## The replay along a state of positive weight -/

theorem replay_hist (ω : Sample) (l : List Entry) : (replay ω l).hist = l := by
  simpa [replay, World.init] using runFrom_hist ω World.init l

theorem weight_replay (ω : Sample) (l : List Entry) : weight (replay ω l) ω = prior ω * lik ω l := by
  unfold weight
  rw [replay_hist, ite_eq_left rfl]

theorem weight_init_eq_prior (ω : Sample) : weight World.init ω = prior ω := by
  simp [weight, replay, lik, runFrom, World.init]

theorem replay_of_weight_ne_zero {s : World} {ω : Sample} (h : weight s ω ≠ 0) : replay ω s.hist = s := by
  unfold weight at h
  split_ifs at h with hr
  · exact hr
  · exact absurd rfl h

/-- **Induction along the replay** of a state of positive weight: a property of the initial state that every
recorded step (live, of positive answer mass, with the bookkeeping's ghost) keeps holds at every state of positive
weight. -/
theorem weight_induction (ω : Sample) (Q : World → Prop) (h0 : Q World.init)
    (hstep : ∀ (s : World) (a : Act) (ans : a.Ans), weight s ω ≠ 0 → Q s → s.Live a →
      s.ansAt ω a ans ≠ 0 → Q (s.next a ans (ghostNext s a ω ans))) :
    ∀ s, weight s ω ≠ 0 → Q s := by
  suffices h : ∀ l, weight (replay ω l) ω ≠ 0 → Q (replay ω l) by
    intro s hw
    have hr := replay_of_weight_ne_zero hw
    rw [← hr]
    exact h s.hist (by rwa [hr])
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; exact h0
  | append_singleton l e ih =>
      intro hw
      have hrep : replay ω (l ++ [e]) = (replay ω l).extend e.1 ω e.2 := by
        simp only [replay]; rw [runFrom_append_single]
      have hlik : lik ω (l ++ [e]) = lik ω l *
          (if (replay ω l).Live e.1 then (replay ω l).ansAt ω e.1 e.2 else 0) := by
        simp only [lik, replay]; rw [runFrom_append_single]; rfl
      rw [weight_replay, hlik, ← mul_assoc] at hw
      have hw0 : weight (replay ω l) ω ≠ 0 := by rw [weight_replay]; exact left_ne_zero_of_mul hw
      have hF := right_ne_zero_of_mul hw
      have hL : (replay ω l).Live e.1 := by
        by_contra hL
        rw [ite_eq_right hL] at hF
        exact hF rfl
      rw [ite_eq_left hL] at hF
      rw [hrep, World.extend_eq_next]
      exact hstep _ e.1 e.2 hw0 (ih hw0) hL hF

/-- **A repeated hash query has its logged answer** at every sample of positive weight. -/
theorem answerFn_of_mem_hist {s : World} {ω : Sample} (hw : weight s ω ≠ 0) {y : HashInput} {a : HashOutput}
    (he : (⟨.hash y, a⟩ : Entry) ∈ s.hist) : ω.answerFn y = a := by
  refine weight_induction ω (fun s => ∀ a, (⟨.hash y, a⟩ : Entry) ∈ s.hist → ω.answerFn y = a)
    (fun a h => absurd h List.not_mem_nil) ?_ s hw a he
  intro s act ans _ ih _ hA a ha
  rw [World.next, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | ha
  · exact ih a ha
  · obtain ⟨rfl, hb⟩ := Sigma.mk.inj_iff.1 ha
    have hb' : ans = a := eq_of_heq hb.symm
    subst hb'
    change PMF.pure (ω.answerFn y) ans ≠ 0 at hA
    exact ((PMF.mem_support_pure_iff _ _).1 hA).symm

/-! ## The posterior weight under a table map -/

/-- **Swap invariance of the posterior weight.** A map `τ` of the samples that is an involution and keeps the prior
keeps the weight of a non-bad state `s` if every recorded step of the history (at a sample of positive weight, the
step's own ghost not bad) is answered alike and moves the ghost alike at `τ ω`. `P` carries the step obligations'
hypotheses and must pass to the state before the last step. -/
theorem weight_swap (τ : Sample → Sample) (hinv : Function.Involutive τ) (hprior : ∀ ω, prior (τ ω) = prior ω)
    (P : World → Prop) (hP : ∀ s a ans g, P (World.next s a ans g) → P s)
    (hstep : ∀ (s : World) (a : Act) (ans : a.Ans) (ω : Sample), P (s.next a ans (ghostNext s a ω ans)) →
      (ghostNext s a ω ans).bad = false → weight s ω ≠ 0 → weight s (τ ω) = weight s ω → s.Live a →
      s.ansAt ω a ans ≠ 0 →
      ghostNext s a (τ ω) ans = ghostNext s a ω ans ∧ s.ansAt (τ ω) a ans = s.ansAt ω a ans)
    (s : World) (hs : P s) (hb : s.ghost.bad = false) (ω : Sample) : weight s (τ ω) = weight s ω := by
  have key : ∀ ω, weight s ω ≠ 0 → weight s (τ ω) = weight s ω := by
    intro ω hw
    refine weight_induction ω (fun s => P s → s.ghost.bad = false → weight s (τ ω) = weight s ω) ?_ ?_ s hw hs
      hb
    · intro _ _
      rw [weight_init_eq_prior, weight_init_eq_prior, hprior]
    · intro s a ans hw hQ hL hA hP' hb'
      have hbs : s.ghost.bad = false := by
        cases hsb : s.ghost.bad
        · rfl
        · have := ghostNext_bad s a ω ans hsb
          change (ghostNext s a ω ans).bad = false at hb'
          rw [this] at hb'
          cases hb'
      have ih := hQ (hP _ _ _ _ hP') hbs
      obtain ⟨hg, hans⟩ := hstep s a ans ω hP' hb' hw ih hL hA
      rw [weight_next, weight_next, ite_eq_left hg, ite_eq_left rfl, ih, ite_eq_left hL, ite_eq_left hL, hans]
  by_cases hw : weight s ω = 0
  · by_cases hw' : weight s (τ ω) = 0
    · rw [hw, hw']
    · have h := key (τ ω) hw'
      rw [hinv ω] at h
      exact absurd (h.symm.trans hw) hw'
  · exact key ω hw

/-- The obligation of `weight_swap` at the steps that are no hash query: key generation, draws and the halt read
nothing the map changes, and a signature none of whose visited honest signatures reads a changed cell is
answered alike. -/
theorem step_mapTable_of_not_hash (e : HiddenGraph.Table → HiddenGraph.Table) (s : World) (a : Act) (ans : a.Ans)
    (ω : Sample) (hne : ∀ y, a ≠ .hash y)
    (hS : ∀ m (h : a = .sign m), ∀ R, Visited (landsAt ω.answerFn ω.parameter ω.data m) digestAttemptLimit
      (h ▸ ans).1 R → GraphView.assembled ω.answerFn ω.parameter ω.data (e ω.table) m R =
        GraphView.assembled ω.answerFn ω.parameter ω.data ω.table m R) :
    ghostNext s a (ω.mapTable e) ans = ghostNext s a ω ans ∧ s.ansAt (ω.mapTable e) a ans = s.ansAt ω a ans := by
  cases a with
  | hash y => exact absurd rfl (hne y)
  | keygen =>
      refine ⟨rfl, ?_⟩
      change PMF.pure (ω.mapTable e).virt ans = PMF.pure ω.virt ans
      rw [Sample.virt_mapTable]
  | draw n => exact ⟨rfl, rfl⟩
  | halt b => exact ⟨rfl, rfl⟩
  | sign m =>
      have hS' := hS m rfl
      refine ⟨?_, ?_⟩
      · unfold ghostNext
        split_ifs
        · rfl
        · exact ghostSign_mapTable e s m ω ans.1
      · dsimp only [World.ansAt]
        split
        · rfl
        · obtain ⟨R0, sig⟩ := ans
          exact Sample.signAns_mapTable e ω m R0 sig hS'



/-! ## The law of a hidden cell -/

section Generic

variable {Ω V : Type} [Fintype V] [DecidableEq V]

/-- **An allowed value has at most its share**: if every swap of two allowed values (`A`) keeps the weight and
moves the cell between them, each allowed value has weight at most `total / |A|` (P1A L3.2(a)). -/
theorem cellMass_le_div_card (w : Ω → ℝ≥0∞) (cell : Ω → V) (A : Finset V) (τ : V → V → Ω ≃ Ω)
    (hw : ∀ u ∈ A, ∀ u' ∈ A, ∀ ω, w (τ u u' ω) = w ω)
    (hc : ∀ u u' ω, cell (τ u u' ω) = u' ↔ cell ω = u) {d : V} (hd : d ∈ A) :
    cellMass w cell d ≤ (∑' ω, w ω) / A.card := by
  have heq : ∀ u ∈ A, cellMass w cell u = cellMass w cell d := fun u hu =>
    tsum_ite_eq_of_swap w cell u d (τ u d) (hw u hu d hd) (hc u d)
  have hsum : (A.card : ℝ≥0∞) * cellMass w cell d ≤ ∑' ω, w ω := by
    rw [tsum_eq_sum_cellMass w cell]
    calc (A.card : ℝ≥0∞) * cellMass w cell d = ∑ u ∈ A, cellMass w cell u := by
          rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u, cellMass w cell u := Finset.sum_le_sum_of_subset (Finset.subset_univ A)
  have hc0 : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨d, hd⟩).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
  exact hsum

end Generic

/-- **The posterior law of a hidden cell** (P1A L3.2(a)): if the swaps of any two values of the allowed set `A`
keep the posterior weight of `s`, an allowed value `d` of the cell `c` has weight at most `mass s / |A|`. -/
theorem tsum_table_eq_le (s : World) (c : Coordinate) (A : Finset Digest)
    (hA : ∀ u ∈ A, ∀ u' ∈ A, ∀ ω, weight s (ω.swapTable c u u') = weight s ω) {d : Digest} (hd : d ∈ A) :
    ∑' ω, (if ω.table c = d then weight s ω else 0) ≤ mass s / A.card :=
  cellMass_le_div_card (weight s) (fun ω => ω.table c) A (fun u u' => (Sample.swapTable_involutive c u u').toPerm _)
    (fun u hu u' hu' ω => hA u hu u' hu' ω) (fun u u' ω => Sample.swapTable_table_eq_iff c u u' ω) hd

/-- The posterior probability of the samples of an event. -/
theorem post_tsum_ite (s : World) (h0 : mass s ≠ 0) (E : Sample → Prop) :
    ∑' ω, (if E ω then s.post h0 ω else 0) = (∑' ω, if E ω then weight s ω else 0) * (mass s)⁻¹ := by
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun ω => ?_
  have hpost : s.post h0 ω = weight s ω * (mass s)⁻¹ := PMF.normalize_apply _ _ ω
  split_ifs <;> simp [hpost]

/-- The posterior law of a pushforward at one value. -/
theorem post_map_apply (s : World) (h0 : mass s ≠ 0) {β : Type} (G : Sample → β) (b : β) :
    (s.post h0).map G b = ∑' ω, (if G ω = b then s.post h0 ω else 0) := by
  rw [PMF.map_apply]
  exact tsum_congr fun ω => by simp only [eq_comm]

/-- **An event that forces an allowed value of a hidden cell** has posterior probability at most `1/|A|`. -/
theorem post_le_of_table_eq (s : World) (h0 : mass s ≠ 0) (E : Sample → Prop) (c : Coordinate) (A : Finset Digest)
    (hA : ∀ u ∈ A, ∀ u' ∈ A, ∀ ω, weight s (ω.swapTable c u u') = weight s ω) {d : Digest} (hd : d ∈ A)
    (himp : ∀ ω, weight s ω ≠ 0 → E ω → ω.table c = d) :
    ∑' ω, (if E ω then s.post h0 ω else 0) ≤ (A.card : ℝ≥0∞)⁻¹ := by
  rw [post_tsum_ite]
  calc (∑' ω, if E ω then weight s ω else 0) * (mass s)⁻¹
      ≤ (mass s / A.card) * (mass s)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ((tsum_le_tsum fun ω => ?_).trans (tsum_table_eq_le s c A hA hd))
          (by positivity)
        by_cases hw : weight s ω = 0
        · simp [hw]
        · by_cases hE : E ω
          · rw [ite_eq_left hE, ite_eq_left (himp ω hw hE)]
          · rw [ite_eq_right hE]; exact zero_le
    _ = (A.card : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.mul_inv_cancel h0 (mass_ne_top s), mul_one]

/-- The joint swap moves the value pair of the two cells between the swapped pairs. -/
theorem Sample.swapTable₂_pair_eq_iff {cL cR : Coordinate} (hne : cL ≠ cR) (p p' : Digest × Digest) (ω : Sample) :
    ((ω.swapTable₂ cL cR p p').table cL, (ω.swapTable₂ cL cR p p').table cR) = p' ↔
      (ω.table cL, ω.table cR) = p := by
  change (tableSwapT₂ cL cR p p' ω.table cL, tableSwapT₂ cL cR p p' ω.table cR) = p' ↔ _
  rw [tableSwapT₂_pair hne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

/-- **The posterior law of a hidden cell pair** (P1A L3.2(a) for the joint exclusions of a FORS pair,
PHASE1A-errata Erratum 3): if the joint swaps of any two pairs of the allowed set `A` keep the posterior weight of
`s`, an allowed pair `d` has weight at most `mass s / |A|`. -/
theorem tsum_table₂_eq_le (s : World) {cL cR : Coordinate} (hne : cL ≠ cR) (A : Finset (Digest × Digest))
    (hA : ∀ p ∈ A, ∀ p' ∈ A, ∀ ω, weight s (ω.swapTable₂ cL cR p p') = weight s ω) {d : Digest × Digest}
    (hd : d ∈ A) : ∑' ω, (if (ω.table cL, ω.table cR) = d then weight s ω else 0) ≤ mass s / A.card :=
  cellMass_le_div_card (weight s) (fun ω => (ω.table cL, ω.table cR)) A
    (fun p p' => (Sample.swapTable₂_involutive hne p p').toPerm _) (fun p hp p' hp' ω => hA p hp p' hp' ω)
    (fun p p' ω => Sample.swapTable₂_pair_eq_iff hne p p' ω) hd

/-- **An event that forces an allowed value pair of two hidden cells** has posterior probability at most
`1/|A|`. -/
theorem post_le_of_table₂_eq (s : World) (h0 : mass s ≠ 0) (E : Sample → Prop) {cL cR : Coordinate}
    (hne : cL ≠ cR) (A : Finset (Digest × Digest))
    (hA : ∀ p ∈ A, ∀ p' ∈ A, ∀ ω, weight s (ω.swapTable₂ cL cR p p') = weight s ω) {d : Digest × Digest}
    (hd : d ∈ A) (himp : ∀ ω, weight s ω ≠ 0 → E ω → (ω.table cL, ω.table cR) = d) :
    ∑' ω, (if E ω then s.post h0 ω else 0) ≤ (A.card : ℝ≥0∞)⁻¹ := by
  rw [post_tsum_ite]
  calc (∑' ω, if E ω then weight s ω else 0) * (mass s)⁻¹
      ≤ (mass s / A.card) * (mass s)⁻¹ := by
        refine mul_le_mul_of_nonneg_right
          ((tsum_le_tsum fun ω => ?_).trans (tsum_table₂_eq_le s hne A hA hd)) (by positivity)
        by_cases hw : weight s ω = 0
        · simp [hw]
        · by_cases hE : E ω
          · rw [ite_eq_left hE, ite_eq_left (himp ω hw hE)]
          · rw [ite_eq_right hE]; exact zero_le
    _ = (A.card : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.mul_inv_cancel h0 (mass_ne_top s), mul_one]

/-- A value excluded from no sample of positive weight has no posterior probability. -/
theorem post_eq_zero_of_imp (s : World) (h0 : mass s ≠ 0) (E : Sample → Prop)
    (himp : ∀ ω, weight s ω ≠ 0 → ¬ E ω) : ∑' ω, (if E ω then s.post h0 ω else 0) = 0 := by
  rw [post_tsum_ite]
  refine mul_eq_zero.2 (Or.inl (tsum_eq_zero_iff.2 fun ω => ?_))
  by_cases hw : weight s ω = 0
  · simp [hw]
  · rw [ite_eq_right (himp ω hw)]

/-- The digests number `2^144`. -/
theorem card_digest : Fintype.card Digest = 2 ^ 144 := by
  rw [Fintype.card_bitVec, digestBits_eq]

/-- **The rate of an allowed set**: if at most `p < 2^144` values are excluded, `1/|A| ≤ a_p`. -/
theorem inv_card_le_aPE (A : Finset Digest) (p : ℕ) (hp : p < 2 ^ 144) (hA : 2 ^ 144 ≤ A.card + p) :
    (A.card : ℝ≥0∞)⁻¹ ≤ aPE p := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := by
    have : 0 < A.card := by omega
    exact_mod_cast this
  have hS : Security.HiddenDebt.spaceReal - p ≤ (A.card : ℝ) := by
    unfold Security.HiddenDebt.spaceReal
    rw [digestBits_eq]
    have : ((2 ^ 144 : ℕ) : ℝ) ≤ (A.card : ℝ) + p := by exact_mod_cast hA
    push_cast at this
    linarith
  have hS0 : 0 < Security.HiddenDebt.spaceReal - p := by
    unfold Security.HiddenDebt.spaceReal
    rw [digestBits_eq]
    have : ((p : ℕ) : ℝ) < ((2 ^ 144 : ℕ) : ℝ) := by exact_mod_cast hp
    push_cast at this
    linarith
  unfold aPE aP
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hpos, one_div]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ hS0 hS)

/-- The allowed set of the values outside an excluded set, and its rate. -/
theorem inv_card_compl_le_aPE (E : Finset Digest) (p : ℕ) (hp : p < 2 ^ 144) (hE : E.card ≤ p) :
    ((Finset.univ \ E).card : ℝ≥0∞)⁻¹ ≤ aPE p := by
  refine inv_card_le_aPE _ p hp ?_
  rw [Finset.card_univ_sdiff, card_digest]
  have := E.card_le_univ
  rw [card_digest] at this
  omega

/-! ## The outside-cell law relative to an event -/

/-- **An unread outside cell is uniform given an event the outside swaps leave alone** (P1A L3.2(b), a hit given
no contact): the posterior weight of the samples of the event whose cell at `y` truncates into a target set of at
most `k` digests is at most `k ν` times the weight of the event. -/
theorem tsum_outside_event_le (s : World) (y : Eager.ShortIn) (E : Sample → Prop)
    (hE : ∀ u u' ω, OutsideUnread ω s.hist y.1 → (E (ω.swapOutside y u u') ↔ E ω))
    (T : Sample → Finset Digest) (hT : ∀ u u' ω, OutsideUnread ω s.hist y.1 → T (ω.swapOutside y u u') = T ω)
    (k : ℕ) (hk : ∀ ω, (T ω).card ≤ k) :
    ∑' ω, (if E ω ∧ OutsideUnread ω s.hist y.1 ∧ truncateHash (ω.outside y) ∈ T ω then weight s ω
      else 0) ≤
      k * nuE * ∑' ω, (if E ω then weight s ω else 0) := by
  let w : Sample → ℝ≥0∞ := fun ω => if OutsideUnread ω s.hist y.1 ∧ E ω then weight s ω else 0
  let S : Sample → Finset HashOutput := fun ω =>
    if OutsideUnread ω s.hist y.1 ∧ E ω then Finset.univ.filter fun h => truncateHash h ∈ T ω else ∅
  let τ : HashOutput → HashOutput → Sample ≃ Sample := fun u u' =>
    (Sample.swapOutside_involutive y u u').toPerm _
  have hcond : ∀ u u' ω, (OutsideUnread (τ u u' ω) s.hist y.1 ∧ E (τ u u' ω)) ↔
      (OutsideUnread ω s.hist y.1 ∧ E ω) := by
    intro u u' ω
    simp only [τ, Function.Involutive.coe_toPerm, outsideUnread_swapOutside]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hE u u' ω h1).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hE u u' ω h1).2 h2⟩
  have hw : ∀ u u' ω, w (τ u u' ω) = w ω := by
    intro u u' ω
    simp only [w]
    by_cases h : OutsideUnread ω s.hist y.1 ∧ E ω
    · rw [ite_eq_left ((hcond u u' ω).2 h), ite_eq_left h]
      exact weight_swapOutside y u u' ω s h.1
    · rw [ite_eq_right (fun h' => h ((hcond u u' ω).1 h')), ite_eq_right h]
  have hc : ∀ u u' ω,
      (fun ω : Sample => ω.outside y) (τ u u' ω) = u' ↔ (fun ω : Sample => ω.outside y) ω = u :=
    fun u u' ω => Sample.swapOutside_outside_eq_iff y u u' ω
  have hS : ∀ u u' ω, S (τ u u' ω) = S ω := by
    intro u u' ω
    simp only [S]
    by_cases h : OutsideUnread ω s.hist y.1 ∧ E ω
    · rw [ite_eq_left ((hcond u u' ω).2 h), ite_eq_left h]
      simp only [τ, Function.Involutive.coe_toPerm]
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT u u' ω h.1]
    · rw [ite_eq_right (fun h' => h ((hcond u u' ω).1 h')), ite_eq_right h]
  have heq := tsum_cell_mem_eq w (fun ω => ω.outside y) S τ hw hc hS
  have hcard : ∀ ω, ((S ω).card : ℝ≥0∞) * w ω ≤
      (k * 2 ^ (hashOutputBits - digestBits) : ℝ≥0∞) * (if E ω then weight s ω else 0) := by
    intro ω
    simp only [S, w]
    split_ifs with h h'
    · rw [card_filter_truncateHash_mem]
      push_cast
      gcongr
      exact_mod_cast hk ω
    · exact absurd h.2 h'
    · simp
    · simp
  calc ∑' ω, (if E ω ∧ OutsideUnread ω s.hist y.1 ∧ truncateHash (ω.outside y) ∈ T ω then weight s ω
        else 0)
      = ∑' ω, (if ω.outside y ∈ S ω then w ω else 0) := by
        refine tsum_congr fun ω => ?_
        simp only [S, w]
        by_cases h : OutsideUnread ω s.hist y.1 ∧ E ω
        · simp only [h, and_self, true_and, ↓reduceIte, Finset.mem_filter, Finset.mem_univ]
        · have h' : ¬ (E ω ∧ OutsideUnread ω s.hist y.1 ∧ truncateHash (ω.outside y) ∈ T ω) :=
            fun h' => h ⟨h'.2.1, h'.1⟩
          simp only [h, h', ↓reduceIte, Finset.notMem_empty]
    _ = (∑' ω, ((S ω).card : ℝ≥0∞) * w ω) / Fintype.card HashOutput := heq
    _ ≤ (∑' ω, (k * 2 ^ (hashOutputBits - digestBits) : ℝ≥0∞) * (if E ω then weight s ω else 0)) /
          Fintype.card HashOutput := ENNReal.div_le_div_right (tsum_le_tsum hcard) _
    _ = k * nuE * ∑' ω, (if E ω then weight s ω else 0) := by
        rw [ENNReal.tsum_mul_left, Fintype.card_bitVec, nuE_eq]
        have hsplit : (2 : ℝ≥0∞) ^ hashOutputBits =
            2 ^ (hashOutputBits - digestBits) * 2 ^ digestBits := by
          rw [← pow_add, Nat.sub_add_cancel digestBits_le_output]
        push_cast
        rw [hsplit, mul_comm (k : ℝ≥0∞), mul_assoc, ENNReal.mul_div_mul_left _ _ (by positivity)
          (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), ENNReal.div_eq_inv_mul]
        ring

/-- **A probe that is bad only when an unread outside cell hits a target, given an event** that the outside swaps
leave alone: its bad mass is at most `k ν` times the posterior probability of the event. -/
theorem post_outside_event_le (s : World) (h0 : mass s ≠ 0) (G : Sample → HState) (b : HState)
    (E : Sample → Prop) (y : Eager.ShortIn)
    (hE : ∀ u u' ω, OutsideUnread ω s.hist y.1 → (E (ω.swapOutside y u u') ↔ E ω))
    (T : Sample → Finset Digest) (hT : ∀ u u' ω, OutsideUnread ω s.hist y.1 → T (ω.swapOutside y u u') = T ω)
    (k : ℕ) (hk : ∀ ω, (T ω).card ≤ k)
    (himp : ∀ ω, weight s ω ≠ 0 → G ω = b →
      E ω ∧ OutsideUnread ω s.hist y.1 ∧ truncateHash (ω.outside y) ∈ T ω) :
    (s.post h0).map G b ≤ k * nuE * ∑' ω, (if E ω then s.post h0 ω else 0) := by
  rw [post_map_apply, post_tsum_ite, post_tsum_ite, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((tsum_le_tsum fun ω => ?_).trans (tsum_outside_event_le s y E hE T hT k hk))
    (by positivity)
  by_cases hw : weight s ω = 0
  · simp [hw]
  · by_cases hg : G ω = b
    · rw [ite_eq_left hg, ite_eq_left (himp ω hw hg)]
    · rw [ite_eq_right hg]; exact zero_le


/-! ## Structural targets under a change of one cell

The structural targets of a hash query (`compTable`, `TargetAssignment.targets`) read the coordinate table through
the canonical labels (`Assembly.labelsOf`) and the canonical inputs (`Graph.canonicalGraphInput`). A change of one
cell `c` changes the label of the position whose sampled answer holds `c` (`coordinateCell c = .inr p`) and the
canonical input of the positions that read it (`CanonReads`); every other entry of the target table stays. -/

/-- The canonical input of a position reads the cell `c`: its secret slot is `c`, or a child's label holds it. -/
def CanonReads (c : Coordinate) : Position → Prop
  | .chain lay tree leaf chain step =>
      if step.val = 0 then coordinateCell c = .inl (.inl (lay, tree, leaf, chain))
      else ∃ child ∈ (Position.chain lay tree leaf chain step).children,
        (Sum.inr child : SampleCell) = coordinateCell c
  | .fleaf index κ lf => coordinateCell c = .inl (.inr (.inl (index, κ, lf)))
  | .leaf lay tree leaf =>
      ∃ child ∈ (Position.leaf lay tree leaf).children, (Sum.inr child : SampleCell) = coordinateCell c
  | .node lay tree level idx =>
      ∃ child ∈ (Position.node lay tree level idx).children, (Sum.inr child : SampleCell) = coordinateCell c
  | .fnode index κ level nd =>
      ∃ child ∈ (Position.fnode index κ level nd).children, (Sum.inr child : SampleCell) = coordinateCell c
  | .froots index => ∃ child ∈ (Position.froots index).children, (Sum.inr child : SampleCell) = coordinateCell c

section TableChange

variable (K : HashOutput) (F : HiddenGraph.Table) (H : CoordinateHighs) (R : RemainingOutputs)

theorem assemble_update_ne (lows : HiddenGraph.Table) (c : Coordinate) (w : Digest) {cell : SampleCell}
    (hcell : cell ≠ coordinateCell c) :
    assemble (Function.update lows c w) H R cell = assemble lows H R cell := by
  by_cases hr : ∃ c', coordinateCell c' = cell
  · obtain ⟨c', rfl⟩ := hr
    have hne : c' ≠ c := fun h => hcell (by rw [h])
    rw [assemble_coordinate, assemble_coordinate, Function.update_of_ne hne]
  · push Not at hr
    have hout : cell ∉ Set.range coordinateCell := by
      rintro ⟨c', hc'⟩
      exact hr c' hc'
    exact (assemble_remaining _ H R ⟨cell, hout⟩).trans (assemble_remaining lows H R ⟨cell, hout⟩).symm

theorem surrogate_ne_coordinateCell (level : Fin maxLayerHeight) (c : Coordinate) :
    (Sum.inl (Sum.inr (Sum.inr level)) : SampleCell) ≠ coordinateCell c := by
  intro h
  have h' := coordinateAtCell_cell c
  rw [← h] at h'
  cases h'

theorem materialSurrogates_update (lows : HiddenGraph.Table) (c : Coordinate) (w : Digest) :
    GraphCorrectness.materialSurrogates (splitMaterial K H R (Function.update lows c w)) =
      GraphCorrectness.materialSurrogates (splitMaterial K H R lows) := by
  funext level
  exact congrArg truncateHash (assemble_update_ne H R lows c w (surrogate_ne_coordinateCell level c))

theorem labelsOf_update (lows : HiddenGraph.Table) (c : Coordinate) (w : Digest) {p : Position}
    (hp : (Sum.inr p : SampleCell) ≠ coordinateCell c) :
    Assembly.labelsOf (splitMaterial K H R (Function.update lows c w)) (splitAnswers H R (Function.update lows c w)) p =
      Assembly.labelsOf (splitMaterial K H R lows) (splitAnswers H R lows) p := by
  simp only [Assembly.labelsOf, Graph.completedLabels, materialSurrogates_update]
  split
  · exact assemble_update_ne H R lows c w hp
  · rfl

/-- The canonical input of a position that does not read the changed cell. -/
theorem canonicalGraphInput_update (lows : HiddenGraph.Table) (c : Coordinate) (w : Digest) (P : PublicParameter)
    {p : Position} (hp : ¬ CanonReads c p) :
    Graph.canonicalGraphInput P
        (GraphCorrectness.materialOts (splitMaterial K H R (Function.update lows c w)))
        (GraphCorrectness.materialFts (splitMaterial K H R (Function.update lows c w))) p
        (Assembly.labelsOf (splitMaterial K H R (Function.update lows c w))
          (splitAnswers H R (Function.update lows c w))) =
      Graph.canonicalGraphInput P (GraphCorrectness.materialOts (splitMaterial K H R lows))
        (GraphCorrectness.materialFts (splitMaterial K H R lows)) p
        (Assembly.labelsOf (splitMaterial K H R lows) (splitAnswers H R lows)) := by
  have hlab : ∀ child ∈ p.children, (Sum.inr child : SampleCell) ≠ coordinateCell c →
      truncateHash (Assembly.labelsOf (splitMaterial K H R (Function.update lows c w))
        (splitAnswers H R (Function.update lows c w)) child) =
      truncateHash (Assembly.labelsOf (splitMaterial K H R lows) (splitAnswers H R lows) child) :=
    fun child _ h => congrArg truncateHash (labelsOf_update K H R lows c w h)
  unfold Graph.canonicalGraphInput
  congr 2
  cases p with
  | chain lay tree leaf chain step =>
      simp only [CanonReads] at hp
      simp only [Graph.canonicalGraphSlots]
      split_ifs with h0
      · rw [ite_eq_left h0] at hp
        simp only [GraphCorrectness.materialOts, splitMaterial, joinedSecrets, Function.comp]
        rw [assemble_update_ne H R lows c w (Ne.symm hp)]
      · rw [ite_eq_right h0] at hp
        push Not at hp
        exact List.map_congr_left fun child hc => hlab child hc (Ne.symm (hp child hc).symm)
  | fleaf index κ lf =>
      simp only [CanonReads] at hp
      simp only [Graph.canonicalGraphSlots, GraphCorrectness.materialFts, splitMaterial, joinedSecrets,
        Function.comp]
      rw [assemble_update_ne H R lows c w (Ne.symm hp)]
  | leaf lay tree leaf =>
      simp only [CanonReads] at hp
      push Not at hp
      exact List.map_congr_left fun child hc => hlab child hc (hp child hc)
  | node lay tree level idx =>
      simp only [CanonReads] at hp
      push Not at hp
      exact List.map_congr_left fun child hc => hlab child hc (hp child hc)
  | fnode index κ level nd =>
      simp only [CanonReads] at hp
      push Not at hp
      exact List.map_congr_left fun child hc => hlab child hc (hp child hc)
  | froots index =>
      simp only [CanonReads] at hp
      push Not at hp
      exact List.map_congr_left fun child hc => hlab child hc (hp child hc)

/-- An unknown cell of the mixed table. -/
theorem mix_update_unknown (T : HiddenGraph.Table) {c : Coordinate} (hc : ¬ KnownCoordinate c) (w : Digest) :
    mix F (Function.update T c w) = Function.update (mix F T) c w := by
  funext c'
  by_cases h : c' = c
  · subst h
    simp [mix, hc]
  · simp only [mix, Function.update_of_ne h]

/-- **The target table off the changed cell**: at a position whose label does not hold the cell and whose canonical
input does not read it, a change of an unknown cell keeps the entry. -/
theorem compTable_update_eq (T : HiddenGraph.Table) (res : Concrete.OtsKey → Option (Counter × Encoding))
    {c : Coordinate} (hc : ¬ KnownCoordinate c) (w : Digest) (fields : TweakFields)
    (hf : ∀ p, Graph.positionAt fields = some p →
      (Sum.inr p : SampleCell) ≠ coordinateCell c ∧ ¬ CanonReads c p) :
    compTable K F H R (Function.update T c w) res fields = compTable K F H R T res fields := by
  unfold compTable materialT answersT
  rw [mix_update_unknown F T hc w]
  split
  · rename_i p hp
    obtain ⟨hl, hr⟩ := hf p hp
    unfold Graph.referenceTable
    rw [hp]
    dsimp only
    rw [materialSurrogates_update, labelsOf_update K H R _ c w hl,
      canonicalGraphInput_update K H R _ c w (truncateHash K) hr]
  · rfl

end TableChange

section Targets

variable (K : HashOutput) (F : HiddenGraph.Table) (H : CoordinateHighs) (R : RemainingOutputs)

/-- The target table at the fields of an active position: its canonical input and its truncated label. -/
theorem compTable_active (T : HiddenGraph.Table) (res : Concrete.OtsKey → Option (Counter × Encoding))
    (p : Position) (hp : PrunedGraph.active p) :
    compTable K F H R T res (hashDomainFields p.domain) =
      some ⟨some (Graph.canonicalGraphInput (truncateHash K)
          (GraphCorrectness.materialOts (materialT K F H R T)) (GraphCorrectness.materialFts (materialT K F H R T))
          p (Assembly.labelsOf (materialT K F H R T) (answersT F H R T))),
        truncateHash (Assembly.labelsOf (materialT K F H R T) (answersT F H R T) p)⟩ := by
  unfold compTable
  rw [(Graph.positionAt_some_iff _ p).2 rfl]
  exact Graph.referenceTable_active _ _ _ _ _ _ p hp

theorem targets_of_entry {P : PublicParameter} {tab : TargetAssignment.Table} {y : HashInput}
    {fields : TweakFields} (hf : TargetAssignment.parseFields P y = some fields) {e : TargetAssignment.Entry}
    (he : tab fields = some e) (hne : e.canonicalInput ≠ some y) :
    TargetAssignment.targets P tab y = {e.value} := by
  simp only [TargetAssignment.targets, hf, he, ite_eq_right hne]

theorem targets_congr_fields {P : PublicParameter} {tab tab' : TargetAssignment.Table} {y : HashInput}
    (h : ∀ fields, TargetAssignment.parseFields P y = some fields → tab' fields = tab fields) :
    TargetAssignment.targets P tab' y = TargetAssignment.targets P tab y := by
  unfold TargetAssignment.targets
  cases hf : TargetAssignment.parseFields P y with
  | none => rfl
  | some fields => simp only [h fields hf]

/-- The label of an active position whose sampled answer holds the unknown cell `c` truncates to `c`'s value. -/
theorem labelsOf_coordinate (T : HiddenGraph.Table) {c : Coordinate} (hc : ¬ KnownCoordinate c) {p : Position}
    (hcell : (Sum.inr p : SampleCell) = coordinateCell c) (hp : PrunedGraph.active p) :
    truncateHash (Assembly.labelsOf (materialT K F H R T) (answersT F H R T) p) = T c := by
  unfold materialT answersT Assembly.labelsOf
  rw [completed_active_label _ _ _ _ hp]
  simp only [splitAnswers, joinedLabels, Function.comp]
  rw [hcell, assemble_coordinate, Prefix.truncate_combine, mix, ite_eq_right hc]

end Targets

end leanSphincs.V2
