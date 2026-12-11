module

public import Proof.V2.Front.RowLeafProbe

@[expose] public section

/-!
# The FORS pair row

A FORS pair probe (`classifyHash v s y = .pairProbe t`) queries the input of the node of height 1 above the leaves
`t = L` and `sib t = R` of a kept tree, on two values `(a, b)`. It is canonical when `(a, b)` are the two leaves'
label cells `(X_L, X_R)`; off canon its answer is an unread outside cell, which hits the node's label with
probability `ν` (P1A L3.2(b), L3.7; Theorem 4.1 pair row).

- Both labels known: the probe is bad on an off-canon hit only.
- One label known: canon makes the hidden label held (`labH`). The hidden cell is uniform on the values that no
  recorded query excludes (P1A L3.2(a)), at most `p` of them, so canon has probability at most `a_p`.
- Neither label known: canon is bad. The pair of cells is uniform on the pairs that no recorded query excludes
  (PHASE1A-errata Erratum 3): a recorded probe of one leaf excludes a row of `S` pairs, a recorded pair query one
  pair, so at least `S (S − p) ≥ (S − p)²` pairs remain and canon has probability at most `2 a_p²`.

The swap of two value pairs of the two label cells (`Sample.swapTable₂`) keeps the posterior weight when no
recorded query tells them apart (`weight_swapPair`): the label cell of a leaf is read by the oracle at the leaf's
canonical row input (a contact, which holds the label) and at the pair input (canon), by the hazard successors at
the hits of the leaf's probes and at canon, and by the signer at a digest that opens the sibling. A hit or canon
at a hidden label holds it or is bad (`pairInv_of_weight`), so the excluded values carry no posterior mass.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

set_option maxRecDepth 10000

/-! ## The two leaves of a pair -/

theorem sib_eq_concreteSib (t : FLeaf) : sib t = Concrete.sib t := Fin.ext rfl

theorem sib_pairLeft' (nd : PairIndex) : sib (pairLeft nd) = pairRight nd :=
  (sib_eq_concreteSib _).trans (sib_pairLeft nd)

theorem pairLeft_ne_pairRight (nd nd' : PairIndex) : pairLeft nd ≠ pairRight nd' := fun h => by
  have := congrArg Fin.val h
  simp only [pairLeft, pairRight] at this
  omega

theorem pairLeft_inj {nd nd' : PairIndex} (h : pairLeft nd = pairLeft nd') : nd = nd' := by
  have := congrArg Fin.val h
  simp only [pairLeft] at this
  exact Fin.ext (by omega)

theorem pairRight_inj {nd nd' : PairIndex} (h : pairRight nd = pairRight nd') : nd = nd' := by
  have := congrArg Fin.val h
  simp only [pairRight] at this
  exact Fin.ext (by omega)

/-- A pair input is short. -/
theorem isShort_pairInput (P : PublicParameter) (I : Index) (κ : FTree) (nd : PairIndex) (a b : Digest) :
    Short.IsShort (pairInput P I κ nd a b) := by
  obtain ⟨-, -, hc, -⟩ := Params.code
  have ha := bytesLE_length hashBytes a
  have hb := bytesLE_length hashBytes b
  simp only [Short.IsShort, Short.bound, pairInput, tweakableHashInput_length', List.length_append, ha, hb, hc]
  omega

/-- The structural cache does not hold a pair input. -/
theorem structCache_pairInput_none (mat : SeedModel.Material) (ans : Graph.CanonicalGraphLabels)
    (P : PublicParameter) (I : Index) (κ : FTree) (nd : PairIndex) (a b : Digest) :
    structCache mat ans (pairInput P I κ nd a b) = none := by
  unfold structCache
  apply programGraphCache_empty_none
  intro pos hmem heq
  obtain ⟨-, -, hpair⟩ := (Graph.mem_graphOrder _ _).mp hmem
  unfold pairInput Graph.canonicalGraphInput at heq
  have hpos := Position.domain_injective (hashFields_injective (Position.domain_inRange _)
    (Position.domain_inRange _) (tweakableInput_injective heq).1)
  apply hpair
  rw [← hpos]
  exact isPairPosition_pair I κ nd

/-- **The answer at a pair input**: the node's label at canon, else the outside table's. -/
theorem Sample.answerFn_pairInput (ω : Sample) (I : Index) (κ : FTree) (nd : PairIndex) (a b : Digest) :
    ω.answerFn (pairInput ω.parameter I κ nd a b) =
      if ω.table (.fors I κ (pairLeft nd) 1) = a ∧ ω.table (.fors I κ (pairRight nd) 1) = b then
        pairLabel ω.remaining I κ nd
      else outsideAt ω.outside (pairInput ω.parameter I κ nd a b) := by
  have hcache := structCache_pairInput_none (splitMaterial ω.keyOutput ω.highs ω.remaining ω.fixed)
    (splitAnswers ω.highs ω.remaining ω.fixed) ω.parameter I κ nd a b
  unfold Sample.answerFn HiddenGraph.answer
  rw [parse_pairInput]
  simp only [Option.elim]
  rw [pairAnswer_pairInput]
  split_ifs
  · rfl
  · simp only [Option.getD_none, outsideFn, Eager.extend]
    rw [hcache, Option.getD_none]
    rfl

/-! ## The joint swap at the two label cells -/

section SwapCells

variable {cL cR : Coordinate} (p p' : Digest × Digest) (T : HiddenGraph.Table)

/-- A value outside the swapped first components is compared alike with the first cell. -/
theorem tableSwapT₂_L_iff (hne : cL ≠ cR) {z : Digest} (hz : z ≠ p.1 ∧ z ≠ p'.1) :
    (z = tableSwapT₂ cL cR p p' T cL ↔ z = T cL) := by
  rw [tableSwapT₂_apply_L hne]
  by_cases h1 : (T cL, T cR) = p
  · have h : T cL = p.1 := by rw [← h1]
    rw [h1, Equiv.swap_apply_left, h]
    exact ⟨fun h' => absurd h' hz.2, fun h' => absurd h' hz.1⟩
  · by_cases h2 : (T cL, T cR) = p'
    · have h : T cL = p'.1 := by rw [← h2]
      rw [h2, Equiv.swap_apply_right, h]
      exact ⟨fun h' => absurd h' hz.1, fun h' => absurd h' hz.2⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- A value outside the swapped second components is compared alike with the second cell. -/
theorem tableSwapT₂_R_iff {z : Digest} (hz : z ≠ p.2 ∧ z ≠ p'.2) :
    (z = tableSwapT₂ cL cR p p' T cR ↔ z = T cR) := by
  rw [tableSwapT₂_apply_R]
  by_cases h1 : (T cL, T cR) = p
  · have h : T cR = p.2 := by rw [← h1]
    rw [h1, Equiv.swap_apply_left, h]
    exact ⟨fun h' => absurd h' hz.2, fun h' => absurd h' hz.1⟩
  · by_cases h2 : (T cL, T cR) = p'
    · have h : T cR = p'.2 := by rw [← h2]
      rw [h2, Equiv.swap_apply_right, h]
      exact ⟨fun h' => absurd h' hz.1, fun h' => absurd h' hz.2⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Swapped pairs that agree on the first component keep the first cell. -/
theorem tableSwapT₂_L_of_eq (hne : cL ≠ cR) (h : p.1 = p'.1) : tableSwapT₂ cL cR p p' T cL = T cL := by
  rw [tableSwapT₂_apply_L hne]
  by_cases h1 : (T cL, T cR) = p
  · rw [h1, Equiv.swap_apply_left, ← h, ← h1]
  · by_cases h2 : (T cL, T cR) = p'
    · rw [h2, Equiv.swap_apply_right, h, ← h2]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Swapped pairs that agree on the second component keep the second cell. -/
theorem tableSwapT₂_R_of_eq (h : p.2 = p'.2) : tableSwapT₂ cL cR p p' T cR = T cR := by
  rw [tableSwapT₂_apply_R]
  by_cases h1 : (T cL, T cR) = p
  · rw [h1, Equiv.swap_apply_left, ← h, ← h1]
  · by_cases h2 : (T cL, T cR) = p'
    · rw [h2, Equiv.swap_apply_right, h, ← h2]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- A pair outside the swapped ones is compared alike with the two cells. -/
theorem tableSwapT₂_pair_iff (hne : cL ≠ cR) {q : Digest × Digest} (hq : q ≠ p ∧ q ≠ p') :
    (q = (tableSwapT₂ cL cR p p' T cL, tableSwapT₂ cL cR p p' T cR) ↔ q = (T cL, T cR)) := by
  rw [tableSwapT₂_pair hne]
  constructor
  · intro h
    rw [← Equiv.swap_apply_of_ne_of_ne hq.1 hq.2, h, Equiv.swap_apply_self]
  · intro h
    rw [← h, Equiv.swap_apply_of_ne_of_ne hq.1 hq.2]

end SwapCells

/-! ## Structural targets at a label cell

The label cell `fors I κ lf 1` of a FORS leaf is the label of the leaf's position and a slot of the canonical
input of the node of height 1 above it. -/

section LabelTargets

variable (I : Index) (κ : FTree) (lf : FLeaf)

theorem coordinateCell_fors1 : coordinateCell (.fors I κ lf 1) = .inr (.fleaf I κ lf) := by
  simp [coordinateCell]

/-- Only the node of height 1 above a leaf reads its label cell in its canonical input. -/
theorem isPairPosition_of_canonReads {p : Position} (h : CanonReads (.fors I κ lf 1) p) : IsPairPosition p := by
  cases p with
  | fnode I' κ' level nd =>
      simp only [CanonReads, coordinateCell_fors1] at h
      obtain ⟨child, hc, hch⟩ := h
      cases hch
      show level.val = 0
      by_contra hl
      simp only [Position.children, dite_eq_left (Nat.pos_of_ne_zero hl)] at hc
      simp at hc
  | node lay tree level idx =>
      simp only [CanonReads, coordinateCell_fors1] at h
      exfalso
      revert h
      simp only [Position.children]
      split_ifs <;> simp
  | _ =>
      simp only [CanonReads, coordinateCell_fors1] at h
      exfalso
      revert h
      simp [Position.children, Position.froot]

theorem fors1_not_known : ¬ KnownCoordinate (.fors I κ lf 1) := fun h => h

variable (K : HashOutput) (F : HiddenGraph.Table) (H : CoordinateHighs) (R : RemainingOutputs)

/-- **The structural targets at a leaf's fields**, off its row inputs: the leaf's label cell. -/
theorem targets_fleaf_fors1 (T : HiddenGraph.Table) (res : Concrete.OtsKey → Option (Counter × Encoding))
    (y : HashInput) (fields : TweakFields) (hf : TargetAssignment.parseFields (truncateHash K) y = some fields)
    (hpos : Graph.positionAt fields = some (.fleaf I κ lf))
    (hy : ∀ z, y ≠ HiddenGraph.input (truncateHash K) (.fleaf I κ lf, z)) :
    TargetAssignment.targets (truncateHash K) (compTable K F H R T res) y = {T (.fors I κ lf 1)} := by
  have hfe := (Graph.positionAt_some_iff fields _).1 hpos
  subst hfe
  rw [targets_of_entry hf (compTable_active K F H R T res (.fleaf I κ lf) trivial)]
  · rw [labelsOf_coordinate K F H R T (fors1_not_known I κ lf) (coordinateCell_fors1 I κ lf).symm trivial]
  · dsimp only
    rw [canonicalGraphInput_fleaf]
    exact fun h => hy _ (Option.some.inj h).symm

/-- **The structural targets after a change of a leaf's label cell**, at an input that is no pair input and whose
fields are not the leaf's. -/
theorem targets_update_fors1 (T : HiddenGraph.Table) (res : Concrete.OtsKey → Option (Counter × Encoding))
    (w : Digest) (y : HashInput)
    (hpair : ∀ I' κ' nd' a b, y ≠ pairInput (truncateHash K) I' κ' nd' a b)
    (hpos : ∀ fields, TargetAssignment.parseFields (truncateHash K) y = some fields →
      Graph.positionAt fields ≠ some (.fleaf I κ lf)) :
    TargetAssignment.targets (truncateHash K) (compTable K F H R (Function.update T (.fors I κ lf 1) w) res) y =
      TargetAssignment.targets (truncateHash K) (compTable K F H R T res) y := by
  unfold TargetAssignment.targets
  cases hf : TargetAssignment.parseFields (truncateHash K) y with
  | none => rfl
  | some fields =>
      dsimp only
      cases hp : Graph.positionAt fields with
      | none =>
          have h1 : compTable K F H R (Function.update T (.fors I κ lf 1) w) res fields =
              compTable K F H R T res fields := by
            unfold compTable
            rw [hp]
          rw [h1]
      | some p =>
          by_cases hr : CanonReads (.fors I κ lf 1) p
          · obtain ⟨I', κ', nd', rfl⟩ := pairPosition_of_isPair (isPairPosition_of_canonReads I κ lf hr)
            have hfe := (Graph.positionAt_some_iff fields _).1 hp
            subst hfe
            rw [compTable_active K F H R _ res (pairPosition I' κ' nd') trivial,
              compTable_active K F H R _ res (pairPosition I' κ' nd') trivial]
            dsimp only
            have hc : ∀ T' : HiddenGraph.Table, some (Graph.canonicalGraphInput (truncateHash K)
                (GraphCorrectness.materialOts (materialT K F H R T'))
                (GraphCorrectness.materialFts (materialT K F H R T')) (pairPosition I' κ' nd')
                (Assembly.labelsOf (materialT K F H R T') (answersT F H R T'))) ≠ some y := fun T' h =>
              hpair _ _ _ _ _ ((Option.some.inj h).symm.trans (HiddenGraph.canonicalGraphInput_pair (truncateHash K)
                (GraphCorrectness.materialOts (materialT K F H R T'))
                (GraphCorrectness.materialFts (materialT K F H R T'))
                (Assembly.labelsOf (materialT K F H R T') (answersT F H R T')) I' κ' nd'))
            rw [ite_eq_right (hc _), ite_eq_right (hc _)]
            unfold materialT answersT
            rw [mix_update_unknown F T (fors1_not_known I κ lf) w,
              labelsOf_update K H R _ _ w (by rw [coordinateCell_fors1]; simp [pairPosition])]
          · rw [compTable_update_eq K F H R T res (fors1_not_known I κ lf) w fields fun p' hp' => ?_]
            rw [hp] at hp'
            obtain rfl := Option.some.inj hp'
            refine ⟨fun hcell => hpos fields hf ?_, hr⟩
            rw [coordinateCell_fors1] at hcell
            cases hcell
            exact hp

end LabelTargets

/-! ## The swap of a pair's label cells -/

/-- A query whose hit reads the label of the leaf `lf` of tree `κ` of index `I` (kept instance `inst`): a probe of
the leaf's row, or a structural query at the leaf's fields. -/
def Touches (v : Virt) (I : Index) (inst : Inst) (κ : FTree) (lf : FLeaf) (y : HashInput) : Prop :=
  (∃ d, hashCase v y = .leaf I (inst, κ, lf) d) ∨
  (hashCase v y = .structural ∧ ∃ fields, TargetAssignment.parseFields v.parameter y = some fields ∧
    Graph.positionAt fields = some (.fleaf I κ lf))

section PairSwap

variable (I : Index) (κ : FTree) (nd : PairIndex)

theorem pairCells_ne : (Coordinate.fors I κ (pairLeft nd) 1) ≠ .fors I κ (pairRight nd) 1 := by
  simp [pairLeft_ne_pairRight]

/-- The label cells of another node of height 1 are not this node's. -/
theorem pairCells_ne_of_ne {I' : Index} {κ' : FTree} {nd' : PairIndex} (h : ¬ (I' = I ∧ κ' = κ ∧ nd' = nd))
    (lf : FLeaf) (hlf : lf = pairLeft nd' ∨ lf = pairRight nd') :
    (Coordinate.fors I' κ' lf 1) ≠ .fors I κ (pairLeft nd) 1 ∧
      (Coordinate.fors I' κ' lf 1) ≠ .fors I κ (pairRight nd) 1 := by
  refine ⟨fun he => h ?_, fun he => h ?_⟩ <;> simp only [Coordinate.fors.injEq] at he <;>
    obtain ⟨rfl, rfl, he, -⟩ := he <;> refine ⟨rfl, rfl, ?_⟩ <;> rcases hlf with rfl | rfl
  · exact pairLeft_inj he
  · exact absurd he.symm (pairLeft_ne_pairRight _ _)
  · exact absurd he (pairLeft_ne_pairRight _ _)
  · exact pairRight_inj he

variable (p p' : Digest × Digest)

theorem tableSwapT₂_L_iff' (T : HiddenGraph.Table) {z : Digest} (hz : p.1 ≠ p'.1 → z ≠ p.1 ∧ z ≠ p'.1) :
    (z = tableSwapT₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p' T
        (.fors I κ (pairLeft nd) 1) ↔
      z = T (.fors I κ (pairLeft nd) 1)) := by
  by_cases h : p.1 = p'.1
  · rw [tableSwapT₂_L_of_eq p p' T (pairCells_ne I κ nd) h]
  · exact tableSwapT₂_L_iff p p' T (pairCells_ne I κ nd) (hz h)

theorem tableSwapT₂_R_iff' (T : HiddenGraph.Table) {z : Digest} (hz : p.2 ≠ p'.2 → z ≠ p.2 ∧ z ≠ p'.2) :
    (z = tableSwapT₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p' T
        (.fors I κ (pairRight nd) 1) ↔
      z = T (.fors I κ (pairRight nd) 1)) := by
  by_cases h : p.2 = p'.2
  · rw [tableSwapT₂_R_of_eq p p' T h]
  · exact tableSwapT₂_R_iff p p' T (hz h)

/-- **The hazard successor of a hash query does not see the swap of a pair's label cells** if the hits of the
leaves' probes and the pair queries of the node are on values outside the swapped ones. -/
theorem ghostHash_swapPair (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput)
    (hP : ω.parameter = v.parameter) (inst : Inst) (hinst : instOpt I = some inst)
    (hL : p.1 ≠ p'.1 → Touches v I inst κ (pairLeft nd) y →
      truncateHash ans ≠ p.1 ∧ truncateHash ans ≠ p'.1)
    (hR : p.2 ≠ p'.2 → Touches v I inst κ (pairRight nd) y →
      truncateHash ans ≠ p.2 ∧ truncateHash ans ≠ p'.2)
    (hpair : ∀ a' b', y = pairInput v.parameter I κ nd a' b' → (a', b') ≠ p ∧ (a', b') ≠ p') :
    ghostHash v s y (ω.swapTable₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p') ans =
      ghostHash v s y ω ans := by
  have hT : (ω.swapTable₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p').table =
      tableSwapT₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p' ω.table := rfl
  have hne : ∀ {c : Coordinate}, c ≠ .fors I κ (pairLeft nd) 1 → c ≠ .fors I κ (pairRight nd) 1 →
      tableSwapT₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p' ω.table c = ω.table c :=
    fun h1 h2 => tableSwapT₂_apply_ne h1 h2 p p' ω.table
  rcases hashCase_cases v y with hcase | ⟨key, i, j, d, x, -, -, hcase⟩ |
      ⟨I', ⟨it, κt, lt⟩, d', -, hp, hcase⟩ | ⟨I', nd', t', a, b, hcase⟩ | ⟨m, R, hcase⟩ |
      ⟨key, x, hcase⟩ | ⟨hs, hp, hpr, -, -, hcase⟩
  · unfold ghostHash; rw [hcase]
  · unfold ghostHash
    rw [hcase, hT]
    dsimp only
    rw [hne (by simp) (by simp), hne (by simp) (by simp)]
  · have hit' := ((hashCase_spec v y).1 _ _ _ hcase).2.2
    dsimp only at hit'
    have hhit : (truncateHash ans = tableSwapT₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p'
        ω.table (.fors I' κt lt 1)) = (truncateHash ans = ω.table (.fors I' κt lt 1)) := by
      by_cases hl : Coordinate.fors I' κt lt 1 = .fors I κ (pairLeft nd) 1
      · simp only [Coordinate.fors.injEq] at hl
        obtain ⟨rfl, rfl, rfl, -⟩ := hl
        rw [hinst] at hit'
        obtain rfl := Option.some.inj hit'
        exact propext (tableSwapT₂_L_iff' I' κt nd p p' ω.table fun h => hL h (Or.inl ⟨d', hcase⟩))
      by_cases hr : Coordinate.fors I' κt lt 1 = .fors I κ (pairRight nd) 1
      · simp only [Coordinate.fors.injEq] at hr
        obtain ⟨rfl, rfl, rfl, -⟩ := hr
        rw [hinst] at hit'
        obtain rfl := Option.some.inj hit'
        exact propext (tableSwapT₂_R_iff' I' κt nd p p' ω.table fun h => hR h (Or.inl ⟨d', hcase⟩))
      rw [hne hl hr]
    unfold ghostHash
    rw [hcase, hT]
    dsimp only
    simp only [hhit, hne (c := .fors I' κt lt 0) (by simp) (by simp)]
  · obtain ⟨-, -, hpo, -, -⟩ := (hashCase_spec v y).2.1 _ _ _ _ _ hcase
    have hy := pairOf_spec hpo
    have hcanon : (a = tableSwapT₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p' ω.table
          (.fors I' t'.2.1 (pairLeft nd') 1) ∧
        b = tableSwapT₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p' ω.table
          (.fors I' t'.2.1 (pairRight nd') 1)) ↔
        (a = ω.table (.fors I' t'.2.1 (pairLeft nd') 1) ∧ b = ω.table (.fors I' t'.2.1 (pairRight nd') 1)) := by
      by_cases hsame : I' = I ∧ t'.2.1 = κ ∧ nd' = nd
      · obtain ⟨rfl, hκ, rfl⟩ := hsame
        rw [hκ] at hy ⊢
        have h := tableSwapT₂_pair_iff p p' ω.table (pairCells_ne I' κ nd') (hpair a b hy.symm)
        simp only [Prod.mk.injEq] at h
        exact h
      · obtain ⟨h1, h2⟩ := pairCells_ne_of_ne I κ nd hsame (pairLeft nd') (Or.inl rfl)
        obtain ⟨h3, h4⟩ := pairCells_ne_of_ne I κ nd hsame (pairRight nd') (Or.inr rfl)
        rw [hne h1 h2, hne h3 h4]
    unfold ghostHash
    rw [hcase, hT]
    dsimp only
    simp only [Sample.swapTable₂, Sample.mapTable_remaining]
    by_cases hh : truncateHash ans = truncateHash (pairLabel ω.remaining I' t'.2.1 nd') <;>
    by_cases hc : a = ω.table (.fors I' t'.2.1 (pairLeft nd') 1) ∧ b = ω.table (.fors I' t'.2.1 (pairRight nd') 1)
    · simp only [eq_true hc, eq_true (hcanon.2 hc), eq_true hh, not_true_eq_false, false_and, true_or, ↓reduceIte]
    · simp only [eq_false hc, eq_false (mt hcanon.1 hc), eq_true hh, not_false_eq_true, true_and, false_or,
        ↓reduceIte]
    · simp only [eq_true hc, eq_true (hcanon.2 hc), eq_false hh, not_true_eq_false, false_and, true_or, ↓reduceIte]
    · simp only [eq_false hc, eq_false (mt hcanon.1 hc), eq_false hh, not_false_eq_true, and_false, or_false,
        ↓reduceIte]
  · unfold ghostHash; rw [hcase]
  · unfold ghostHash; rw [hcase]
  · have hP' : v.parameter = truncateHash ω.keyOutput := hP.symm
    have hy : ∀ lf z, y ≠ HiddenGraph.input (truncateHash ω.keyOutput) (.fleaf I κ lf, z) := by
      rintro lf z rfl
      have h := (parse_some_iff (truncateHash ω.keyOutput) candidateActive _ (.fleaf I κ lf, z)).2 ⟨rfl, trivial⟩
      rw [hP'] at hp
      rw [hp] at h
      cases h
    have hnp : ∀ I' κ' nd' a b, y ≠ pairInput (truncateHash ω.keyOutput) I' κ' nd' a b := by
      rintro I' κ' nd' a b rfl
      unfold pairOf at hpr
      rw [dite_eq_left ⟨(I', κ', nd', a, b), by rw [hP']⟩] at hpr
      cases hpr
    have hprep : (ω.swapTable₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p').prepared =
        ω.prepared := Sample.prepared_mapTable _ ω
    have htg : (truncateHash ans ∈ TargetAssignment.targets v.parameter (compTable ω.keyOutput ω.fixed ω.highs
        ω.remaining (tableSwapT₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p' ω.table)
        ω.prepared) y) ↔ (truncateHash ans ∈ TargetAssignment.targets v.parameter
          (compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared) y) := by
      rw [hP']
      by_cases hfL : ∃ fields, TargetAssignment.parseFields v.parameter y = some fields ∧
          Graph.positionAt fields = some (.fleaf I κ (pairLeft nd))
      · obtain ⟨fields, hf, hpos⟩ := hfL
        rw [hP'] at hf
        rw [targets_fleaf_fors1 I κ _ _ _ _ _ _ _ y fields hf hpos (hy _),
          targets_fleaf_fors1 I κ _ _ _ _ _ _ _ y fields hf hpos (hy _), Finset.mem_singleton,
          Finset.mem_singleton]
        exact tableSwapT₂_L_iff' I κ nd p p' ω.table fun h =>
          hL h (Or.inr ⟨hcase, fields, by rw [hP']; exact hf, hpos⟩)
      by_cases hfR : ∃ fields, TargetAssignment.parseFields v.parameter y = some fields ∧
          Graph.positionAt fields = some (.fleaf I κ (pairRight nd))
      · obtain ⟨fields, hf, hpos⟩ := hfR
        rw [hP'] at hf
        rw [targets_fleaf_fors1 I κ _ _ _ _ _ _ _ y fields hf hpos (hy _),
          targets_fleaf_fors1 I κ _ _ _ _ _ _ _ y fields hf hpos (hy _), Finset.mem_singleton,
          Finset.mem_singleton]
        exact tableSwapT₂_R_iff' I κ nd p p' ω.table fun h =>
          hR h (Or.inr ⟨hcase, fields, by rw [hP']; exact hf, hpos⟩)
      rw [hP'] at hfL hfR
      unfold tableSwapT₂
      rw [targets_update_fors1 I κ (pairRight nd) _ _ _ _ _ _ _ y hnp
          fun fields hf hpos => hfR ⟨fields, hf, hpos⟩,
        targets_update_fors1 I κ (pairLeft nd) _ _ _ _ _ _ _ y hnp fun fields hf hpos => hfL ⟨fields, hf, hpos⟩]
    unfold ghostHash
    rw [hcase, hprep, hT]
    simp only [Sample.swapTable₂, Sample.mapTable_keyOutput, Sample.mapTable_fixed, Sample.mapTable_highs,
      Sample.mapTable_remaining]
    by_cases hm : truncateHash ans ∈ TargetAssignment.targets v.parameter
        (compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared) y
    · simp [hm, htg.2 hm]
    · simp [hm, mt htg.1 hm]

/-- The oracle after the swap of a pair's label cells, at an input that is no contact of a changed leaf and whose
pair test, if any, is outside the swapped pairs. -/
theorem Sample.answerFn_swapPair (ω : Sample) (y : HashInput)
    (hrowL : p.1 ≠ p'.1 → ∀ d, parse ω.parameter candidateActive y = some (.fleaf I κ (pairLeft nd), d) →
      d ≠ ω.table (.fors I κ (pairLeft nd) 0))
    (hrowR : p.2 ≠ p'.2 → ∀ d, parse ω.parameter candidateActive y = some (.fleaf I κ (pairRight nd), d) →
      d ≠ ω.table (.fors I κ (pairRight nd) 0))
    (hpair : ∀ a' b', y = pairInput ω.parameter I κ nd a' b' → (a', b') ≠ p ∧ (a', b') ≠ p') :
    (ω.swapTable₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p').answerFn y = ω.answerFn y := by
  have hne : ∀ {c : Coordinate}, c ≠ .fors I κ (pairLeft nd) 1 → c ≠ .fors I κ (pairRight nd) 1 →
      tableSwapT₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p' ω.table c = ω.table c :=
    fun h1 h2 => tableSwapT₂_apply_ne h1 h2 p p' ω.table
  have hin : ∀ q : Address, q.inputCoordinate ≠ .fors I κ (pairLeft nd) 1 ∧
      q.inputCoordinate ≠ .fors I κ (pairRight nd) 1 := fun q => by
    cases q <;> simp [Address.inputCoordinate]
  refine Sample.answerFn_mapTable _ ω y (fun q hq => ⟨?_, fun hc => ?_⟩) (fun pr hpr => ?_)
  · rw [hne (hin q.1).1 (hin q.1).2]
  · obtain ⟨q, z⟩ := q
    dsimp only at hc ⊢
    rw [hne (hin q).1 (hin q).2] at hc
    cases q with
    | chain lay tree leaf i j =>
        exact hne (by simp [Address.outputCoordinate]) (by simp [Address.outputCoordinate])
    | fleaf I' κ' lf' =>
        simp only [Address.outputCoordinate, Address.inputCoordinate] at hc ⊢
        by_cases hl : Coordinate.fors I' κ' lf' 1 = .fors I κ (pairLeft nd) 1
        · simp only [Coordinate.fors.injEq] at hl
          obtain ⟨rfl, rfl, rfl, -⟩ := hl
          by_cases h : p.1 = p'.1
          · exact tableSwapT₂_L_of_eq p p' ω.table (pairCells_ne I' κ' nd) h
          · exact absurd hc (hrowL h z hq)
        by_cases hr : Coordinate.fors I' κ' lf' 1 = .fors I κ (pairRight nd) 1
        · simp only [Coordinate.fors.injEq] at hr
          obtain ⟨rfl, rfl, rfl, -⟩ := hr
          by_cases h : p.2 = p'.2
          · exact tableSwapT₂_R_of_eq p p' ω.table h
          · exact absurd hc (hrowR h z hq)
        exact hne hl hr
  · obtain ⟨I', κ', nd', a, b, rfl, rfl⟩ := pairRow_some hpr
    unfold HiddenRows.PairCanon
    dsimp only
    by_cases hsame : I' = I ∧ κ' = κ ∧ nd' = nd
    · obtain ⟨rfl, rfl, rfl⟩ := hsame
      have h := tableSwapT₂_pair_iff p p' ω.table (pairCells_ne I' κ' nd') (hpair a b rfl)
      simp only [Prod.mk.injEq] at h
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨h3, h4⟩ := h.1 ⟨h1.symm, h2.symm⟩
        exact ⟨h3.symm, h4.symm⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨h3, h4⟩ := h.2 ⟨h1.symm, h2.symm⟩
        exact ⟨h3.symm, h4.symm⟩
    · obtain ⟨h1, h2⟩ := pairCells_ne_of_ne I κ nd hsame (pairLeft nd') (Or.inl rfl)
      obtain ⟨h3, h4⟩ := pairCells_ne_of_ne I κ nd hsame (pairRight nd') (Or.inr rfl)
      rw [hne h1 h2, hne h3 h4]

end PairSwap

/-! ## The signer and a label cell -/

/-- The honest signature reads a leaf's label cell only at a digest that opens the leaf's sibling. -/
theorem assembledReads_fors1 {f : HashInput → HashOutput} {P : PublicParameter} {data : GraphView.PublicData}
    {m : Message} {R : Randomness} {I : Index} {κ : FTree} {lf : FLeaf}
    (h : AssembledReads f P data m R (.fors I κ lf 1)) :
    Concrete.blockIndex (f (messageDigestInput P data.root m R)) = I ∧
      Concrete.digestLeaves (digestOfOutput (f (messageDigestInput P data.root m R))) κ = Concrete.sib lf := by
  unfold AssembledReads at h
  rw [eval_messageDigest] at h
  rcases h with ⟨κ', h | h⟩ | ⟨found, -, lay, chain, h⟩
  · simp at h
  · simp only [Coordinate.fors.injEq] at h
    obtain ⟨h1, h2, h3, -⟩ := h
    subst h2
    exact ⟨h1.symm, by rw [h3, Concrete.sib_sib]⟩
  · cases h

/-- A visited landing at the kept instance `inst` of the index `I` is disclosed: its leaves are opened. -/
theorem ghostSign_opens (s : World) (m : Message) (ω : Sample) (R0 R : Randomness) {I : Index} {inst : Inst}
    (hI : FrontInv ω s) (hinst : instOpt I = some inst)
    (hR : Visited (landsAt ω.answerFn ω.parameter ω.data m) digestAttemptLimit R0 R)
    (hbI : Concrete.blockIndex (ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)) = I) (κ : FTree) :
    Concrete.digestLeaves (digestOfOutput (ω.answerFn (messageDigestInput ω.parameter ω.data.root m R))) κ ∈
      HState.openedIn (ghostSign s m ω R0).views inst κ := by
  have hland : landsAt ω.answerFn ω.parameter ω.data m R := by
    unfold landsAt
    rw [hbI]
    exact landed_of_instOpt hinst
  have hfun : landsAt ω.answerFn ω.parameter ω.data m =
      fun R => LandsOut (ω.answerFn (messageDigestInput ω.parameter ω.data.root m R)) := rfl
  rw [hfun] at hR hland
  have hscan := scanFirst_of_visited
    (fun R => LandsOut (ω.answerFn (messageDigestInput ω.parameter ω.data.root m R))) digestAttemptLimit
    R0 R hR hland
  obtain ⟨d, hd, hdv⟩ := ghostSign_discloses s m ω R0 R _ hI.cache hscan (viewOf_of_blockIndex hbI hinst)
  exact ⟨d, hd, by rw [hdv], by rw [hdv]⟩

/-! ## The posterior weight under the swap of a pair's label cells -/

/-- The facts of a state that a swap of one leaf's label cell between the values `u`, `u'` needs: no ghost so far
holds the label, and no recorded hit of the leaf's label is on `u` or `u'`. -/
def SideClear (v : Virt) (I : Index) (inst : Inst) (κ : FTree) (lf : FLeaf) (u u' : Digest) (s : World) : Prop :=
  (∀ g ∈ s.trail ++ [s.ghost], ¬ g.labIn g.views inst κ lf) ∧
  (∀ y a, (⟨.hash y, a⟩ : Entry) ∈ s.hist → Touches v I inst κ lf y →
    truncateHash a ≠ u ∧ truncateHash a ≠ u')

/-- The facts of a state that the swap of the value pairs `p`, `p'` of the label cells of the node `nd` of tree `κ`
of index `I` (kept instance `inst`) needs: the key is `v`, each changed leaf is clear (`SideClear`), and no
recorded pair query of the node tested `p` or `p'`. -/
def PairClear (v : Virt) (I : Index) (inst : Inst) (κ : FTree) (nd : PairIndex) (p p' : Digest × Digest)
    (s : World) : Prop :=
  (∀ v', virtOf s.hist = some v' → v' = v) ∧
  (p.1 ≠ p'.1 → SideClear v I inst κ (pairLeft nd) p.1 p'.1 s) ∧
  (p.2 ≠ p'.2 → SideClear v I inst κ (pairRight nd) p.2 p'.2 s) ∧
  (∀ y a, (⟨.hash y, a⟩ : Entry) ∈ s.hist → ∀ a' b', y = pairInput v.parameter I κ nd a' b' →
    (a', b') ≠ p ∧ (a', b') ≠ p')

theorem sideClear_prev {v : Virt} {I : Index} {inst : Inst} {κ : FTree} {lf : FLeaf} {u u' : Digest}
    {s : World} {a : Act} {ans : a.Ans} {g : HState}
    (h : SideClear v I inst κ lf u u' (World.next s a ans g)) : SideClear v I inst κ lf u u' s :=
  ⟨fun g' hg' => h.1 g' (List.mem_append_left _ hg'), fun y a' he => h.2 y a' (List.mem_append_left _ he)⟩

theorem pairClear_prev {v : Virt} {I : Index} {inst : Inst} {κ : FTree} {nd : PairIndex} {p p' : Digest × Digest}
    {s : World} {a : Act} {ans : a.Ans} {g : HState}
    (h : PairClear v I inst κ nd p p' (World.next s a ans g)) : PairClear v I inst κ nd p p' s :=
  ⟨fun v' hv' => h.1 v' (virtOf_append_of_some _ hv'), fun hne => sideClear_prev (h.2.1 hne),
    fun hne => sideClear_prev (h.2.2.1 hne), fun y a' he => h.2.2.2 y a' (List.mem_append_left _ he)⟩

/-- The obligation of `weight_swap` at a signing query: the signer reads a leaf's label cell only at a digest that
opens the leaf's sibling, and the step's ghost does not hold a changed label. -/
theorem step_swapPair_sign (v : Virt) (I : Index) (inst : Inst) (κ : FTree) (nd : PairIndex) (hbad0 : ¬ v.Bad₀)
    (hinst : instOpt I = some inst) (p p' : Digest × Digest) (s : World) (m : Message)
    (ans : Randomness × Option Signature) (ω : Sample) (hv : virtOf s.hist = some v) (hw : weight s ω ≠ 0)
    (hopenL : p.1 ≠ p'.1 → ¬ (ghostNext s (.sign m) ω ans).labIn (ghostNext s (.sign m) ω ans).views inst κ
      (pairLeft nd))
    (hopenR : p.2 ≠ p'.2 → ¬ (ghostNext s (.sign m) ω ans).labIn (ghostNext s (.sign m) ω ans).views inst κ
      (pairRight nd)) :
    ghostNext s (.sign m) (ω.swapTable₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p') ans =
        ghostNext s (.sign m) ω ans ∧
      s.ansAt (ω.swapTable₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p') (.sign m) ans =
        s.ansAt ω (.sign m) ans := by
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
      rw [hg] at hopenL hopenR
      have key : ∀ R, Visited (landsAt ω.answerFn ω.parameter ω.data m) digestAttemptLimit R0 R →
          GraphView.assembled ω.answerFn ω.parameter ω.data
            (tableSwapT₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p' ω.table) m R =
            GraphView.assembled ω.answerFn ω.parameter ω.data ω.table m R := fun R hR =>
        assembled_table_congr _ _ _ _ _ m R fun c hc => by
          by_cases hcL : c = .fors I κ (pairLeft nd) 1
          · subst hcL
            by_cases h : p.1 = p'.1
            · exact tableSwapT₂_L_of_eq p p' ω.table (pairCells_ne I κ nd) h
            · exfalso
              obtain ⟨hbI, hleaf⟩ := assembledReads_fors1 hc
              have ho := ghostSign_opens s m ω R0 R hI hinst hR hbI κ
              rw [hleaf, ← sib_eq_concreteSib] at ho
              exact hopenL h (Or.inr (Or.inl ho))
          by_cases hcR : c = .fors I κ (pairRight nd) 1
          · subst hcR
            by_cases h : p.2 = p'.2
            · exact tableSwapT₂_R_of_eq p p' ω.table h
            · exfalso
              obtain ⟨hbI, hleaf⟩ := assembledReads_fors1 hc
              have ho := ghostSign_opens s m ω R0 R hI hinst hR hbI κ
              rw [hleaf, ← sib_eq_concreteSib] at ho
              exact hopenR h (Or.inr (Or.inl ho))
          exact tableSwapT₂_apply_ne hcL hcR p p' ω.table
      rw [show ω.swapTable₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p' =
        ω.mapTable (tableSwapT₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p') from rfl]
      exact Sample.signAns_mapTable _ ω m R0 sig key

/-- **The swap of two clear value pairs of a pair's label cells keeps the posterior weight** (P1A L3.2(a),
PHASE1A-errata Erratum 3): the oracle reads the cells only at a contact of the leaves' rows and at the node's pair
input, the hazard successors at the hits of the leaves' probes and at canon, and the signer at a digest that opens a
sibling. -/
theorem weight_swapPair (v : Virt) (I : Index) (inst : Inst) (κ : FTree) (nd : PairIndex) (hbad0 : ¬ v.Bad₀)
    (hinst : instOpt I = some inst) (p p' : Digest × Digest) (s : World)
    (hs : PairClear v I inst κ nd p p' s) (hb : s.ghost.bad = false) (ω : Sample) :
    weight s (ω.swapTable₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) p p') = weight s ω := by
  refine weight_swap _ (Sample.swapTable₂_involutive (pairCells_ne I κ nd) p p')
    (prior_swapTable₂ (pairCells_ne I κ nd) (fors1_not_known I κ _) (fors1_not_known I κ _) p p')
    (PairClear v I inst κ nd p p') (fun s a ans g h => pairClear_prev h) ?_ s hs hb ω
  intro s a ans ω hP _ hw hw' hL _
  have hI := frontInv_of_weight hw
  have hvirt : ∀ v', virtOf s.hist = some v' → v' = v := fun v' hv' => hP.1 v' (virtOf_append_of_some _ hv')
  have hpost : ghostNext s a ω ans ∈ (s.next a ans (ghostNext s a ω ans)).trail ++
      [(s.next a ans (ghostNext s a ω ans)).ghost] := List.mem_append_right _ (List.mem_singleton_self _)
  have hcur : s.ghost ∈ (s.next a ans (ghostNext s a ω ans)).trail ++
      [(s.next a ans (ghostNext s a ω ans)).ghost] :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  cases a with
  | hash y =>
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 (hL.resolve_left (fun h => by cases h))
      obtain rfl := hvirt v' hv'
      have hω := virt_eq_of_weight_ne_zero hv' hw
      have hPar : ω.parameter = v'.parameter := by rw [← hω]; rfl
      have hmem : (⟨.hash y, ans⟩ : Entry) ∈ (s.next (.hash y) ans (ghostNext s (.hash y) ω ans)).hist :=
        List.mem_append_right _ (List.mem_singleton_self _)
      by_cases hask : s.Asked y
      · obtain ⟨a0, he⟩ := (asked_iff_mem s y).1 hask
        have ht := classifyCore_hash_trivial_of_asked s y hask
        refine ⟨by rw [ghostNext_of_trivial s (.hash y) _ ans ht, ghostNext_of_trivial s (.hash y) _ ans ht], ?_⟩
        change PMF.pure ((ω.swapTable₂ _ _ p p').answerFn y) ans = PMF.pure (ω.answerFn y) ans
        rw [answerFn_of_mem_hist (by rw [hw']; exact hw) he, answerFn_of_mem_hist hw he]
      refine ⟨?_, ?_⟩
      · by_cases ht : (classifyCore s (.hash y)).Trivial
        · rw [ghostNext_of_trivial s (.hash y) _ ans ht, ghostNext_of_trivial s (.hash y) _ ans ht]
        · refine (ghostNext_hash s y v' hv' ht _ ans).trans (Eq.trans ?_ (ghostNext_hash s y v' hv' ht ω ans).symm)
          exact ghostHash_swapPair I κ nd p p' v' s y ω ans hPar inst hinst
            (fun h ht => (hP.2.1 h).2 y ans hmem ht) (fun h ht => (hP.2.2.1 h).2 y ans hmem ht)
            (fun a' b' hy => hP.2.2.2 y ans hmem a' b' hy)
      · have hrow : ∀ lf, (lf = pairLeft nd ∨ lf = pairRight nd) →
            (∀ g ∈ (s.next (.hash y) ans (ghostNext s (.hash y) ω ans)).trail ++
              [(s.next (.hash y) ans (ghostNext s (.hash y) ω ans)).ghost], ¬ g.labIn g.views inst κ lf) →
            ∀ d, parse ω.parameter candidateActive y = some (.fleaf I κ lf, d) →
              d ≠ ω.table (.fors I κ lf 0) := by
          intro lf _ hcl d hpar hcon
          rw [hPar] at hpar
          have hcase := hashCase_of_parse_fleaf hpar hinst
          have hnl := hcl _ hcur
          have hcls : classifyHash v' s y = .leafProbe (inst, κ, lf) := by
            rw [classifyHash, hcase]
            dsimp only
            refine ite_eq_right fun h => ?_
            rcases h with h | h
            · exact hnl (Or.inl h)
            · exact hnl (Or.inr (Or.inr (hI.held h)))
          have hnt : ¬ (classifyCore s (.hash y)).Trivial := by
            rw [classifyCore_hash_eq s y v' hv', ite_eq_right (by push Not; exact ⟨hbad0, hask⟩), hcls]
            simp [HashClass.toStep, StepClass.Trivial]
          have hgh : ghostHash v' s y ω ans = s.ghost.withProbe.addSkH (inst, κ, lf) := by
            unfold ghostHash
            rw [hcase, hcls]
            dsimp only
            rw [ite_eq_left hcon]
          have hp := hcl _ hpost
          rw [ghostNext_hash s y v' hv' hnt ω ans, hgh] at hp
          exact hp (Or.inr (Or.inr (Finset.mem_insert_self _ _)))
        change PMF.pure ((ω.swapTable₂ _ _ p p').answerFn y) ans = PMF.pure (ω.answerFn y) ans
        rw [Sample.answerFn_swapPair I κ nd p p' ω y
          (fun h => hrow _ (Or.inl rfl) (hP.2.1 h).1) (fun h => hrow _ (Or.inr rfl) (hP.2.2.1 h).1)
          (by rw [hPar]; exact fun a' b' hy => hP.2.2.2 y ans hmem a' b' hy)]
  | sign m =>
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 (hL.resolve_left (fun h => by cases h))
      obtain rfl := hvirt v' hv'
      exact step_swapPair_sign v' I inst κ nd hbad0 hinst p p' s m ans ω hv' hw
        (fun h => (hP.2.1 h).1 _ hpost) (fun h => (hP.2.2.1 h).1 _ hpost)
  | keygen =>
      exact step_mapTable_of_not_hash _ s .keygen ans ω (fun y h => by cases h) (fun m h => by cases h)
  | draw n =>
      exact step_mapTable_of_not_hash _ s (.draw n) ans ω (fun y h => by cases h) (fun m h => by cases h)
  | halt b =>
      exact step_mapTable_of_not_hash _ s (.halt b) ans ω (fun y h => by cases h) (fun m h => by cases h)

/-! ## Hits and canon at a hidden label -/

theorem pairOf_pairInput (v : Virt) (I : Index) (κ : FTree) (nd : PairIndex) (a b : Digest) :
    pairOf v (pairInput v.parameter I κ nd a b) = some (I, κ, nd, a, b) := by
  have hex : ∃ x : Index × FTree × PairIndex × Digest × Digest,
      pairInput v.parameter x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = pairInput v.parameter I κ nd a b :=
    ⟨(I, κ, nd, a, b), rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := pairInput_injective hex.choose_spec
  unfold pairOf
  rw [dite_eq_left hex]
  exact congrArg some (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5))))

/-- The site of a pair input of a kept instance. -/
theorem hashCase_pairInput (v : Virt) {I : Index} {inst : Inst} (hi : instOpt I = some inst) (κ : FTree)
    (nd : PairIndex) (a b : Digest) :
    hashCase v (pairInput v.parameter I κ nd a b) = .pair I nd (inst, κ, pairLeft nd) a b := by
  have h : hashCase v (pairInput v.parameter I κ nd a b) = match instOpt I with
      | some inst => .pair I nd (inst, κ, pairLeft nd) a b
      | none => .free := by
    rw [hashCase, ite_eq_right (not_not.2 (isShort_pairInput _ _ _ _ _ _)), parse_pairInput, pairOf_pairInput]
    rfl
  rw [h, hi]

/-- What the states of positive weight know about the label cells of a pair at the sample `ω`: a recorded hit of a
leaf's label holds it, and a recorded canonical pair query holds both labels. -/
def PairInv (ω : Sample) (I : Index) (inst : Inst) (κ : FTree) (nd : PairIndex) (s : World) : Prop :=
  ∀ v, virtOf s.hist = some v → ¬ v.Bad₀ → s.ghost.bad = false →
    (∀ lf y a, (⟨.hash y, a⟩ : Entry) ∈ s.hist → Touches v I inst κ lf y →
      truncateHash a = ω.table (.fors I κ lf 1) → s.ghost.labIn s.ghost.views inst κ lf) ∧
    (∀ y a, (⟨.hash y, a⟩ : Entry) ∈ s.hist →
      y = pairInput v.parameter I κ nd (ω.table (.fors I κ (pairLeft nd) 1))
        (ω.table (.fors I κ (pairRight nd) 1)) →
      s.ghost.labIn s.ghost.views inst κ (pairLeft nd) ∧ s.ghost.labIn s.ghost.views inst κ (pairRight nd))

/-- **A hit or canon at a hidden label holds it or is bad**, at every state of positive weight (P1A L3.6, L3.7). -/
theorem pairInv_of_weight {s : World} {ω : Sample} (hw : weight s ω ≠ 0) {I : Index} {inst : Inst}
    (hinst : instOpt I = some inst) (κ : FTree) (nd : PairIndex) : PairInv ω I inst κ nd s := by
  refine weight_induction ω (PairInv ω I inst κ nd) ?_ ?_ s hw
  · intro v hv
    simp [World.init, virtOf] at hv
  intro s a ans hws hQ hL hA v hv hbad0 hb
  have hI := frontInv_of_weight hws
  have hbs : s.ghost.bad = false := by
    cases hsb : s.ghost.bad
    · rfl
    · have := ghostNext_bad s a ω ans hsb
      change (ghostNext s a ω ans).bad = false at hb
      rw [this] at hb
      cases hb
  obtain ⟨hmv, -, hmlab, -⟩ := ghostNext_mono s a ω ans
  have hmono : ∀ lf, s.ghost.labIn s.ghost.views inst κ lf →
      (ghostNext s a ω ans).labIn (ghostNext s a ω ans).views inst κ lf :=
    fun lf h => HState.labIn_mono hmlab hmv h
  -- the history before the step
  cases hv0 : virtOf s.hist with
  | none =>
      have h0 := hI.start hv0
      have hk : a = .keygen := by
        rcases hL with hk | hk
        · exact hk
        · rw [hv0] at hk; cases hk
      subst hk
      refine ⟨fun lf y a' he => ?_, fun y a' he => ?_⟩ <;>
        · change (⟨.hash y, a'⟩ : Entry) ∈ s.hist ++ [⟨.keygen, ans⟩] at he
          rw [h0] at he
          simp at he
  | some v' =>
  have hvv : v' = v := by
    change virtOf (s.hist ++ [⟨a, ans⟩]) = some v at hv
    rw [virtOf_append_of_some _ hv0] at hv
    exact Option.some.inj hv
  subst hvv
  obtain ⟨hQ1, hQ2⟩ := hQ v' hv0 hbad0 hbs
  have hω := virt_eq_of_weight_ne_zero hv0 hws
  have hPar : ω.parameter = v'.parameter := by rw [← hω]; rfl
  have hfresh : ∀ y (ans' : HashOutput), ¬ s.Asked y → ProbeSite (hashCase v' y) →
      ghostNext s (.hash y) ω ans' = ghostHash v' s y ω ans' := by
    intro y ans' hask hps
    have hnt : ¬ (classifyCore s (.hash y)).Trivial := by
      rw [classifyCore_hash_eq s y v' hv0, ite_eq_right (by push Not; exact ⟨hbad0, hask⟩)]
      have := classifyHash_ne_free_of_probeSite v' s y hps
      cases hk : classifyHash v' s y <;> simp_all [HashClass.toStep, StepClass.Trivial]
    exact ghostNext_hash s y v' hv0 hnt ω ans'
  have hbn : (ghostNext s a ω ans).bad = false := hb
  refine ⟨fun lf y a' he ht hhit => ?_, fun y a' he hy => ?_⟩
  · change (⟨.hash y, a'⟩ : Entry) ∈ s.hist ++ [⟨a, ans⟩] at he
    rcases List.mem_append.1 he with he | he
    · exact hmono _ (hQ1 lf y a' he ht hhit)
    rw [List.mem_singleton] at he
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 he
    have hx' : ans = a' := eq_of_heq hx.symm
    subst hx'
    have hans : ans = ω.answerFn y := by
      change PMF.pure (ω.answerFn y) ans ≠ 0 at hA
      exact (PMF.mem_support_pure_iff _ _).1 hA
    by_cases hask : s.Asked y
    · obtain ⟨a0, he0⟩ := (asked_iff_mem s y).1 hask
      have h0 := answerFn_of_mem_hist hws he0
      rw [hans, h0] at hhit
      exact hmono _ (hQ1 lf y a0 he0 ht hhit)
    by_cases hl : s.ghost.labIn s.ghost.views inst κ lf
    · exact hmono _ hl
    rcases ht with ⟨d, hcase⟩ | ⟨hcase, fields, hf, hpos⟩
    · have hps : ProbeSite (hashCase v' y) := by rw [hcase]; trivial
      have hcls : classifyHash v' s y = .leafProbe (inst, κ, lf) := by
        rw [classifyHash, hcase]
        dsimp only
        refine ite_eq_right fun h => ?_
        rcases h with h | h
        · exact hl (Or.inl h)
        · exact hl (Or.inr (Or.inr (hI.held h)))
      have hg : ghostHash v' s y ω ans = if d = ω.table (.fors I κ lf 0) then s.ghost.withProbe.addSkH (inst, κ, lf)
          else s.ghost.withProbe.addPre (inst, κ, lf) := by
        unfold ghostHash
        rw [hcase, hcls]
        dsimp only
        simp only [eq_false hl, eq_true hhit, ↓reduceIte]
      change (ghostNext s (.hash y) ω ans).labIn (ghostNext s (.hash y) ω ans).views inst κ lf
      rw [hfresh y ans hask hps, hg]
      refine Or.inr (Or.inr ?_)
      split_ifs <;> simp [HState.addSkH, HState.addPre, HState.withProbe]
    · have hps : ProbeSite (hashCase v' y) := by rw [hcase]; trivial
      exfalso
      have hp := ((hashCase_cases v' y).resolve_left (by rw [hcase]; simp)).resolve_left (by
        rintro ⟨_, _, _, _, _, _, _, h⟩; rw [hcase] at h; cases h)
      have hp := (hp.resolve_left (by rintro ⟨_, _, _, _, _, h⟩; rw [hcase] at h; cases h)).resolve_left (by
        rintro ⟨_, _, _, _, _, h⟩; rw [hcase] at h; cases h)
      have hp := (hp.resolve_left (by rintro ⟨_, _, h⟩; rw [hcase] at h; cases h)).resolve_left (by
        rintro ⟨_, _, h⟩; rw [hcase] at h; cases h)
      obtain ⟨-, hpar, -, -, -, -⟩ := hp
      have hP' : v'.parameter = truncateHash ω.keyOutput := hPar.symm
      have hy : ∀ z, y ≠ HiddenGraph.input (truncateHash ω.keyOutput) (.fleaf I κ lf, z) := by
        rintro z rfl
        have h :=
          (parse_some_iff (truncateHash ω.keyOutput) candidateActive _ (.fleaf I κ lf, z)).2 ⟨rfl, trivial⟩
        rw [hP'] at hpar
        rw [hpar] at h
        cases h
      rw [hP'] at hf
      have htg := targets_fleaf_fors1 I κ lf ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared y fields
        hf hpos hy
      have hg : ghostHash v' s y ω ans = s.ghost.withProbe.setBad := by
        unfold ghostHash
        rw [hcase]
        dsimp only
        rw [hP', htg]
        exact ite_eq_left (Finset.mem_singleton.2 hhit)
      have hb' := hbn
      rw [hfresh y ans hask hps, hg] at hb'
      simp [HState.setBad, HState.withProbe] at hb'
  · change (⟨.hash y, a'⟩ : Entry) ∈ s.hist ++ [⟨a, ans⟩] at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨h1, h2⟩ := hQ2 y a' he hy
      exact ⟨hmono _ h1, hmono _ h2⟩
    rw [List.mem_singleton] at he
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 he
    by_cases hask : s.Asked y
    · obtain ⟨a0, he0⟩ := (asked_iff_mem s y).1 hask
      obtain ⟨h1, h2⟩ := hQ2 y a0 he0 hy
      exact ⟨hmono _ h1, hmono _ h2⟩
    have hcase := hashCase_pairInput v' hinst κ nd (ω.table (.fors I κ (pairLeft nd) 1))
      (ω.table (.fors I κ (pairRight nd) 1))
    rw [← hy] at hcase
    have hps : ProbeSite (hashCase v' y) := by rw [hcase]; trivial
    have hg := hfresh y ans hask hps
    change (ghostNext s (.hash y) ω ans).labIn (ghostNext s (.hash y) ω ans).views inst κ (pairLeft nd) ∧
      (ghostNext s (.hash y) ω ans).labIn (ghostNext s (.hash y) ω ans).views inst κ (pairRight nd)
    have hb' : (ghostNext s (.hash y) ω ans).bad = false := hbn
    rw [hg] at hb' ⊢
    unfold ghostHash at hb' ⊢
    rw [hcase] at hb' ⊢
    dsimp only at hb' ⊢
    rw [sib_pairLeft'] at hb' ⊢
    simp only [and_self, not_true_eq_false, false_and, true_or, ↓reduceIte] at hb' ⊢
    by_cases h1 : s.ghost.labIn s.ghost.views inst κ (pairLeft nd) <;>
      by_cases h2 : s.ghost.labIn s.ghost.views inst κ (pairRight nd)
    · simp only [h1, h2, and_self, ↓reduceIte]
      exact ⟨h1, h2⟩
    · simp only [h1, h2, and_false, or_false, ↓reduceIte]
      exact ⟨HState.labIn_mono (Finset.subset_insert _ _) le_rfl h1,
        Or.inr (Or.inr (by simp [HState.addLabH, HState.withProbe]))⟩
    · simp only [h1, h2, and_true, or_true, ↓reduceIte]
      exact ⟨Or.inr (Or.inr (by simp [HState.addLabH, HState.withProbe])),
        HState.labIn_mono (Finset.subset_insert _ _) le_rfl h2⟩
    · simp only [h1, h2, and_false, or_false, ↓reduceIte] at hb'
      simp [HState.setBad, HState.withProbe] at hb'

/-! ## The excluded values of a pair -/

theorem touches_probeSite {v : Virt} {I : Index} {inst : Inst} {κ : FTree} {lf : FLeaf} {y : HashInput}
    (h : Touches v I inst κ lf y) : ProbeSite (hashCase v y) := by
  rcases h with ⟨d, h⟩ | ⟨h, -⟩ <;> rw [h] <;> trivial

/-- No query reads the labels of both leaves of a pair. -/
theorem touches_left_right {v : Virt} {I : Index} {inst : Inst} {κ : FTree} {nd : PairIndex} {y : HashInput}
    (hL : Touches v I inst κ (pairLeft nd) y) (hR : Touches v I inst κ (pairRight nd) y) : False := by
  rcases hL with ⟨d, h1⟩ | ⟨h1, f1, hf1, hp1⟩ <;> rcases hR with ⟨d', h2⟩ | ⟨h2, f2, hf2, hp2⟩
  · rw [h1] at h2
    simp only [HashCase.leaf.injEq, Prod.mk.injEq, true_and] at h2
    exact pairLeft_ne_pairRight nd nd h2.1
  · rw [h1] at h2; cases h2
  · rw [h1] at h2; cases h2
  · rw [hf1] at hf2
    obtain rfl := Option.some.inj hf2
    rw [hp1] at hp2
    simp only [Option.some.injEq, Position.fleaf.injEq, true_and] at hp2
    exact pairLeft_ne_pairRight nd nd hp2

/-- A pair input of the node reads no single label through a hit. -/
theorem touches_pairInput {v : Virt} {I : Index} {inst : Inst} {κ : FTree} {nd : PairIndex} {lf : FLeaf}
    (hinst : instOpt I = some inst) {a b : Digest}
    (h : Touches v I inst κ lf (pairInput v.parameter I κ nd a b)) : False := by
  rw [Touches, hashCase_pairInput v hinst] at h
  rcases h with ⟨d, h⟩ | ⟨h, -⟩ <;> cases h

/-- The truncated answers of the recorded queries that read a leaf's label, at a sample `ω0` of positive weight. -/
noncomputable def touchedLabels (v : Virt) (ω0 : Sample) (s : World) (I : Index) (inst : Inst) (κ : FTree)
    (lf : FLeaf) : Finset Digest :=
  ((probeInputs v s.hist).filter (Touches v I inst κ lf)).image fun y => truncateHash (ω0.answerFn y)

/-- The value pairs that the recorded pair queries of a node tested. -/
noncomputable def testedPairs (v : Virt) (s : World) (I : Index) (κ : FTree) (nd : PairIndex) :
    Finset (Digest × Digest) :=
  Finset.univ.filter fun q => pairInput v.parameter I κ nd q.1 q.2 ∈ probeInputs v s.hist

theorem mem_touchedLabels_of {v : Virt} {ω0 : Sample} {s : World} {I : Index} {inst : Inst} {κ : FTree}
    {lf : FLeaf} (hw0 : weight s ω0 ≠ 0) {y : HashInput} {a : HashOutput}
    (he : (⟨.hash y, a⟩ : Entry) ∈ s.hist)
    (ht : Touches v I inst κ lf y) : truncateHash a ∈ touchedLabels v ω0 s I inst κ lf :=
  Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨mem_probeInputs.2 ⟨⟨a, he⟩, touches_probeSite ht⟩, ht⟩,
    by rw [answerFn_of_mem_hist hw0 he]⟩

theorem exists_of_mem_touchedLabels {v : Virt} {ω0 : Sample} {s : World} {I : Index} {inst : Inst} {κ : FTree}
    {lf : FLeaf} (hw0 : weight s ω0 ≠ 0) {x : Digest} (hx : x ∈ touchedLabels v ω0 s I inst κ lf) :
    ∃ y a, (⟨.hash y, a⟩ : Entry) ∈ s.hist ∧ Touches v I inst κ lf y ∧ truncateHash a = x := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨hy, ht⟩ := Finset.mem_filter.1 hy
  obtain ⟨⟨a, he⟩, -⟩ := mem_probeInputs.1 hy
  exact ⟨y, a, he, ht, by rw [answerFn_of_mem_hist hw0 he]⟩

theorem mem_testedPairs_of {v : Virt} {s : World} {I : Index} {inst : Inst} (hinst : instOpt I = some inst)
    {κ : FTree} {nd : PairIndex} {a' b' : Digest} {a : HashOutput}
    (he : (⟨.hash (pairInput v.parameter I κ nd a' b'), a⟩ : Entry) ∈ s.hist) :
    (a', b') ∈ testedPairs v s I κ nd :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_probeInputs.2 ⟨⟨a, he⟩, by
    rw [hashCase_pairInput v hinst]; trivial⟩⟩

/-- Three exclusive kinds of elements of a finite set number at most its size. -/
theorem card_filter_add_add_le {α : Type} (S : Finset α) (P1 P2 P3 : α → Prop) [DecidablePred P1]
    [DecidablePred P2] [DecidablePred P3] (h12 : ∀ x, P1 x → ¬ P2 x)
    (h13 : ∀ x, P1 x → ¬ P3 x) (h23 : ∀ x, P2 x → ¬ P3 x) :
    (S.filter P1).card + (S.filter P2).card + (S.filter P3).card ≤ S.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun x _ => h12 x),
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2
      ⟨Finset.disjoint_filter.2 fun x _ => h13 x, Finset.disjoint_filter.2 fun x _ => h23 x⟩)]
  exact Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)) (Finset.filter_subset _ _))

/-- **The excluded values of a pair number at most the probes**: the recorded hits of the two leaves' labels and the
recorded pair tests of the node are distinct probe inputs. -/
theorem card_excluded_le (v : Virt) (ω0 : Sample) (s : World) (I : Index) (inst : Inst)
    (hinst : instOpt I = some inst) (κ : FTree) (nd : PairIndex) :
    (touchedLabels v ω0 s I inst κ (pairLeft nd)).card + (touchedLabels v ω0 s I inst κ (pairRight nd)).card +
      (testedPairs v s I κ nd).card ≤ (probeInputs v s.hist).card := by
  refine le_trans ?_ (card_filter_add_add_le (probeInputs v s.hist) (Touches v I inst κ (pairLeft nd))
    (Touches v I inst κ (pairRight nd)) (fun y => ∃ a b, y = pairInput v.parameter I κ nd a b)
    (fun y h1 h2 => touches_left_right h1 h2) (fun y h1 ⟨a, b, h⟩ => touches_pairInput hinst (h ▸ h1))
    (fun y h1 ⟨a, b, h⟩ => touches_pairInput hinst (h ▸ h1)))
  refine Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le) ?_
  refine Finset.card_le_card_of_injOn (fun q => pairInput v.parameter I κ nd q.1 q.2) (fun q hq => ?_)
    (fun q _ q' _ h => ?_)
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).2, q.1, q.2, rfl⟩
  · obtain ⟨-, -, -, h1, h2⟩ := pairInput_injective h
    exact Prod.ext h1 h2

/-- The facts of `PairClear` from the excluded values: a changed leaf's label is hidden and its swapped values are
no recorded hit, and the swapped pairs are no recorded test. -/
theorem pairClear_of {v : Virt} {s : World} (hv : virtOf s.hist = some v) {ω0 : Sample} (hw0 : weight s ω0 ≠ 0)
    {I : Index} {inst : Inst} (hinst : instOpt I = some inst) {κ : FTree} {nd : PairIndex} (p p' : Digest × Digest)
    (hL : p.1 ≠ p'.1 → ¬ s.ghost.labIn s.ghost.views inst κ (pairLeft nd) ∧
      p.1 ∉ touchedLabels v ω0 s I inst κ (pairLeft nd) ∧ p'.1 ∉ touchedLabels v ω0 s I inst κ (pairLeft nd))
    (hR : p.2 ≠ p'.2 → ¬ s.ghost.labIn s.ghost.views inst κ (pairRight nd) ∧
      p.2 ∉ touchedLabels v ω0 s I inst κ (pairRight nd) ∧
      p'.2 ∉ touchedLabels v ω0 s I inst κ (pairRight nd))
    (hJ : p ∉ testedPairs v s I κ nd ∧ p' ∉ testedPairs v s I κ nd) : PairClear v I inst κ nd p p' s := by
  have hI0 := frontInv_of_weight hw0
  have hside : ∀ lf u u', ¬ s.ghost.labIn s.ghost.views inst κ lf → u ∉ touchedLabels v ω0 s I inst κ lf →
      u' ∉ touchedLabels v ω0 s I inst κ lf → SideClear v I inst κ lf u u' s := by
    intro lf u u' hk hu hu'
    refine ⟨fun g hg hl => ?_, fun y a he ht => ⟨fun h => hu ?_, fun h => hu' ?_⟩⟩
    · rw [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · obtain ⟨h1, -, h3⟩ := hI0.trail g hg
        exact hk (HState.labIn_mono h3 h1 hl)
      · exact hk hl
    · rw [← h]; exact mem_touchedLabels_of hw0 he ht
    · rw [← h]; exact mem_touchedLabels_of hw0 he ht
  refine ⟨fun v' hv' => ?_, fun h => ?_, fun h => ?_,
    fun y a he a' b' hy => ⟨fun h => hJ.1 ?_, fun h => hJ.2 ?_⟩⟩
  · rw [hv] at hv'
    exact (Option.some.inj hv').symm
  · obtain ⟨h1, h2, h3⟩ := hL h
    exact hside _ _ _ h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := hR h
    exact hside _ _ _ h1 h2 h3
  · rw [← h]; rw [hy] at he; exact mem_testedPairs_of hinst he
  · rw [← h]; rw [hy] at he; exact mem_testedPairs_of hinst he

/-- **The rate of the allowed pairs**: if at least `S (S − p)` pairs remain, `1/|A| ≤ 2 a_p²`. -/
theorem inv_card_le_two_aPE_sq (A : Finset (Digest × Digest)) (p : ℕ) (hp : p < 2 ^ 144)
    (hA : (2 ^ 144 - p) * 2 ^ 144 ≤ A.card) : (A.card : ℝ≥0∞)⁻¹ ≤ 2 * aPE p ^ 2 := by
  have hS : Security.HiddenDebt.spaceReal = (2 : ℝ) ^ 144 := by
    unfold Security.HiddenDebt.spaceReal; rw [digestBits_eq]
  have hpS : (p : ℝ) < (2 : ℝ) ^ 144 := by exact_mod_cast hp
  have hSp : (0 : ℝ) < Security.HiddenDebt.spaceReal - p := by rw [hS]; linarith
  have hA' : (Security.HiddenDebt.spaceReal - p) ^ 2 ≤ (A.card : ℝ) := by
    have h1 : (((2 ^ 144 - p) * 2 ^ 144 : ℕ) : ℝ) ≤ A.card := by exact_mod_cast hA
    rw [Nat.cast_mul, Nat.cast_sub hp.le, Nat.cast_pow, Nat.cast_ofNat] at h1
    have h2 : ((2 : ℝ) ^ 144 - p) * ((2 : ℝ) ^ 144 - p) ≤ ((2 : ℝ) ^ 144 - p) * (2 : ℝ) ^ 144 :=
      mul_le_mul_of_nonneg_left (by have := Nat.cast_nonneg (α := ℝ) p; linarith) (by linarith)
    rw [hS, sq]
    exact h2.trans h1
  have hpos : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hA'
  unfold aPE aP
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hpos]
  calc ENNReal.ofReal ((A.card : ℝ)⁻¹) ≤ ENNReal.ofReal ((1 / (Security.HiddenDebt.spaceReal - p)) ^ 2) :=
        ENNReal.ofReal_le_ofReal (by rw [div_pow, one_pow, one_div]; exact inv_anti₀ (by positivity) hA')
    _ ≤ 2 * ENNReal.ofReal ((1 / (Security.HiddenDebt.spaceReal - p)) ^ 2) :=
        le_mul_of_one_le_left zero_le one_le_two

/-! ## The pair row -/

/-- The site and the facts of a pair probe. -/
theorem classifyHash_pairProbe {v : Virt} {s : World} {y : HashInput} {t : LeafAt}
    (h : classifyHash v s y = .pairProbe t) :
    ∃ I nd a b, hashCase v y = .pair I nd t a b ∧ y = pairInput v.parameter I t.2.1 nd a b ∧
      instOpt I = some t.1 ∧ t.2.2 = pairLeft nd ∧ Short.IsShort y := by
  rcases hashCase_cases v y with hcase | ⟨key, i, j, d, x, -, -, hcase⟩ | ⟨I, t', d, -, hp, hcase⟩ |
      ⟨I, nd, t', a, b, hcase⟩ | ⟨m, R, hcase⟩ | ⟨key, x, hcase⟩ | ⟨-, -, -, -, -, hcase⟩
  · rw [classifyHash, hcase] at h; cases h
  · rw [classifyHash, hcase] at h
    dsimp only at h
    split_ifs at h
  · rw [classifyHash, hcase] at h
    dsimp only at h
    split_ifs at h
  · obtain ⟨hs, -, hpo, hi, hl⟩ := (hashCase_spec v y).2.1 _ _ _ _ _ hcase
    rw [classifyHash, hcase] at h
    cases h
    exact ⟨I, nd, a, b, hcase, (pairOf_spec hpo).symm, hi, hl, hs⟩
  · rw [classifyHash, hcase] at h
    dsimp only at h
    split_ifs at h
  · rw [classifyHash, hcase] at h; cases h
  · rw [classifyHash, hcase] at h; cases h

/-- Off canon, a fresh pair input is answered by its unread outside cell. -/
theorem pair_offCanon (s : World) {v : Virt} (hv : virtOf s.hist = some v) {y : HashInput} (hask : ¬ s.Asked y)
    (hs : Short.IsShort y) {I : Index} {κ : FTree} {nd : PairIndex} {a b : Digest}
    (hy : y = pairInput v.parameter I κ nd a b) (ω : Sample) (hw : weight s ω ≠ 0)
    (hnc : ¬ (a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1))) :
    OutsideUnread ω s.hist y ∧ ω.answerFn y = ω.outside ⟨y, hs⟩ := by
  have hP : ω.parameter = v.parameter := by rw [← virt_eq_of_weight_ne_zero hv hw]; rfl
  have hy' : y = pairInput ω.parameter I κ nd a b := by rw [hP]; exact hy
  refine ⟨outsideUnread_of s ω y hask (fun m R heq => ?_) (fun key payload heq => ?_), ?_⟩
  · exfalso
    have h := pairRow_digest_none ω.parameter ω.parameter (pairLabel ω.remaining) ω.data.root m R
    rw [heq, hy', pairRow_input] at h
    cases h
  · have h := pairRow_encoding_none ω.parameter ω.parameter (pairLabel ω.remaining) key.1 key.2.1 key.2.2 payload
    rw [heq, hy', pairRow_input] at h
    cases h
  · have h1 := Sample.answerFn_pairInput ω I κ nd a b
    rw [← hy'] at h1
    rw [h1, ite_eq_right (fun h => hnc ⟨h.1.symm, h.2.symm⟩)]
    unfold outsideAt
    rw [dite_eq_left hs]

/-- **FORS pair row** (P1A L3.2, L3.7, PHASE1A-errata Erratum 3; Theorem 4.1 pair row). Off canon the answer is an
unread outside cell, which hits the node's label with probability `ν`. With one label hidden, canon fixes the
hidden cell to a value no recorded query excludes, with probability at most `a_p` (`weight_swapPair`); with both
hidden, it fixes the pair of cells to one of at least `S (S − p)` allowed pairs, with probability at most
`2 a_p²`. -/
theorem kernelRow_pairProbe_of (s : World) (a : Act) (t : LeafAt) (hb : ¬ s.ghost.IsBad)
    (hp : s.ghost.probes < 2 ^ 143) (hc : classify s a = .pairProbe t) :
    KernelRow s.ghost (.pairProbe t) ((s.step a).map World.ghost) := by
  obtain ⟨h0, y, v, rfl, hL, hv, hbad0, hask, hcls'⟩ :=
    classify_eq_hashClass_toStep (c := .pairProbe t) hc (by simp [HashClass.toStep, StepClass.Trivial])
  have hcls : classifyHash v s y = .pairProbe t := by
    cases hk : classifyHash v s y <;> rw [hk] at hcls' <;> cases hcls'
    rfl
  obtain ⟨I, nd, a, b, hcase, hy, hinst, hleft, hs⟩ := classifyHash_pairProbe hcls
  have hnt : ¬ (classifyCore s (.hash y)).Trivial := by
    rw [classifyCore_hash_of_classify h0 hL hc]
    simp [StepClass.Trivial]
  rw [step_hash_map_ghost s y h0 hL]
  simp only [ghostNext_hash s y v hv hnt]
  obtain ⟨inst, κ, lf⟩ := t
  dsimp only at hcase hy hinst hleft
  subst hleft
  have hbf : s.ghost.bad = false := by
    cases h : s.ghost.bad
    · rfl
    · exact absurd (Or.inl h) hb
  have hp1 : s.ghost.probes < 2 ^ 144 := by
    have : (2 : ℕ) ^ 143 < 2 ^ 144 := by norm_num
    omega
  have hG : ∀ ω, ghostHash v s y ω (ω.answerFn y) =
      if s.ghost.labIn s.ghost.views inst κ (pairLeft nd) ∧ s.ghost.labIn s.ghost.views inst κ (pairRight nd) then
        (if ¬ (a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)) ∧
            truncateHash (ω.answerFn y) = truncateHash (pairLabel ω.remaining I κ nd) then
          s.ghost.withProbe.setBad else s.ghost.withProbe)
      else if s.ghost.labIn s.ghost.views inst κ (pairLeft nd) ∨
          s.ghost.labIn s.ghost.views inst κ (pairRight nd) then
        (if a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1) then
          s.ghost.withProbe.addLabH (if s.ghost.labIn s.ghost.views inst κ (pairLeft nd) then (inst, κ, pairRight nd)
            else (inst, κ, pairLeft nd))
        else if truncateHash (ω.answerFn y) = truncateHash (pairLabel ω.remaining I κ nd) then
          s.ghost.withProbe.setBad
        else s.ghost.withProbe)
      else if (a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)) ∨
          truncateHash (ω.answerFn y) = truncateHash (pairLabel ω.remaining I κ nd) then s.ghost.withProbe.setBad
      else s.ghost.withProbe := fun ω => by
    unfold ghostHash
    rw [hcase]
    dsimp only
    rw [sib_pairLeft']
  -- the excluded values
  obtain ⟨ω0, hw0⟩ := exists_weight_ne_zero h0
  have hI0 := frontInv_of_weight hw0
  have hcount := (card_excluded_le v ω0 s I inst hinst κ nd).trans (hI0.count v hv hbad0)
  have hnJ : (a, b) ∉ testedPairs v s I κ nd := fun h => by
    obtain ⟨⟨a', he⟩, -⟩ := mem_probeInputs.1 (Finset.mem_filter.1 h).2
    exact hask ⟨_, he, by rw [hy]⟩
  have hzero : ∀ lf (x : Digest), x ∈ touchedLabels v ω0 s I inst κ lf →
      ¬ s.ghost.labIn s.ghost.views inst κ lf → ∀ ω, weight s ω ≠ 0 → ω.table (.fors I κ lf 1) ≠ x := by
    intro lf x hx hk ω hw hxe
    obtain ⟨y', a', he, ht, hta⟩ := exists_of_mem_touchedLabels hw0 hx
    exact hk ((pairInv_of_weight hw hinst κ nd v hv hbad0 hbf).1 lf y' a' he ht (hta.trans hxe.symm))
  have hswap : ∀ q q' : Digest × Digest, PairClear v I inst κ nd q q' s → ∀ ω,
      weight s (ω.swapTable₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) q q') = weight s ω :=
    fun q q' hq ω => weight_swapPair v I inst κ nd hbad0 hinst q q' s hq hbf ω
  -- off canon
  have hoffc : ∀ ω, weight s ω ≠ 0 →
      ¬ (a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)) →
      truncateHash (ω.answerFn y) = truncateHash (pairLabel ω.remaining I κ nd) →
      OutsideUnread ω s.hist y ∧ truncateHash (ω.outside ⟨y, hs⟩) ∈
        ({truncateHash (pairLabel ω.remaining I κ nd)} : Finset Digest) := fun ω hw hnc hhit => by
    obtain ⟨hU, hans⟩ := pair_offCanon s hv hask hs hy ω hw hnc
    rw [← hans]
    exact ⟨hU, Finset.mem_singleton.2 hhit⟩
  dsimp only [KernelRow]
  rw [sib_pairLeft']
  by_cases hboth : s.ghost.labIn s.ghost.views inst κ (pairLeft nd) ∧
      s.ghost.labIn s.ghost.views inst κ (pairRight nd)
  · -- both labels known
    rw [ite_eq_left hboth]
    exact kernelRow_hitOnly_of_cond s h0 hb _
      (fun ω => ¬ (a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)) ∧
        truncateHash (ω.answerFn y) = truncateHash (pairLabel ω.remaining I κ nd))
      (fun ω => ⟨fun h => by rw [hG ω, ite_eq_left hboth, ite_eq_left h],
        fun h => by rw [hG ω, ite_eq_left hboth, ite_eq_right h]⟩) ⟨y, hs⟩
      (fun ω => {truncateHash (pairLabel ω.remaining I κ nd)}) (fun _ _ _ _ => rfl)
      (fun _ => (Finset.card_singleton _).le) (fun ω hw hcd => hoffc ω hw hcd.1 hcd.2)
  rw [ite_eq_right hboth]
  have hσne : s.ghost.withProbe ≠ s.ghost.withProbe.setBad := fun h => by
    have h2 := congrArg HState.bad h
    simp [HState.withProbe, HState.setBad, hbf] at h2
  by_cases hone : s.ghost.labIn s.ghost.views inst κ (pairLeft nd) ∨
      s.ghost.labIn s.ghost.views inst κ (pairRight nd)
  · -- one label known
    rw [ite_eq_left hone]
    have hcan : ∀ E : Sample → Prop, (∀ ω, weight s ω ≠ 0 → E ω →
        a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)) →
        ∑' ω, (if E ω then s.post h0 ω else 0) ≤ aPE s.ghost.probes := by
      intro E0 hE0
      by_cases hkL : s.ghost.labIn s.ghost.views inst κ (pairLeft nd)
      · have hkR : ¬ s.ghost.labIn s.ghost.views inst κ (pairRight nd) := fun h => hboth ⟨hkL, h⟩
        let E : Finset Digest := touchedLabels v ω0 s I inst κ (pairRight nd) ∪
          Finset.univ.filter fun x => (a, x) ∈ testedPairs v s I κ nd
        have hE : E.card ≤ s.ghost.probes := by
          refine (Finset.card_union_le _ _).trans ?_
          have : (Finset.univ.filter fun x => (a, x) ∈ testedPairs v s I κ nd).card ≤
              (testedPairs v s I κ nd).card :=
            Finset.card_le_card_of_injOn (fun x => (a, x)) (fun x hx => (Finset.mem_filter.1 hx).2)
              (fun x _ x' _ h => (Prod.mk.inj h).2)
          omega
        let A : Finset (Digest × Digest) := (Finset.univ \ E).image fun x => (a, x)
        have hAc : A.card = (Finset.univ \ E).card :=
          Finset.card_image_of_injective _ (fun x x' h => (Prod.mk.inj h).2)
        have hA : ∀ q ∈ A, ∀ q' ∈ A, ∀ ω,
            weight s (ω.swapTable₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) q q') =
              weight s ω := by
          intro q hq q' hq' ω
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hq'
          have hx1 := (Finset.mem_sdiff.1 hx).2
          have hx2 := (Finset.mem_sdiff.1 hx').2
          exact hswap _ _ (pairClear_of hv hw0 hinst (a, x) (a, x') (fun h => absurd rfl h)
            (fun _ => ⟨hkR, fun h => hx1 (Finset.mem_union_left _ h), fun h => hx2 (Finset.mem_union_left _ h)⟩)
            ⟨fun h => hx1 (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)),
              fun h => hx2 (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))⟩) ω
        by_cases hbE : b ∈ E
        · refine (post_eq_zero_of_imp s h0 E0 fun ω hw hcn => ?_).trans_le zero_le
          replace hcn := hE0 ω hw hcn
          rcases Finset.mem_union.1 hbE with hbE | hbE
          · exact hzero _ b hbE hkR ω hw hcn.2.symm
          · exact hnJ (Finset.mem_filter.1 hbE).2
        · refine (post_le_of_table₂_eq s h0 E0 (pairCells_ne I κ nd) A hA (d := (a, b))
            (Finset.mem_image.2 ⟨b, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hbE⟩, rfl⟩)
            fun ω hw h => by rw [← (hE0 ω hw h).1, ← (hE0 ω hw h).2]).trans ?_
          rw [hAc]
          exact inv_card_compl_le_aPE E _ hp1 hE
      · have hkR : s.ghost.labIn s.ghost.views inst κ (pairRight nd) := hone.resolve_left hkL
        let E : Finset Digest := touchedLabels v ω0 s I inst κ (pairLeft nd) ∪
          Finset.univ.filter fun x => (x, b) ∈ testedPairs v s I κ nd
        have hE : E.card ≤ s.ghost.probes := by
          refine (Finset.card_union_le _ _).trans ?_
          have : (Finset.univ.filter fun x => (x, b) ∈ testedPairs v s I κ nd).card ≤
              (testedPairs v s I κ nd).card :=
            Finset.card_le_card_of_injOn (fun x => (x, b)) (fun x hx => (Finset.mem_filter.1 hx).2)
              (fun x _ x' _ h => (Prod.mk.inj h).1)
          omega
        let A : Finset (Digest × Digest) := (Finset.univ \ E).image fun x => (x, b)
        have hAc : A.card = (Finset.univ \ E).card :=
          Finset.card_image_of_injective _ (fun x x' h => (Prod.mk.inj h).1)
        have hA : ∀ q ∈ A, ∀ q' ∈ A, ∀ ω,
            weight s (ω.swapTable₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) q q') =
              weight s ω := by
          intro q hq q' hq' ω
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hq'
          have hx1 := (Finset.mem_sdiff.1 hx).2
          have hx2 := (Finset.mem_sdiff.1 hx').2
          exact hswap _ _ (pairClear_of hv hw0 hinst (x, b) (x', b)
            (fun _ => ⟨hkL, fun h => hx1 (Finset.mem_union_left _ h), fun h => hx2 (Finset.mem_union_left _ h)⟩)
            (fun h => absurd rfl h)
            ⟨fun h => hx1 (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)),
              fun h => hx2 (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))⟩) ω
        by_cases haE : a ∈ E
        · refine (post_eq_zero_of_imp s h0 E0 fun ω hw hcn => ?_).trans_le zero_le
          replace hcn := hE0 ω hw hcn
          rcases Finset.mem_union.1 haE with haE | haE
          · exact hzero _ a haE hkL ω hw hcn.1.symm
          · exact hnJ (Finset.mem_filter.1 haE).2
        · refine (post_le_of_table₂_eq s h0 E0 (pairCells_ne I κ nd) A hA (d := (a, b))
            (Finset.mem_image.2 ⟨a, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, haE⟩, rfl⟩)
            fun ω hw h => by rw [← (hE0 ω hw h).1, ← (hE0 ω hw h).2]).trans ?_
          rw [hAc]
          exact inv_card_compl_le_aPE E _ hp1 hE
    have hX : (if s.ghost.labIn s.ghost.views inst κ (pairLeft nd) then (inst, κ, pairRight nd)
        else (inst, κ, pairLeft nd)) ∉ s.ghost.labH := by
      split_ifs with h
      · exact fun hm => hboth ⟨h, Or.inr (Or.inr hm)⟩
      · exact fun hm => h (Or.inr (Or.inr hm))
    have hGone : ∀ ω, ghostHash v s y ω (ω.answerFn y) =
        if a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1) then
          s.ghost.withProbe.addLabH (if s.ghost.labIn s.ghost.views inst κ (pairLeft nd) then (inst, κ, pairRight nd)
            else (inst, κ, pairLeft nd))
        else if truncateHash (ω.answerFn y) = truncateHash (pairLabel ω.remaining I κ nd) then
          s.ghost.withProbe.setBad
        else s.ghost.withProbe := fun ω => by
      rw [hG ω, ite_eq_right hboth, ite_eq_left hone]
    generalize (if s.ghost.labIn s.ghost.views inst κ (pairLeft nd) then (inst, κ, pairRight nd)
      else (inst, κ, pairLeft nd)) = X at hX hGone ⊢
    have hne1 : s.ghost.withProbe.addLabH X ≠ s.ghost.withProbe.setBad := fun h => by
      have h2 := congrArg HState.bad h
      simp [HState.withProbe, HState.setBad, HState.addLabH, hbf] at h2
    have hne2 : s.ghost.withProbe.addLabH X ≠ s.ghost.withProbe := fun h => by
      have h2 := congrArg HState.labH h
      simp [HState.withProbe, HState.addLabH] at h2
      exact hX h2
    have hiff : ∀ ω, ghostHash v s y ω (ω.answerFn y) = s.ghost.withProbe.addLabH X ↔
        (a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)) := by
      intro ω
      rw [hGone ω]
      constructor
      · intro h
        by_contra hc
        rw [ite_eq_right hc] at h
        split_ifs at h
        · exact hne1 h.symm
        · exact hne2 h.symm
      · intro h
        rw [ite_eq_left h]
    refine ⟨fun b0 hb0 => ?_, ?_, ?_⟩
    · rw [PMF.support_map] at hb0
      obtain ⟨ω, -, rfl⟩ := hb0
      dsimp only
      rw [hGone ω]
      split_ifs <;> simp
    · rw [post_map_apply]
      exact hcan _ fun ω _ h => (hiff ω).1 h
    · have h := post_outside_event_le s h0 (fun ω => ghostHash v s y ω (ω.answerFn y)) s.ghost.withProbe.setBad
        (fun ω => ¬ (a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)))
        ⟨y, hs⟩ (fun _ _ _ _ => Iff.rfl) (fun ω => {truncateHash (pairLabel ω.remaining I κ nd)})
        (fun _ _ _ _ => rfl) 1 (fun _ => (Finset.card_singleton _).le) (fun ω hw hg => ?_)
      · rw [Nat.cast_one, one_mul, mul_comm] at h
        refine h.trans (le_of_eq (congrArg (· * nuE) ?_))
        rw [post_map_apply]
        refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top one_ne_top
          ((tsum_le_tsum fun ω => by split_ifs <;> simp).trans (PMF.tsum_coe (s.post h0)).le)) ?_
        rw [← tsum_add, ← PMF.tsum_coe (s.post h0)]
        refine tsum_congr fun ω => ?_
        by_cases hc0 : a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)
        · rw [ite_eq_left ((hiff ω).2 hc0), ite_eq_right (not_not.2 hc0), zero_add]
        · rw [ite_eq_right (mt (hiff ω).1 hc0), ite_eq_left hc0, add_zero]
      · rw [hGone ω] at hg
        have hnc : ¬ (a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)) :=
          fun hc0 => by rw [ite_eq_left hc0] at hg; exact hne1 hg
        rw [ite_eq_right hnc] at hg
        have hhit : truncateHash (ω.answerFn y) = truncateHash (pairLabel ω.remaining I κ nd) := by
          by_contra hh
          rw [ite_eq_right hh] at hg
          exact hσne hg
        exact ⟨hnc, hoffc ω hw hnc hhit⟩
  · -- neither label known
    rw [ite_eq_right hone]
    have hkL : ¬ s.ghost.labIn s.ghost.views inst κ (pairLeft nd) := fun h => hone (Or.inl h)
    have hkR : ¬ s.ghost.labIn s.ghost.views inst κ (pairRight nd) := fun h => hone (Or.inr h)
    have hGn : ∀ ω, ghostHash v s y ω (ω.answerFn y) =
        if (a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)) ∨
          truncateHash (ω.answerFn y) = truncateHash (pairLabel ω.remaining I κ nd) then s.ghost.withProbe.setBad
        else s.ghost.withProbe := fun ω => by
      rw [hG ω, ite_eq_right hboth, ite_eq_right hone]
    let Ex : Finset (Digest × Digest) := (touchedLabels v ω0 s I inst κ (pairLeft nd) ×ˢ Finset.univ) ∪
      (Finset.univ ×ˢ touchedLabels v ω0 s I inst κ (pairRight nd)) ∪ testedPairs v s I κ nd
    let A : Finset (Digest × Digest) := Finset.univ \ Ex
    have hExc : Ex.card ≤ s.ghost.probes * 2 ^ 144 := by
      have h1 : Ex.card ≤ (touchedLabels v ω0 s I inst κ (pairLeft nd)).card * 2 ^ 144 +
          2 ^ 144 * (touchedLabels v ω0 s I inst κ (pairRight nd)).card + (testedPairs v s I κ nd).card := by
        refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) _)
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, card_digest]
      have h2 : (testedPairs v s I κ nd).card ≤ (testedPairs v s I κ nd).card * 2 ^ 144 :=
        Nat.le_mul_of_pos_right _ (by positivity)
      calc Ex.card ≤ ((touchedLabels v ω0 s I inst κ (pairLeft nd)).card +
            (touchedLabels v ω0 s I inst κ (pairRight nd)).card + (testedPairs v s I κ nd).card) * 2 ^ 144 := by
            rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (touchedLabels v ω0 s I inst κ (pairRight nd)).card]
            omega
        _ ≤ s.ghost.probes * 2 ^ 144 := Nat.mul_le_mul_right _ hcount
    have hAc : (2 ^ 144 - s.ghost.probes) * 2 ^ 144 ≤ A.card := by
      have hu : (Finset.univ : Finset (Digest × Digest)).card = 2 ^ 144 * 2 ^ 144 := by
        rw [Finset.card_univ, Fintype.card_prod, card_digest]
      have hsd : A.card = 2 ^ 144 * 2 ^ 144 - Ex.card := by
        rw [Finset.card_univ_sdiff, Fintype.card_prod, card_digest]
      rw [hsd, Nat.sub_mul]
      omega
    have hA : ∀ q ∈ A, ∀ q' ∈ A, ∀ ω,
        weight s (ω.swapTable₂ (.fors I κ (pairLeft nd) 1) (.fors I κ (pairRight nd) 1) q q') = weight s ω := by
      intro q hq q' hq' ω
      have hq1 := (Finset.mem_sdiff.1 hq).2
      have hq2 := (Finset.mem_sdiff.1 hq').2
      simp only [Ex, Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, true_and, not_or] at hq1 hq2
      exact hswap _ _ (pairClear_of hv hw0 hinst _ _ (fun _ => ⟨hkL, hq1.1.1, hq2.1.1⟩)
        (fun _ => ⟨hkR, hq1.1.2, hq2.1.2⟩) ⟨hq1.2, hq2.2⟩) ω
    have hcan : ∀ E : Sample → Prop, (∀ ω, weight s ω ≠ 0 → E ω →
        a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)) →
        ∑' ω, (if E ω then s.post h0 ω else 0) ≤ 2 * aPE s.ghost.probes ^ 2 := by
      intro E0 hE0
      by_cases hd : (a, b) ∈ A
      · exact (post_le_of_table₂_eq s h0 E0 (pairCells_ne I κ nd) A hA hd
          fun ω hw h => by rw [← (hE0 ω hw h).1, ← (hE0 ω hw h).2]).trans (inv_card_le_two_aPE_sq A _ hp1 hAc)
      · refine (post_eq_zero_of_imp s h0 E0 fun ω hw hcn => ?_).trans_le zero_le
        replace hcn := hE0 ω hw hcn
        have hd' : (a, b) ∈ Ex := by
          by_contra h
          exact hd (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩)
        simp only [Ex, Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, true_and] at hd'
        rcases hd' with (h | h) | h
        · exact hzero _ a h hkL ω hw hcn.1.symm
        · exact hzero _ b h hkR ω hw hcn.2.symm
        · exact hnJ h
    have hhitN := post_outside_event_le s h0
      (fun ω => if ¬ (a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)) ∧
          truncateHash (ω.answerFn y) = truncateHash (pairLabel ω.remaining I κ nd) then s.ghost.withProbe.setBad
        else s.ghost.withProbe) s.ghost.withProbe.setBad (fun _ => True) ⟨y, hs⟩ (fun _ _ _ _ => Iff.rfl)
      (fun ω => {truncateHash (pairLabel ω.remaining I κ nd)}) (fun _ _ _ _ => rfl) 1
      (fun _ => (Finset.card_singleton _).le) (fun ω hw hg => by
        have hcd : ¬ (a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)) ∧
            truncateHash (ω.answerFn y) = truncateHash (pairLabel ω.remaining I κ nd) := by
          by_contra hcd
          rw [ite_eq_right hcd] at hg
          exact hσne hg
        exact ⟨trivial, hoffc ω hw hcd.1 hcd.2⟩)
    simp only [ite_true, PMF.tsum_coe, mul_one, Nat.cast_one, one_mul] at hhitN
    refine ⟨fun b0 hb0 => ?_, ?_⟩
    · rw [PMF.support_map] at hb0
      obtain ⟨ω, -, rfl⟩ := hb0
      dsimp only
      rw [hGn ω]
      split_ifs <;> simp
    · rw [post_map_apply] at hhitN ⊢
      rw [add_comm]
      refine le_trans ?_ (add_le_add (hcan (fun ω => ghostHash v s y ω (ω.answerFn y) = s.ghost.withProbe.setBad ∧
        (a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)))
        fun _ _ h => h.2) hhitN)
      rw [← tsum_add]
      refine tsum_le_tsum fun ω => ?_
      by_cases hg : ghostHash v s y ω (ω.answerFn y) = s.ghost.withProbe.setBad
      · rw [ite_eq_left hg]
        by_cases hc0 : a = ω.table (.fors I κ (pairLeft nd) 1) ∧ b = ω.table (.fors I κ (pairRight nd) 1)
        · rw [ite_eq_left ⟨hg, hc0⟩]
          exact le_self_add
        · have hhit : truncateHash (ω.answerFn y) = truncateHash (pairLabel ω.remaining I κ nd) := by
            by_contra hh
            rw [hGn ω, ite_eq_right (not_or.2 ⟨hc0, hh⟩)] at hg
            exact hσne hg
          rw [ite_eq_left (⟨hc0, hhit⟩ : ¬ (_ ∧ _) ∧ _), ite_eq_left (rfl : s.ghost.withProbe.setBad = _)]
          exact le_add_self
      · rw [ite_eq_right hg]
        exact zero_le

end leanSphincs.V2
