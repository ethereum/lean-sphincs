module

public import Proof.Rom.FrontEnd.Swap.Outside

@[expose] public section

/-!
# The hit-only row

A hit-only hash query (`classifyHash v s y = .hitOnly`) is a chain step at or past the key's codeword, a FORS leaf
that is opened or held, or a structural tweakable input. Its hazard successor goes bad only when the answer, read
off the outside table at an input whose value misses the sample's table, truncates to the site's single target
(`TargetAssignment.targets` has at most one element). That cell is unread by the history (`OutsideUnread`), so the
posterior bad mass is at most `ν` (`kernelRow_hitOnly_of`).
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.Rom

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

set_option maxRecDepth 10000

/-! ## The class of a hit-only step -/

/-- A hit-only step is a live, unasked hash query whose class is `.hitOnly`. -/
theorem classify_eq_hitOnly {s : World} {a : Act} (hc : classify s a = .hitOnly) :
    mass s ≠ 0 ∧ ∃ (y : HashInput) (v : Virt), a = .hash y ∧ s.Live (.hash y) ∧ virtOf s.hist = some v ∧
      ¬ s.Asked y ∧ classifyHash v s y = .hitOnly := by
  unfold classify at hc
  by_cases h : mass s = 0 ∨ ¬ s.Live a
  · rw [ite_eq_left h] at hc
    cases a <;> exact absurd hc (by simp [byCost])
  rw [ite_eq_right h] at hc
  push Not at h
  obtain ⟨h0, hL⟩ := h
  cases a with
  | hash y =>
      cases hv : virtOf s.hist with
      | none => simp only [classifyCore, hv] at hc; cases hc
      | some v =>
          simp only [classifyCore, hv] at hc
          by_cases hbad : v.Bad₀ ∨ s.Asked y
          · rw [ite_eq_left hbad] at hc; cases hc
          · rw [ite_eq_right hbad] at hc
            push Not at hbad
            refine ⟨h0, y, v, rfl, hL, rfl, hbad.2, ?_⟩
            cases hk : classifyHash v s y <;> simp only [hk, HashClass.toStep] at hc <;> first | rfl | cases hc
  | sign m =>
      cases hv : virtOf s.hist with
      | none => simp only [classifyCore, hv] at hc; cases hc
      | some v =>
          simp only [classifyCore, hv] at hc
          by_cases hbad : v.Bad₀ ∨ m ∈ s.ghost.signed ∨ (prevSign m s.hist).isSome
          · rw [ite_eq_left hbad] at hc; cases hc
          · rw [ite_eq_right hbad] at hc; cases hc
  | keygen => cases hc
  | draw n => cases hc
  | halt b => cases hc

/-- The sites of a hash query, with the parse facts of the row and structural sites. -/
theorem hashCase_cases (v : Virt) (y : HashInput) :
    hashCase v y = .free ∨
    (∃ key i j d x, Short.IsShort y ∧
      parse v.parameter candidateActive y = some (.chain key.1 key.2.1 key.2.2 i j, d) ∧
      hashCase v y = .chain key i j d x) ∨
    (∃ I t d, Short.IsShort y ∧ parse v.parameter candidateActive y = some (.fleaf I t.2.1 t.2.2, d) ∧
      hashCase v y = .leaf I t d) ∨
    (∃ I nd t a b, hashCase v y = .pair I nd t a b) ∨
    (∃ m R, hashCase v y = .digest m R) ∨
    (∃ key x, hashCase v y = .encoding key x) ∨
    (Short.IsShort y ∧ parse v.parameter candidateActive y = none ∧ pairOf v y = none ∧ digestQ v y = none ∧
      encQ v y = none ∧ hashCase v y = .structural) := by
  by_cases hs : Short.IsShort y
  swap
  · left
    rw [hashCase, ite_eq_left hs]
  rcases hp : parse v.parameter candidateActive y with _ | ⟨addr, d⟩
  · rcases hq : pairOf v y with _ | ⟨I, κ, nd, a, b⟩
    · rcases hd : digestQ v y with _ | ⟨m, R⟩
      · rcases he : encQ v y with _ | ⟨key, payload⟩
        · have h : hashCase v y =
              if TargetAssignment.parseFields v.parameter y = none then .free else .structural := by
            rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq, hd, he]
          by_cases hf : TargetAssignment.parseFields v.parameter y = none
          · left
            rw [h, ite_eq_left hf]
          · right; right; right; right; right; right
            exact ⟨hs, rfl, rfl, rfl, rfl, by rw [h, ite_eq_right hf]⟩
        · have h : hashCase v y = match v.prepared key with
              | some (c, x) => if HonestEnc v key c payload then .free else .encoding key x
              | none => .free := by
            rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq, hd, he]
            rfl
          rcases hpr : v.prepared key with _ | ⟨c, x⟩
          · left
            rw [h, hpr]
          · by_cases hh : HonestEnc v key c payload
            · left
              rw [h, hpr]
              exact ite_eq_left hh
            · right; right; right; right; right; left
              exact ⟨key, x, by rw [h, hpr]; exact ite_eq_right hh⟩
      · right; right; right; right; left
        exact ⟨m, R, by rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq, hd]⟩
    · have h : hashCase v y = match instOpt I with
          | some inst => .pair I nd (inst, κ, pairLeft nd) a b
          | none => .free := by
        rw [hashCase, ite_eq_right (not_not.2 hs), hp, hq]
        rfl
      rcases hi : instOpt I with _ | inst
      · left
        rw [h, hi]
      · right; right; right; left
        exact ⟨I, nd, _, a, b, by rw [h, hi]⟩
  · cases addr with
    | chain lay tree leaf i j =>
        have h : hashCase v y = match v.word (lay, tree, leaf) with
            | some x => .chain (lay, tree, leaf) i j d x
            | none => .free := by
          rw [hashCase, ite_eq_right (not_not.2 hs), hp]
          rfl
        rcases hw : v.word (lay, tree, leaf) with _ | x
        · left
          rw [h, hw]
        · right; left
          exact ⟨(lay, tree, leaf), i, j, d, x, hs, rfl, by rw [h, hw]⟩
    | fleaf I κ t =>
        have h : hashCase v y = match instOpt I with
            | some inst => .leaf I (inst, κ, t) d
            | none => .free := by
          rw [hashCase, ite_eq_right (not_not.2 hs), hp]
          rfl
        rcases hi : instOpt I with _ | inst
        · left
          rw [h, hi]
        · right; right; left
          exact ⟨I, (inst, κ, t), d, hs, rfl, by rw [h, hi]⟩


/-! ## Answers at the cell -/

/-- The structural cache does not hold a row input. -/
theorem structCache_input_none (mat : SeedModel.Material) (ans : Graph.CanonicalGraphLabels) (P : PublicParameter)
    (addr : Address) (d : Digest) : structCache mat ans (HiddenGraph.input P (addr, d)) = none := by
  unfold structCache
  apply programGraphCache_empty_none
  intro pos hmem heq
  obtain ⟨-, hrow, -⟩ := (Graph.mem_graphOrder _ _).mp hmem
  unfold HiddenGraph.input Graph.canonicalGraphInput at heq
  have hpos := Position.domain_injective (hashFields_injective (Position.domain_inRange _)
    (Position.domain_inRange _) (tweakableInput_injective heq).1)
  apply hrow
  rw [← hpos]
  cases addr <;> trivial

/-- At a row input whose value is not the table's, the sample answers from the outside table. -/
theorem Sample.answerFn_of_parse_miss (ω : Sample) (y : HashInput) (addr : Address) (d : Digest)
    (hp : parse ω.parameter candidateActive y = some (addr, d)) (hd : d ≠ ω.table addr.inputCoordinate) :
    ω.answerFn y = outsideAt ω.outside y := by
  have hy := ((parse_some_iff _ _ _ _).mp hp).1
  have hcache := structCache_input_none (splitMaterial ω.keyOutput ω.highs ω.remaining ω.fixed)
    (splitAnswers ω.highs ω.remaining ω.fixed) ω.parameter addr d
  rw [← hy] at hcache
  unfold Sample.answerFn HiddenGraph.answer
  rw [hp]
  simp only [Option.elim]
  rw [ite_eq_right hd]
  simp only [outsideFn, Eager.extend]
  rw [hcache, Option.getD_none]
  rfl

/-- At an input that is no row and no pair input, the sample answers from the structural cache, else from the
outside table. -/
theorem Sample.answerFn_of_parse_none (ω : Sample) (y : HashInput)
    (hp : parse ω.parameter candidateActive y = none)
    (hpair : ∀ x : Index × FTree × PairIndex × Digest × Digest,
      pairInput ω.parameter x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 ≠ y) :
    ω.answerFn y = (structCache (splitMaterial ω.keyOutput ω.highs ω.remaining ω.fixed)
      (splitAnswers ω.highs ω.remaining ω.fixed) y).getD (outsideAt ω.outside y) := by
  have hrow : pairRow ω.parameter (pairLabel ω.remaining) y = none := by
    unfold pairRow
    rw [dite_eq_right]
    rintro ⟨x, hx⟩
    exact hpair x hx
  unfold Sample.answerFn HiddenGraph.answer
  rw [hp]
  simp only [Option.elim]
  rw [HiddenRows.pairAnswer_of_pair_none _ _ _ hrow]
  rfl

/-- A canonical structural input has no target (`TargetAssignment.canonical_input_excluded`). -/
theorem targets_of_structCache_some (keyOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs) (table : HiddenGraph.Table)
    (results : Concrete.OtsKey → Option (Counter × Encoding)) (y : HashInput) (val : HashOutput)
    (h : structCache (splitMaterial keyOutput highs remaining fixed) (splitAnswers highs remaining fixed) y =
      some val) :
    TargetAssignment.targets (truncateHash keyOutput) (compTable keyOutput fixed highs remaining table results) y =
      ∅ := by
  obtain ⟨position, hmem, rfl⟩ : ∃ position ∈ Graph.graphOrder (structActive),
      y = Graph.canonicalGraphInput (truncateHash keyOutput)
        (GraphCorrectness.materialOts (splitMaterial keyOutput highs remaining fixed))
        (GraphCorrectness.materialFts (splitMaterial keyOutput highs remaining fixed)) position
        (Assembly.labelsOf (splitMaterial keyOutput highs remaining fixed) (splitAnswers highs remaining fixed)) := by
    by_contra hno
    push Not at hno
    have hnone := programGraphCache_empty_none (truncateHash keyOutput)
      (GraphCorrectness.materialOts (splitMaterial keyOutput highs remaining fixed))
      (GraphCorrectness.materialFts (splitMaterial keyOutput highs remaining fixed))
      (Assembly.labelsOf (splitMaterial keyOutput highs remaining fixed) (splitAnswers highs remaining fixed))
      _ y hno
    unfold structCache at h
    simp only [splitMaterial_parameter] at h
    rw [hnone] at h
    cases h
  obtain ⟨hactive, hrow, hpairP⟩ := (Graph.mem_graphOrder _ _).mp hmem
  have hempty := targets_canonical keyOutput fixed highs remaining table results position hactive
  unfold materialT answersT at hempty
  rw [canonicalGraphInput_struct (truncateHash keyOutput) _
    (GraphCorrectness.materialOts (splitMaterial keyOutput highs remaining fixed)) _
    (GraphCorrectness.materialFts (splitMaterial keyOutput highs remaining fixed)) _ _ _ hrow fun child hchild =>
      labelsOf_agree keyOutput highs remaining _ fixed (mix_agree_fixed fixed table) child
        (cellKnown_children position hrow hpairP child hchild)] at hempty
  exact hempty

/-- An input has at most one target. -/
theorem targets_card_le_one (P : PublicParameter) (table : TargetAssignment.Table) (y : HashInput) :
    (TargetAssignment.targets P table y).card ≤ 1 := by
  unfold TargetAssignment.targets
  split
  · simp
  · split
    · simp
    · split_ifs <;> simp

/-! ## A hit-only probe's row -/

/-- The hit-only row from the condition under which the probe goes bad. -/
theorem kernelRow_hitOnly_of_cond (s : World) (h0 : mass s ≠ 0) (hb : ¬ s.ghost.IsBad) (G : Sample → HState)
    (cond : Sample → Prop)
    (hG : ∀ ω, (cond ω → G ω = s.ghost.withProbe.setBad) ∧ (¬ cond ω → G ω = s.ghost.withProbe))
    (y : Eager.ShortIn) (T : Sample → Finset Digest)
    (hT : ∀ u u' ω, OutsideUnread ω s.hist y.1 → T (ω.swapOutside y u u') = T ω)
    (hk : ∀ ω, (T ω).card ≤ 1)
    (himp : ∀ ω, weight s ω ≠ 0 → cond ω →
      OutsideUnread ω s.hist y.1 ∧ truncateHash (ω.outside y) ∈ T ω) :
    KernelRow s.ghost .hitOnly ((s.post h0).map G) := by
  have hne : s.ghost.withProbe.setBad ≠ s.ghost.withProbe := fun h =>
    hb (Or.inl (by have := congrArg HState.bad h; exact this.symm))
  refine ⟨fun b hb' => ?_, ?_⟩
  · rw [PMF.support_map] at hb'
    obtain ⟨ω, -, rfl⟩ := hb'
    by_cases hcd : cond ω
    · rw [(hG ω).1 hcd]
      exact Or.inl rfl
    · rw [(hG ω).2 hcd]
      exact Or.inr rfl
  · have h := post_map_le_of_outside s h0 G _ y T hT 1 hk fun ω hw hg => himp ω hw (by
      by_contra hcd
      exact hne (hg.symm.trans ((hG ω).2 hcd)))
    rwa [Nat.cast_one, one_mul] at h

/-! ## The hit-only row -/

theorem classifyCore_hash_of_classify {s : World} {y : HashInput} {c : StepClass} (h0 : mass s ≠ 0)
    (hL : s.Live (.hash y)) (hc : classify s (.hash y) = c) : classifyCore s (.hash y) = c := by
  unfold classify at hc
  rwa [ite_eq_right (by push Not; exact ⟨h0, hL⟩)] at hc

/-- The game's step on a hash query, projected to the ghost: the posterior pushed through the ghost's successor. -/
theorem step_hash_map_ghost (s : World) (y : HashInput) (h0 : mass s ≠ 0) (hL : s.Live (.hash y)) :
    (s.step (.hash y)).map World.ghost =
      (s.post h0).map fun ω => ghostNext s (.hash y) ω (ω.answerFn y) := by
  unfold World.step
  rw [dite_eq_right h0, ite_eq_left hL, PMF.map_bind, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun ω => (PMF.map_comp _ _ _).trans (PMF.pure_map _ _))

/-- The ghost after a non-trivial hash query is the hazard successor `ghostHash`. -/
theorem ghostNext_hash (s : World) (y : HashInput) (v : Virt) (hv : virtOf s.hist = some v)
    (hnt : ¬ (classifyCore s (.hash y)).Trivial) (ω : Sample) (ans : HashOutput) :
    ghostNext s (.hash y) ω ans = ghostHash v s y ω ans := by
  unfold ghostNext
  rw [ite_eq_right hnt]
  simp only [hv]

/-- **Hit-only row**: the input has at most one target, and the answer, an unread outside cell, equals it with
posterior probability at most `ν`. -/
theorem kernelRow_hitOnly_of (s : World) (a : Act) (hb : ¬ s.ghost.IsBad) (hc : classify s a = .hitOnly) :
    KernelRow s.ghost .hitOnly ((s.step a).map World.ghost) := by
  obtain ⟨h0, y, v, rfl, hL, hv, hask, hcls⟩ := classify_eq_hitOnly hc
  have hnt : ¬ (classifyCore s (.hash y)).Trivial := by
    rw [classifyCore_hash_of_classify h0 hL hc]
    simp [StepClass.Trivial]
  rw [step_hash_map_ghost s y h0 hL]
  simp only [ghostNext_hash s y v hv hnt]
  have hnodig : ∀ ω, weight s ω ≠ 0 → ω.parameter = v.parameter ∧ ω.data = v.data := fun ω hw => by
    have hvirt := virt_eq_of_weight_ne_zero hv hw
    exact ⟨by rw [← hvirt]; rfl, by rw [← hvirt]; rfl⟩
  have hrowUnread : ∀ ω, weight s ω ≠ 0 → ∀ q, parse v.parameter candidateActive y = some q →
      OutsideUnread ω s.hist y := fun ω _ q hp => by
    refine outsideUnread_of s ω y hask (fun m R heq => ?_) (fun key payload heq => ?_)
    · rw [← heq, parse_digest_none] at hp; cases hp
    · rw [← heq, parse_tweakable_none _ _ _ _ _ (fun address => by
        cases address <;> simp [Address.position, Position.domain]) (by trivial)] at hp
      cases hp
  rcases hashCase_cases v y with hcase | ⟨key, i, j, d, x, hs, hp, hcase⟩ | ⟨I, t, d, hs, hp, hcase⟩ |
      ⟨I, nd, t, a, b, hcase⟩ | ⟨m, R, hcase⟩ | ⟨key, x, hcase⟩ | ⟨hs, hp, hpair, hdig, henc, hcase⟩
  · have h : classifyHash v s y = .free := by rw [classifyHash, hcase]
    rw [h] at hcls; cases hcls
  · refine kernelRow_hitOnly_of_cond s h0 hb _
      (fun ω => ¬ d = ω.table (.chain key.1 key.2.1 key.2.2 i ⟨j.val, by have := j.isLt; omega⟩) ∧
        truncateHash (ω.answerFn y) =
          ω.table (.chain key.1 key.2.1 key.2.2 i ⟨j.val + 1, by have := j.isLt; omega⟩))
      (fun ω => ⟨fun h => ?_, fun h => ?_⟩) ⟨y, hs⟩
      (fun ω => {ω.table (.chain key.1 key.2.1 key.2.2 i ⟨j.val + 1, by have := j.isLt; omega⟩)})
      (fun _ _ _ _ => rfl) (fun _ => (Finset.card_singleton _).le) (fun ω hw hcond => ?_)
    · rw [ghostHash, hcase, hcls]
      exact ite_eq_left h
    · rw [ghostHash, hcase, hcls]
      exact ite_eq_right h
    · obtain ⟨hP, -⟩ := hnodig ω hw
      have hp' : parse ω.parameter candidateActive y = some (.chain key.1 key.2.1 key.2.2 i j, d) := by
        rw [hP]; exact hp
      have hans := ω.answerFn_of_parse_miss y _ d hp' hcond.1
      refine ⟨hrowUnread ω hw _ hp, ?_⟩
      rw [Finset.mem_singleton, ← hcond.2, hans]
      unfold outsideAt
      rw [dite_eq_left hs]
  · refine kernelRow_hitOnly_of_cond s h0 hb _
      (fun ω => ¬ d = ω.table (.fors I t.2.1 t.2.2 0) ∧
        truncateHash (ω.answerFn y) = ω.table (.fors I t.2.1 t.2.2 1))
      (fun ω => ⟨fun h => ?_, fun h => ?_⟩) ⟨y, hs⟩ (fun ω => {ω.table (.fors I t.2.1 t.2.2 1)})
      (fun _ _ _ _ => rfl)
      (fun _ => (Finset.card_singleton _).le) (fun ω hw hcond => ?_)
    · rw [ghostHash, hcase, hcls]
      exact ite_eq_left h
    · rw [ghostHash, hcase, hcls]
      exact ite_eq_right h
    · obtain ⟨hP, -⟩ := hnodig ω hw
      have hp' : parse ω.parameter candidateActive y = some (.fleaf I t.2.1 t.2.2, d) := by rw [hP]; exact hp
      have hans := ω.answerFn_of_parse_miss y _ d hp' hcond.1
      refine ⟨hrowUnread ω hw _ hp, ?_⟩
      rw [Finset.mem_singleton, ← hcond.2, hans]
      unfold outsideAt
      rw [dite_eq_left hs]
  · have h : classifyHash v s y = .pairProbe t := by rw [classifyHash, hcase]
    rw [h] at hcls; cases hcls
  · by_cases h1 : m ∈ s.ghost.signed ∧ s.InSignedScan m R
    · have h : classifyHash v s y = .free := by
        rw [classifyHash, hcase]
        exact ite_eq_left h1
      rw [h] at hcls; cases hcls
    · by_cases h2 : s.ghost.cache m R = .fresh
      · have h : classifyHash v s y = .digest m R := by
          rw [classifyHash, hcase]
          exact (ite_eq_right h1).trans (ite_eq_left h2)
        rw [h] at hcls; cases hcls
      · have h : classifyHash v s y = .free := by
          rw [classifyHash, hcase]
          exact (ite_eq_right h1).trans (ite_eq_right h2)
        rw [h] at hcls; cases hcls
  · have h : classifyHash v s y = .encoding key x := by rw [classifyHash, hcase]
    rw [h] at hcls; cases hcls
  · have hnpair : ¬ ∃ x : Index × FTree × PairIndex × Digest × Digest,
        pairInput v.parameter x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = y := fun hex => by
      unfold pairOf at hpair; rw [dite_eq_left hex] at hpair; cases hpair
    have hndig : ¬ ∃ x : Message × Randomness, messageDigestInput v.parameter v.data.root x.1 x.2 = y :=
      fun hex => by unfold digestQ at hdig; rw [dite_eq_left hex] at hdig; cases hdig
    have hnenc : ¬ ∃ x : Concrete.OtsKey × HashInput,
        tweakableHashInput v.parameter (.encoding x.1.1 x.1.2.1 x.1.2.2) x.2 = y :=
      fun hex => by unfold encQ at henc; rw [dite_eq_left hex] at henc; cases henc
    refine kernelRow_hitOnly_of_cond s h0 hb _
      (fun ω => truncateHash (ω.answerFn y) ∈ TargetAssignment.targets v.parameter
        (compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared) y)
      (fun ω => ⟨fun h => ?_, fun h => ?_⟩) ⟨y, hs⟩
      (fun ω => TargetAssignment.targets v.parameter
        (compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared) y)
      (fun u u' ω hU => ?_) (fun ω => targets_card_le_one _ _ _) (fun ω hw hcond => ?_)
    · rw [ghostHash, hcase]
      exact ite_eq_left h
    · rw [ghostHash, hcase]
      exact ite_eq_right h
    · change TargetAssignment.targets v.parameter (compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table
        (ω.swapOutside ⟨y, hs⟩ u u').prepared) y = _
      rw [Sample.prepared_swapOutside _ u u' ω hU.1]
    · obtain ⟨hP, hD⟩ := hnodig ω hw
      have hans := ω.answerFn_of_parse_none y (by rw [hP]; exact hp)
        (fun x hx => hnpair ⟨x, by rw [← hP]; exact hx⟩)
      refine ⟨outsideUnread_of s ω y hask
        (fun m R heq => absurd ⟨(m, R), by rw [← hP, ← hD]; exact heq⟩ hndig)
        (fun key payload heq => hnenc ⟨(key, payload), by rw [← hP]; exact heq⟩), ?_⟩
      cases hsc : structCache (splitMaterial ω.keyOutput ω.highs ω.remaining ω.fixed)
          (splitAnswers ω.highs ω.remaining ω.fixed) y with
      | some val =>
          have hempty := targets_of_structCache_some ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared
            y val hsc
          have hT : TargetAssignment.targets v.parameter
              (compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared) y = ∅ := by
            rw [← hP]
            exact hempty
          rw [hT] at hcond
          exact absurd hcond (Finset.notMem_empty _)
      | none =>
          rw [hsc, Option.getD_none] at hans
          rw [hans] at hcond
          unfold outsideAt at hcond
          rwa [dite_eq_left hs] at hcond

end leanSphincs.Rom
