module

public import Proof.V2.Front.TableSwap

@[expose] public section

/-!
# The posterior law of a hidden chain cell (P1A L3.2(a), L3.3, L3.4)

The four chain rows of P1A Theorem 4.1 price a hash query at step `j` of chain `i` of a key on the input value `d`.
Its contact test compares `d` with the hidden cell `c_j` (`chainCell`), its hit test compares the truncated answer
with `c_{j+1}` (`chainCellSucc`). This file proves the contact law: under the posterior of a non-bad state, the
probability that `c_j = d` for an unasked input is at most `a_p` (`post_chainContact_le`).

The argument is the hidden-cell swap of `TableSwap.lean`. The history excludes values of `c_j` only through
- the contact tests of the queries at `c_j`'s own address (their input values), and
- the target tests of the structural queries at the fields of the address below (their truncated answers),
(`chainExcl`, `chainExclSet`). Each such query is one probe (`ChainFacts.count`). Any two values outside these
exclusions are exchangeable (`weight_swapTable_chain`). The following hold along every history of positive weight
whose ghost is not bad (`chainFacts_of_weight`):
- no contact happens below the frontier (`ChainFacts.noContact`);
- a reached chain's frontier value is the input of a logged query (`ChainFacts.pinned`, so the held-cell hit of
  P1A Theorem 5.1 never separates two allowed values);
- the structural targets were missed (`ChainFacts.passed`).
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge

attribute [local instance] Classical.propDecidable

set_option maxRecDepth 10000

/-! ## Chain cells -/

/-- The hidden value `c_j` of chain `i` of the key `key`: the input coordinate of the chain address at step `j`. -/
def chainCell (key : Key) (i : ChainIndex) (j : ChainStep) : Coordinate :=
  .chain key.1 key.2.1 key.2.2 i ⟨j.val, by have := j.isLt; omega⟩

/-- The value `c_{j+1}`: the output coordinate of the chain address at step `j`. -/
def chainCellSucc (key : Key) (i : ChainIndex) (j : ChainStep) : Coordinate :=
  .chain key.1 key.2.1 key.2.2 i ⟨j.val + 1, by have := j.isLt; omega⟩

theorem chainCell_inj {key key' : Key} {i i' : ChainIndex} {j j' : ChainStep}
    (h : chainCell key' i' j' = chainCell key i j) : key' = key ∧ i' = i ∧ j' = j := by
  simp only [chainCell, Coordinate.chain.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨Prod.ext h1 (Prod.ext h2 h3), h4, Fin.ext h5⟩

theorem chainCellSucc_eq_chainCell {key key' : Key} {i i' : ChainIndex} {j j' : ChainStep}
    (h : chainCellSucc key' i' j' = chainCell key i j) : key' = key ∧ i' = i ∧ j'.val + 1 = j.val := by
  simp only [chainCellSucc, chainCell, Coordinate.chain.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨Prod.ext h1 (Prod.ext h2 h3), h4, h5⟩

theorem chainCellSucc_ne (key : Key) (i : ChainIndex) (j : ChainStep) : chainCellSucc key i j ≠ chainCell key i j :=
  fun h => by have := (chainCellSucc_eq_chainCell h).2.2; omega

theorem fors_ne_chainCell (I : Index) (κ : FTree) (l : FLeaf) (b : Fin 2) (key : Key) (i : ChainIndex)
    (j : ChainStep) : Coordinate.fors I κ l b ≠ chainCell key i j := by
  simp [chainCell]

/-- A hidden chain cell below the top of an active key is unknown. -/
theorem chainCell_unknown (key : Key) (i : ChainIndex) (j : ChainStep)
    (hact : PrunedGraph.KeyActive key.1 key.2.1 key.2.2) : ¬ KnownCoordinate (chainCell key i j) := by
  simp only [KnownCoordinate, chainCell, not_or, not_not]
  exact ⟨by have := j.isLt; omega, hact⟩

theorem inputCoordinate_eq_chainCell {a : Address} {key : Key} {i : ChainIndex} {j : ChainStep}
    (h : a.inputCoordinate = chainCell key i j) : a = .chain key.1 key.2.1 key.2.2 i j := by
  cases a with
  | chain lay tree leaf ch st =>
      simp only [Address.inputCoordinate, chainCell, Coordinate.chain.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, h⟩ := h
      rw [Fin.ext h]
  | fleaf => simp [Address.inputCoordinate, chainCell] at h

theorem outputCoordinate_eq_chainCell {a : Address} {key : Key} {i : ChainIndex} {j : ChainStep}
    (h : a.outputCoordinate = chainCell key i j) :
    ∃ j' : ChainStep, j'.val + 1 = j.val ∧ a = .chain key.1 key.2.1 key.2.2 i j' := by
  cases a with
  | chain lay tree leaf ch st =>
      simp only [Address.outputCoordinate, chainCell, Coordinate.chain.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, h⟩ := h
      exact ⟨st, h, rfl⟩
  | fleaf => simp [Address.outputCoordinate, chainCell] at h

theorem tableSwapT_apply_ne {c c' : Coordinate} (h : c' ≠ c) (u u' : Digest) (T : HiddenGraph.Table) :
    tableSwapT c u u' T c' = T c' :=
  Function.update_of_ne h _ _

section SwapFields

variable (key : Key) (i : ChainIndex) (j : ChainStep) (u u' : Digest) (ω : Sample)

@[simp] theorem Sample.swapTable_keyOutput (c : Coordinate) : (ω.swapTable c u u').keyOutput = ω.keyOutput := rfl
@[simp] theorem Sample.swapTable_fixed (c : Coordinate) : (ω.swapTable c u u').fixed = ω.fixed := rfl
@[simp] theorem Sample.swapTable_highs (c : Coordinate) : (ω.swapTable c u u').highs = ω.highs := rfl
@[simp] theorem Sample.swapTable_remaining (c : Coordinate) : (ω.swapTable c u u').remaining = ω.remaining := rfl
@[simp] theorem Sample.swapTable_outside (c : Coordinate) : (ω.swapTable c u u').outside = ω.outside := rfl
@[simp] theorem Sample.swapTable_parameter (c : Coordinate) : (ω.swapTable c u u').parameter = ω.parameter := rfl

@[simp] theorem Sample.swapTable_prepared (c : Coordinate) : (ω.swapTable c u u').prepared = ω.prepared :=
  Sample.prepared_mapTable _ ω

@[simp] theorem Sample.swapTable_chain_fors (I : Index) (κ : FTree) (l : FLeaf) (b : Fin 2) :
    (ω.swapTable (chainCell key i j) u u').table (.fors I κ l b) = ω.table (.fors I κ l b) :=
  Sample.swapTable_table_ne _ _ _ _ (fors_ne_chainCell I κ l b key i j)

end SwapFields

/-! ## Sites and classes of chain queries -/

/-- An input that parses as a hidden row is short. -/
theorem isShort_of_parse {P : PublicParameter} {a : Address → Prop} {y : HashInput} {q : Address × Digest}
    (h : HiddenGraph.parse P a y = some q) : Short.IsShort y := by
  obtain ⟨rfl, -⟩ := (parse_some_iff P a y q).1 h
  obtain ⟨-, -, hc, -⟩ := Params.code
  have hl : (bytesLE hashBytes q.2).length = hashBytes := bytesLE_length hashBytes q.2
  simp only [Short.IsShort, Short.bound, HiddenGraph.input, tweakableHashInput_length', hl, hc]
  omega

/-- A query that parses at a chain address of a key with a codeword is a chain site. -/
theorem hashCase_of_parse_chain {v : Virt} {y : HashInput} {key : Key} {i : ChainIndex} {j : ChainStep}
    {d : Digest} {x : Encoding}
    (hp : parse v.parameter candidateActive y = some (.chain key.1 key.2.1 key.2.2 i j, d))
    (hw : v.word key = some x) : hashCase v y = .chain key i j d x := by
  have h : hashCase v y = match v.word (key.1, key.2.1, key.2.2) with
      | some x => .chain (key.1, key.2.1, key.2.2) i j d x
      | none => .free := by
    rw [hashCase, ite_eq_right (not_not.2 (isShort_of_parse hp)), hp]
    rfl
  have hw' : v.word (key.1, key.2.1, key.2.2) = some x := hw
  rw [h, hw']

/-- A chain site parses at its address, and its codeword is the key's. -/
theorem parse_of_hashCase_chain {v : Virt} {y : HashInput} {key : Key} {i : ChainIndex} {j : ChainStep}
    {d : Digest} {x : Encoding} (h : hashCase v y = .chain key i j d x) :
    parse v.parameter candidateActive y = some (.chain key.1 key.2.1 key.2.2 i j, d) ∧ v.word key = some x := by
  rcases hashCase_cases v y with hc | ⟨key', i', j', d', x', hs, hp, hc⟩ | ⟨_, _, _, -, -, hc⟩ |
      ⟨_, _, _, _, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨-, -, -, -, -, hc⟩ <;> rw [hc] at h <;> cases h
  refine ⟨hp, ?_⟩
  have h' : hashCase v y = match v.word (key.1, key.2.1, key.2.2) with
      | some x => .chain (key.1, key.2.1, key.2.2) i j d x
      | none => .free := by
    rw [hashCase, ite_eq_right (not_not.2 hs), hp]
    rfl
  rw [hc] at h'
  change v.word (key.1, key.2.1, key.2.2) = some x
  cases hw : v.word (key.1, key.2.1, key.2.2) with
  | none => rw [hw] at h'; cases h'
  | some x'' => rw [hw] at h'; cases h'; rfl

/-- A structural site does not parse. -/
theorem parse_of_hashCase_structural {v : Virt} {y : HashInput} (h : hashCase v y = .structural) :
    parse v.parameter candidateActive y = none := by
  rcases hashCase_cases v y with hc | ⟨_, _, _, _, _, -, -, hc⟩ | ⟨_, _, _, -, -, hc⟩ |
      ⟨_, _, _, _, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨-, hp, -, -, -, hc⟩ <;> rw [hc] at h <;> cases h
  exact hp

/-- The class of a chain site. -/
theorem classifyHash_of_chain {v : Virt} {s : World} {y : HashInput} {key : Key} {i : ChainIndex} {j : ChainStep}
    {d : Digest} {x : Encoding} (hcase : hashCase v y = .chain key i j d x) :
    classifyHash v s y = if (x i).val ≤ j.val then .hitOnly
      else if (s.ghost.depth key).isSome then .chainContact key
      else if j.val + 1 = (x i).val then
        if (∃ d, hashCase v y = .chain key i j d x ∧ s.IsTicket v key i x d) ∧ (key, i) ∈ s.ghost.tickets then
          .chainTicket key i
        else .chainFrontier key i
      else .chainDeep key i (decide (j.val + 2 = (x i).val)) := by
  rw [classifyHash, hcase]

/-- A chain site has a paid class. -/
theorem classifyHash_ne_free_of_chain {v : Virt} {s : World} {y : HashInput} {key : Key} {i : ChainIndex}
    {j : ChainStep} {d : Digest} {x : Encoding} (hcase : hashCase v y = .chain key i j d x) :
    classifyHash v s y ≠ .free := by
  rw [classifyHash_of_chain hcase]
  split_ifs <;> exact fun h => by cases h

theorem classifyHash_ne_free_of_structural {v : Virt} {s : World} {y : HashInput}
    (hcase : hashCase v y = .structural) : classifyHash v s y ≠ .free := by
  rw [classifyHash, hcase]
  exact fun h => by cases h

/-- A query of a chain class is a chain site. -/
theorem exists_chain_of_classifyHash {v : Virt} {s : World} {y : HashInput} {c : HashClass}
    (hc : classifyHash v s y = c) (hfree : c ≠ .free) (hhit : c ≠ .hitOnly)
    (henc : ∀ ℓ x, c ≠ .encoding ℓ x)
    (hleaf : ∀ t, c ≠ .leafProbe t) (hpair : ∀ t, c ≠ .pairProbe t) (hdig : ∀ m R, c ≠ .digest m R) :
    ∃ key i j d x, hashCase v y = .chain key i j d x := by
  rcases hashCase_cases v y with hcase | ⟨key, i, j, d, x, -, -, hcase⟩ | ⟨I, t, d, -, -, hcase⟩ |
      ⟨I, nd, t, a, b, hcase⟩ | ⟨m, R, hcase⟩ | ⟨key, x, hcase⟩ | ⟨-, -, -, -, -, hcase⟩
  · rw [classifyHash, hcase] at hc; exact absurd hc.symm hfree
  · exact ⟨key, i, j, d, x, hcase⟩
  · rw [classifyHash, hcase] at hc
    dsimp only at hc
    split_ifs at hc
    · exact absurd hc.symm hhit
    · exact absurd hc.symm (hleaf t)
  · rw [classifyHash, hcase] at hc; exact absurd hc.symm (hpair t)
  · rw [classifyHash, hcase] at hc
    dsimp only at hc
    split_ifs at hc
    · exact absurd hc.symm hfree
    · exact absurd hc.symm (hdig m R)
    · exact absurd hc.symm hfree
  · rw [classifyHash, hcase] at hc; exact absurd hc.symm (henc key x)
  · rw [classifyHash, hcase] at hc; exact absurd hc.symm hhit

theorem classifyHash_frontier {v : Virt} {s : World} {y : HashInput} {key : Key} {i : ChainIndex}
    {j : ChainStep} {d : Digest} {x : Encoding} {ℓ : Key} {i' : ChainIndex}
    (hcase : hashCase v y = .chain key i j d x) (hc : classifyHash v s y = .chainFrontier ℓ i') :
    ℓ = key ∧ i' = i ∧ j.val + 1 = (x i).val ∧ s.ghost.depth key = none := by
  rw [classifyHash_of_chain hcase] at hc
  by_cases h1 : (x i).val ≤ j.val
  · rw [ite_eq_left h1] at hc; cases hc
  rw [ite_eq_right h1] at hc
  by_cases h2 : (s.ghost.depth key).isSome
  · rw [ite_eq_left h2] at hc; cases hc
  rw [ite_eq_right h2] at hc
  by_cases h3 : j.val + 1 = (x i).val
  · rw [ite_eq_left h3] at hc
    split_ifs at hc
    cases hc
    exact ⟨rfl, rfl, h3, by simpa using h2⟩
  · rw [ite_eq_right h3] at hc; cases hc

theorem classifyHash_ticket {v : Virt} {s : World} {y : HashInput} {key : Key} {i : ChainIndex}
    {j : ChainStep} {d : Digest} {x : Encoding} {ℓ : Key} {i' : ChainIndex}
    (hcase : hashCase v y = .chain key i j d x) (hc : classifyHash v s y = .chainTicket ℓ i') :
    ℓ = key ∧ i' = i ∧ j.val + 1 = (x i).val ∧ s.ghost.depth key = none ∧ (key, i) ∈ s.ghost.tickets := by
  rw [classifyHash_of_chain hcase] at hc
  by_cases h1 : (x i).val ≤ j.val
  · rw [ite_eq_left h1] at hc; cases hc
  rw [ite_eq_right h1] at hc
  by_cases h2 : (s.ghost.depth key).isSome
  · rw [ite_eq_left h2] at hc; cases hc
  rw [ite_eq_right h2] at hc
  by_cases h3 : j.val + 1 = (x i).val
  · rw [ite_eq_left h3] at hc
    split_ifs at hc with h4
    cases hc
    exact ⟨rfl, rfl, h3, by simpa using h2, h4.2⟩
  · rw [ite_eq_right h3] at hc; cases hc

theorem classifyHash_deep {v : Virt} {s : World} {y : HashInput} {key : Key} {i : ChainIndex}
    {j : ChainStep} {d : Digest} {x : Encoding} {ℓ : Key} {i' : ChainIndex} {b : Bool}
    (hcase : hashCase v y = .chain key i j d x) (hc : classifyHash v s y = .chainDeep ℓ i' b) :
    ℓ = key ∧ i' = i ∧ j.val + 1 < (x i).val ∧ s.ghost.depth key = none ∧
      b = decide (j.val + 2 = (x i).val) := by
  rw [classifyHash_of_chain hcase] at hc
  by_cases h1 : (x i).val ≤ j.val
  · rw [ite_eq_left h1] at hc; cases hc
  rw [ite_eq_right h1] at hc
  by_cases h2 : (s.ghost.depth key).isSome
  · rw [ite_eq_left h2] at hc; cases hc
  rw [ite_eq_right h2] at hc
  by_cases h3 : j.val + 1 = (x i).val
  · rw [ite_eq_left h3] at hc
    split_ifs at hc
  · rw [ite_eq_right h3] at hc
    cases hc
    exact ⟨rfl, rfl, by omega, by simpa using h2, rfl⟩

theorem classifyHash_contact {v : Virt} {s : World} {y : HashInput} {key : Key} {i : ChainIndex}
    {j : ChainStep} {d : Digest} {x : Encoding} {ℓ : Key}
    (hcase : hashCase v y = .chain key i j d x) (hc : classifyHash v s y = .chainContact ℓ) :
    ℓ = key ∧ j.val < (x i).val ∧ (s.ghost.depth key).isSome := by
  rw [classifyHash_of_chain hcase] at hc
  by_cases h1 : (x i).val ≤ j.val
  · rw [ite_eq_left h1] at hc; cases hc
  rw [ite_eq_right h1] at hc
  by_cases h2 : (s.ghost.depth key).isSome
  · rw [ite_eq_left h2] at hc
    cases hc
    exact ⟨rfl, by omega, h2⟩
  rw [ite_eq_right h2] at hc
  split_ifs at hc

/-! ## The ghost of a chain query -/

section Ghost

variable {v : Virt} {s : World} {y : HashInput} {key : Key} {i : ChainIndex} {j : ChainStep} {d : Digest}
  {x : Encoding}

theorem ghostHash_frontier (hcase : hashCase v y = .chain key i j d x) {ℓ : Key} {i' : ChainIndex}
    (hc : classifyHash v s y = .chainFrontier ℓ i') (ω : Sample) (ans : HashOutput) :
    ghostHash v s y ω ans = if d = ω.table (chainCell key i j) then s.ghost.withProbe.setDepth key i
      else if truncateHash ans = ω.table (chainCellSucc key i j) then s.ghost.withProbe.setBad
      else s.ghost.withProbe := by
  rw [ghostHash, hcase, hc]
  rfl

theorem ghostHash_ticket (hcase : hashCase v y = .chain key i j d x) {ℓ : Key} {i' : ChainIndex}
    (hc : classifyHash v s y = .chainTicket ℓ i') (ω : Sample) (ans : HashOutput) :
    ghostHash v s y ω ans = if d = ω.table (chainCell key i j) ∨
        truncateHash ans = ω.table (chainCellSucc key i j) then s.ghost.withProbe.setBad
      else s.ghost.withProbe.useTicket key i := by
  rw [ghostHash, hcase, hc]
  rfl

theorem ghostHash_deep (hcase : hashCase v y = .chain key i j d x) {ℓ : Key} {i' : ChainIndex} {b : Bool}
    (hc : classifyHash v s y = .chainDeep ℓ i' b) (ω : Sample) (ans : HashOutput) :
    ghostHash v s y ω ans = if d = ω.table (chainCell key i j) then s.ghost.withProbe.setBad
      else if b then s.ghost.withProbe.addTicket key i else s.ghost.withProbe := by
  rw [ghostHash, hcase, hc]
  rfl

theorem ghostHash_contact (hcase : hashCase v y = .chain key i j d x) {ℓ : Key}
    (hc : classifyHash v s y = .chainContact ℓ) (ω : Sample) (ans : HashOutput) :
    ghostHash v s y ω ans = if d = ω.table (chainCell key i j) ∨
        ((j.val + 1 = (x i).val ∨ (s.ghost.depth key = some i ∧ j.val + 2 = (x i).val)) ∧
          truncateHash ans = ω.table (chainCellSucc key i j)) then s.ghost.withProbe.setBad
      else s.ghost.withProbe := by
  rw [ghostHash, hcase, hc]
  rfl

theorem ghostHash_structural (hcase : hashCase v y = .structural) (ω : Sample) (ans : HashOutput) :
    ghostHash v s y ω ans = if truncateHash ans ∈ TargetAssignment.targets v.parameter
        (compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared) y then s.ghost.withProbe.setBad
      else s.ghost.withProbe := by
  rw [ghostHash, hcase]

/-- **A contact below the frontier is bad** (P1A L3.3). -/
theorem ghostHash_bad_of_contact (hcase : hashCase v y = .chain key i j d x) (hlt : j.val + 1 < (x i).val)
    (ω : Sample) (ans : HashOutput) (hct : d = ω.table (chainCell key i j)) :
    (ghostHash v s y ω ans).bad = true := by
  by_cases h2 : (s.ghost.depth key).isSome
  · have hk : classifyHash v s y = .chainContact key := by
      rw [classifyHash_of_chain hcase, ite_eq_right (show ¬ (x i).val ≤ j.val by omega), ite_eq_left h2]
    rw [ghostHash_contact hcase hk, ite_eq_left (Or.inl hct)]
    rfl
  · have hk : classifyHash v s y = .chainDeep key i (decide (j.val + 2 = (x i).val)) := by
      rw [classifyHash_of_chain hcase, ite_eq_right (show ¬ (x i).val ≤ j.val by omega), ite_eq_right h2,
        ite_eq_right (show ¬ j.val + 1 = (x i).val by omega)]
    rw [ghostHash_deep hcase hk, ite_eq_left hct]
    rfl

/-- A structural target hit is bad. -/
theorem ghostHash_bad_of_structural (hcase : hashCase v y = .structural) (ω : Sample) (ans : HashOutput)
    (hm : truncateHash ans ∈ TargetAssignment.targets v.parameter
      (compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared) y) :
    (ghostHash v s y ω ans).bad = true := by
  rw [ghostHash_structural hcase, ite_eq_left hm]
  rfl

end Ghost

theorem encodingNext_depth (σ : HState) (key : Key) (x w : Encoding) :
    (encodingNext σ key x w).depth = σ.depth := by
  unfold encodingNext
  split_ifs
  · rfl
  · split <;> (try split_ifs) <;> simp [HState.addMark, HState.setBad]
  · rfl

theorem ghostSign_depth (s : World) (m : Message) (ω : Sample) (R0 : Randomness) :
    (ghostSign s m ω R0).depth = s.ghost.depth := by
  unfold ghostSign
  dsimp only
  (repeat' split) <;> simp [HState.disclose, HState.markSigned]

/-- **Only a frontier contact moves a depth** (P1A L3.3): a hash query keeps every depth, or is a contact at the
frontier `x_i − 1` of a chain and sets the key's depth to it. -/
theorem ghostHash_depth (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput) :
    (ghostHash v s y ω ans).depth = s.ghost.depth ∨
      ∃ key i j d x, hashCase v y = .chain key i j d x ∧ j.val + 1 = (x i).val ∧
        d = ω.table (chainCell key i j) ∧ ghostHash v s y ω ans = s.ghost.withProbe.setDepth key i := by
  rcases hashCase_cases v y with hcase | ⟨key, i, j, d, x, -, -, hcase⟩ | ⟨I, t, d, -, -, hcase⟩ |
      ⟨I, nd, t, a, b, hcase⟩ | ⟨m, R, hcase⟩ | ⟨key, x, hcase⟩ | ⟨-, -, -, -, -, hcase⟩
  · left; rw [ghostHash, hcase]
  · by_cases hf : ∃ ℓ i', classifyHash v s y = .chainFrontier ℓ i'
    · obtain ⟨ℓ, i', hk⟩ := hf
      obtain ⟨-, -, h3, -⟩ := classifyHash_frontier hcase hk
      rw [ghostHash_frontier hcase hk]
      split_ifs with hct
      · exact Or.inr ⟨key, i, j, d, x, hcase, h3, hct, rfl⟩
      · left; rfl
      · left; rfl
    · left
      rcases hk : classifyHash v s y with
        _ | _ | ⟨ℓ, i'⟩ | ⟨ℓ, i'⟩ | ⟨ℓ, i', b⟩ | ℓ | ⟨ℓ, x'⟩ | t | t | ⟨m, R⟩
      · exact absurd hk (classifyHash_ne_free_of_chain hcase)
      · rw [ghostHash, hcase, hk]
        dsimp only
        split_ifs <;> rfl
      · exact absurd ⟨_, _, hk⟩ hf
      · rw [ghostHash_ticket hcase hk]
        split_ifs <;> rfl
      · rw [ghostHash_deep hcase hk]
        split_ifs <;> rfl
      · rw [ghostHash_contact hcase hk]
        split_ifs <;> rfl
      all_goals rw [classifyHash_of_chain hcase] at hk; split_ifs at hk
  all_goals left; rw [ghostHash, hcase]; dsimp only
  all_goals (repeat' split) <;> simp [HState.withProbe, HState.setBad, HState.addSkH, HState.addPre,
    HState.addLabH, HState.landDigest, HState.missDigest, encodingNext_depth]

/-- A step that is no hash query keeps every depth. -/
theorem ghostNext_depth_of_not_hash (s : World) (a : Act) (ω : Sample) (ans : a.Ans) (hne : ∀ y, a ≠ .hash y) :
    (ghostNext s a ω ans).depth = s.ghost.depth := by
  cases a with
  | hash y => exact absurd rfl (hne y)
  | sign m =>
      unfold ghostNext
      split_ifs
      · rfl
      · exact ghostSign_depth _ _ _ _
  | _ =>
      unfold ghostNext
      split_ifs <;> rfl

theorem HashClass.toStep_trivial_iff (c : HashClass) : c.toStep.Trivial ↔ c = .free := by
  cases c <;> simp [HashClass.toStep, StepClass.Trivial]


/-! ## The exclusions of a hidden chain cell -/

/-- The value that a logged entry excludes for the hidden cell `c_j` of chain `i` of `key` (P1A L3.2(a)): the input
value of a query at the cell's own address (its contact test), or the truncated answer of a structural query at the
fields of the chain address below (its target test). -/
noncomputable def chainExcl (v : Virt) (key : Key) (i : ChainIndex) (j : ChainStep) : Entry → Option Digest
  | ⟨.hash z, ans⟩ =>
      match hashCase v z with
      | .chain key' i' j' d _ => if key' = key ∧ i' = i ∧ j' = j then some d else none
      | .structural =>
          if ∃ j' : ChainStep, j'.val + 1 = j.val ∧ TargetAssignment.parseFields v.parameter z =
              some (hashDomainFields (Position.chain key.1 key.2.1 key.2.2 i j').domain) then
            some (truncateHash ans)
          else none
      | _ => none
  | _ => none

/-- The values that a history excludes for the hidden cell `c_j` of chain `i` of `key`. -/
noncomputable def chainExclSet (v : Virt) (key : Key) (i : ChainIndex) (j : ChainStep) (l : List Entry) :
    Finset Digest :=
  (l.filterMap (chainExcl v key i j)).toFinset

section Excl

variable {v : Virt} {key : Key} {i : ChainIndex} {j : ChainStep}

theorem mem_chainExclSet {l : List Entry} {d : Digest} :
    d ∈ chainExclSet v key i j l ↔ ∃ e ∈ l, chainExcl v key i j e = some d := by
  simp [chainExclSet, List.mem_filterMap]

theorem chainExclSet_mono {l l' : List Entry} (h : ∀ e ∈ l, e ∈ l') :
    chainExclSet v key i j l ⊆ chainExclSet v key i j l' := by
  intro d hd
  rw [mem_chainExclSet] at hd ⊢
  obtain ⟨e, he, h'⟩ := hd
  exact ⟨e, h e he, h'⟩

theorem chainExclSet_subset_append (l : List Entry) (e : Entry) :
    chainExclSet v key i j l ⊆ chainExclSet v key i j (l ++ [e]) :=
  chainExclSet_mono fun _ h => List.mem_append_left _ h

theorem chainExclSet_append_of_none {l : List Entry} {e : Entry} (h : chainExcl v key i j e = none) :
    chainExclSet v key i j (l ++ [e]) = chainExclSet v key i j l := by
  ext d
  simp only [mem_chainExclSet, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨e', he' | rfl, h'⟩
    · exact ⟨e', he', h'⟩
    · rw [h] at h'; cases h'
  · rintro ⟨e', he', h'⟩
    exact ⟨e', Or.inl he', h'⟩

theorem chainExclSet_append_of_mem {l : List Entry} {e : Entry} (h : e ∈ l) :
    chainExclSet v key i j (l ++ [e]) = chainExclSet v key i j l := by
  ext d
  simp only [mem_chainExclSet, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨e', he' | rfl, h'⟩
    · exact ⟨e', he', h'⟩
    · exact ⟨e', h, h'⟩
  · rintro ⟨e', he', h'⟩
    exact ⟨e', Or.inl he', h'⟩

theorem chainExclSet_append_subset {l : List Entry} {e : Entry} {d : Digest} (h : chainExcl v key i j e = some d) :
    chainExclSet v key i j (l ++ [e]) ⊆ insert d (chainExclSet v key i j l) := by
  intro d' hd'
  rw [mem_chainExclSet] at hd'
  obtain ⟨e', he', h'⟩ := hd'
  rcases List.mem_append.1 he' with he' | he'
  · exact Finset.mem_insert_of_mem (mem_chainExclSet.2 ⟨e', he', h'⟩)
  · rw [List.mem_singleton] at he'
    subst he'
    rw [h] at h'
    cases h'
    exact Finset.mem_insert_self _ _

theorem chainExcl_not_hash {a : Act} (hne : ∀ y, a ≠ .hash y) (r : a.Ans) :
    chainExcl v key i j ⟨a, r⟩ = none := by
  cases a with
  | hash y => exact absurd rfl (hne y)
  | _ => rfl

/-- An entry that excludes a value is a query at a chain or a structural site. -/
theorem chainExcl_site {z : HashInput} {ans : HashOutput} {d : Digest}
    (h : chainExcl v key i j ⟨.hash z, ans⟩ = some d) :
    (∃ key' i' j' d' x', hashCase v z = .chain key' i' j' d' x') ∨ hashCase v z = .structural := by
  simp only [chainExcl] at h
  split at h
  · exact Or.inl ⟨_, _, _, _, _, by assumption⟩
  · exact Or.inr (by assumption)
  · cases h

theorem chainExcl_chain {z : HashInput} {ans : HashOutput} {d : Digest} {x : Encoding}
    (hc : hashCase v z = .chain key i j d x) : chainExcl v key i j ⟨.hash z, ans⟩ = some d := by
  simp [chainExcl, hc]

theorem chainExcl_structural {z : HashInput} {ans : HashOutput} {j' : ChainStep}
    (hc : hashCase v z = .structural) (hj : j'.val + 1 = j.val)
    (hf : TargetAssignment.parseFields v.parameter z =
      some (hashDomainFields (Position.chain key.1 key.2.1 key.2.2 i j').domain)) :
    chainExcl v key i j ⟨.hash z, ans⟩ = some (truncateHash ans) := by
  simp only [chainExcl, hc]
  exact ite_eq_left ⟨j', hj, hf⟩

/-- The two kinds of exclusions. -/
theorem mem_chainExclSet_cases {l : List Entry} {d : Digest} (hd : d ∈ chainExclSet v key i j l) :
    (∃ (z : HashInput) (ans : HashOutput) (x : Encoding), (⟨.hash z, ans⟩ : Entry) ∈ l ∧
      hashCase v z = .chain key i j d x) ∨
    (∃ (z : HashInput) (ans : HashOutput) (j' : ChainStep), (⟨.hash z, ans⟩ : Entry) ∈ l ∧
      hashCase v z = .structural ∧ j'.val + 1 = j.val ∧ TargetAssignment.parseFields v.parameter z =
        some (hashDomainFields (Position.chain key.1 key.2.1 key.2.2 i j').domain) ∧ truncateHash ans = d) := by
  obtain ⟨⟨a, r⟩, he, h⟩ := mem_chainExclSet.1 hd
  cases a with
  | hash z =>
      simp only [chainExcl] at h
      split at h
      · next key' i' j' d' x' hc =>
          split_ifs at h with hk
          obtain ⟨rfl, rfl, rfl⟩ := hk
          cases h
          exact Or.inl ⟨z, r, x', he, hc⟩
      · next hc =>
          split_ifs at h with hk
          obtain ⟨j', hj, hf⟩ := hk
          cases h
          exact Or.inr ⟨z, r, j', he, hc, hj, hf, rfl⟩
      · cases h
  | _ => cases h

end Excl

/-! ## The facts of a history -/

theorem entry_hash_inj {z z' : HashInput} {ans ans' : HashOutput}
    (h : (⟨.hash z', ans'⟩ : Entry) = ⟨.hash z, ans⟩) : z' = z ∧ ans' = ans := by
  cases h
  exact ⟨rfl, rfl⟩

theorem ansAt_hash {s : World} {ω : Sample} {z : HashInput} {ans : HashOutput}
    (hA : s.ansAt ω (.hash z) ans ≠ 0) : ω.answerFn z = ans := by
  change PMF.pure (ω.answerFn z) ans ≠ 0 at hA
  exact ((PMF.mem_support_pure_iff _ _).1 hA).symm

theorem virtOf_of_live_hash {s : World} {z : HashInput} (hL : s.Live (.hash z)) : ∃ v, virtOf s.hist = some v := by
  rcases hL with h | h
  · cases h
  · exact Option.isSome_iff_exists.1 h

/-- The facts of a history at a sample of positive weight whose ghost is not bad (P1A L3.2–L3.4). -/
structure ChainFacts (ω : Sample) (s : World) : Prop where
  /-- No query below a chain's frontier hit its hidden input (such a contact is bad, P1A L3.3). -/
  noContact : ∀ (z : HashInput) (ans : HashOutput), (⟨.hash z, ans⟩ : Entry) ∈ s.hist → ∀ key i j d x,
    hashCase ω.virt z = .chain key i j d x → j.val + 1 < (x i).val → d ≠ ω.table (chainCell key i j)
  /-- A reached chain's frontier value is the input of a logged query (P1A L3.3). -/
  pinned : ∀ key i, s.ghost.depth key = some i →
    ∃ (z : HashInput) (ans : HashOutput) (j : ChainStep) (d : Digest) (x : Encoding),
      (⟨.hash z, ans⟩ : Entry) ∈ s.hist ∧ hashCase ω.virt z = .chain key i j d x ∧ j.val + 1 = (x i).val ∧
        d = ω.table (chainCell key i j)
  /-- Every structural query missed its target. -/
  passed : ∀ (z : HashInput) (ans : HashOutput), (⟨.hash z, ans⟩ : Entry) ∈ s.hist →
    hashCase ω.virt z = .structural → truncateHash ans ∉ TargetAssignment.targets ω.virt.parameter
      (compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared) z
  /-- Every exclusion is a probe (P1A L3.2(a): `e ≤ p`). -/
  count : ∀ key i j, (chainExclSet ω.virt key i j s.hist).card ≤ s.ghost.probes

/-- **The facts of a history** hold at every state of positive weight whose ghost is not bad. -/
theorem chainFacts_of_weight (ω : Sample) (hv0 : ¬ ω.virt.Bad₀) :
    ∀ s, weight s ω ≠ 0 → s.ghost.bad = false → ChainFacts ω s := by
  refine weight_induction ω (fun s => s.ghost.bad = false → ChainFacts ω s) ?_ ?_
  · intro _
    refine ⟨fun z ans h => absurd h List.not_mem_nil, fun key i h => ?_, fun z ans h => absurd h List.not_mem_nil,
      fun key i j => ?_⟩
    · simp [World.init, HState.init] at h
    · simp [chainExclSet, World.init]
  intro s a ans hw ih hL hA hb'
  change (ghostNext s a ω ans).bad = false at hb'
  have hbs : s.ghost.bad = false := by
    cases hsb : s.ghost.bad
    · rfl
    · rw [ghostNext_bad s a ω ans hsb] at hb'; cases hb'
  have F := ih hbs
  have hmem : ∀ e, e ∈ (s.next a ans (ghostNext s a ω ans)).hist → e ∈ s.hist ∨ e = ⟨a, ans⟩ := by
    intro e he
    simpa [World.next] using he
  have hmem' : ∀ e ∈ s.hist, e ∈ (s.next a ans (ghostNext s a ω ans)).hist := fun e he =>
    List.mem_append_left _ he
  have hhist : (s.next a ans (ghostNext s a ω ans)).hist = s.hist ++ [⟨a, ans⟩] := rfl
  have hghost : (s.next a ans (ghostNext s a ω ans)).ghost = ghostNext s a ω ans := rfl
  by_cases hh : ∃ z, a = .hash z
  swap
  · have hne : ∀ y, a ≠ .hash y := fun y h => hh ⟨y, h⟩
    have hd := ghostNext_depth_of_not_hash s a ω ans hne
    have hnew : ∀ (z : HashInput) (ans' : HashOutput), (⟨.hash z, ans'⟩ : Entry) ∈
        (s.next a ans (ghostNext s a ω ans)).hist → (⟨.hash z, ans'⟩ : Entry) ∈ s.hist := by
      intro z ans' h
      rcases hmem _ h with h | h
      · exact h
      · exact absurd (congrArg Sigma.fst h).symm (hne z)
    refine ⟨fun z ans' h => F.noContact z ans' (hnew z ans' h), fun key i h => ?_,
      fun z ans' h => F.passed z ans' (hnew z ans' h), fun key i j => ?_⟩
    · rw [hghost, hd] at h
      obtain ⟨z, ans', j, d, x, h1, h2⟩ := F.pinned key i h
      exact ⟨z, ans', j, d, x, hmem' _ h1, h2⟩
    · rw [hhist, chainExclSet_append_of_none (chainExcl_not_hash hne ans), hghost]
      exact (F.count key i j).trans (ghostNext_probes_ge s a ω ans)
  obtain ⟨z, rfl⟩ := hh
  have hans : ω.answerFn z = ans := ansAt_hash hA
  obtain ⟨v, hv⟩ := virtOf_of_live_hash hL
  have hvω : ω.virt = v := virt_eq_of_weight_ne_zero hv hw
  subst hvω
  have hnew : ∀ (z' : HashInput) (ans' : HashOutput), (⟨.hash z', ans'⟩ : Entry) ∈
      (s.next (.hash z) ans (ghostNext s (.hash z) ω ans)).hist →
      (⟨.hash z', ans'⟩ : Entry) ∈ s.hist ∨ (z' = z ∧ ans' = ans) := by
    intro z' ans' h
    rcases hmem _ h with h | h
    · exact Or.inl h
    · exact Or.inr (entry_hash_inj h)
  by_cases hask : s.Asked z
  · have hg : ghostNext s (.hash z) ω ans = s.ghost :=
      ghostNext_of_trivial s _ ω ans (classifyCore_hash_trivial_of_asked s z hask)
    obtain ⟨⟨a', r⟩, he, h1⟩ := hask
    change a' = .hash z at h1
    subst h1
    have hin : (⟨.hash z, ans⟩ : Entry) ∈ s.hist := by
      have hr : ω.answerFn z = r := answerFn_of_mem_hist hw he
      rw [← hans, hr]
      exact he
    have hold : ∀ (z' : HashInput) (ans' : HashOutput), (⟨.hash z', ans'⟩ : Entry) ∈
        (s.next (.hash z) ans (ghostNext s (.hash z) ω ans)).hist → (⟨.hash z', ans'⟩ : Entry) ∈ s.hist := by
      intro z' ans' h
      rcases hnew z' ans' h with h | ⟨rfl, rfl⟩
      · exact h
      · exact hin
    refine ⟨fun z' ans' h => F.noContact z' ans' (hold z' ans' h), fun key i h => ?_,
      fun z' ans' h => F.passed z' ans' (hold z' ans' h), fun key i j => ?_⟩
    · rw [hghost, hg] at h
      obtain ⟨z', ans', j, d, x, h1, h2⟩ := F.pinned key i h
      exact ⟨z', ans', j, d, x, hmem' _ h1, h2⟩
    · rw [hhist, chainExclSet_append_of_mem hin, hghost, hg]
      exact F.count key i j
  have hcore : classifyCore s (.hash z) = (classifyHash ω.virt s z).toStep := by
    simp only [classifyCore, hv]
    exact ite_eq_right (fun h => h.elim hv0 hask)
  by_cases hfree : classifyHash ω.virt s z = .free
  · have hg : ghostNext s (.hash z) ω ans = s.ghost := by
      refine ghostNext_of_trivial s _ ω ans ?_
      rw [hcore, hfree]
      exact Or.inr (Or.inl rfl)
    have hnc : ∀ key i j d x, hashCase ω.virt z ≠ .chain key i j d x := fun key i j d x hc =>
      classifyHash_ne_free_of_chain hc hfree
    have hns : hashCase ω.virt z ≠ .structural := fun hc => classifyHash_ne_free_of_structural hc hfree
    have hx : ∀ key i j, chainExcl ω.virt key i j ⟨.hash z, ans⟩ = none := by
      intro key i j
      by_contra hx
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hx
      rcases chainExcl_site hd with ⟨key', i', j', d', x', hc⟩ | hc
      · exact hnc key' i' j' d' x' hc
      · exact hns hc
    refine ⟨fun z' ans' h key i j d x hc => ?_, fun key i h => ?_, fun z' ans' h hc => ?_, fun key i j => ?_⟩
    · rcases hnew z' ans' h with h | ⟨rfl, rfl⟩
      · exact F.noContact z' ans' h key i j d x hc
      · exact absurd hc (hnc key i j d x)
    · rw [hghost, hg] at h
      obtain ⟨z', ans', j, d, x, h1, h2⟩ := F.pinned key i h
      exact ⟨z', ans', j, d, x, hmem' _ h1, h2⟩
    · rcases hnew z' ans' h with h | ⟨rfl, rfl⟩
      · exact F.passed z' ans' h hc
      · exact absurd hc hns
    · rw [hhist, chainExclSet_append_of_none (hx key i j), hghost, hg]
      exact F.count key i j
  have hnt : ¬ (classifyCore s (.hash z)).Trivial := by
    rw [hcore, HashClass.toStep_trivial_iff]
    exact hfree
  have hg : ghostNext s (.hash z) ω ans = ghostHash ω.virt s z ω ans := ghostNext_hash s z ω.virt hv hnt ω ans
  rw [hg] at hb'
  refine ⟨fun z' ans' h key i j d x hc hlt => ?_, fun key i h => ?_, fun z' ans' h hc => ?_, fun key i j => ?_⟩
  · rcases hnew z' ans' h with h | ⟨rfl, rfl⟩
    · exact F.noContact z' ans' h key i j d x hc hlt
    · intro hct
      rw [ghostHash_bad_of_contact hc hlt ω ans' hct] at hb'
      cases hb'
  · rw [hghost, hg] at h
    rcases ghostHash_depth ω.virt s z ω ans with hd | ⟨key', i', j, d, x, hc, h3, hct, heq⟩
    · rw [hd] at h
      obtain ⟨z', ans', j, d, x, h1, h2⟩ := F.pinned key i h
      exact ⟨z', ans', j, d, x, hmem' _ h1, h2⟩
    · rw [heq] at h
      by_cases hk : key = key'
      · subst hk
        simp only [HState.setDepth, HState.withProbe, Function.update_self, Option.some.injEq] at h
        subst h
        exact ⟨z, ans, j, d, x, by rw [hhist]; exact List.mem_append_right _ (List.mem_singleton_self _), hc, h3,
          hct⟩
      · simp only [HState.setDepth, HState.withProbe, Function.update_of_ne hk] at h
        obtain ⟨z', ans', j, d, x, h1, h2⟩ := F.pinned key i h
        exact ⟨z', ans', j, d, x, hmem' _ h1, h2⟩
  · rcases hnew z' ans' h with h | ⟨rfl, rfl⟩
    · exact F.passed z' ans' h hc
    · intro hm
      rw [ghostHash_bad_of_structural hc ω ans' hm] at hb'
      cases hb'
  · rw [hhist, hghost, hg]
    by_cases hx : chainExcl ω.virt key i j ⟨.hash z, ans⟩ = none
    · rw [chainExclSet_append_of_none hx]
      exact (F.count key i j).trans (ghostHash_probes_ge _ _ _ _ _)
    · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hx
      have hp : (ghostHash ω.virt s z ω ans).probes = s.ghost.probes + 1 := by
        rcases chainExcl_site hd with ⟨key', i', j', d', x', hc⟩ | hc
        · exact ghostHash_probes_of_chain _ _ _ _ _ hc
        · exact ghostHash_probes_of_structural _ _ _ _ _ hc
      rw [hp]
      calc (chainExclSet ω.virt key i j (s.hist ++ [⟨.hash z, ans⟩])).card
          ≤ (insert d (chainExclSet ω.virt key i j s.hist)).card :=
            Finset.card_le_card (chainExclSet_append_subset hd)
        _ ≤ (chainExclSet ω.virt key i j s.hist).card + 1 := Finset.card_insert_le _ _
        _ ≤ s.ghost.probes + 1 := Nat.add_le_add_right (F.count key i j) 1


/-! ## The canonical inputs and the structural targets of a chain cell -/

theorem coordinateCell_chainCell (key : Key) (i : ChainIndex) (j : ChainStep) :
    coordinateCell (chainCell key i j) = if _h : j.val = 0 then .inl (.inl (key.1, key.2.1, key.2.2, i))
      else .inr (.chain key.1 key.2.1 key.2.2 i ⟨j.val - 1, by have := j.isLt; omega⟩) := rfl

/-- The sampled answer of the chain position below a cell holds the cell. -/
theorem coordinateCell_chainCell_of_succ (key : Key) (i : ChainIndex) {j j' : ChainStep}
    (hj : j'.val + 1 = j.val) :
    (Sum.inr (Position.chain key.1 key.2.1 key.2.2 i j') : SampleCell) = coordinateCell (chainCell key i j) := by
  rw [coordinateCell_chainCell, dite_eq_right (by omega)]
  congr 2
  exact Fin.ext (by simp; omega)

/-- A position whose sampled answer holds a chain cell is the chain position below it. -/
theorem eq_of_coordinateCell_chainCell {key : Key} {i : ChainIndex} {j : ChainStep} {p : Position}
    (h : (Sum.inr p : SampleCell) = coordinateCell (chainCell key i j)) :
    ∃ j' : ChainStep, j'.val + 1 = j.val ∧ p = .chain key.1 key.2.1 key.2.2 i j' := by
  rw [coordinateCell_chainCell] at h
  split_ifs at h with h0
  obtain rfl := Sum.inr.inj h
  exact ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), rfl⟩

/-- A chain position among the children of a position: its successor, or the leaf over the chain tops. -/
theorem chain_mem_children {p : Position} {lay : Layer} {tree : TreeIndex} {leaf : LeafIndex} {ch : ChainIndex}
    {st : ChainStep} (h : Position.chain lay tree leaf ch st ∈ p.children) :
    (∃ lay' tree' leaf' ch' st', p = .chain lay' tree' leaf' ch' st') ∨ st = Position.lastChainStep := by
  cases p with
  | chain lay' tree' leaf' ch' st' => exact Or.inl ⟨_, _, _, _, _, rfl⟩
  | leaf lay' tree' leaf' =>
      simp only [Position.children, List.mem_ofFn] at h
      obtain ⟨c, hc⟩ := h
      simp only [Position.chain.injEq] at hc
      exact Or.inr hc.2.2.2.2.symm
  | node lay' tree' level idx =>
      simp only [Position.children] at h
      split_ifs at h <;> simp at h
  | fleaf => simp [Position.children] at h
  | fnode index κ level nd =>
      simp only [Position.children] at h
      split_ifs at h <;> simp at h
  | froots index => simp [Position.children, Position.froot] at h

/-- Only chain positions read a hidden chain cell in their canonical input. -/
theorem canonReads_chainCell {key : Key} {i : ChainIndex} {j : ChainStep} {p : Position}
    (h : CanonReads (chainCell key i j) p) : ∃ lay tree leaf ch st, p = .chain lay tree leaf ch st := by
  have hchild : ∀ q : Position,
      (∃ child ∈ q.children, (Sum.inr child : SampleCell) = coordinateCell (chainCell key i j)) →
      (∃ lay tree leaf ch st, q = .chain lay tree leaf ch st) := by
    rintro q ⟨child, hmem, hc⟩
    obtain ⟨j', hj, rfl⟩ := eq_of_coordinateCell_chainCell hc
    rcases chain_mem_children hmem with h' | h'
    · exact h'
    · have := congrArg Fin.val h'
      simp only [Position.lastChainStep] at this
      have := j.isLt
      omega
  cases p with
  | chain lay tree leaf ch st => exact ⟨_, _, _, _, _, rfl⟩
  | fleaf I κ l =>
      simp only [CanonReads] at h
      rw [coordinateCell_chainCell] at h
      split_ifs at h
      cases h
  | leaf lay tree leaf => exact hchild _ h
  | node lay tree level idx => exact hchild _ h
  | fnode index κ level nd => exact hchild _ h
  | froots index => exact hchild _ h

/-- The canonical input of a chain position is a row input. -/
theorem canonicalGraphInput_chain (P : PublicParameter)
    (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
    (fts : ForsSecrets) (labels : Graph.CanonicalGraphLabels) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (ch : ChainIndex) (st : ChainStep) :
    ∃ val, Graph.canonicalGraphInput P ots fts (.chain lay tree leaf ch st) labels =
      HiddenGraph.input P (.chain lay tree leaf ch st, val) := by
  simp only [Graph.canonicalGraphInput, Graph.canonicalGraphSlots]
  split_ifs with h0
  · exact ⟨ots lay tree leaf ch, congrArg (tweakableHashInput _ _) (List.flatMap_singleton _ _)⟩
  · refine ⟨truncateHash (labels (.chain lay tree leaf ch ⟨st.val - 1, by have := st.isLt; omega⟩)), ?_⟩
    rw [Position.children, dite_eq_left (Nat.pos_of_ne_zero h0), List.map_singleton]
    exact congrArg (tweakableHashInput _ _) (List.flatMap_singleton _ _)

/-- The canonical input of an active chain position is no input that does not parse. -/
theorem canonicalGraphInput_chain_ne {P : PublicParameter}
    {ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest}
    {fts : ForsSecrets} {labels : Graph.CanonicalGraphLabels} {lay : Layer} {tree : TreeIndex} {leaf : LeafIndex}
    {ch : ChainIndex} {st : ChainStep} (hact : PrunedGraph.KeyActive lay tree leaf) {z : HashInput}
    (hz : parse P candidateActive z = none) :
    Graph.canonicalGraphInput P ots fts (.chain lay tree leaf ch st) labels ≠ z := by
  obtain ⟨val, hval⟩ := canonicalGraphInput_chain P ots fts labels lay tree leaf ch st
  intro h
  rw [← h, hval, parse_input P candidateActive (Address.chain lay tree leaf ch st, val) hact] at hz
  cases hz

section Targets

variable (K : HashOutput) (F : HiddenGraph.Table) (H : CoordinateHighs) (R : RemainingOutputs)

/-- The target table at the fields of an inactive position: the boundary surrogate, if any. -/
theorem compTable_inactive (T : HiddenGraph.Table) (res : Concrete.OtsKey → Option (Counter × Encoding))
    (p : Position) (hp : ¬ PrunedGraph.active p) :
    compTable K F H R T res (hashDomainFields p.domain) =
      (PrunedGraph.boundary (GraphCorrectness.materialSurrogates (materialT K F H R T)) p).map
        fun value => ⟨none, value⟩ := by
  unfold compTable
  rw [(Graph.positionAt_some_iff _ p).2 rfl]
  unfold Graph.referenceTable
  rw [(Graph.positionAt_some_iff _ p).2 rfl]
  exact ite_eq_right hp

/-- A change of an unknown cell keeps the label of a position whose sampled answer does not hold the cell. -/
theorem labelsOf_materialT_update (T : HiddenGraph.Table) {c : Coordinate} (hc : ¬ KnownCoordinate c) (w : Digest)
    {p : Position} (hp : (Sum.inr p : SampleCell) ≠ coordinateCell c) :
    Assembly.labelsOf (materialT K F H R (Function.update T c w)) (answersT F H R (Function.update T c w)) p =
      Assembly.labelsOf (materialT K F H R T) (answersT F H R T) p := by
  unfold materialT answersT
  rw [mix_update_unknown F T hc w]
  exact labelsOf_update K H R _ c w hp

/-- A change of an unknown cell keeps the boundary surrogates. -/
theorem materialSurrogates_materialT_update (T : HiddenGraph.Table) {c : Coordinate} (hc : ¬ KnownCoordinate c)
    (w : Digest) :
    GraphCorrectness.materialSurrogates (materialT K F H R (Function.update T c w)) =
      GraphCorrectness.materialSurrogates (materialT K F H R T) := by
  unfold materialT
  rw [mix_update_unknown F T hc w]
  exact materialSurrogates_update K H R _ c w

/-- **The target of a structural query at the chain position below a hidden cell** is the cell's value. -/
theorem targets_compTable_chain_label (T : HiddenGraph.Table) (res : Concrete.OtsKey → Option (Counter × Encoding))
    {c : Coordinate} (hc : ¬ KnownCoordinate c) {lay : Layer} {tree : TreeIndex} {leaf : LeafIndex}
    {ch : ChainIndex} {st : ChainStep} (hact : PrunedGraph.KeyActive lay tree leaf)
    (hcell : (Sum.inr (Position.chain lay tree leaf ch st) : SampleCell) = coordinateCell c) {P : PublicParameter}
    (hP : P = truncateHash K) {z : HashInput}
    (hf : TargetAssignment.parseFields P z = some (hashDomainFields (Position.chain lay tree leaf ch st).domain))
    (hz : parse P candidateActive z = none) :
    TargetAssignment.targets P (compTable K F H R T res) z = {T c} := by
  subst hP
  rw [targets_of_entry hf (compTable_active K F H R T res (.chain lay tree leaf ch st) hact)
    (fun h => canonicalGraphInput_chain_ne hact hz (Option.some.inj h))]
  exact congrArg _ (labelsOf_coordinate K F H R T hc hcell hact)

/-- **The targets of a structural query off the chain position below a hidden cell** do not see the cell. -/
theorem targets_compTable_update (T : HiddenGraph.Table) (res : Concrete.OtsKey → Option (Counter × Encoding))
    (key : Key) (i : ChainIndex) (j : ChainStep) (hc : ¬ KnownCoordinate (chainCell key i j)) (w : Digest)
    {P : PublicParameter} (hP : P = truncateHash K) {z : HashInput} (hz : parse P candidateActive z = none)
    (hoff : ∀ fields p, TargetAssignment.parseFields P z = some fields → Graph.positionAt fields = some p →
      (Sum.inr p : SampleCell) ≠ coordinateCell (chainCell key i j)) :
    TargetAssignment.targets P (compTable K F H R (Function.update T (chainCell key i j) w) res) z =
      TargetAssignment.targets P (compTable K F H R T res) z := by
  subst hP
  cases hf : TargetAssignment.parseFields (truncateHash K) z with
  | none => simp [TargetAssignment.targets, hf]
  | some fields =>
      cases hpos : Graph.positionAt fields with
      | none =>
          refine targets_congr_fields fun f hf' => ?_
          rw [hf] at hf'
          cases hf'
          exact compTable_update_eq K F H R T res hc w _ fun p hp => by rw [hpos] at hp; cases hp
      | some p =>
          have hcell := hoff fields p hf hpos
          by_cases hch : ∃ lay tree leaf ch st, p = .chain lay tree leaf ch st
          · obtain ⟨lay, tree, leaf, ch, st, rfl⟩ := hch
            have hfields := (Graph.positionAt_some_iff _ _).1 hpos
            subst hfields
            by_cases hact : PrunedGraph.KeyActive lay tree leaf
            · rw [targets_of_entry hf (compTable_active K F H R _ res (.chain lay tree leaf ch st) hact)
                (fun h => canonicalGraphInput_chain_ne hact hz (Option.some.inj h)),
                targets_of_entry hf (compTable_active K F H R T res (.chain lay tree leaf ch st) hact)
                (fun h => canonicalGraphInput_chain_ne hact hz (Option.some.inj h)),
                labelsOf_materialT_update K F H R T hc w hcell]
            · refine targets_congr_fields fun f hf' => ?_
              rw [hf] at hf'
              cases hf'
              rw [compTable_inactive K F H R _ res (.chain lay tree leaf ch st) hact,
                compTable_inactive K F H R T res (.chain lay tree leaf ch st) hact,
                materialSurrogates_materialT_update K F H R T hc w]
          · refine targets_congr_fields fun f hf' => ?_
            rw [hf] at hf'
            cases hf'
            refine compTable_update_eq K F H R T res hc w _ fun p' hp' => ?_
            rw [hpos] at hp'
            cases hp'
            exact ⟨hcell, fun h => hch (canonReads_chainCell h)⟩

end Targets

/-- **A structural query's target test does not separate two allowed values** of a hidden chain cell: the only
target that reads the cell is at the chain position below it, and the query's truncated answer is excluded. -/
theorem structural_targets_swap (ω : Sample) (key : Key) (i : ChainIndex) (j : ChainStep) (u u' : Digest)
    (hact : PrunedGraph.KeyActive key.1 key.2.1 key.2.2) (z : HashInput) (ans : HashOutput)
    (hz : parse ω.virt.parameter candidateActive z = none)
    (h3 : ∀ j' : ChainStep, j'.val + 1 = j.val → TargetAssignment.parseFields ω.virt.parameter z =
      some (hashDomainFields (Position.chain key.1 key.2.1 key.2.2 i j').domain) →
        truncateHash ans ≠ u ∧ truncateHash ans ≠ u') :
    truncateHash ans ∈ TargetAssignment.targets ω.virt.parameter (compTable ω.keyOutput ω.fixed ω.highs
        ω.remaining (ω.swapTable (chainCell key i j) u u').table ω.prepared) z ↔
      truncateHash ans ∈ TargetAssignment.targets ω.virt.parameter
        (compTable ω.keyOutput ω.fixed ω.highs ω.remaining ω.table ω.prepared) z := by
  have hX := chainCell_unknown key i j hact
  have hP : ω.virt.parameter = truncateHash ω.keyOutput := rfl
  by_cases hp1 : ∃ j' : ChainStep, j'.val + 1 = j.val ∧ TargetAssignment.parseFields ω.virt.parameter z =
      some (hashDomainFields (Position.chain key.1 key.2.1 key.2.2 i j').domain)
  · obtain ⟨j', hj, hf⟩ := hp1
    have hcell := coordinateCell_chainCell_of_succ key i hj
    rw [targets_compTable_chain_label _ _ _ _ _ _ hX hact hcell hP hf hz,
      targets_compTable_chain_label _ _ _ _ _ _ hX hact hcell hP hf hz,
      Finset.mem_singleton, Finset.mem_singleton]
    obtain ⟨h1, h2⟩ := h3 j' hj hf
    exact Sample.swapTable_eq_iff_of_ne (chainCell key i j) u u' ω h1 h2
  · change truncateHash ans ∈ TargetAssignment.targets ω.virt.parameter (compTable ω.keyOutput ω.fixed ω.highs
      ω.remaining (Function.update ω.table (chainCell key i j) (Equiv.swap u u' (ω.table (chainCell key i j))))
      ω.prepared) z ↔ _
    rw [targets_compTable_update _ _ _ _ _ _ key i j hX _ hP hz fun fields p hf hpos hcell => ?_]
    obtain ⟨j', hj, rfl⟩ := eq_of_coordinateCell_chainCell hcell
    exact hp1 ⟨j', hj, by rw [hf, (Graph.positionAt_some_iff _ _).1 hpos]⟩

/-! ## The oracle and the ghost under a swap of a chain cell -/

/-- **The oracle does not separate two allowed values** of a hidden chain cell: the contact tests at the cell's
address use excluded values, and no query at the address below matched its input. -/
theorem answerFn_swapTable_chain (ω : Sample) (key : Key) (i : ChainIndex) (j : ChainStep) (u u' : Digest)
    (z : HashInput)
    (hin : ∀ dd, parse ω.parameter candidateActive z = some (.chain key.1 key.2.1 key.2.2 i j, dd) →
      dd ≠ u ∧ dd ≠ u')
    (hout : ∀ (j' : ChainStep) dd, j'.val + 1 = j.val →
      parse ω.parameter candidateActive z = some (.chain key.1 key.2.1 key.2.2 i j', dd) →
        dd ≠ ω.table (chainCell key i j')) :
    (ω.swapTable (chainCell key i j) u u').answerFn z = ω.answerFn z := by
  have hfors : ∀ I κ l b,
      tableSwapT (chainCell key i j) u u' ω.table (.fors I κ l b) = ω.table (.fors I κ l b) :=
    fun I κ l b => tableSwapT_apply_ne (fors_ne_chainCell I κ l b key i j) u u' ω.table
  refine Sample.answerFn_mapTable (tableSwapT (chainCell key i j) u u') ω z (fun q hq => ?_) (fun p hp => ?_)
  · obtain ⟨a, dd⟩ := q
    dsimp only
    by_cases hinX : a.inputCoordinate = chainCell key i j
    · have ha := inputCoordinate_eq_chainCell hinX
      subst ha
      obtain ⟨h1, h2⟩ := hin dd hq
      exact ⟨Sample.swapTable_eq_iff_of_ne (chainCell key i j) u u' ω h1 h2,
        fun _ => tableSwapT_apply_ne (chainCellSucc_ne key i j) u u' ω.table⟩
    · rw [tableSwapT_apply_ne hinX]
      refine ⟨Iff.rfl, fun h => ?_⟩
      by_cases houtX : a.outputCoordinate = chainCell key i j
      · obtain ⟨j', hj, rfl⟩ := outputCoordinate_eq_chainCell houtX
        exact absurd h (hout j' dd hj hq)
      · exact tableSwapT_apply_ne houtX u u' ω.table
  · unfold pairRow at hp
    split at hp
    · cases hp
      simp only [HiddenRows.PairCanon, hfors]
    · cases hp

/-- The ghost of a chain query is moved alike by two samples whose contact tests agree and whose hit tests agree,
or whose class reads no hit (a deep query, or a reached key's query off its held cell). -/
theorem ghostHash_chain_congr {v : Virt} {s : World} {z : HashInput} {key : Key} {i : ChainIndex}
    {j : ChainStep} {d : Digest} {x : Encoding} (hcase : hashCase v z = .chain key i j d x) (ω ω' : Sample)
    (ans : HashOutput) (hc : d = ω'.table (chainCell key i j) ↔ d = ω.table (chainCell key i j))
    (hh : (truncateHash ans = ω'.table (chainCellSucc key i j) ↔
        truncateHash ans = ω.table (chainCellSucc key i j)) ∨
      (j.val + 1 < (x i).val ∧ ¬ (s.ghost.depth key = some i ∧ j.val + 2 = (x i).val))) :
    ghostHash v s z ω' ans = ghostHash v s z ω ans := by
  rcases hk : classifyHash v s z with
    _ | _ | ⟨ℓ, i'⟩ | ⟨ℓ, i'⟩ | ⟨ℓ, i', b⟩ | ℓ | ⟨ℓ, x'⟩ | t | t | ⟨m, R⟩
  · exact absurd hk (classifyHash_ne_free_of_chain hcase)
  · have hle : (x i).val ≤ j.val := by
      rw [classifyHash_of_chain hcase] at hk
      by_contra h
      rw [ite_eq_right h] at hk
      split_ifs at hk
    rcases hh with hh | ⟨hlt, -⟩
    · rw [ghostHash, hcase, hk, ghostHash, hcase, hk]
      simp only [chainCell, chainCellSucc] at hc hh
      simp only [hc, hh]
    · omega
  · obtain ⟨-, -, h3, -⟩ := classifyHash_frontier hcase hk
    rcases hh with hh | ⟨hlt, -⟩
    · simp only [ghostHash_frontier hcase hk, hc, hh]
    · omega
  · obtain ⟨-, -, h3, -⟩ := classifyHash_ticket hcase hk
    rcases hh with hh | ⟨hlt, -⟩
    · simp only [ghostHash_ticket hcase hk, hc, hh]
    · omega
  · simp only [ghostHash_deep hcase hk, hc]
  · rcases hh with hh | ⟨hlt, hnd⟩
    · simp only [ghostHash_contact hcase hk, hc, hh]
    · have hk' : ¬ (j.val + 1 = (x i).val ∨ (s.ghost.depth key = some i ∧ j.val + 2 = (x i).val)) := by
        rintro (h | h)
        · omega
        · exact hnd h
      simp only [ghostHash_contact hcase hk, hc, hk', false_and, or_false]
  all_goals rw [classifyHash_of_chain hcase] at hk; split_ifs at hk

/-! ## The signer under a swap of a chain cell -/

/-- The honest counter search on the sample's oracle is the prepared one. -/
theorem firstEncoding_eq_firstSome_sample (ω : Sample) (key : Key) : ∀ (n c : ℕ),
    Prefix.firstEncoding ω.answerFn ω.parameter key.1 key.2.1 key.2.2 (keyMessages ω.data key) n c =
      (firstSome (fun c => TargetSum.decodeOutput (ω.answerFn (Completeness.encodeInput ω.parameter key.1
        key.2.1 key.2.2 (keyMessages ω.data key) c))) n c).map fun r => (BitVec.ofNat counterBits r.1, r.2)
  | 0, c => rfl
  | n + 1, c => by
      rw [Prefix.firstEncoding, firstSome]
      have he : evalWithAnswerFn ω.answerFn (Concrete.encode ω.parameter key.1 key.2.1 key.2.2
          (keyMessages ω.data key) (BitVec.ofNat counterBits c) : OracleComp HashSpec (Option Encoding)) =
          TargetSum.decodeOutput (ω.answerFn (Completeness.encodeInput ω.parameter key.1
            key.2.1 key.2.2 (keyMessages ω.data key) c)) := rfl
      rw [he]
      cases TargetSum.decodeOutput (ω.answerFn (Completeness.encodeInput ω.parameter key.1
            key.2.1 key.2.2 (keyMessages ω.data key) c)) with
      | none => exact firstEncoding_eq_firstSome_sample ω key n (c + 1)
      | some w => rfl

/-- **The honest signature reads no chain value below the codeword** (P1A L3.2: the signer reveals `c_{x_i}`). -/
theorem assembledReads_ne_chainCell (ω : Sample) (m : Message) (R : Randomness) {key : Key} {i : ChainIndex}
    {j : ChainStep} {x : Encoding} (hx : ω.virt.word key = some x) (hlt : j.val < (x i).val) {c : Coordinate}
    (hc : AssembledReads ω.answerFn ω.parameter ω.data m R c) : c ≠ chainCell key i j := by
  rcases hc with ⟨κ, rfl | rfl⟩ | ⟨found, hfound, lay, ch, rfl⟩
  · exact fors_ne_chainCell _ _ _ _ key i j
  · exact fors_ne_chainCell _ _ _ _ key i j
  · intro h
    simp only [chainCell, Coordinate.chain.injEq] at h
    obtain ⟨rfl, h2, h3, rfl, h5⟩ := h
    have hf := allSome_some hfound key.1
    rw [h2, h3] at hf
    have hp : ω.prepared key = some (found key.1) := by
      have := firstEncoding_eq_firstSome_sample ω key encodingAttemptLimit 0
      exact (this.symm.trans hf : _)
    have hw : ω.virt.word key = some (found key.1).2 := by
      change (ω.prepared key).map Prod.snd = _
      rw [hp]
      rfl
    rw [hx] at hw
    cases hw
    have := congrArg Fin.val h5
    simp only at this
    omega

/-! ## The swap of a chain cell keeps the posterior weight -/

theorem virtOf_append_single (l : List Entry) (e : Entry) : virtOf l = none ∨ virtOf (l ++ [e]) = virtOf l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons e' l ih =>
      obtain ⟨a, r⟩ := e'
      cases a with
      | keygen => exact Or.inr rfl
      | _ => simpa [virtOf] using ih

theorem virtOf_next {s' : World} {a : Act} {ans : a.Ans} {w v : Virt} (hw : virtOf s'.hist = some w)
    (hn : virtOf (s'.hist ++ [⟨a, ans⟩]) = none ∨ virtOf (s'.hist ++ [⟨a, ans⟩]) = some v) : w = v := by
  rcases virtOf_append_single s'.hist ⟨a, ans⟩ with h | h
  · rw [hw] at h; cases h
  · rw [h, hw] at hn
    rcases hn with h' | h'
    · cases h'
    · exact Option.some.inj h'

/-- **Two values outside the exclusions of a hidden chain cell are exchangeable** under the posterior weight of a
non-bad state (P1A L3.2(a)). -/
theorem weight_swapTable_chain (s : World) (hb : s.ghost.bad = false) (v : Virt) (hv : virtOf s.hist = some v)
    (hv0 : ¬ v.Bad₀) (key : Key) (i : ChainIndex) (j : ChainStep) (x : Encoding) (hx : v.word key = some x)
    (hlt : j.val < (x i).val) (hact : PrunedGraph.KeyActive key.1 key.2.1 key.2.2) (u u' : Digest)
    (hu : u ∉ chainExclSet v key i j s.hist) (hu' : u' ∉ chainExclSet v key i j s.hist) (ω : Sample) :
    weight s (ω.swapTable (chainCell key i j) u u') = weight s ω := by
  refine weight_swap _ (Sample.swapTable_involutive _ u u')
    (fun ω => prior_swapTable (chainCell_unknown key i j hact) u u' ω)
    (fun s' => u ∉ chainExclSet v key i j s'.hist ∧ u' ∉ chainExclSet v key i j s'.hist ∧
      (virtOf s'.hist = none ∨ virtOf s'.hist = some v)) ?_ ?_ s ⟨hu, hu', Or.inr hv⟩ hb ω
  · intro s' a ans g ⟨h1, h2, h3⟩
    refine ⟨fun h => h1 (chainExclSet_subset_append _ _ h), fun h => h2 (chainExclSet_subset_append _ _ h), ?_⟩
    rcases virtOf_append_single s'.hist ⟨a, ans⟩ with h | h
    · exact Or.inl h
    · change virtOf (s'.hist ++ [⟨a, ans⟩]) = none ∨ virtOf (s'.hist ++ [⟨a, ans⟩]) = some v at h3
      rw [h] at h3
      exact h3
  intro s' a ans ω hP hbn hw _ hL hA
  obtain ⟨hun, hun', hvn⟩ := hP
  change virtOf (s'.hist ++ [⟨a, ans⟩]) = none ∨ virtOf (s'.hist ++ [⟨a, ans⟩]) = some v at hvn
  by_cases hX : ω.table (chainCell key i j) = u ∨ ω.table (chainCell key i j) = u'
  swap
  · push Not at hX
    rw [Sample.swapTable_of_not_mem (chainCell key i j) u u' ω hX.1 hX.2]
    exact ⟨rfl, rfl⟩
  have hwn : weight (s'.next a ans (ghostNext s' a ω ans)) ω ≠ 0 := by
    rw [weight_next, ite_eq_left rfl, ite_eq_left hL]
    exact mul_ne_zero hw hA
  by_cases hh : ∃ z, a = .hash z
  swap
  · have hne : ∀ y, a ≠ .hash y := fun y h => hh ⟨y, h⟩
    refine step_mapTable_of_not_hash _ s' a ans ω hne ?_
    intro m hm R _
    subst hm
    obtain ⟨w, hw'⟩ : ∃ w, virtOf s'.hist = some w :=
      Option.isSome_iff_exists.1 (hL.resolve_left fun h => by cases h)
    have hwv := virtOf_next hw' hvn
    subst hwv
    have hωv : ω.virt = w := virt_eq_of_weight_ne_zero hw' hw
    refine assembled_table_congr _ _ _ _ _ _ _ fun c hc => ?_
    exact tableSwapT_apply_ne (assembledReads_ne_chainCell ω m R (by rw [hωv]; exact hx) hlt hc) u u' ω.table
  obtain ⟨z, rfl⟩ := hh
  change HashOutput at ans
  have hans : ω.answerFn z = ans := ansAt_hash hA
  obtain ⟨w, hw'⟩ := virtOf_of_live_hash hL
  have hwv := virtOf_next hw' hvn
  subst hwv
  have hωv : ω.virt = w := virt_eq_of_weight_ne_zero hw' hw
  subst hωv
  have hbs : s'.ghost.bad = false := by
    cases hsb : s'.ghost.bad
    · rfl
    · rw [ghostNext_bad s' (.hash z) ω ans hsb] at hbn; cases hbn
  have F := chainFacts_of_weight ω hv0 s' hw hbs
  have Fn := chainFacts_of_weight ω hv0 _ hwn hbn
  have hin : (⟨.hash z, ans⟩ : Entry) ∈ (s'.next (.hash z) ans (ghostNext s' (.hash z) ω ans)).hist :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hexcl : ∀ dd, chainExcl ω.virt key i j ⟨.hash z, ans⟩ = some dd → dd ≠ u ∧ dd ≠ u' := fun dd h =>
    ⟨fun h' => hun (mem_chainExclSet.2 ⟨_, hin, h' ▸ h⟩),
      fun h' => hun' (mem_chainExclSet.2 ⟨_, hin, h' ▸ h⟩)⟩
  have hold : ∀ dd, dd ∈ chainExclSet ω.virt key i j s'.hist → dd ≠ u ∧ dd ≠ u' := fun dd h =>
    ⟨fun h' => hun (chainExclSet_subset_append _ _ (h' ▸ h)),
      fun h' => hun' (chainExclSet_subset_append _ _ (h' ▸ h))⟩
  have hansEq : (ω.swapTable (chainCell key i j) u u').answerFn z = ω.answerFn z :=
    answerFn_swapTable_chain ω key i j u u' z
      (fun dd hp => hexcl dd (chainExcl_chain (hashCase_of_parse_chain hp hx)))
      (fun j' dd hj hp => Fn.noContact z ans hin key i j' dd x (hashCase_of_parse_chain hp hx) (by omega))
  refine ⟨?_, ?_⟩
  · by_cases htriv : (classifyCore s' (.hash z)).Trivial
    · rw [ghostNext_of_trivial s' (.hash z) (ω.swapTable (chainCell key i j) u u') ans htriv,
        ghostNext_of_trivial s' (.hash z) ω ans htriv]
    rw [ghostNext_hash s' z _ hw' htriv (ω.swapTable (chainCell key i j) u u') ans,
      ghostNext_hash s' z _ hw' htriv ω ans]
    rcases hashCase_cases ω.virt z with hcase | ⟨key', i', j', d', x', -, -, hcase⟩ | ⟨I, t, d', -, -, hcase⟩ |
        ⟨I, nd, t, a, b, hcase⟩ | ⟨m, R, hcase⟩ | ⟨key', x', hcase⟩ | ⟨-, hz, -, -, -, hcase⟩
    · rw [ghostHash, hcase, ghostHash, hcase]
    · refine ghostHash_chain_congr hcase _ _ ans ?_ ?_
      · by_cases hcX : chainCell key' i' j' = chainCell key i j
        · obtain ⟨rfl, rfl, rfl⟩ := chainCell_inj hcX
          obtain ⟨h1, h2⟩ := hexcl d' (chainExcl_chain hcase)
          exact Sample.swapTable_eq_iff_of_ne (chainCell key' i' j') u u' ω h1 h2
        · rw [Sample.swapTable_table_ne _ _ _ _ hcX]
      · by_cases hsX : chainCellSucc key' i' j' = chainCell key i j
        · obtain ⟨rfl, rfl, hj⟩ := chainCellSucc_eq_chainCell hsX
          have hx' : x' = x := by
            have := (parse_of_hashCase_chain hcase).2
            rw [hx] at this
            exact (Option.some.inj this).symm
          subst hx'
          refine Or.inr ⟨by omega, fun ⟨hd, h2⟩ => ?_⟩
          obtain ⟨z0, ans0, j0, d0, x0, hin0, hc0, h30, hd0⟩ := F.pinned key' i' hd
          have hx0 : x0 = x' := by
            have := (parse_of_hashCase_chain hc0).2
            rw [hx] at this
            exact (Option.some.inj this).symm
          subst hx0
          have hj0 : j0 = j := Fin.ext (by omega)
          subst hj0
          obtain ⟨h1, h1'⟩ := hold d0 (mem_chainExclSet.2 ⟨_, hin0, chainExcl_chain hc0⟩)
          rcases hX with hX | hX
          · exact h1 (hd0.trans hX)
          · exact h1' (hd0.trans hX)
        · exact Or.inl (by rw [Sample.swapTable_table_ne _ _ _ _ hsX])
    · rw [ghostHash, hcase, ghostHash, hcase]
      simp only [Sample.swapTable_chain_fors]
    · rw [ghostHash, hcase, ghostHash, hcase]
      rfl
    · rw [ghostHash, hcase, ghostHash, hcase]
    · rw [ghostHash, hcase, ghostHash, hcase]
    · rw [ghostHash_structural hcase, ghostHash_structural hcase]
      simp only [Sample.swapTable_keyOutput, Sample.swapTable_fixed, Sample.swapTable_highs,
        Sample.swapTable_remaining, Sample.swapTable_prepared]
      simp only [structural_targets_swap ω key i j u u' hact z ans hz fun j' hj hf =>
        hexcl _ (chainExcl_structural hcase hj hf)]
  · change PMF.pure ((ω.swapTable (chainCell key i j) u u').answerFn z) ans = PMF.pure (ω.answerFn z) ans
    rw [hansEq]

/-! ## The contact law -/

theorem exists_weight_ne_zero {s : World} (h0 : mass s ≠ 0) : ∃ ω, weight s ω ≠ 0 := by
  by_contra h
  push Not at h
  exact h0 (by simp [mass, h])

/-- `post_tsum_ite` for any decision procedure of the event. -/
theorem post_tsum_ite' (s : World) (h0 : mass s ≠ 0) (E : Sample → Prop) [DecidablePred E] :
    ∑' ω, (if E ω then s.post h0 ω else 0) = (∑' ω, if E ω then weight s ω else 0) * (mass s)⁻¹ := by
  convert post_tsum_ite s h0 E 

/-- `post_eq_zero_of_imp` for any decision procedure of the event. -/
theorem post_eq_zero_of_imp' (s : World) (h0 : mass s ≠ 0) (E : Sample → Prop) [DecidablePred E]
    (himp : ∀ ω, weight s ω ≠ 0 → ¬ E ω) : ∑' ω, (if E ω then s.post h0 ω else 0) = 0 := by
  convert post_eq_zero_of_imp s h0 E himp 

/-- `post_le_of_table_eq` for any decision procedure of the event. -/
theorem post_le_of_table_eq' (s : World) (h0 : mass s ≠ 0) (E : Sample → Prop) [DecidablePred E] (c : Coordinate)
    (A : Finset Digest) (hA : ∀ u ∈ A, ∀ u' ∈ A, ∀ ω, weight s (ω.swapTable c u u') = weight s ω)
    {d : Digest} (hd : d ∈ A) (himp : ∀ ω, weight s ω ≠ 0 → E ω → ω.table c = d) :
    ∑' ω, (if E ω then s.post h0 ω else 0) ≤ (A.card : ℝ≥0∞)⁻¹ := by
  convert post_le_of_table_eq s h0 E c A hA hd himp 

/-- **The contact law of a chain query** (P1A L3.2(a)): under the posterior of a non-bad state, an unasked query at
step `j < x_i` of a chain meets the hidden value `c_j` with probability at most `a_p`. -/
theorem post_chainContact_le (s : World) (h0 : mass s ≠ 0) (hb : s.ghost.bad = false) (v : Virt)
    (hv : virtOf s.hist = some v) (hv0 : ¬ v.Bad₀) (y : HashInput) (hask : ¬ s.Asked y) {key : Key}
    {i : ChainIndex} {j : ChainStep} {d : Digest} {x : Encoding} (hcase : hashCase v y = .chain key i j d x)
    (hlt : j.val < (x i).val) (hp : s.ghost.probes < 2 ^ 144) :
    ∑' ω, (if d = ω.table (chainCell key i j) then s.post h0 ω else 0) ≤ aPE s.ghost.probes := by
  obtain ⟨hpar, hx⟩ := parse_of_hashCase_chain hcase
  have hact : PrunedGraph.KeyActive key.1 key.2.1 key.2.2 := ((parse_some_iff _ _ _ _).1 hpar).2
  obtain ⟨ω0, hω0⟩ := exists_weight_ne_zero h0
  have hcard : (chainExclSet v key i j s.hist).card ≤ s.ghost.probes := by
    have hvω := virt_eq_of_weight_ne_zero hv hω0
    subst hvω
    exact (chainFacts_of_weight ω0 hv0 s hω0 hb).count key i j
  by_cases hd : d ∈ chainExclSet v key i j s.hist
  · refine le_of_eq_of_le (post_eq_zero_of_imp' s h0 _ fun ω hw hct => ?_) zero_le
    have hvω := virt_eq_of_weight_ne_zero hv hw
    subst hvω
    rcases mem_chainExclSet_cases hd with ⟨z, ans, x', hz, hc⟩ | ⟨z, ans, j', hz, hc, hj, hf, hdd⟩
    · have h1 := (parse_of_hashCase_chain hc).1
      have hzy : z = y := by
        rw [((parse_some_iff _ _ _ _).1 h1).1, ((parse_some_iff _ _ _ _).1 hpar).1]
      exact hask ⟨_, hz, by rw [hzy]⟩
    · apply (chainFacts_of_weight ω hv0 s hw hb).passed z ans hz hc
      rw [targets_compTable_chain_label _ _ _ _ _ _ (chainCell_unknown key i j hact) hact
        (coordinateCell_chainCell_of_succ key i hj)
        (show ω.virt.parameter = truncateHash ω.keyOutput from rfl) hf (parse_of_hashCase_structural hc),
        Finset.mem_singleton, hdd]
      exact hct
  · have hA : d ∈ Finset.univ \ chainExclSet v key i j s.hist := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hd⟩
    refine (post_le_of_table_eq' s h0 (fun ω => d = ω.table (chainCell key i j)) (chainCell key i j) _
      (fun u hu u' hu' ω => ?_) hA (fun ω _ h => h.symm)).trans (inv_card_compl_le_aPE _ _ hp hcard)
    exact weight_swapTable_chain s hb v hv hv0 key i j x hx hlt hact u u' (Finset.mem_sdiff.1 hu).2
      (Finset.mem_sdiff.1 hu').2 ω

/-! ## The hit law and the arithmetic of the rows -/

/-- **A hit given no contact** (P1A L3.2(b)): an unasked chain query that misses the hidden input is answered by an
unread outside cell, which meets the value `c_{j+1}` with probability `ν`. -/
theorem post_chainHit_le (s : World) (h0 : mass s ≠ 0) (v : Virt) (hv : virtOf s.hist = some v) (y : HashInput)
    (hask : ¬ s.Asked y) {key : Key} {i : ChainIndex} {j : ChainStep} {d : Digest} {x : Encoding}
    (hcase : hashCase v y = .chain key i j d x) :
    ∑' ω, (if ¬ d = ω.table (chainCell key i j) ∧ truncateHash (ω.answerFn y) = ω.table (chainCellSucc key i j)
      then s.post h0 ω else 0) ≤
      nuE * ∑' ω, (if ¬ d = ω.table (chainCell key i j) then s.post h0 ω else 0) := by
  obtain ⟨hpar, -⟩ := parse_of_hashCase_chain hcase
  have hs := isShort_of_parse hpar
  rw [post_tsum_ite', post_tsum_ite']
  calc (∑' ω, if ¬ d = ω.table (chainCell key i j) ∧
          truncateHash (ω.answerFn y) = ω.table (chainCellSucc key i j) then weight s ω else 0) * (mass s)⁻¹
      ≤ (((1 : ℕ) : ℝ≥0∞) * nuE * ∑' ω, if ¬ d = ω.table (chainCell key i j) then weight s ω else 0) *
          (mass s)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ((tsum_le_tsum fun ω => ?_).trans ((tsum_outside_event_le s ⟨y, hs⟩
          (fun ω => ¬ d = ω.table (chainCell key i j)) (fun _ _ _ _ => Iff.rfl)
          (fun ω => {ω.table (chainCellSucc key i j)}) (fun _ _ _ _ => rfl) 1
          (fun _ => (Finset.card_singleton _).le)).trans_eq (by congr!))) (by positivity)
        by_cases hw : weight s ω = 0
        · simp [hw]
        by_cases hc : ¬ d = ω.table (chainCell key i j) ∧
            truncateHash (ω.answerFn y) = ω.table (chainCellSucc key i j)
        · have hvω := virt_eq_of_weight_ne_zero hv hw
          have hp' : parse ω.parameter candidateActive y = some (.chain key.1 key.2.1 key.2.2 i j, d) := by
            rw [← hvω] at hpar; exact hpar
          have hans := ω.answerFn_of_parse_miss y _ d hp' hc.1
          have hun : OutsideUnread ω s.hist y := by
            refine outsideUnread_of s ω y hask (fun m R heq => ?_) (fun key' payload heq => ?_)
            · rw [← heq, parse_digest_none] at hpar; cases hpar
            · rw [← heq, parse_tweakable_none _ _ _ _ _ (fun address => by
                cases address <;> simp [Address.position, Position.domain]) (by trivial)] at hpar
              cases hpar
          have hmem : truncateHash (ω.outside ⟨y, hs⟩) ∈
              ({ω.table (chainCellSucc key i j)} : Finset Digest) := by
            rw [Finset.mem_singleton, ← hc.2, hans, outsideAt, dite_eq_left hs]
          rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hun, hmem⟩]
        · rw [ite_eq_right hc]
          exact zero_le
    _ = nuE * ((∑' ω, if ¬ d = ω.table (chainCell key i j) then weight s ω else 0) * (mass s)⁻¹) := by
        rw [Nat.cast_one, one_mul, mul_assoc]

/-- The posterior probability of the complement of an event. -/
theorem tsum_post_not (s : World) (h0 : mass s ≠ 0) (E : Sample → Prop) [DecidablePred E] :
    ∑' ω, (if ¬ E ω then s.post h0 ω else 0) = 1 - ∑' ω, (if E ω then s.post h0 ω else 0) := by
  have hsum : ∑' ω, (if ¬ E ω then s.post h0 ω else 0) + ∑' ω, (if E ω then s.post h0 ω else 0) = 1 := by
    rw [← tsum_add, ← (s.post h0).tsum_coe]
    refine tsum_congr fun ω => ?_
    by_cases h : E ω <;> simp [h]
  have hfin : ∑' ω, (if E ω then s.post h0 ω else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top one_ne_top (by rw [← hsum]; exact le_add_self)
  exact ENNReal.eq_sub_of_add_eq hfin hsum

/-- A pushed-forward posterior puts on a value at most the probability of an event its preimage implies. -/
theorem map_le_of_imp (μ : PMF Sample) (G : Sample → HState) (b : HState) (E : Sample → Prop) [DecidablePred E]
    (h : ∀ ω, G ω = b → E ω) : μ.map G b ≤ ∑' ω, (if E ω then μ ω else 0) := by
  rw [PMF.map_apply]
  refine tsum_le_tsum fun ω => ?_
  by_cases hg : b = G ω
  · rw [ite_eq_left hg, ite_eq_left (h ω hg.symm)]
  · rw [ite_eq_right hg]
    exact zero_le

/-- `c + ν (1 − c) ≤ γ_p` for `c ≤ a_p`: a contact or else a hit (P1A Theorem 4.1, the two-hazard rows). -/
theorem add_nu_mul_le_gammaPE {c : ℝ≥0∞} {p : ℕ} (hc : c ≤ aPE p) (hp : p < 2 ^ 144) :
    c + nuE * (1 - c) ≤ gammaPE p := by
  have hnu0 : 0 ≤ nu := nu_pos.le
  have hnu1 : nu ≤ 1 := nu_le_half.trans (by norm_num)
  have hS : (p : ℝ) + 1 ≤ Security.HiddenDebt.spaceReal := by
    unfold Security.HiddenDebt.spaceReal
    rw [digestBits_eq]
    exact_mod_cast (show p + 1 ≤ 2 ^ 144 by omega)
  have ha0 : 0 ≤ aP p := by unfold aP; exact one_div_nonneg.2 (by linarith)
  have ha1 : aP p ≤ 1 := by unfold aP; exact (div_le_one (by linarith)).2 (by linarith)
  have hcfin : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc
  have hr0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
  have hra : c.toReal ≤ aP p := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc.trans_eq rfl : c ≤ ENNReal.ofReal (aP p))
    rwa [ENNReal.toReal_ofReal ha0] at this
  unfold nuE gammaPE
  rw [← ENNReal.ofReal_toReal hcfin, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0,
    ← ENNReal.ofReal_mul hnu0, ← ENNReal.ofReal_add hr0 (mul_nonneg hnu0 (by linarith))]
  apply ENNReal.ofReal_le_ofReal
  unfold gammaP fP
  nlinarith [mul_le_mul_of_nonneg_left hra (by linarith : (0 : ℝ) ≤ 1 - nu)]

/-! ## The bounds of the chain rows -/

section RowBounds

variable (s : World) (h0 : mass s ≠ 0) (hb : s.ghost.bad = false) (v : Virt) (hv : virtOf s.hist = some v)
  (hv0 : ¬ v.Bad₀) (y : HashInput) (hask : ¬ s.Asked y) {key : Key} {i : ChainIndex} {j : ChainStep} {d : Digest}
  {x : Encoding} (hcase : hashCase v y = .chain key i j d x) (hlt : j.val < (x i).val)
  (hp : s.ghost.probes < 2 ^ 144)

include hb hv hv0 hask hcase hlt hp in
/-- **A successor reached only by a contact** has probability at most `a_p` (P1A L3.2(a)). -/
theorem post_map_le_aPE_of_contact (G : Sample → HState) (b : HState)
    (hG : ∀ ω, G ω = b → d = ω.table (chainCell key i j)) : (s.post h0).map G b ≤ aPE s.ghost.probes :=
  (map_le_of_imp _ G b _ hG).trans (post_chainContact_le s h0 hb v hv hv0 y hask hcase hlt hp)

include hv hask hcase in
/-- **A successor reached only by a hit without a contact** has probability at most `ν` times the probability of
no contact (P1A L3.2(b)). -/
theorem post_map_le_nu_of_hit (G : Sample → HState) (b : HState)
    (hG : ∀ ω, G ω = b → ¬ d = ω.table (chainCell key i j) ∧
      truncateHash (ω.answerFn y) = ω.table (chainCellSucc key i j)) :
    (s.post h0).map G b ≤ (1 - ∑' ω, (if d = ω.table (chainCell key i j) then s.post h0 ω else 0)) * nuE := by
  refine (map_le_of_imp _ G b _ hG).trans ((post_chainHit_le s h0 v hv y hask hcase).trans_eq ?_)
  rw [tsum_post_not s h0 (fun ω => d = ω.table (chainCell key i j)), mul_comm]

include hb hv hv0 hask hcase hlt hp in
/-- **A successor reached only by a contact or a hit** has probability at most `γ_p = a_p + ν (1 − a_p)`
(P1A Theorem 4.1, the two-hazard rows). -/
theorem post_map_le_gammaPE (G : Sample → HState) (b : HState)
    (hG : ∀ ω, G ω = b → d = ω.table (chainCell key i j) ∨
      truncateHash (ω.answerFn y) = ω.table (chainCellSucc key i j)) :
    (s.post h0).map G b ≤ gammaPE s.ghost.probes := by
  have hc := post_chainContact_le s h0 hb v hv hv0 y hask hcase hlt hp
  have hh := post_chainHit_le s h0 v hv y hask hcase
  rw [tsum_post_not s h0 (fun ω => d = ω.table (chainCell key i j))] at hh
  calc (s.post h0).map G b
      ≤ ∑' ω, (if d = ω.table (chainCell key i j) ∨
          truncateHash (ω.answerFn y) = ω.table (chainCellSucc key i j) then s.post h0 ω else 0) :=
        map_le_of_imp _ G b _ hG
    _ ≤ ∑' ω, ((if d = ω.table (chainCell key i j) then s.post h0 ω else 0) +
          (if ¬ d = ω.table (chainCell key i j) ∧
            truncateHash (ω.answerFn y) = ω.table (chainCellSucc key i j) then s.post h0 ω else 0)) :=
        tsum_le_tsum fun ω => by
          by_cases h1 : d = ω.table (chainCell key i j) <;>
            by_cases h2 : truncateHash (ω.answerFn y) = ω.table (chainCellSucc key i j) <;> simp [h1, h2]
    _ = ∑' ω, (if d = ω.table (chainCell key i j) then s.post h0 ω else 0) +
          ∑' ω, (if ¬ d = ω.table (chainCell key i j) ∧
            truncateHash (ω.answerFn y) = ω.table (chainCellSucc key i j) then s.post h0 ω else 0) := tsum_add
    _ ≤ _ := add_le_add_right hh _
    _ ≤ gammaPE s.ghost.probes := add_nu_mul_le_gammaPE hc hp

end RowBounds

/-! ## The class of a chain step -/

theorem HashClass.toStep_injective : Function.Injective HashClass.toStep := by
  intro c c' h
  cases c <;> cases c' <;> simp_all [HashClass.toStep]

/-- **A step of a non-trivial hash class** is a live, unasked hash query at a state of positive mass and of a good
virtual sample, whose hash class it is. -/
theorem classify_eq_hashClass {s : World} {a : Act} {c : HashClass} (hc : classify s a = c.toStep)
    (hnt : ¬ c.toStep.Trivial) (hsign : ∀ m, c.toStep ≠ .sign m) :
    mass s ≠ 0 ∧ ∃ (y : HashInput) (v : Virt), a = .hash y ∧ s.Live (.hash y) ∧ virtOf s.hist = some v ∧
      ¬ v.Bad₀ ∧ ¬ s.Asked y ∧ classifyHash v s y = c ∧ ¬ (classifyCore s (.hash y)).Trivial := by
  unfold classify at hc
  by_cases h : mass s = 0 ∨ ¬ s.Live a
  · rw [ite_eq_left h] at hc
    have ht : (byCost a).Trivial := by
      cases a <;> simp [byCost, StepClass.Trivial]
    exact absurd (hc ▸ ht) hnt
  rw [ite_eq_right h] at hc
  push Not at h
  obtain ⟨h0, hL⟩ := h
  have hnt' : ¬ (classifyCore s a).Trivial := hc ▸ hnt
  cases a with
  | hash y =>
      cases hv : virtOf s.hist with
      | none =>
          simp only [classifyCore, hv] at hnt'
          exact absurd (Or.inr (Or.inl rfl)) hnt'
      | some v =>
          by_cases hbad : v.Bad₀ ∨ s.Asked y
          · simp only [classifyCore, hv, ite_eq_left hbad] at hnt'
            exact absurd (Or.inr (Or.inl rfl)) hnt'
          · simp only [classifyCore, hv, ite_eq_right hbad] at hc
            push Not at hbad
            exact ⟨h0, y, v, rfl, hL, rfl, hbad.1, hbad.2, HashClass.toStep_injective hc, hnt'⟩
  | sign m =>
      cases hv : virtOf s.hist with
      | none =>
          simp only [classifyCore, hv] at hnt'
          exact absurd (Or.inr (Or.inr rfl)) hnt'
      | some v =>
          by_cases hbad : v.Bad₀ ∨ m ∈ s.ghost.signed ∨ (prevSign m s.hist).isSome
          · simp only [classifyCore, hv, ite_eq_left hbad] at hnt'
            exact absurd (Or.inr (Or.inr rfl)) hnt'
          · simp only [classifyCore, hv, ite_eq_right hbad] at hc
            exact absurd hc.symm (hsign m)
  | keygen => exact absurd (Or.inl rfl) hnt'
  | draw n => exact absurd (Or.inl rfl) hnt'
  | halt b => exact absurd (Or.inl rfl) hnt'

/-! ## Distinct successors -/

theorem HState.setBad_ne_of_bad {σ τ : HState} (h : τ.bad = false) : σ.setBad ≠ τ := fun e => by
  have h' : true = τ.bad := congrArg HState.bad e
  rw [h] at h'
  cases h'

theorem HState.ne_setDepth_of_depth {σ : HState} {ℓ : Key} {i : ChainIndex} (h : σ.depth ℓ = none) :
    σ ≠ σ.setDepth ℓ i := fun e => by
  have h' : σ.depth ℓ = Function.update σ.depth ℓ (some i) ℓ := congrFun (congrArg HState.depth e) ℓ
  rw [Function.update_self, h] at h'
  cases h'

end leanSphincs.V2
