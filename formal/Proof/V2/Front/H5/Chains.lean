module

public import Proof.V2.Front.H5.Encoding

@[expose] public section

/-!
# H5, the chains of a forged WOTS+C signature (P1A Theorem 5.1, step 2; REVIEW-H5 §1.2)

The verifier walks chain `i` of a key from the forged digit `w_i` to the top, and its last value is the canonical
top. On a good path:

- **(b), above the codeword** (`chain_canonical`): every step at an address `j ≥ x_i` is a `hitOnly` site, whose
  answer hits the next coordinate; a hit without contact is bad, so walking down from the top the verifier's values
  are the sample's coordinates. In particular a chain with `w_i ≥ x_i` starts at the coordinate at `w_i`.
- **(a), the deficit** (`chain_canonical`): if `w_i < x_i`, the frontier step at address `x_i − 1` hits the
  coordinate at `x_i`. At its first query it is a contact (`chainContact`, `chainTicket` and a non-contact frontier
  hit are bad), so it sets `D_ℓ = e_i` (`chain_frontier`), and depths only grow (`GMono`). A further step at
  `x_i − 2` hits the frontier's input: asked after the frontier step it is a held-cell hit (`chain_xm2`), asked
  before it its answer is a ticket value (`ticket_available_front`) and the frontier step is a `chainTicket` hit.
  So `x_i ≤ w_i + 1` and `D_ℓ = e_i`.

The path facts: a first query's state lies on the path (`FirstAsk.pathGood`), two first queries are ordered
(`firstAsk_order`), and the ghost after an earlier step is `GMono`-below the ghost of a later state
(`runFrom_gmono`).
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge Concrete

attribute [local instance] Classical.propDecidable

namespace H5

/-! ## Runs along a path -/

theorem runFrom_append_fst (ω : Sample) :
    ∀ (s : World) (l l' : List Entry), (runFrom ω s (l ++ l')).1 = (runFrom ω (runFrom ω s l).1 l').1
  | _, [], _ => rfl
  | s, e :: l, l' => runFrom_append_fst ω (s.extend e.1 ω e.2) l l'

/-- Depths and markers only grow along a run. -/
theorem runFrom_gmono (ω : Sample) : ∀ (s : World) (l : List Entry), GMono s.ghost (runFrom ω s l).1.ghost
  | _, [] => GMono.refl _
  | s, e :: l => (ghostNext_gmono s e.1 ω e.2).trans (runFrom_gmono ω (s.extend e.1 ω e.2) l)

/-- A run extends the trail. -/
theorem runFrom_trail (ω : Sample) : ∀ (s : World) (l : List Entry), ∃ r, (runFrom ω s l).1.trail = s.trail ++ r
  | _, [] => ⟨[], (List.append_nil _).symm⟩
  | s, e :: l => by
      obtain ⟨r, hr⟩ := runFrom_trail ω (s.extend e.1 ω e.2) l
      refine ⟨s.ghost :: r, ?_⟩
      change (runFrom ω (s.extend e.1 ω e.2) l).1.trail = _
      rw [hr]
      simp [World.extend]

/-- The state after a history extending the history of a replayed state `t` is a run from `t`. -/
theorem replay_append {ω : Sample} {t : World} (ht : replay ω t.hist = t) (l : List Entry) :
    replay ω (t.hist ++ l) = (runFrom ω t l).1 := by
  unfold replay
  rw [runFrom_append_fst]
  change (runFrom ω (replay ω t.hist) l).1 = _
  rw [ht]

/-- The state before a first query on a good path is good. -/
theorem FirstAsk.pathGood {ω : Sample} {s : World} {y : HashInput} {t : World} (h : FirstAsk ω s y t)
    (hs : V2.replay ω s.hist = s) (hg : PathGood s) : PathGood t := by
  refine ⟨fun g hm => hg.1 g ?_, hg.1 _ h.before⟩
  obtain ⟨l, hl⟩ := h.pre
  obtain ⟨r, hr⟩ := runFrom_trail ω t (⟨.hash y, ω.answerFn y⟩ :: l)
  have e := replay_append h.replay (⟨.hash y, ω.answerFn y⟩ :: l)
  rw [← hl, hs] at e
  rw [e, hr]
  exact List.mem_append_left _ hm

/-- Two first queries of distinct inputs on the path to `s` are ordered. -/
theorem firstAsk_order {ω : Sample} {s : World} {y₁ y₂ : HashInput} {t₁ t₂ : World} (h₁ : FirstAsk ω s y₁ t₁)
    (h₂ : FirstAsk ω s y₂ t₂) (hne : y₁ ≠ y₂) :
    (∃ l, t₂.hist = t₁.hist ++ ⟨.hash y₁, ω.answerFn y₁⟩ :: l) ∨
      ∃ l, t₁.hist = t₂.hist ++ ⟨.hash y₂, ω.answerFn y₂⟩ :: l := by
  obtain ⟨l₁, e₁⟩ := h₁.pre
  obtain ⟨l₂, e₂⟩ := h₂.pre
  rcases List.append_eq_append_iff.1 (e₁.symm.trans e₂) with ⟨as, ha, hb⟩ | ⟨bs, ha, hb⟩
  · cases as with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hb
        have h₀ := congrArg Sigma.fst hb.1
        injection h₀ with h₀
        exact absurd h₀ hne
    | cons e as =>
        simp only [List.cons_append, List.cons.injEq] at hb
        exact Or.inl ⟨as, by rw [ha, ← hb.1]⟩
  · cases bs with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hb
        have h₀ := congrArg Sigma.fst hb.1
        injection h₀ with h₀
        exact absurd h₀.symm hne
    | cons e bs =>
        simp only [List.cons_append, List.cons.injEq] at hb
        exact Or.inr ⟨bs, by rw [ha, ← hb.1]⟩

/-- After the first query of `y` on the path, the ghosts are `GMono`-above the ghost after it. -/
theorem FirstAsk.gmono_later {ω : Sample} {s : World} {y y' : HashInput} {t₁ t₂ : World} (h₁ : FirstAsk ω s y t₁)
    (h₂ : FirstAsk ω s y' t₂) {l : List Entry} (hl : t₂.hist = t₁.hist ++ ⟨.hash y, ω.answerFn y⟩ :: l) :
    GMono (t₁.extend (.hash y) ω (ω.answerFn y)).ghost t₂.ghost := by
  have e := replay_append h₁.replay (⟨.hash y, ω.answerFn y⟩ :: l)
  rw [← hl, h₂.replay] at e
  rw [e]
  exact runFrom_gmono ω _ l

theorem mem_of_hist_eq {l₀ l₁ l : List Entry} {e : Entry} (h : l₁ = l₀ ++ e :: l) : e ∈ l₁ := by
  rw [h]
  exact List.mem_append_right _ List.mem_cons_self

/-- A chain input of the history is first asked at a state after key generation, and the ghost after it, the
step's successor, is not bad. -/
theorem chain_ask {ω : Sample} {s : World} {F : SignedMessage} {log : QueryLog SigningSpec}
    (W : WinWitness ω s F log) (hg : PathGood s) (hω : ¬ ω.virt.Bad₀) {y : HashInput}
    (hy : (⟨.hash y, ω.answerFn y⟩ : Entry) ∈ s.hist) {key : Key} {i : ChainIndex} {j : ChainStep} {d : Digest}
    {x : Encoding} (hc : hashCase ω.virt y = .chain key i j d x) :
    ∃ t, FirstAsk ω s y t ∧ virtOf t.hist = some ω.virt ∧ ¬ (ghostHash ω.virt t y ω (ω.answerFn y)).IsBad ∧
      (t.extend (.hash y) ω (ω.answerFn y)).ghost = ghostHash ω.virt t y ω (ω.answerFn y) := by
  obtain ⟨t, ht, hv, -, hgood⟩ := ask_good W hg hω hy
  have hne := classifyHash_chain_ne_free (s := t) hc
  simp only [hne, ↓reduceIte] at hgood
  refine ⟨t, ht, hv, hgood, ?_⟩
  change ghostNext t (.hash y) ω (ω.answerFn y) = _
  rw [ghostNext_hash hv hω y ω]
  simp only [ht.notAsked, hne, or_self, ↓reduceIte]

/-! ## Chain sites -/

/-- The sample's coordinate of chain `i` of a key at position `p` (`0` past the chain's end). -/
noncomputable def ctab (ω : Sample) (key : Key) (i : ChainIndex) (p : ℕ) : Digest :=
  if h : p < chainLength then ω.table (.chain key.1 key.2.1 key.2.2 i ⟨p, h⟩) else 0

theorem ctab_of_lt (ω : Sample) (key : Key) (i : ChainIndex) {p : ℕ} (h : p < chainLength) :
    ctab ω key i p = ω.table (.chain key.1 key.2.1 key.2.2 i ⟨p, h⟩) := by
  simp only [ctab, h, ↓reduceDIte]

/-- The class of a chain site (`classifyHash`, PLAN-FRONTEND §2.4, rules 3–6). -/
theorem classifyHash_chain {v : Virt} {s : World} {y : HashInput} {key : Key} {i : ChainIndex} {j : ChainStep}
    {d : Digest} {x : Encoding} (h : hashCase v y = .chain key i j d x) :
    classifyHash v s y =
      if (x i).val ≤ j.val then .hitOnly
      else if (s.ghost.depth key).isSome then .chainContact key
      else if j.val + 1 = (x i).val then
        (if TicketCond v s y key i j x then .chainTicket key i else .chainFrontier key i)
      else .chainDeep key i (decide (j.val + 2 = (x i).val)) := by
  unfold classifyHash TicketCond
  rw [h]
  dsimp only
  split_ifs <;> rfl

/-- **A step at or above the codeword** (`hitOnly`; P1A Theorem 5.1, step 2): a good answer hitting the next
coordinate comes from the coordinate itself. -/
theorem chain_hitOnly {v : Virt} {s : World} {y : HashInput} {ω : Sample} {ans : HashOutput} {key : Key}
    {i : ChainIndex} {j : ChainStep} {d : Digest} {x : Encoding} (h : hashCase v y = .chain key i j d x)
    (hj : (x i).val ≤ j.val) (hb : ¬ (ghostHash v s y ω ans).IsBad)
    (hhit : truncateHash ans = ctab ω key i (j.val + 1)) : d = ctab ω key i j.val := by
  have hcl := classifyHash_chain (s := s) h
  simp only [hj, ↓reduceIte] at hcl
  have hlt := j.isLt
  rw [ctab_of_lt ω key i (by omega)] at hhit ⊢
  unfold ghostHash at hb
  rw [h] at hb
  dsimp only at hb
  rw [hcl] at hb
  dsimp only at hb
  split_ifs at hb with hc
  · exact absurd (Or.inl rfl) hb
  · by_contra hd
    exact hc ⟨hd, hhit⟩

/-- **The frontier step** (P1A L3.3; Theorem 5.1, step 2): a good step at address `x_i − 1` whose answer hits the
coordinate at `x_i` is a contact at a key with `D_ℓ = 0` and without a ticket, and it sets `D_ℓ = e_i`. -/
theorem chain_frontier {v : Virt} {s : World} {y : HashInput} {ω : Sample} {ans : HashOutput} {key : Key}
    {i : ChainIndex} {j : ChainStep} {d : Digest} {x : Encoding} (h : hashCase v y = .chain key i j d x)
    (hj : j.val + 1 = (x i).val) (hb : ¬ (ghostHash v s y ω ans).IsBad)
    (hhit : truncateHash ans = ctab ω key i (j.val + 1)) :
    s.ghost.depth key = none ∧ ¬ TicketCond v s y key i j x ∧ d = ctab ω key i j.val ∧
      (ghostHash v s y ω ans).depth key = some i := by
  have hcl := classifyHash_chain (s := s) h
  have hn : ¬ (x i).val ≤ j.val := by omega
  simp only [hn, hj, ↓reduceIte] at hcl
  have hlt := j.isLt
  rw [ctab_of_lt ω key i (by omega)] at hhit ⊢
  unfold ghostHash at hb ⊢
  rw [h] at hb ⊢
  dsimp only at hb ⊢
  rw [hcl] at hb ⊢
  by_cases hd : (s.ghost.depth key).isSome
  · simp only [hd, ↓reduceIte] at hb
    split_ifs at hb with hc
    · exact absurd (Or.inl rfl) hb
    · exact absurd (Or.inr ⟨Or.inl hj, hhit⟩) hc
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    have hd' : s.ghost.depth key = none := Option.not_isSome_iff_eq_none.1 hd
    by_cases ht : TicketCond v s y key i j x
    · simp only [ht, ↓reduceIte] at hb
      split_ifs at hb with hc
      · exact absurd (Or.inl rfl) hb
      · exact absurd (Or.inr hhit) hc
    · simp only [ht, ↓reduceIte] at hb ⊢
      by_cases hc : d = ω.table (.chain key.1 key.2.1 key.2.2 i ⟨j.val, by omega⟩)
      · simp only [hc, ↓reduceIte, not_false_eq_true, true_and, hd']
        simp [HState.setDepth, HState.withProbe]
      · simp only [hc, hhit, ↓reduceIte] at hb
        exact absurd (Or.inl rfl) hb

/-- **The held-cell hit** (P1A Theorem 5.1, step 2, "known or held"): at a key with `D_ℓ = e_i`, a step at address
`x_i − 2` hitting the coordinate at `x_i − 1` is bad. -/
theorem chain_xm2 {v : Virt} {s : World} {y : HashInput} {ω : Sample} {ans : HashOutput} {key : Key}
    {i : ChainIndex} {j : ChainStep} {d : Digest} {x : Encoding} (h : hashCase v y = .chain key i j d x)
    (hj : j.val + 2 = (x i).val) (hb : ¬ (ghostHash v s y ω ans).IsBad)
    (hhit : truncateHash ans = ctab ω key i (j.val + 1)) : s.ghost.depth key ≠ some i := by
  intro hdi
  have hcl := classifyHash_chain (s := s) h
  have hn : ¬ (x i).val ≤ j.val := by omega
  simp only [hn, hdi, Option.isSome_some, ↓reduceIte] at hcl
  have hlt := j.isLt
  rw [ctab_of_lt ω key i (by omega)] at hhit
  unfold ghostHash at hb
  rw [h] at hb
  dsimp only at hb
  rw [hcl] at hb
  dsimp only at hb
  split_ifs at hb with hc
  · exact hb (Or.inl rfl)
  · exact hc (Or.inr ⟨Or.inr ⟨hdi, hj⟩, hhit⟩)

/-- **Tickets at the frontier** (P1A L3.4; `TicketInv`): while `D_ℓ = 0`, a ticket value of chain `i` that is not
the input of an earlier frontier step (address `x_i − 1`) of the chain has a ticket. -/
theorem ticket_available_front (ω : Sample) {s : World} (hrep : replay ω s.hist = s) (hlik : lik ω s.hist ≠ 0)
    (hg : PathGood s) (v : Virt) (hv : virtOf s.hist = some v) (hv0 : ¬ v.Bad₀)
    (ℓ : Key) (i : ChainIndex) (x : Encoding) (hx : v.word ℓ = some x) (hd : s.ghost.depth ℓ = none)
    (d : Digest) (ht : s.IsTicket v ℓ i x d)
    (hunused : ∀ y ans j, (⟨.hash y, ans⟩ : Entry) ∈ s.hist → j.val + 1 = (x i).val →
      hashCase v y ≠ .chain ℓ i j d x) :
    (ℓ, i) ∈ s.ghost.tickets := by
  have hI := ticketInv_replay ω s.hist hlik
  rw [hrep] at hI
  have hgb : ∀ g ∈ s.trail, g.bad = false := fun g hm => by
    cases hb : g.bad
    · rfl
    · exact absurd (Or.inl hb) (hg.1 g hm)
  have hsb : s.ghost.bad = false := by
    cases hb : s.ghost.bad
    · rfl
    · exact absurd (Or.inl hb) hg.2
  have hcard := hI.2.2 v hv hv0 hgb hsb ℓ i x hx hd
  have hmem : d ∈ openTickets s v ℓ i x := by
    simp only [openTickets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ht, fun ⟨y, a, hm, j, hp, hj⟩ => hunused y a j hm hj (hashCase_of_parse hp hx)⟩
  exact Multiset.count_pos.1 (lt_of_lt_of_le (Finset.card_pos.2 ⟨d, hmem⟩) hcard)

/-! ## The forgery's chains -/

/-- The chain walks of a WOTS+C public key recovery are queries of its run. -/
theorem otsLeaf_chain_queried (f : QueryImpl HashSpec Id) (P : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (msg : HashInput) (ctr : Counter) (values : ChainIndex → Digest) (w : Encoding)
    (henc : evalWithAnswerFn f (encode P lay tree leaf msg ctr : OracleComp HashSpec (Option Encoding)) = some w)
    (i : ChainIndex) (y : HashInput)
    (hy : y ∈ queriedInputs f (recoverChain P lay tree leaf i (w i) (values i) : OracleComp HashSpec Digest)) :
    y ∈ queriedInputs f (otsLeaf P lay tree leaf msg ctr values : OracleComp HashSpec (Option Digest)) := by
  rw [otsLeaf]
  apply queriedInputs_mono_bind_right
  rw [henc]
  apply queriedInputs_mono_bind_left
  exact queriedInputs_sequenceFin_component f _ i hy

/-- **A chain of the forgery** (P1A Theorem 5.1, step 2; L3.3, L3.4; the ticket rule and the held-cell hit). On a
good path, a chain of an active key walked by the verifier from the digit `a` and the value `c` to the canonical top
has `x_i ≤ a + 1`, with `D_ℓ = e_i` if `x_i = a + 1`, and starts at the sample's coordinate if `x_i ≤ a`. -/
theorem chain_canonical {ω : Sample} {s : World} {F : SignedMessage} {log : QueryLog SigningSpec}
    (W : WinWitness ω s F log) (hg : PathGood s) (hω : ¬ ω.virt.Bad₀) (ℓ : Key)
    (hka : PrunedGraph.KeyActive ℓ.1 ℓ.2.1 ℓ.2.2) (x : Encoding) (hx : ω.virt.word ℓ = some x) (i : ChainIndex)
    (a : Digit) (c : Digest)
    (hrun : ∀ y ∈ queriedInputs (impl ω)
      (recoverChain ω.virt.parameter ℓ.1 ℓ.2.1 ℓ.2.2 i a c : OracleComp HashSpec Digest),
      (⟨.hash y, ω.answerFn y⟩ : Entry) ∈ s.hist)
    (hend : evalWithAnswerFn (impl ω) (recoverChain ω.virt.parameter ℓ.1 ℓ.2.1 ℓ.2.2 i a c : OracleComp HashSpec Digest)
      = ctab ω ℓ i (chainLength - 1)) :
    (x i).val ≤ a.val + (if s.ghost.depth ℓ = some i then 1 else 0) ∧
      ((x i).val ≤ a.val → c = ω.table (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i a)) := by
  have hL := two_le_chainLength
  have hxL := (x i).isLt
  have haL := a.isLt
  set P := ω.virt.parameter with hP
  set val : ℕ → Digest := Chain.walkValue (impl ω) P ℓ.1 ℓ.2.1 ℓ.2.2 i a.val c with hval
  have hcase : ∀ n (hn : a.val + n < chainLength - 1),
      hashCase ω.virt (tweakableHashInput P (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i ⟨a.val + n, hn⟩)
        (bytesLE hashBytes (val n))) = .chain ℓ i ⟨a.val + n, hn⟩ (val n) x := fun n hn =>
    hashCase_of_parse ((parse_some_iff _ _ _ _).2 ⟨rfl, hka⟩) hx
  have hmem : ∀ n (hn : a.val + n < chainLength - 1),
      (⟨.hash (tweakableHashInput P (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i ⟨a.val + n, hn⟩) (bytesLE hashBytes (val n))),
        ω.answerFn (tweakableHashInput P (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i ⟨a.val + n, hn⟩)
          (bytesLE hashBytes (val n)))⟩ : Entry) ∈ s.hist := fun n hn =>
    hrun _ (@Chain.chainWalk_query_mem _ ⟨fun _ => 0⟩ (impl ω) P ℓ.1 ℓ.2.1 ℓ.2.2 i a.val
      (chainLength - 1 - a.val) c n (by omega) hn)
  have hsucc : ∀ n (hn : a.val + n < chainLength - 1),
      val (n + 1) = truncateHash (ω.answerFn
        (tweakableHashInput P (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i ⟨a.val + n, hn⟩) (bytesLE hashBytes (val n)))) :=
    fun n hn => Chain.walkValue_succ (impl ω) P ℓ.1 ℓ.2.1 ℓ.2.2 i a.val c n hn
  have htop : val (chainLength - 1 - a.val) = ctab ω ℓ i (chainLength - 1) := hend
  have hdown : ∀ r n, n + r = chainLength - 1 - a.val → (x i).val ≤ a.val + n →
      val n = ctab ω ℓ i (a.val + n) := by
    intro r
    induction r with
    | zero =>
        intro n hn _
        have e : n = chainLength - 1 - a.val := by omega
        subst e
        rw [htop]
        congr 1
        omega
    | succ r ih =>
        intro n hn hxn
        have hlt : a.val + n < chainLength - 1 := by omega
        have h1 := ih (n + 1) (by omega) (by omega)
        obtain ⟨t, -, -, hb, -⟩ := chain_ask W hg hω (hmem n hlt) (hcase n hlt)
        exact chain_hitOnly (hcase n hlt) hxn hb (by rw [← hsucc n hlt, h1]; rfl)
  have hval0 : val 0 = c := by
    simp only [hval, Chain.walkValue, chainWalk, evalWithAnswerFn_pure]
  refine ⟨?_, fun hxa => ?_⟩
  swap
  · have h0 := hdown (chainLength - 1 - a.val) 0 (by omega) (by omega)
    rw [hval0, ctab_of_lt ω ℓ i (by omega)] at h0
    exact h0
  by_cases hxa : (x i).val ≤ a.val
  · exact le_trans hxa (Nat.le_add_right _ _)
  obtain ⟨nf, hnf⟩ : ∃ nf, a.val + nf + 1 = (x i).val := ⟨(x i).val - 1 - a.val, by omega⟩
  have hf : a.val + nf < chainLength - 1 := by omega
  have hup := hdown (chainLength - 1 - a.val - (nf + 1)) (nf + 1) (by omega) (by omega)
  obtain ⟨t₁, h₁, hv₁, hb₁, he₁⟩ := chain_ask W hg hω (hmem nf hf) (hcase nf hf)
  obtain ⟨hd₁, hT₁, hc₁, hdep₁⟩ := chain_frontier (hcase nf hf) (by simp only; omega) hb₁
    (by rw [← hsucc nf hf]; exact hup)
  have hmono : ∀ g ∈ s.trail ++ [s.ghost], GMono g s.ghost := by
    have h := gmono_replay ω s.hist
    rwa [W.replay] at h
  have hsd : s.ghost.depth ℓ = some i := (hmono _ (by rw [← he₁]; exact h₁.after)).1 ℓ i hdep₁
  simp only [hsd, ↓reduceIte]
  by_contra hlt2
  obtain ⟨n₂, hn₂⟩ : ∃ n₂, n₂ + 1 = nf := ⟨nf - 1, by omega⟩
  subst hn₂
  have h2 : a.val + n₂ < chainLength - 1 := by omega
  obtain ⟨t₂, h₂, -, hb₂, -⟩ := chain_ask W hg hω (hmem n₂ h2) (hcase n₂ h2)
  have hnd₂ := chain_xm2 (hcase n₂ h2) (by simp only; omega) hb₂ (by rw [← hsucc n₂ h2]; exact hc₁)
  have hne : tweakableHashInput P (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i ⟨a.val + (n₂ + 1), hf⟩) (bytesLE hashBytes (val (n₂ + 1)))
      ≠ tweakableHashInput P (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i ⟨a.val + n₂, h2⟩) (bytesLE hashBytes (val n₂)) := by
    intro heq
    have e := (hcase (n₂ + 1) hf).symm.trans ((congrArg (hashCase ω.virt) heq).trans (hcase n₂ h2))
    injection e with _ _ e3
    have e4 := congrArg Fin.val e3
    simp only at e4
    omega
  rcases firstAsk_order h₁ h₂ hne with ⟨l, hl⟩ | ⟨l, hl⟩
  · have hm := h₁.gmono_later h₂ hl
    rw [he₁] at hm
    exact hnd₂ (hm.1 ℓ i hdep₁)
  · apply hT₁
    have hE₂ := mem_of_hist_eq hl
    have hIT : t₁.IsTicket ω.virt ℓ i x (val (n₂ + 1)) :=
      ⟨_, _, hE₂, ⟨a.val + n₂, h2⟩, val n₂, (parse_some_iff _ _ _ _).2 ⟨rfl, hka⟩, by simp only; omega,
        (hsucc n₂ h2).symm⟩
    refine ⟨⟨val (n₂ + 1), hcase (n₂ + 1) hf, hIT⟩, ?_⟩
    refine ticket_available_front ω h₁.replay h₁.lik (h₁.pathGood W.replay hg) ω.virt hv₁ hω ℓ i x hx hd₁
      (val (n₂ + 1)) hIT ?_
    intro y ans j hm hj hcy
    obtain ⟨hp, -⟩ := parse_of_hashCase hcy
    have hy := ((parse_some_iff _ _ _ _).1 hp).1
    have hjj : j = ⟨a.val + (n₂ + 1), hf⟩ := Fin.ext (by simp only; omega)
    subst hjj
    exact h₁.notAsked ⟨_, hm, by rw [hy]; rfl⟩

end H5

end leanSphincs.V2
