module

public import Proof.V2.Front.H5.Facts
public import Proof.V2.Front.H5.Bridge

@[expose] public section

/-!
# H5, the ticket invariant (P1A L3.4; REVIEW-H5 §1.2 (b))

While `D_ℓ = 0` on a good path, chain `i` of key `ℓ` holds at least as many tickets as it has *open* ticket
values: truncated answers of queries at address `x_i − 2` (`World.IsTicket`) whose value has not been the input
of a frontier step at address `x_i − 1` (`FrontUsed`). Each first-asked `x_i − 2` query adds a ticket
(`chainDeep` with `atXm2`) or is bad, each `chainTicket` step spends one on an open value, and only `setDepth`
drops tickets (`TicketInv.extend`). `ticket_available` reads the invariant at a reached state.

The step analysis rests on frame lemmas: off the chains a hash step changes no ticket and no depth
(`ghostHash_frame`), a step on another chain keeps the count of `(ℓ, i)` (`ghostHash_other`), and the successors
of a step on chain `i` of `ℓ` are those of `ghostHash_own`.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge Concrete

attribute [local instance] Classical.propDecidable

namespace H5

/-! ## Frame lemmas -/


theorem encodingNext_frame (σ : HState) (key : Key) (x w : Encoding) :
    (encodingNext σ key x w).tickets = σ.tickets ∧ (encodingNext σ key x w).depth = σ.depth := by
  unfold encodingNext
  split_ifs
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split_ifs <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem ghostSign_frame (s : World) (m : Message) (ω : Sample) (R0 : Randomness) :
    (ghostSign s m ω R0).tickets = s.ghost.tickets ∧ (ghostSign s m ω R0).depth = s.ghost.depth := by
  unfold ghostSign
  dsimp only
  repeat' (first | exact ⟨rfl, rfl⟩ | split)

/-- Off the chains, a hash step changes neither tickets nor depths. -/
theorem ghostHash_frame (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput)
    (hc : ∀ key i j d x, hashCase v y ≠ .chain key i j d x) :
    (ghostHash v s y ω ans).tickets = s.ghost.tickets ∧ (ghostHash v s y ω ans).depth = s.ghost.depth := by
  unfold ghostHash
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · rename_i h; exact absurd h (hc _ _ _ _ _)
  all_goals repeat' (first | exact ⟨rfl, rfl⟩ | exact encodingNext_frame _ _ _ _ | split)

/-- The successors of a chain step. -/
theorem ghostHash_chain_mem (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput)
    {key : Key} {i : ChainIndex} {j : ChainStep} {d : Digest} {x : Encoding}
    (h : hashCase v y = .chain key i j d x) :
    ghostHash v s y ω ans ∈ ({s.ghost.withProbe.setBad, s.ghost.withProbe, s.ghost.withProbe.setDepth key i,
      s.ghost.withProbe.useTicket key i, s.ghost.withProbe.addTicket key i} : Set HState) := by
  unfold ghostHash
  rw [h]
  dsimp only
  repeat' split
  all_goals simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]

/-- A step on another chain keeps the count of `(ℓ, i)` and, while `D_ℓ = 0`, the depth of `ℓ`. -/
theorem ghostHash_other (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput)
    (ℓ : Key) (i : ChainIndex) (hc : ∀ j d x, hashCase v y ≠ .chain ℓ i j d x)
    (hd : (ghostHash v s y ω ans).depth ℓ = none) :
    s.ghost.depth ℓ = none ∧ (ghostHash v s y ω ans).tickets.count (ℓ, i) = s.ghost.tickets.count (ℓ, i) := by
  by_cases hch : ∃ key i' j d x, hashCase v y = .chain key i' j d x
  swap
  · have hf := ghostHash_frame v s y ω ans fun key i j d x h => hch ⟨key, i, j, d, x, h⟩
    rw [hf.1, ← hf.2]
    exact ⟨hd, rfl⟩
  obtain ⟨key, i', j, d, x, hcase⟩ := hch
  have hne : (key, i') ≠ (ℓ, i) := by
    intro he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hc j d x hcase
  have hm := ghostHash_chain_mem v s y ω ans hcase
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hm | hm | hm | hm | hm <;> rw [hm] at hd ⊢
  · exact ⟨hd, rfl⟩
  · exact ⟨hd, rfl⟩
  · by_cases hk : key = ℓ
    · subst hk; simp [HState.setDepth] at hd
    · simp only [HState.setDepth, HState.withProbe, Function.update_apply, Ne.symm hk, ↓reduceIte] at hd ⊢
      refine ⟨hd, ?_⟩
      rw [Multiset.count_filter_of_pos]
      exact Ne.symm hk
  · refine ⟨hd, ?_⟩
    exact Multiset.count_erase_of_ne (Ne.symm hne) _
  · refine ⟨hd, ?_⟩
    exact Multiset.count_cons_of_ne (Ne.symm hne) _

/-- The ticket condition of a frontier step. -/
def TicketCond (v : Virt) (s : World) (y : HashInput) (ℓ : Key) (i : ChainIndex) (j : ChainStep) (x : Encoding) :
    Prop :=
  (∃ d', hashCase v y = .chain ℓ i j d' x ∧ s.IsTicket v ℓ i x d') ∧ (ℓ, i) ∈ s.ghost.tickets

/-- A good step on chain `i` of `ℓ` while `D_ℓ = 0`: a ticket is added at address `x_i − 2`, one is used at a
frontier step with a ticket, and nothing else changes. -/
theorem ghostHash_own (v : Virt) (s : World) (y : HashInput) (ω : Sample) (ans : HashOutput)
    {ℓ : Key} {i : ChainIndex} {j : ChainStep} {d : Digest} {x : Encoding}
    (h : hashCase v y = .chain ℓ i j d x) (hd : s.ghost.depth ℓ = none)
    (hb : (ghostHash v s y ω ans).bad = false) (hd' : (ghostHash v s y ω ans).depth ℓ = none) :
    (ghostHash v s y ω ans).depth = s.ghost.depth ∧
    (ghostHash v s y ω ans).tickets.count (ℓ, i) +
        (if j.val + 1 = (x i).val ∧ TicketCond v s y ℓ i j x then 1 else 0) =
      s.ghost.tickets.count (ℓ, i) + (if j.val + 2 = (x i).val then 1 else 0) := by
  have hcl : classifyHash v s y =
      if (x i).val ≤ j.val then .hitOnly
      else if j.val + 1 = (x i).val then
        (if TicketCond v s y ℓ i j x then .chainTicket ℓ i else .chainFrontier ℓ i)
      else .chainDeep ℓ i (decide (j.val + 2 = (x i).val)) := by
    unfold classifyHash
    rw [h]
    simp only [hd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, TicketCond]
    simp only [← h]
    split_ifs <;> first | rfl | simp_all
  unfold ghostHash at hb hd' ⊢
  rw [h] at hb hd' ⊢
  dsimp only at hb hd' ⊢
  rw [hcl] at hb hd' ⊢
  by_cases h1 : (x i).val ≤ j.val
  · have h2 : ¬ j.val + 1 = (x i).val := by omega
    have h3 : ¬ j.val + 2 = (x i).val := by omega
    simp only [h1, ↓reduceIte, h2, h3, false_and] at hb hd' ⊢
    split_ifs at hb hd' ⊢
    · simp [HState.setBad] at hb
    · exact ⟨rfl, rfl⟩
  · by_cases h2 : j.val + 1 = (x i).val
    · have h3 : ¬ j.val + 2 = (x i).val := by omega
      by_cases h4 : TicketCond v s y ℓ i j x
      · simp only [h1, h2, h4, h3, ↓reduceIte, and_self] at hb hd' ⊢
        split_ifs at hb hd' ⊢
        · simp [HState.setBad] at hb
        · refine ⟨rfl, ?_⟩
          simp only [HState.useTicket, HState.withProbe, add_zero]
          rw [Multiset.count_erase_self]
          exact Nat.sub_add_cancel (Multiset.one_le_count_iff_mem.mpr h4.2)
      · simp only [h1, h2, h4, h3, ↓reduceIte, and_false] at hb hd' ⊢
        split_ifs at hb hd' ⊢
        · simp [HState.setDepth] at hd'
        · simp [HState.setBad] at hb
        · exact ⟨rfl, rfl⟩
    · by_cases h3 : j.val + 2 = (x i).val
      · simp only [h1, h2, h3, ↓reduceIte, false_and, decide_true] at hb hd' ⊢
        split_ifs at hb hd' ⊢
        · simp [HState.setBad] at hb
        · exact ⟨rfl, by simp [HState.addTicket, HState.withProbe]⟩
      · simp only [h1, h2, h3, ↓reduceIte, false_and, decide_false] at hb hd' ⊢
        split_ifs at hb hd' ⊢ <;>
          first | exact ⟨rfl, rfl⟩ | (exfalso; assumption)

theorem hashCase_of_parse {v : Virt} {y : HashInput} {ℓ : Key} {i : ChainIndex} {j : ChainStep} {d : Digest}
    {x : Encoding} (hp : HiddenGraph.parse v.parameter candidateActive y = some (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i j, d))
    (hx : v.word ℓ = some x) : hashCase v y = .chain ℓ i j d x := by
  have hs := H5.parse_isShort hp
  unfold hashCase
  simp only [hs, not_true_eq_false, ↓reduceIte, hp, hx]

/-- The state of a hash step on an input of a chain is the step's successor. -/
theorem classifyHash_chain_ne_free {v : Virt} {s : World} {y : HashInput} {ℓ : Key} {i : ChainIndex}
    {j : ChainStep} {d : Digest} {x : Encoding} (h : hashCase v y = .chain ℓ i j d x) :
    classifyHash v s y ≠ .free := by
  unfold classifyHash
  rw [h]
  dsimp only
  split_ifs <;> simp


/-- A chain site is read from the parse of a hidden-row input of the chain. -/
theorem parse_of_hashCase {v : Virt} {y : HashInput} {ℓ : Key} {i : ChainIndex} {j : ChainStep} {d : Digest}
    {x : Encoding} (h : hashCase v y = .chain ℓ i j d x) :
    HiddenGraph.parse v.parameter candidateActive y = some (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i j, d) ∧ v.word ℓ = some x := by
  unfold hashCase at h
  by_cases hs : Short.IsShort y
  swap
  · simp only [hs, not_false_eq_true, ↓reduceIte, reduceCtorEq] at h
  simp only [hs, not_true_eq_false, ↓reduceIte] at h
  rcases hp : HiddenGraph.parse v.parameter candidateActive y with _ | ⟨⟨lay, tree, leaf, i', j'⟩ | ⟨I, κ, t⟩, d'⟩
  · exfalso
    simp only [hp] at h
    generalize V2.pairOf v y = po at h
    generalize digestQ v y = dq at h
    generalize encQ v y = eq at h
    generalize v.prepared = pr at h
    generalize HonestEnc v = P at h
    generalize TargetAssignment.parseFields v.parameter y = pf at h
    generalize instOpt = io at h
    rcases po with _ | ⟨I, κ, nd, a, b⟩
    · rcases dq with _ | ⟨m, R⟩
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
      · cases h
    · dsimp only at h
      generalize io I = q at h
      rcases q with _ | inst <;> cases h
  · simp only [hp] at h
    rcases hw : v.word (lay, tree, leaf) with _ | x'
    · simp only [hw, reduceCtorEq] at h
    · simp only [hw, HashCase.chain.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, hw⟩
  · exfalso
    simp only [hp] at h
    rcases hio : instOpt I with _ | inst <;> simp only [hio, reduceCtorEq] at h

theorem ghostNext_nonhash (t : World) (a : Act) (ω : Sample) (ans : a.Ans) (ha : ∀ y, a ≠ .hash y) :
    (ghostNext t a ω ans).tickets = t.ghost.tickets ∧ (ghostNext t a ω ans).depth = t.ghost.depth := by
  unfold ghostNext
  split_ifs
  · exact ⟨rfl, rfl⟩
  · cases a with
    | hash y => exact absurd rfl (ha y)
    | sign m => exact ghostSign_frame _ _ _ _
    | _ => exact ⟨rfl, rfl⟩

theorem ghostNext_hash {t : World} {v : Virt} (hv : virtOf t.hist = some v) (hv0 : ¬ v.Bad₀) (y : HashInput)
    (ω : Sample) (ans : HashOutput) :
    ghostNext t (.hash y) ω ans =
      if t.Asked y ∨ classifyHash v t y = .free then t.ghost else ghostHash v t y ω ans := by
  have htr : (classifyHash v t y).toStep.Trivial ↔ classifyHash v t y = .free := by
    cases classifyHash v t y <;> simp [HashClass.toStep, StepClass.Trivial]
  unfold ghostNext classifyCore
  simp only [hv, hv0, false_or]
  by_cases hA : t.Asked y
  · simp [hA, StepClass.Trivial]
  · simp only [hA, ↓reduceIte, htr, false_or]

/-- `d` is the input value of an earlier frontier step (address `x_i − 1`) of chain `i` of `ℓ`. -/
def FrontUsed (s : World) (v : Virt) (ℓ : Key) (i : ChainIndex) (x : Encoding) (d : Digest) : Prop :=
  ∃ y ans, (⟨.hash y, ans⟩ : Entry) ∈ s.hist ∧ ∃ j : ChainStep,
    HiddenGraph.parse v.parameter candidateActive y = some (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i j, d) ∧ j.val + 1 = (x i).val

/-- The ticket values of chain `i` of `ℓ` not yet spent at the frontier. -/
noncomputable def openTickets (s : World) (v : Virt) (ℓ : Key) (i : ChainIndex) (x : Encoding) : Finset Digest :=
  Finset.univ.filter fun d => s.IsTicket v ℓ i x d ∧ ¬ FrontUsed s v ℓ i x d

theorem mem_append_hash {l : List Entry} {y y' : HashInput} {a a' : HashOutput} :
    (⟨.hash y', a'⟩ : Entry) ∈ l ++ [⟨.hash y, a⟩] ↔ (⟨.hash y', a'⟩ : Entry) ∈ l ∨ (y' = y ∧ a' = a) := by
  rw [List.mem_append, List.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · injection h with h1 h2
      injection h1 with h3
      subst h3
      exact Or.inr ⟨rfl, h2⟩
  · rintro (h | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr rfl

/-- Extending by an entry that is not a step of chain `i` of `ℓ` (or that repeats one) spends no ticket value
and makes none. -/
theorem openTickets_subset {t t' : World} {v : Virt} {ℓ : Key} {i : ChainIndex} {x : Encoding}
    (hsub : ∀ e ∈ t.hist, e ∈ t'.hist)
    (hnew : ∀ y a, (⟨.hash y, a⟩ : Entry) ∈ t'.hist → (⟨.hash y, a⟩ : Entry) ∈ t.hist ∨
      ∀ j d, HiddenGraph.parse v.parameter candidateActive y ≠ some (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i j, d)) :
    openTickets t' v ℓ i x ⊆ openTickets t v ℓ i x := by
  intro d hd
  simp only [openTickets, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
  obtain ⟨⟨y, a, hm, j, d', hp, hj, hd'⟩, hf⟩ := hd
  refine ⟨?_, fun ⟨y', a', hm', hf'⟩ => hf ⟨y', a', hsub _ hm', hf'⟩⟩
  rcases hnew y a hm with hm | hn
  · exact ⟨y, a, hm, j, d', hp, hj, hd'⟩
  · exact absurd hp (hn j d')

/-- Extending by a step of chain `i` of `ℓ` at address `j` on the value `d0`: the step's answer becomes a ticket
value at `j = x_i − 2`, and `d0` is spent at `j = x_i − 1`. -/
theorem openTickets_own {t : World} {v : Virt} {ℓ : Key} {i : ChainIndex} {x : Encoding} {y : HashInput}
    {ans : HashOutput} {j : ChainStep} {d0 : Digest}
    (hp : HiddenGraph.parse v.parameter candidateActive y = some (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i j, d0))
    (t' : World) (ht' : t'.hist = t.hist ++ [⟨.hash y, ans⟩]) :
    openTickets t' v ℓ i x ⊆
        (if j.val + 2 = (x i).val then insert (truncateHash ans) (openTickets t v ℓ i x)
          else openTickets t v ℓ i x) ∧
      (j.val + 1 = (x i).val → d0 ∉ openTickets t' v ℓ i x) := by
  constructor
  · intro d hd
    simp only [openTickets, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨⟨y', a, hm, j', d', hp', hj, hd'⟩, hf⟩ := hd
    have hf0 : ¬ FrontUsed t v ℓ i x d := fun ⟨y'', a'', hm'', hf''⟩ =>
      hf ⟨y'', a'', by rw [ht']; exact List.mem_append_left _ hm'', hf''⟩
    rw [ht'] at hm
    rcases mem_append_hash.1 hm with hm | ⟨rfl, rfl⟩
    · have hin : d ∈ openTickets t v ℓ i x := by
        simp only [openTickets, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨y', a, hm, j', d', hp', hj, hd'⟩, hf0⟩
      split_ifs
      · exact Finset.mem_insert_of_mem hin
      · exact hin
    · rw [hp] at hp'
      simp only [Option.some.injEq, Prod.mk.injEq] at hp'
      obtain ⟨hA, -⟩ := hp'
      injection hA with _ _ _ _ hjj
      subst hjj hd'
      simp only [hj, ↓reduceIte]
      exact Finset.mem_insert_self _ _
  · intro hj hd
    simp only [openTickets, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact hd.2 ⟨y, ans, by rw [ht']; exact List.mem_append_right _ (List.mem_singleton_self _), j, hp, hj⟩

/-- Every hash entry of the history is answered by the sample's oracle. -/
def HashDet (ω : Sample) (s : World) : Prop := ∀ y a, (⟨.hash y, a⟩ : Entry) ∈ s.hist → a = ω.answerFn y

/-- The ticket invariant (P1A L3.4): on a good path, while `D_ℓ = 0`, chain `i` of `ℓ` holds at least as many
tickets as it has open ticket values. -/
def TicketInv (ω : Sample) (s : World) : Prop :=
  HashDet ω s ∧ (virtOf s.hist = none → s.hist = []) ∧
  ∀ v, virtOf s.hist = some v → ¬ v.Bad₀ → (∀ g ∈ s.trail, g.bad = false) → s.ghost.bad = false →
    ∀ ℓ i x, v.word ℓ = some x → s.ghost.depth ℓ = none →
      (openTickets s v ℓ i x).card ≤ s.ghost.tickets.count (ℓ, i)

theorem ticketInv_init (ω : Sample) : TicketInv ω World.init :=
  ⟨fun _ _ h => by simp [World.init] at h, fun _ => rfl, fun _ hv => by simp [World.init, virtOf] at hv⟩

theorem TicketInv.extend {ω : Sample} {t : World} (hI : TicketInv ω t) {a : Act} (hL : t.Live a) {ans : a.Ans}
    (hans : ans ∈ (t.ansAt ω a).support) : TicketInv ω (t.extend a ω ans) := by
  obtain ⟨hdet, hnil, hinv⟩ := hI
  have hh : (t.extend a ω ans).hist = t.hist ++ [⟨a, ans⟩] := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro y a' hm
    rw [hh, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact hdet y a' hm
    · cases hm
      exact H5.hash_ans hans
  · intro hv'
    cases hvt : virtOf t.hist with
    | some v => rw [hh, H5.virtOf_append _ _ hvt] at hv'; cases hv'
    | none =>
        rcases hL with rfl | h
        · rw [hh, hnil hvt] at hv'; simp [virtOf] at hv'
        · simp [hvt] at h
  intro v hv hv0 htr hbad ℓ i x hx hdep
  have htr' : ∀ g ∈ t.trail, g.bad = false := fun g hg => htr g (List.mem_append_left _ hg)
  have hbad' : t.ghost.bad = false := htr t.ghost (List.mem_append_right _ (List.mem_singleton_self _))
  have hsub : ∀ e ∈ t.hist, e ∈ (t.extend a ω ans).hist := fun e he => by
    rw [hh]; exact List.mem_append_left _ he
  cases hvt : virtOf t.hist with
  | none =>
      have hnil' := hnil hvt
      have ha : a = .keygen := by
        rcases hL with h | h
        · exact h
        · simp [hvt] at h
      subst ha
      have hE : openTickets (t.extend .keygen ω ans) v ℓ i x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        simp only [openTickets, Finset.mem_filter, Finset.mem_univ, true_and] at hd
        obtain ⟨⟨y, a', hm, -⟩, -⟩ := hd
        rw [hh, hnil'] at hm
        simp at hm
      rw [hE, Finset.card_empty]
      exact Nat.zero_le _
  | some v0 =>
      have hvv : v0 = v := by
        rw [hh, H5.virtOf_append _ _ hvt] at hv
        exact Option.some.inj hv
      subst hvv
      have IH := hinv v0 hvt hv0 htr' hbad' ℓ i x hx
      by_cases hah : ∃ y, a = .hash y
      swap
      · have hfr := ghostNext_nonhash t a ω ans fun y h => hah ⟨y, h⟩
        have hdep0 : t.ghost.depth ℓ = none := by rw [← hfr.2]; exact hdep
        refine (Finset.card_le_card (openTickets_subset hsub ?_)).trans ?_
        · intro y a' hm
          rw [hh, List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hm
          · exact Or.inl hm
          · exact absurd ⟨y, (congrArg Sigma.fst hm).symm⟩ hah
        · change _ ≤ (ghostNext t a ω ans).tickets.count (ℓ, i)
          rw [hfr.1]
          exact IH hdep0
      obtain ⟨y, rfl⟩ := hah
      have hans' : ans = ω.answerFn y := H5.hash_ans hans
      have hg : (t.extend (.hash y) ω ans).ghost = ghostNext t (.hash y) ω ans := rfl
      rw [hg, ghostNext_hash hvt hv0 y ω ans] at hdep hbad ⊢
      by_cases hA : t.Asked y
      · simp only [hA, true_or, ↓reduceIte] at hdep hbad ⊢
        refine (Finset.card_le_card (openTickets_subset hsub ?_)).trans (IH hdep)
        intro y' a' hm
        rw [hh] at hm
        rcases mem_append_hash.1 hm with hm | ⟨rfl, rfl⟩
        · exact Or.inl hm
        · left
          obtain ⟨⟨a0, b0⟩, he, he1⟩ := hA
          simp only at he1
          subst he1
          rw [hdet y' b0 he] at he
          rw [hans']
          exact he
      simp only [hA, false_or] at hdep hbad ⊢
      by_cases hown : ∃ j d, hashCase v0 y = .chain ℓ i j d x
      · obtain ⟨j, d0, hc⟩ := hown
        have hnf := classifyHash_chain_ne_free (s := t) hc
        simp only [hnf, ↓reduceIte] at hdep hbad ⊢
        have hdep0 : t.ghost.depth ℓ = none := by
          by_contra hne
          have hm := ghostHash_chain_mem v0 t y ω ans hc
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          rcases hm with hm | hm | hm | hm | hm <;> rw [hm] at hdep <;>
            simp [HState.setBad, HState.withProbe, HState.setDepth, HState.useTicket, HState.addTicket] at hdep <;>
            exact hne hdep
        obtain ⟨-, hcount⟩ := ghostHash_own v0 t y ω ans hc hdep0 hbad hdep
        have hp := (parse_of_hashCase hc).1
        obtain ⟨hsub', hspent⟩ := openTickets_own hp (ans := ans) (x := x) (t.extend (.hash y) ω ans) hh
        have IH' := IH hdep0
        by_cases h2 : j.val + 2 = (x i).val
        · have h1 : ¬ (j.val + 1 = (x i).val ∧ TicketCond v0 t y ℓ i j x) := fun h => by omega
          simp only [h2, h1, ↓reduceIte, add_zero] at hsub' hcount
          calc _ ≤ (insert (truncateHash ans) (openTickets t v0 ℓ i x)).card := Finset.card_le_card hsub'
            _ ≤ (openTickets t v0 ℓ i x).card + 1 := Finset.card_insert_le _ _
            _ ≤ _ := by omega
        · simp only [h2, ↓reduceIte, add_zero] at hsub' hcount
          by_cases h1 : j.val + 1 = (x i).val ∧ TicketCond v0 t y ℓ i j x
          · simp only [h1, and_self, ↓reduceIte] at hcount
            have hin : d0 ∈ openTickets t v0 ℓ i x := by
              simp only [openTickets, Finset.mem_filter, Finset.mem_univ, true_and]
              obtain ⟨⟨d', hc', hT⟩, -⟩ := h1.2
              rw [hc] at hc'
              injection hc' with _ _ _ hdd
              subst hdd
              refine ⟨hT, fun ⟨y', a', hm', j', hp', hj'⟩ => hA ?_⟩
              have hjj : j' = j := Fin.ext (by omega)
              subst hjj
              have e1 := ((parse_some_iff _ _ _ _).1 hp').1
              have e2 := ((parse_some_iff _ _ _ _).1 hp).1
              exact ⟨⟨.hash y', a'⟩, hm', congrArg Act.hash (e1.trans e2.symm)⟩
            have hsub'' : openTickets (t.extend (.hash y) ω ans) v0 ℓ i x ⊆ (openTickets t v0 ℓ i x).erase d0 :=
              fun d hd => Finset.mem_erase.2 ⟨fun he => hspent h1.1 (he ▸ hd), hsub' hd⟩
            calc _ ≤ ((openTickets t v0 ℓ i x).erase d0).card := Finset.card_le_card hsub''
              _ = (openTickets t v0 ℓ i x).card - 1 := Finset.card_erase_of_mem hin
              _ ≤ _ := by omega
          · simp only [h1, ↓reduceIte, add_zero] at hcount
            rw [hcount]
            exact (Finset.card_le_card hsub').trans IH'
      · have hc : ∀ j d x', hashCase v0 y ≠ .chain ℓ i j d x' := by
          intro j d x' h
          have hw := (parse_of_hashCase h).2
          rw [hx] at hw
          cases hw
          exact hown ⟨j, d, h⟩
        have hframe : t.ghost.depth ℓ = none ∧
            (if classifyHash v0 t y = .free then t.ghost else ghostHash v0 t y ω ans).tickets.count (ℓ, i) =
              t.ghost.tickets.count (ℓ, i) := by
          split_ifs at hdep ⊢
          · exact ⟨hdep, rfl⟩
          · exact ghostHash_other v0 t y ω ans ℓ i hc hdep
        refine (Finset.card_le_card (openTickets_subset hsub ?_)).trans ?_
        · intro y' a' hm
          rw [hh] at hm
          rcases mem_append_hash.1 hm with hm | ⟨rfl, rfl⟩
          · exact Or.inl hm
          · right
            intro j d hp
            exact hown ⟨j, d, hashCase_of_parse hp hx⟩
        · rw [hframe.2]
          exact IH hframe.1

/-! ## Along a history -/

/-- The ticket invariant holds at every state of positive likelihood. -/
theorem ticketInv_replay (ω : Sample) (l : List Entry) (hl : lik ω l ≠ 0) : TicketInv ω (replay ω l) := by
  induction l using List.reverseRecOn with
  | nil => simpa [replay, runFrom] using ticketInv_init ω
  | append_singleton l e ih =>
      have h := runFrom_append_single ω World.init l e
      simp only [lik, replay] at hl ⊢
      rw [h] at hl ⊢
      have h1 : lik ω l ≠ 0 := left_ne_zero_of_mul hl
      have h2 := right_ne_zero_of_mul hl
      split_ifs at h2 with hL
      · exact (ih h1).extend hL ((PMF.mem_support_iff _ _).2 h2)
      · exact absurd rfl h2

/-- **Tickets** (REVIEW-H5 §1.2 (b); P1A L3.4). On a path of the eager world (the state is the replay of its
history, of nonzero likelihood), while `D_ℓ = 0`, a ticket value `d` of chain `i` that no earlier query of the
chain used has a ticket (`TicketInv`). -/
theorem ticket_available (ω : Sample) {s : World} (hrep : replay ω s.hist = s) (hlik : lik ω s.hist ≠ 0)
    (hg : PathGood s) (v : Virt) (hv : virtOf s.hist = some v) (hv0 : ¬ v.Bad₀)
    (ℓ : Key) (i : ChainIndex) (x : Encoding) (hx : v.word ℓ = some x) (hd : s.ghost.depth ℓ = none)
    (d : Digest) (ht : s.IsTicket v ℓ i x d)
    (hunused : ∀ y ans j, (⟨.hash y, ans⟩ : Entry) ∈ s.hist → hashCase v y ≠ .chain ℓ i j d x) :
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
    exact ⟨ht, fun ⟨y, a, hm, j, hp, _⟩ => hunused y a j hm (hashCase_of_parse hp hx)⟩
  exact Multiset.count_pos.1 (lt_of_lt_of_le (Finset.card_pos.2 ⟨d, hmem⟩) hcard)

end H5

end leanSphincs.V2
