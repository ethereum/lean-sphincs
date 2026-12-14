module

public import Quantum.SlotUniqueness
public import Quantum.CoinTable

@[expose] public section

/-!
# Clean coins from distinct cells

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, §7 item 7 (a)). The coins are *clean*
(`Clean`, `Quantum/IdealCoins.lean`) when the path of the honest calls under them is the ideal
history. This file proves the bridge: **distinct indices, sequential occurrences and distinct
cells of the ideal history give clean coins** (`clean_of_cellsNodup`).

The path of the honest calls (`honestRule`) replays the honest calls at its history and
proposes the first cell it finds unvisited, at the first occurrence number not yet used at the
cell's address fields, round and kind (`nextOccurrence`). The ideal history indexes a round by
the input's own occurrence (`occurrenceOf`: the counter of an encoding input, `0` otherwise).
The two agree when, at every honest index, every smaller occurrence at the same kind, fields
and round comes earlier in the honest indices (`OccurrencesSequential`): the encoding counters
of one address are tried in the order `0, 1, 2, …`. Under distinct indices
(`IndicesNodup`) the index itself is unused, so the first unused occurrence is the ideal one
(`nextOccurrence_take_idealHistory`).

* **The replay at a prefix of the ideal history** stops at the next ideal record: the queries
  before the first occurrence of the query holding it replay to their ideal answers (their
  records are in the prefix), and that query replays to the proposal of the record, when its
  cell is unvisited and its occurrence the first unused one (`roundReplay_eq_error`,
  `absorbReplay_eq_error`, `queryReplay_eq_error`, `compReplay_eq_error`).
* **The step of the path at a prefix** of the ideal history is the proposal of the next record
  (`honestStep_take_idealHistory`), and the coins answer it with the record's value
  (`coinAnswer_proposal_eq`), so the exploration runs through the ideal history
  (`explore_eq_take_idealHistory`) and stops there (`honestStep_idealHistory`).

The two structural conditions, distinct indices and sequential occurrences, are properties of
the honest calls under any answers (the signer computes every address with one payload, and its
counter search tries the counters in order); they are hypotheses here.

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

/-! ## Lists -/

section lists

/-- **A position of a flattened list** lies in the block of one element: the prefix up to it is
the blocks before that element and a prefix of its block. -/
theorem exists_take_flatMap_eq {α β : Type} (f : α → List β) :
    ∀ (l : List α) {i : ℕ} (hi : i < (l.flatMap f).length),
      ∃ j, ∃ hj : j < l.length, ∃ k, ∃ hk : k < (f l[j]).length,
        (l.flatMap f).take i = (l.take j).flatMap f ++ (f l[j]).take k ∧
          (l.flatMap f)[i] = (f l[j])[k]
  | [], i, hi => by simp at hi
  | a :: l, i, hi => by
    simp only [List.flatMap_cons] at hi ⊢
    by_cases hia : i < (f a).length
    · refine ⟨0, by simp, i, hia, ?_, ?_⟩
      · simp [List.take_append_of_le_length hia.le]
      · simp [List.getElem_append_left hia]
    · have hi' : i - (f a).length < (l.flatMap f).length := by
        rw [List.length_append] at hi
        omega
      obtain ⟨j, hj, k, hk, htake, hget⟩ := exists_take_flatMap_eq f l hi'
      refine ⟨j + 1, by simp; omega, k, by simpa using hk, ?_, ?_⟩
      · rw [List.take_append, List.take_of_length_le (by omega), htake, List.take_succ_cons,
          List.flatMap_cons, List.append_assoc]
        simp
      · rw [List.getElem_append_right (by omega)]
        simpa using hget

/-- An element of a list without repeats does not occur before its position. -/
theorem getElem_not_mem_take_of_nodup {α : Type} {l : List α} (hnodup : l.Nodup) {i : ℕ}
    (hi : i < l.length) : l[i] ∉ l.take i := by
  intro hmem
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 hmem
  rw [List.length_take] at hj
  rw [List.getElem_take] at hget
  have := (hnodup.getElem_inj_iff (hi := by omega) (hj := hi)).1 hget
  omega

/-- In a list without repeats, the position of an element following a prefix is the length of
the prefix, and the list up to it is the prefix. -/
theorem take_eq_of_prefix_of_nodup {α : Type} {l p : List α} {a : α} (hpre : p ++ [a] <+: l)
    (hnodup : l.Nodup) {j : ℕ} (hj : j < l.length) (hget : l[j] = a) : l.take j = p := by
  obtain ⟨r, rfl⟩ := hpre
  have hp : p.length < (p ++ [a] ++ r).length := by simp
  have hgetp : (p ++ [a] ++ r)[p.length] = a := by simp
  have := (hnodup.getElem_inj_iff (hi := hj) (hj := hp)).1 (hget.trans hgetp.symm)
  subst this
  simp

/-- A flattened list is at most `c` times as long as another when every block is. -/
theorem length_flatMap_le_mul {α β γ : Type} (f : α → List β) (g : α → List γ) (c : ℕ)
    (h : ∀ a, (f a).length ≤ c * (g a).length) :
    ∀ l : List α, (l.flatMap f).length ≤ c * (l.flatMap g).length
  | [] => by simp
  | a :: l => by
    simp only [List.flatMap_cons, List.length_append, Nat.mul_add]
    exact Nat.add_le_add (h a) (length_flatMap_le_mul f g c h l)

end lists

variable [Params]

/-! ## The coins answer an ideal record with its value -/

section answer

variable (π : Equiv.Perm SpongeState) (coins : Coins)

/-- A record found by the coins: its value is its encoding of the coin at its index. -/
def CoinRecord (record : Record CoinIndex SpongeKind.Cell SpongeKind.Val) : Prop :=
  record.value = record.2.1 (coins record.1.index)

theorem coinRecord_of_mem_idealRound (index : CoinSlot) (state : SpongeState) (block : RateBits) :
    ∀ record ∈ idealRound π coins index state block, CoinRecord coins record := by
  intro record h
  simp only [idealRound, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

theorem coinRecord_of_mem_idealAbsorb (input : HashInput) :
    ∀ (state : SpongeState) (round : ℕ) (blocks : List RateBits),
      ∀ record ∈ idealAbsorb π coins input state round blocks, CoinRecord coins record
  | _, _, [], record, h => by simp [idealAbsorb] at h
  | state, round, block :: rest, record, h => by
    rw [idealAbsorb] at h
    split_ifs at h with hround
    · rcases List.mem_append.1 h with h | h
      · exact coinRecord_of_mem_idealRound π coins _ _ _ record h
      · exact coinRecord_of_mem_idealAbsorb input _ _ rest record h
    · simp at h

theorem coinRecord_of_mem_idealHistory (seed : MasterSeed)
    {record : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    (h : record ∈ idealHistory π seed coins) : CoinRecord coins record := by
  obtain ⟨t, -, ht⟩ := List.mem_flatMap.1 h
  rw [idealRecords_eq_idealAbsorb] at ht
  exact coinRecord_of_mem_idealAbsorb π coins _ _ _ _ record ht

/-- **The coins answer the proposal of a record they found with its value.** -/
theorem coinAnswer_proposal_eq {record : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    (h : CoinRecord coins record) :
    record.proposal.record (coinAnswer coins record.proposal) = record := by
  show (⟨record.1, record.2.1, record.2.1 (coins record.1.index)⟩ :
    Record CoinIndex SpongeKind.Cell SpongeKind.Val) = record
  rw [← h]

end answer


/-! ## The replay at a history missing an ideal record -/

section replayError

variable (π : Equiv.Perm SpongeState) (coins : Coins) {history : CoinHistory}
  (hnodup : (History.cells history).Nodup)
include hnodup

/-- The occurrence of a record is the first unused one at its fields, round and kind. -/
def FirstUnused (history : CoinHistory)
    (record : Record CoinIndex SpongeKind.Cell SpongeKind.Val) : Prop :=
  nextOccurrence history record.1.2.1.1 record.1.2.1.2.1 record.1.1 = some record.1.2.1.2.2

/-- **The replay of a round at a history holding its first `k` ideal records but not the
cell of the next one** proposes that record, when its occurrence is the first unused one. -/
theorem roundReplay_eq_error (input : HashInput) {round : ℕ} (hround : round < maxRounds)
    (state : SpongeState) (block : RateBits) (k : ℕ)
    (hk : k < (idealRound π coins (coinIndexOf input round hround) state block).length)
    (hprev : ∀ k' (hk' : k' < k),
      (idealRound π coins (coinIndexOf input round hround) state block)[k'] ∈ history)
    (hcell : (idealRound π coins (coinIndexOf input round hround) state block)[k].1.cell ∉
      History.cells history)
    (hfirst : FirstUnused history
      (idealRound π coins (coinIndexOf input round hround) state block)[k]) :
    roundReplay π history (slotFields input) round state block =
      .error (some (idealRound π coins (coinIndexOf input round hround) state block)[k].proposal) := by
  have hlen : (idealRound π coins (coinIndexOf input round hround) state block).length = 3 := rfl
  have hnone := (History.lookup_eq_none_iff history _).2 hcell
  unfold FirstUnused at hfirst
  unfold roundReplay
  rw [dite_eq_left hround]
  set x := state.1 + block with hx
  set kin := coins ⟨.capacityKeyIn, coinIndexOf input round hround⟩ + -state.2 with hkin
  set y := π (x, state.2 + kin) with hy
  set kout := coins ⟨.capacityKeyOut, coinIndexOf input round hround⟩ + -y.2 with hkout
  rcases k with _ | _ | _ | k
  · have hn : History.lookup history ⟨.capacityKeyIn, x⟩ = none := hnone
    have hf : nextOccurrence history (slotFields input) ⟨round, hround⟩ .capacityKeyIn =
        some (occurrenceOf input) := hfirst
    rw [hn]
    simp only [propose, hf, Option.map_some]
    rfl
  · have h0 : History.lookup history ⟨.capacityKeyIn, x⟩ = some kin :=
      History.lookup_of_mem history hnodup (hprev 0 (by omega))
    have hn : History.lookup history ⟨.capacityKeyOut, y.1⟩ = none := hnone
    have hf : nextOccurrence history (slotFields input) ⟨round, hround⟩ .capacityKeyOut =
        some (occurrenceOf input) := hfirst
    rw [h0]
    simp only
    rw [hn]
    simp only [propose, hf, Option.map_some]
    rfl
  · have h0 : History.lookup history ⟨.capacityKeyIn, x⟩ = some kin :=
      History.lookup_of_mem history hnodup (hprev 0 (by omega))
    have h1 : History.lookup history ⟨.capacityKeyOut, y.1⟩ = some kout :=
      History.lookup_of_mem history hnodup (hprev 1 (by omega))
    have hn : History.lookup history ⟨.rateKey, y.2 + kout⟩ = none := hnone
    have hf : nextOccurrence history (slotFields input) ⟨round, hround⟩ .rateKey =
        some (occurrenceOf input) := hfirst
    rw [h0]
    simp only
    rw [h1]
    simp only
    rw [hn]
    simp only [propose, hf, Option.map_some]
    rfl
  · exact absurd hk (by rw [hlen]; omega)

/-- The round lemma with the position given by a split of the round's records. -/
theorem roundReplay_eq_error' (input : HashInput) {round : ℕ} (hround : round < maxRounds)
    (state : SpongeState) (block : RateBits)
    {pre post : List (Record CoinIndex SpongeKind.Cell SpongeKind.Val)}
    {record : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    (hsplit : idealRound π coins (coinIndexOf input round hround) state block =
      pre ++ record :: post)
    (hpre : ∀ r ∈ pre, r ∈ history) (hcell : record.1.cell ∉ History.cells history)
    (hfirst : FirstUnused history record) :
    roundReplay π history (slotFields input) round state block = .error (some record.proposal) := by
  obtain ⟨hk, hget⟩ : ∃ hk : pre.length <
      (idealRound π coins (coinIndexOf input round hround) state block).length,
      (idealRound π coins (coinIndexOf input round hround) state block)[pre.length] = record := by
    rw [hsplit]
    exact ⟨by simp, by simp⟩
  have hprev : ∀ k' (hk' : k' < pre.length),
      (idealRound π coins (coinIndexOf input round hround) state block)[k']'(by omega) ∈ history := by
    intro k' hk'
    have : ∃ h : k' < (idealRound π coins (coinIndexOf input round hround) state block).length,
        (idealRound π coins (coinIndexOf input round hround) state block)[k'] = pre[k'] := by
      rw [hsplit]
      exact ⟨by simp; omega, List.getElem_append_left hk'⟩
    obtain ⟨_, h⟩ := this
    rw [h]
    exact hpre _ (List.getElem_mem _)
  have := roundReplay_eq_error π coins hnodup input hround state block pre.length hk hprev
    (by rw [hget]; exact hcell) (by rw [hget]; exact hfirst)
  rw [this, hget]

/-- **The replay of an absorption at a history holding the ideal records before one record but
not the cell of that record** proposes it, when its occurrence is the first unused one. -/
theorem absorbReplay_eq_error (input : HashInput) :
    ∀ (state : SpongeState) (round : ℕ) (blocks : List RateBits)
      (pre post : List (Record CoinIndex SpongeKind.Cell SpongeKind.Val))
      (record : Record CoinIndex SpongeKind.Cell SpongeKind.Val),
      round + blocks.length ≤ maxRounds →
      idealAbsorb π coins input state round blocks = pre ++ record :: post →
      (∀ r ∈ pre, r ∈ history) → record.1.cell ∉ History.cells history →
      FirstUnused history record →
      absorbReplay π history (slotFields input) state round blocks = .error (some record.proposal)
  | _, _, [], pre, post, record, _, hsplit, _, _, _ => by simp [idealAbsorb] at hsplit
  | state, round, block :: rest, pre, post, record, hle, hsplit, hpre, hcell, hfirst => by
    have hround : round < maxRounds := by
      rw [List.length_cons] at hle
      omega
    rw [idealAbsorb, dite_eq_left hround] at hsplit
    rcases List.append_eq_append_iff.1 hsplit with ⟨a', hpre', hrest⟩ | ⟨c', hround', hrest⟩
    · -- the round's records all lie before the record
      have hok := roundReplay_of_idealRound π coins hnodup (coinIndexOf input round hround)
        (slotFields input) hround state block fun r hr ↦
          hpre r (by rw [hpre']; exact List.mem_append_left _ hr)
      have herr := absorbReplay_eq_error input
        (idealStateAfter coins (coinIndexOf input round hround)) (round + 1) rest a' post record
        (by rw [List.length_cons] at hle; omega) hrest
        (fun r hr ↦ hpre r (by rw [hpre']; exact List.mem_append_right _ hr)) hcell hfirst
      simp only [absorbReplay, hok, Except.ok_bind', herr]
      rfl
    · rcases c' with _ | ⟨r, c''⟩
      · -- the round's records are exactly the ones before the record
        rw [List.append_nil] at hround'
        have hok := roundReplay_of_idealRound π coins hnodup (coinIndexOf input round hround)
          (slotFields input) hround state block fun r hr ↦ hpre r (by rw [← hround']; exact hr)
        have herr := absorbReplay_eq_error input
          (idealStateAfter coins (coinIndexOf input round hround)) (round + 1) rest [] post record
          (by rw [List.length_cons] at hle; omega) (by rw [List.nil_append] at hrest; exact hrest.symm)
          (fun _ h ↦ absurd h List.not_mem_nil) hcell hfirst
        simp only [absorbReplay, hok, Except.ok_bind', herr]
        rfl
      · -- the record is one of the round's
        rw [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, -⟩ := hrest
        have herr := roundReplay_eq_error' π coins hnodup input hround state block hround' hpre
          hcell hfirst
        simp only [absorbReplay, herr]
        rfl

/-- **The replay of a query at a history holding its ideal records before one record but not
the cell of that record** proposes it, when its occurrence is the first unused one. -/
theorem queryReplay_eq_error (t : SchemeHashSpec.Domain) (hrounds : idealRoundCount t ≤ maxRounds)
    {pre post : List (Record CoinIndex SpongeKind.Cell SpongeKind.Val)}
    {record : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    (hsplit : idealRecords π coins t = pre ++ record :: post) (hpre : ∀ r ∈ pre, r ∈ history)
    (hcell : record.1.cell ∉ History.cells history) (hfirst : FirstUnused history record) :
    queryReplay π history t = .error (some record.proposal) := by
  rw [idealRecords_eq_idealAbsorb] at hsplit
  have hle : 0 + (blocksOf t).length ≤ maxRounds := by rw [length_blocksOf]; omega
  have herr := absorbReplay_eq_error π coins hnodup (inputOf' t) 0 0 (blocksOf t) pre post record
    hle hsplit hpre hcell hfirst
  cases t with
  | inl input =>
    simp only [queryReplay]
    rw [show blocks padFirst input = blocksOf (.inl input) from rfl,
      show slotFields input = slotFields (inputOf' (.inl input)) from rfl, herr]
    rfl
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    simp only [queryReplay]
    rw [show blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0 =
        blocksOf (.inr (input, read)) from rfl,
      show slotFields input = slotFields (inputOf' (.inr (input, read))) from rfl, herr]
    rfl

/-- **The replay of a computation stops at a missing ideal record**: when the queries before
the first occurrence of a query `t` have their ideal records in the history, and the history
holds the ideal records of `t` before one record but not that record's cell, the replay
proposes that record, when its occurrence is the first unused one. -/
theorem compReplay_eq_error {α : Type} (t : SchemeHashSpec.Domain)
    (hrounds : idealRoundCount t ≤ maxRounds)
    {pre' post' : List (Record CoinIndex SpongeKind.Cell SpongeKind.Val)}
    {record : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    (hsplit : idealRecords π coins t = pre' ++ record :: post') (hpre' : ∀ r ∈ pre', r ∈ history)
    (hcell : record.1.cell ∉ History.cells history) (hfirst : FirstUnused history record) :
    ∀ (computation : OracleComp SchemeHashSpec α) (pre post : List SchemeHashSpec.Domain),
      queries (coinHashes coins) computation = pre ++ t :: post →
      (∀ t' ∈ pre, idealRoundCount t' ≤ maxRounds ∧
        ∀ r ∈ idealRecords π coins t', r ∈ history) →
      compReplay π history computation = .error (some record.proposal) := by
  intro computation
  induction computation using OracleComp.inductionOn with
  | pure value =>
    intro pre post hq _
    rw [queries_pure] at hq
    simp at hq
  | query_bind t₀ next ih =>
    intro pre post hq hpre
    rw [queries_query_bind] at hq
    rw [compReplay_query_bind]
    rcases pre with _ | ⟨t₁, pre⟩
    · rw [List.nil_append, List.cons.injEq] at hq
      obtain ⟨rfl, -⟩ := hq
      rw [queryReplay_eq_error π coins hnodup t₀ hrounds hsplit hpre' hcell hfirst]
      rfl
    · rw [List.cons_append, List.cons.injEq] at hq
      obtain ⟨rfl, hq⟩ := hq
      have h₀ := hpre t₀ List.mem_cons_self
      rw [queryReplay_of_idealRecords π coins hnodup t₀ h₀.1 h₀.2, Except.ok_bind']
      exact ih _ pre post hq fun t' ht' ↦ hpre t' (List.mem_cons_of_mem _ ht')

end replayError

/-! ## Sequential occurrences -/

/-- **Sequential occurrences**: at every honest index, every smaller occurrence at the same
kind, address fields and round is an earlier honest index. Only the encoding inputs have a
nonzero occurrence, their counter; the condition says that the counters of one address are
tried in the order `0, 1, 2, …`. -/
def OccurrencesSequential (seed : MasterSeed) (coins : Coins) : Prop :=
  ∀ i (hi : i < (honestIndices seed coins).length) (o : Fin maxVisits),
    o < ((honestIndices seed coins)[i]).2.2.2 →
      (⟨((honestIndices seed coins)[i]).1, (((honestIndices seed coins)[i]).2.1,
        ((honestIndices seed coins)[i]).2.2.1, o)⟩ : CoinName) ∈
        (honestIndices seed coins).take i

/-! ## The path of the honest calls runs through the ideal history -/

section path

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

theorem indices_take_idealHistory (i : ℕ) :
    History.indices ((idealHistory π seed coins).take i) = (honestIndices seed coins).take i := by
  have h := indices_idealHistory_eq π seed coins
  unfold History.indices at h ⊢
  rw [List.map_take, h]

theorem cells_take_idealHistory (i : ℕ) :
    History.cells ((idealHistory π seed coins).take i) =
      (History.cells (idealHistory π seed coins)).take i := by
  unfold History.cells
  rw [List.map_take]

theorem length_honestIndices :
    (honestIndices seed coins).length = (idealHistory π seed coins).length := by
  rw [← indices_idealHistory_eq π seed coins]
  simp [History.indices]

theorem getElem_honestIndices {i : ℕ} (hi : i < (idealHistory π seed coins).length) :
    (honestIndices seed coins)[i]'(by rw [length_honestIndices π]; exact hi) =
      (idealHistory π seed coins)[i].1.index := by
  have h := indices_idealHistory_eq π seed coins
  rw [List.getElem_of_eq h.symm]
  simp [History.indices]

/-- **The occurrence of the next ideal record is the first unused one** at a prefix of the
ideal history, under distinct indices and sequential occurrences. -/
theorem firstUnused_take_idealHistory (hind : IndicesNodup seed coins)
    (hocc : OccurrencesSequential seed coins) {i : ℕ}
    (hi : i < (idealHistory π seed coins).length) :
    FirstUnused ((idealHistory π seed coins).take i) (idealHistory π seed coins)[i] := by
  have hi' : i < (honestIndices seed coins).length := by rw [length_honestIndices π]; exact hi
  have hget := getElem_honestIndices π seed coins hi
  have hO : (⟨(idealHistory π seed coins)[i].1.1, ((idealHistory π seed coins)[i].1.2.1.1,
      (idealHistory π seed coins)[i].1.2.1.2.1, (idealHistory π seed coins)[i].1.2.1.2.2)⟩ :
      CoinName) ∉ History.indices ((idealHistory π seed coins).take i) := by
    rw [indices_take_idealHistory]
    have := getElem_not_mem_take_of_nodup hind hi'
    rw [hget] at this
    exact this
  have hp : ∃ o : Fin maxVisits, (⟨(idealHistory π seed coins)[i].1.1,
      ((idealHistory π seed coins)[i].1.2.1.1, (idealHistory π seed coins)[i].1.2.1.2.1, o)⟩ :
      CoinName) ∉ History.indices ((idealHistory π seed coins).take i) := ⟨_, hO⟩
  unfold FirstUnused nextOccurrence
  rw [dite_eq_left hp, Option.some.injEq, Fin.find_eq_iff]
  refine ⟨hO, fun o ho hnot ↦ hnot ?_⟩
  rw [indices_take_idealHistory]
  have := hocc i hi' o (by rw [hget]; exact ho)
  rw [hget] at this
  exact this

/-- **The step of the path at a prefix of the ideal history** proposes the next ideal record,
when the cells of the ideal history are distinct, the indices distinct and the occurrences
sequential. -/
theorem honestStep_take_idealHistory (hcells : (History.cells (idealHistory π seed coins)).Nodup)
    (hind : IndicesNodup seed coins) (hocc : OccurrencesSequential seed coins) {i : ℕ}
    (hi : i < (idealHistory π seed coins).length) :
    honestStep π seed ((idealHistory π seed coins).take i) =
      some (idealHistory π seed coins)[i].proposal := by
  obtain ⟨j, hj, k, hk, htake, hgetrec⟩ :=
    exists_take_flatMap_eq (idealRecords π coins) (honestQueries seed coins) (i := i) hi
  set t := (honestQueries seed coins)[j] with ht_def
  set Q := queries (coinHashes coins) (honestCallsOf seed) with hQ_def
  have ht : t ∈ Q := mem_honestQueries.1 (List.getElem_mem _)
  obtain ⟨m, hm, hQm, hnot⟩ := exists_first_getElem ht
  -- the queries before the first occurrence of `t` are among the honest queries before it
  have hsplitQ : Q = Q.take m ++ t :: Q.drop (m + 1) := by
    conv_lhs => rw [← List.take_append_drop m Q, List.drop_eq_getElem_cons hm, hQm]
  have hpref : firstOccurrences (Q.take m) ++ [t] <+: honestQueries seed coins := by
    have h := firstOccurrences_take_prefix Q (m + 1)
    rw [List.take_succ_eq_append_getElem hm, hQm,
      firstOccurrences_append_singleton_of_not_mem hnot] at h
    rw [honestQueries]
    exact h
  have hqtake : (honestQueries seed coins).take j = firstOccurrences (Q.take m) :=
    take_eq_of_prefix_of_nodup hpref (nodup_honestQueries seed coins) hj rfl
  -- the history
  set history := (idealHistory π seed coins).take i with hhistory
  have hnodup : (History.cells history).Nodup := by
    rw [hhistory, cells_take_idealHistory]
    exact hcells.sublist (List.take_sublist _ _)
  have hmem_of : ∀ r ∈ ((honestQueries seed coins).take j).flatMap (idealRecords π coins),
      r ∈ history := by
    intro r hr
    have : history = ((honestQueries seed coins).take j).flatMap (idealRecords π coins) ++
        (idealRecords π coins t).take k := htake
    rw [this]
    exact List.mem_append_left _ hr
  have hpreQ : ∀ t' ∈ Q.take m, idealRoundCount t' ≤ maxRounds ∧
      ∀ r ∈ idealRecords π coins t', r ∈ history := by
    intro t' ht'
    refine ⟨idealRoundCount_le_maxRounds π seed coins
      (List.mem_of_mem_take ht'), fun r hr ↦ hmem_of r ?_⟩
    rw [hqtake]
    exact List.mem_flatMap.2 ⟨t', mem_firstOccurrences.2 ht', hr⟩
  -- the record
  have hsplit : idealRecords π coins t = (idealRecords π coins t).take k ++
      (idealHistory π seed coins)[i] :: (idealRecords π coins t).drop (k + 1) := by
    have hgetrec' : (idealHistory π seed coins)[i] = (idealRecords π coins t)[k] := hgetrec
    rw [hgetrec']
    conv_lhs => rw [← List.take_append_drop k (idealRecords π coins t),
      List.drop_eq_getElem_cons hk]
  have hpre' : ∀ r ∈ (idealRecords π coins t).take k, r ∈ history := by
    intro r hr
    have : history = ((honestQueries seed coins).take j).flatMap (idealRecords π coins) ++
        (idealRecords π coins t).take k := htake
    rw [this]
    exact List.mem_append_right _ hr
  have hcell : (idealHistory π seed coins)[i].1.cell ∉ History.cells history := by
    rw [hhistory, cells_take_idealHistory]
    have := getElem_not_mem_take_of_nodup hcells (i := i) (by simpa [History.cells] using hi)
    simpa [History.cells] using this
  have hfirst := firstUnused_take_idealHistory π seed coins hind hocc hi
  have herr := compReplay_eq_error π coins hnodup t
    (idealRoundCount_le_maxRounds π seed coins ht) hsplit hpre' hcell hfirst
    (honestCallsOf seed) (Q.take m) (Q.drop (m + 1)) hsplitQ hpreQ
  unfold honestStep
  rw [herr]

/-- **The path at the whole ideal history stops**, when its cells are distinct. -/
theorem honestStep_idealHistory (hcells : (History.cells (idealHistory π seed coins)).Nodup) :
    honestStep π seed (idealHistory π seed coins) = none := by
  unfold honestStep
  rw [compReplay_idealHistory π seed coins hcells fun t ht ↦
    idealRoundCount_le_maxRounds π seed coins ht]

/-- **The exploration runs through the ideal history**: after `t` steps it is the first `t`
ideal records. -/
theorem explore_eq_take_idealHistory (hcells : (History.cells (idealHistory π seed coins)).Nodup)
    (hind : IndicesNodup seed coins) (hocc : OccurrencesSequential seed coins) :
    ∀ t ≤ (idealHistory π seed coins).length,
      (honestRule π seed).explore (coinAnswer coins) t = (idealHistory π seed coins).take t
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := explore_eq_take_idealHistory hcells hind hocc t (by omega)
    have hstep : (honestRule π seed).step ((honestRule π seed).explore (coinAnswer coins) t) =
        some (idealHistory π seed coins)[t].proposal := by
      rw [ih]
      exact honestStep_take_idealHistory π seed coins hcells hind hocc (by omega)
    rw [(honestRule π seed).explore_succ_of_some hstep, ih,
      coinAnswer_proposal_eq coins
        (coinRecord_of_mem_idealHistory π coins seed (List.getElem_mem _)),
      List.take_succ_eq_append_getElem (by omega)]

theorem length_absorbIndices_le (input : HashInput) :
    ∀ (round : ℕ) (blocks : List RateBits),
      (absorbIndices input round blocks).length ≤ 3 * blocks.length
  | _, [] => by simp [absorbIndices]
  | round, block :: rest => by
    simp only [absorbIndices]
    split_ifs
    · simp only [List.length_append, roundIndices, List.length_cons, List.length_nil,
        Nat.mul_add]
      have := length_absorbIndices_le input (round + 1) rest
      omega
    · simp

/-- **The ideal history is shorter than the visits of the path.** -/
theorem length_idealHistory_lt_maxVisits :
    (idealHistory π seed coins).length < maxVisits := by
  rw [← length_honestIndices π]
  have h := length_flatMap_le_mul queryIndices
    (fun t ↦ (List.range (idealRoundCount t)).map fun r ↦ (t, r)) 3
    (fun t ↦ by
      rw [List.length_map, List.length_range, queryIndices, ← length_blocksOf]
      exact length_absorbIndices_le _ 0 _) (honestQueries seed coins)
  have hq := length_queryRounds_le seed coins
  rw [queryRounds] at hq
  rw [honestIndices]
  unfold maxVisits
  omega

/-- **Distinct cells, distinct indices and sequential occurrences give clean coins**: the path
of the honest calls under the coins is the ideal history. -/
theorem clean_of_cellsNodup (hcells : (History.cells (idealHistory π seed coins)).Nodup)
    (hind : IndicesNodup seed coins) (hocc : OccurrencesSequential seed coins) :
    Clean π seed coins := by
  have hlen := length_idealHistory_lt_maxVisits π seed coins
  have hrest : ∀ s, (honestRule π seed).explore (coinAnswer coins)
      ((idealHistory π seed coins).length + s) = idealHistory π seed coins := by
    intro s
    induction s with
    | zero =>
      rw [Nat.add_zero, explore_eq_take_idealHistory π seed coins hcells hind hocc _ le_rfl,
        List.take_length]
    | succ s ih =>
      rw [← Nat.add_assoc, (honestRule π seed).explore_succ_of_none (by
        rw [ih]
        exact honestStep_idealHistory π seed coins hcells), ih]
  have := hrest (maxVisits - (idealHistory π seed coins).length)
  rw [Nat.add_sub_cancel' hlen.le] at this
  exact this

end path

end leanSphincs.Quantum

end
