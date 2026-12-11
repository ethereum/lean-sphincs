module

public import Quantum.CoinConsistency

@[expose] public section

/-!
# The ideal answers of the honest calls from the coins

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. The lazy replay of the
honest calls (`Quantum/CoinReplay.lean`) reads a cell it meets again off its history, so the
value of an honest call is a function of the coins through the whole history. The **ideal
answers** read every call off the coins at its own indices and nothing else: the index of a
round of a query is the query's address fields, the round and the occurrence of the input
(`coinIndexOf`, with `occurrenceOf` the counter of an encoding input, `0` otherwise), the state
after a round is the rate coin and the capacity coin leaving it (`idealStateAfter`), and a query
is read off the states of its rounds (`coinHashes`). The **ideal history** records, for every
honest query under the ideal answers in order, the three cells of each of its rounds with the
encodings of the replay (`idealRound`, `idealAbsorb`, `idealRecords`, `idealHistory`); the
coins are **clean** when the path of the honest calls under them is the ideal history (`Clean`).

* **The replay at a history holding the ideal records** of a round, an absorption, a query, a
  computation returns the ideal answer when the history's cells are distinct
  (`roundReplay_of_idealRound`, `absorbReplay_of_idealAbsorb`, `queryReplay_of_idealRecords`,
  `compReplay_of_idealRecords`): every cell the replay looks up is a cell of an ideal record,
  whose value the history returns.
* **The replay at the ideal history** of the honest calls returns, and every honest query
  under the ideal answers replays to its ideal answer (`queryReplay_idealHistory`,
  `compReplay_idealHistory`), when the ideal history's cells are distinct and the rounds of the
  honest queries are within the bound.

**Status.** Definitions and the correspondence; no security theorem is proved here. That clean
coins make the hardwired data of the coins' table the ideal data comes next.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst shakePadFirst)

namespace leanSphincs.Quantum

variable [Params]

/-! ## The ideal answers -/

/-- **The occurrence of an input's coins**: the counter of an encoding input (type `7`, the four
bytes after `P ‖ ADRS ‖ M`, `2 n + 22 = 58` bytes into the input), `0` for any other input. -/
def occurrenceOf (input : HashInput) : Fin maxVisits :=
  if (slotFields input).type = 7 then
    ⟨(ofBytesBE 4 ((input.drop (2 * hashBytes + 22)).take 4)).toNat % maxVisits,
      Nat.mod_lt _ (by unfold maxVisits; omega)⟩
  else ⟨0, by unfold maxVisits; omega⟩

/-- The index of the coins of a round of an input's query. -/
def coinIndexOf (input : HashInput) (round : ℕ) (hround : round < maxRounds) : CoinSlot :=
  (slotFields input, ⟨round, hround⟩, occurrenceOf input)

/-- **The ideal state after a round**: the rate coin and the capacity coin leaving it. -/
def idealStateAfter (coins : Coins) (index : CoinSlot) : SpongeState :=
  (coins ⟨.rateKey, index⟩, coins ⟨.capacityKeyOut, index⟩)

/-- The ideal state after the round `round` of an input's query, the zero state beyond the
bound on the rounds. -/
def idealState (coins : Coins) (input : HashInput) (round : ℕ) : SpongeState :=
  if h : round < maxRounds then idealStateAfter coins (coinIndexOf input round h) else 0

/-- The ideal states after each of `count` rounds from the round `round`. -/
def idealStatesFrom (coins : Coins) (input : HashInput) (round count : ℕ) : List SpongeState :=
  (List.range count).map fun i ↦ idealState coins input (round + i)

/-- The ideal states after each of the first `count` rounds of an input's query. -/
def idealStates (coins : Coins) (input : HashInput) (count : ℕ) : List SpongeState :=
  idealStatesFrom coins input 0 count

theorem idealStatesFrom_zero (coins : Coins) (input : HashInput) (round : ℕ) :
    idealStatesFrom coins input round 0 = [] :=
  rfl

theorem idealStatesFrom_succ (coins : Coins) (input : HashInput) (round count : ℕ) :
    idealStatesFrom coins input round (count + 1) =
      idealState coins input round :: idealStatesFrom coins input (round + 1) count := by
  unfold idealStatesFrom
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  refine congrArg _ (List.map_congr_left fun i _ ↦ ?_)
  show idealState coins input (round + (i + 1)) = idealState coins input (round + 1 + i)
  rw [Nat.add_right_comm, Nat.add_assoc]

/-- **The ideal answers**: Keccak-256 read off the ideal state after the last round of its
input, SHAKE256 squeezed from the ideal states of the rounds of its read, as the replay reads
them (`queryReplay`). -/
def coinHashes (coins : Coins) : QueryImpl SchemeHashSpec Id
  | .inl input =>
    pure (rateOutput hashOutputBits (by decide)
      ((idealStates coins input (blocks padFirst input).length).getLastD 0).1)
  | .inr (input, read) =>
    pure (squeezeStates
      (idealStates coins input ((blocks shakePadFirst input).length + (read.blocks - 1)))
      (blocks shakePadFirst input).length read.bytes)

/-- The rounds of a query: the blocks of its input, and of its read. -/
def idealRoundCount : SchemeHashSpec.Domain → ℕ
  | .inl input => (blocks padFirst input).length
  | .inr (input, read) => (blocks shakePadFirst input).length + (read.blocks - 1)

/-! ## The ideal records -/

/-- **The ideal records of a round** from a state and a block at an index: the three cells of
the round of the replay with the coins at the index, with the encodings of the replay
(`roundReplay`): the capacity key in at the rate entering, the capacity key out at the rate the
inner permutation leaves, the rate key at the capacity reached. -/
def idealRound (π : Equiv.Perm SpongeState) (coins : Coins) (index : CoinSlot)
    (state : SpongeState) (block : RateBits) :
    List (Record CoinIndex SpongeKind.Cell SpongeKind.Val) :=
  [⟨⟨.capacityKeyIn, (index, state.1 + block)⟩, Equiv.addRight (-state.2),
      coins ⟨.capacityKeyIn, index⟩ + -state.2⟩,
    ⟨⟨.capacityKeyOut, (index,
        (π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1)⟩,
      Equiv.addRight
        (-(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2),
      coins ⟨.capacityKeyOut, index⟩ +
        -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2⟩,
    ⟨⟨.rateKey, (index,
        (π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2 +
          (coins ⟨.capacityKeyOut, index⟩ +
            -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2))⟩,
      Equiv.addRight
        (-(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1),
      coins ⟨.rateKey, index⟩ +
        -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1⟩]

/-- The ideal records of an absorption from a state and a round number. -/
def idealAbsorb (π : Equiv.Perm SpongeState) (coins : Coins) (input : HashInput) :
    SpongeState → ℕ → List RateBits → List (Record CoinIndex SpongeKind.Cell SpongeKind.Val)
  | _, _, [] => []
  | state, round, block :: rest =>
    if h : round < maxRounds then
      idealRound π coins (coinIndexOf input round h) state block ++
        idealAbsorb π coins input (idealStateAfter coins (coinIndexOf input round h)) (round + 1)
          rest
    else []

/-- The ideal records of a query: the records of its rounds from the zero state. -/
def idealRecords (π : Equiv.Perm SpongeState) (coins : Coins) :
    SchemeHashSpec.Domain → List (Record CoinIndex SpongeKind.Cell SpongeKind.Val)
  | .inl input => idealAbsorb π coins input 0 0 (blocks padFirst input)
  | .inr (input, read) =>
    idealAbsorb π coins input 0 0 (blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0)

/-- **The ideal history**: the records of every honest query under the ideal answers, in
order. -/
noncomputable def idealHistory (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) :
    CoinHistory :=
  (queries (coinHashes coins) (honestCallsOf seed)).flatMap (idealRecords π coins)

/-- **Clean coins**: the path of the honest calls under the coins is the ideal history. -/
def Clean (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins) : Prop :=
  (honestRule π seed).explore (coinAnswer coins) maxVisits = idealHistory π seed coins

/-! ## The replay at a history holding the ideal records -/

section replay

variable (π : Equiv.Perm SpongeState) (coins : Coins) {history : CoinHistory}
  (hnodup : (History.cells history).Nodup)
include hnodup

/-- **The replay of a round at a history holding its ideal records** returns the ideal state
after it. -/
theorem roundReplay_of_idealRound (index : CoinSlot) (fields : TweakFields) {round : ℕ}
    (hround : round < maxRounds) (state : SpongeState) (block : RateBits)
    (hmem : ∀ record ∈ idealRound π coins index state block, record ∈ history) :
    roundReplay π history fields round state block = .ok (idealStateAfter coins index) := by
  have h₁ : History.lookup history ⟨.capacityKeyIn, state.1 + block⟩ =
      some (coins ⟨.capacityKeyIn, index⟩ + -state.2) :=
    History.lookup_of_mem history hnodup
      (hmem _ (by unfold idealRound; exact List.mem_cons_self ..))
  have h₂ : History.lookup history ⟨.capacityKeyOut,
      (π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1⟩ =
      some (coins ⟨.capacityKeyOut, index⟩ +
        -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2) :=
    History.lookup_of_mem history hnodup
      (hmem _ (by unfold idealRound; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have h₃ : History.lookup history ⟨.rateKey,
      (π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2 +
        (coins ⟨.capacityKeyOut, index⟩ +
          -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).2)⟩ =
      some (coins ⟨.rateKey, index⟩ +
        -(π (state.1 + block, state.2 + (coins ⟨.capacityKeyIn, index⟩ + -state.2))).1) :=
    History.lookup_of_mem history hnodup
      (hmem _ (by
        unfold idealRound
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  unfold roundReplay
  rw [dite_eq_left hround, h₁]
  dsimp only
  rw [h₂]
  dsimp only
  rw [h₃]
  dsimp only
  unfold idealStateAfter
  congr 1
  ext1 <;> simp only <;> abel

/-- **The replay of an absorption at a history holding its ideal records** returns the ideal
states of its rounds. -/
theorem absorbReplay_of_idealAbsorb (input : HashInput) :
    ∀ (state : SpongeState) (round : ℕ) (blocks : List RateBits),
      round + blocks.length ≤ maxRounds →
      (∀ record ∈ idealAbsorb π coins input state round blocks, record ∈ history) →
      absorbReplay π history (slotFields input) state round blocks =
        .ok (idealStatesFrom coins input round blocks.length)
  | _, _, [], _, _ => rfl
  | state, round, block :: rest, hle, hmem => by
    have hround : round < maxRounds := by
      rw [List.length_cons] at hle
      omega
    rw [idealAbsorb, dite_eq_left hround] at hmem
    have hok := roundReplay_of_idealRound π coins hnodup (coinIndexOf input round hround)
      (slotFields input) hround state block fun record h ↦
        hmem record (List.mem_append_left _ h)
    have hrest := absorbReplay_of_idealAbsorb input
      (idealStateAfter coins (coinIndexOf input round hround)) (round + 1) rest
      (by rw [List.length_cons] at hle; omega) fun record h ↦
        hmem record (List.mem_append_right _ h)
    simp only [absorbReplay, hok, Except.ok_bind', hrest, List.length_cons,
      idealStatesFrom_succ]
    rw [idealState, dite_eq_left hround]
    rfl

/-- **The replay of a query at a history holding its ideal records** returns its ideal
answer. -/
theorem queryReplay_of_idealRecords (t : SchemeHashSpec.Domain)
    (hrounds : idealRoundCount t ≤ maxRounds)
    (hmem : ∀ record ∈ idealRecords π coins t, record ∈ history) :
    queryReplay π history t = .ok (coinHashes coins t).run := by
  cases t with
  | inl input =>
    have h := absorbReplay_of_idealAbsorb π coins hnodup input 0 0 (blocks padFirst input)
      (by rw [Nat.zero_add]; exact hrounds) hmem
    simp only [queryReplay, h, Except.ok_bind']
    rfl
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    have h := absorbReplay_of_idealAbsorb π coins hnodup input 0 0
      (blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0)
      (by rw [Nat.zero_add, List.length_append, List.length_replicate]; exact hrounds) hmem
    simp only [queryReplay, h, Except.ok_bind', List.length_append, List.length_replicate]
    rfl

/-- **The replay of a computation at a history holding the ideal records of its queries**
under the ideal answers returns the computation's value under the ideal answers. -/
theorem compReplay_of_idealRecords {α : Type} (computation : OracleComp SchemeHashSpec α)
    (h : ∀ t ∈ queries (coinHashes coins) computation,
      idealRoundCount t ≤ maxRounds ∧ ∀ record ∈ idealRecords π coins t, record ∈ history) :
    compReplay π history computation = .ok (simulateQ (coinHashes coins) computation).run := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
    rw [compReplay_pure, simulateQ_pure]
    rfl
  | query_bind t next ih =>
    rw [queries_query_bind] at h
    rw [compReplay_query_bind,
      queryReplay_of_idealRecords π coins hnodup t (h t List.mem_cons_self).1
        (h t List.mem_cons_self).2, Except.ok_bind', simulateQ_bind, simulateQ_spec_query]
    exact ih _ fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')

end replay

/-! ## The replay at the ideal history -/

section ideal

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
  (hnodup : (History.cells (idealHistory π seed coins)).Nodup)
  (hrounds : ∀ t ∈ queries (coinHashes coins) (honestCallsOf seed), idealRoundCount t ≤ maxRounds)
include hnodup hrounds

/-- The ideal records of an honest query under the ideal answers are in the ideal history. -/
theorem mem_idealHistory_of_mem_idealRecords {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed))
    {record : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    (h : record ∈ idealRecords π coins t) : record ∈ idealHistory π seed coins :=
  List.mem_flatMap.2 ⟨t, ht, h⟩

/-- **Every honest query under the ideal answers replays at the ideal history to its ideal
answer.** -/
theorem queryReplay_idealHistory {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (coinHashes coins) (honestCallsOf seed)) :
    queryReplay π (idealHistory π seed coins) t = .ok (coinHashes coins t).run :=
  queryReplay_of_idealRecords π coins hnodup t (hrounds t ht) fun _ h ↦
    mem_idealHistory_of_mem_idealRecords π seed coins hnodup hrounds ht h

/-- **The replay of the honest calls at the ideal history returns.** -/
theorem compReplay_idealHistory :
    compReplay π (idealHistory π seed coins) (honestCallsOf seed) = .ok () :=
  compReplay_of_idealRecords π coins hnodup (honestCallsOf seed) fun t ht ↦
    ⟨hrounds t ht, fun _ h ↦ mem_idealHistory_of_mem_idealRecords π seed coins hnodup hrounds ht h⟩

end ideal

end leanSphincs.Quantum

end
