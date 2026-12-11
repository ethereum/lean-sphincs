module

public import Quantum.PathExchange
public import Quantum.SignerRounds
public import Quantum.KeccakSlots
public import Quantum.CellOperators

@[expose] public section

/-!
# The lazy replay of the honest calls with coins

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. The coins of the honest
table are the components of the sponge state at every round of the honest calls (key generation
and the message-independent calls of the signer, `honestCallsOf`): the capacity entering the
inner permutation, the capacity leaving the second key round and the rate leaving the round,
one coin per round and kind of cell. This file instantiates the generic exchange of
`Quantum/PathExchange.lean` with the path of the honest calls.

* **Kinds, cells, coins** (`SpongeKind`, `SpongeKind.Cell`, `SpongeKind.Val`, `CoinIndex`,
  `Coins`): the three kinds of cells of the decomposed permutation, their cells and values; the
  index of a coin is the address fields of its query (`slotFields`, the 22 bytes after the
  parameter of the query's input), the round within the query and an occurrence number (the
  first unused, so that no index repeats whatever the history); `keysEquiv`, the keys as a
  table of the generic exchange.
* **The replay** (`roundReplay`, `absorbReplay`, `queryReplay`, `compReplay`): the honest calls
  run with the values of a history: a round whose three cells the history visited is computed
  from the recorded values, the first cell it did not visit is proposed, with the encoding of
  its coin (the coin minus the component of the state so far); a query's answer is read off the
  states of its rounds (`squeezeStates`).
* **The path of the honest calls** (`honestStep`, `honestRule`): the next proposal of the replay
  of `honestCallsOf seed` under the inner permutation; it is fresh and its index unused
  (`proposed_of_compReplay`).
* **The exchange of a decomposed table with coins** (`coinExchange`): the generic exchange along
  the path of the honest calls, at the table's inner permutation and seed.

**Status.** Definitions and the bijection; no security theorem is proved here. That the replay
under the table's own values is the honest computation, and the coin game, come next.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

namespace leanSphincs.Quantum

/-! ## Kinds, cells, coins -/

/-- **The three kinds of cells** of the decomposed permutation, in the order of
`SpongeDatabaseRegister`. -/
inductive SpongeKind where
  | capacityKeyIn
  | capacityKeyOut
  | rateKey
deriving DecidableEq

instance : Fintype SpongeKind :=
  ⟨{.capacityKeyIn, .capacityKeyOut, .rateKey}, fun kind ↦ by cases kind <;> simp⟩

/-- The cells of a kind: the rate blocks for the two capacity keys, the capacities for the rate
key. -/
@[reducible]
def SpongeKind.Cell : SpongeKind → Type
  | .capacityKeyIn => RateBits
  | .capacityKeyOut => RateBits
  | .rateKey => CapacityBits

/-- The values of a kind: capacities for the two capacity keys, rates for the rate key. -/
@[reducible]
def SpongeKind.Val : SpongeKind → Type
  | .capacityKeyIn => CapacityBits
  | .capacityKeyOut => CapacityBits
  | .rateKey => RateBits

instance (kind : SpongeKind) : DecidableEq kind.Cell := by cases kind <;> exact inferInstance

instance (kind : SpongeKind) : DecidableEq kind.Val := by cases kind <;> exact inferInstance

instance (kind : SpongeKind) : Fintype kind.Val := by cases kind <;> exact inferInstance

instance (kind : SpongeKind) : AddCommGroup kind.Val := by cases kind <;> exact inferInstance

/-- The sponge's cell of a kind and cell. -/
def spongeCellOf : (cell : Σ kind : SpongeKind, kind.Cell) → SpongeCell RateBits CapacityBits
  | ⟨.capacityKeyIn, block⟩ => .capacityKeyIn block
  | ⟨.capacityKeyOut, rateMid⟩ => .capacityKeyOut rateMid
  | ⟨.rateKey, capacity⟩ => .rateKey capacity

/-- The kind and cell of a sponge's cell. -/
def kindCellOf : SpongeCell RateBits CapacityBits → Σ kind : SpongeKind, kind.Cell
  | .capacityKeyIn block => ⟨.capacityKeyIn, block⟩
  | .capacityKeyOut rateMid => ⟨.capacityKeyOut, rateMid⟩
  | .rateKey capacity => ⟨.rateKey, capacity⟩

/-- The cells by kind are the sponge's cells. -/
def spongeCellEquiv : (Σ kind : SpongeKind, kind.Cell) ≃ SpongeCell RateBits CapacityBits where
  toFun := spongeCellOf
  invFun := kindCellOf
  left_inv cell := by
    obtain ⟨kind, cell⟩ := cell
    cases kind <;> rfl
  right_inv cell := by cases cell <;> rfl

/-- The keys as a table of the generic exchange. -/
def tableOfKeys (keys : SpongeKeys RateBits CapacityBits) :
    PathTable SpongeKind.Cell SpongeKind.Val
  | ⟨.capacityKeyIn, block⟩ => keys.capacityKeyIn block
  | ⟨.capacityKeyOut, rateMid⟩ => keys.capacityKeyOut rateMid
  | ⟨.rateKey, capacity⟩ => keys.rateKey capacity

/-- The keys of a table of the generic exchange. -/
def keysOfTable (table : PathTable SpongeKind.Cell SpongeKind.Val) :
    SpongeKeys RateBits CapacityBits :=
  ⟨fun block ↦ table ⟨.capacityKeyIn, block⟩, fun rateMid ↦ table ⟨.capacityKeyOut, rateMid⟩,
    fun capacity ↦ table ⟨.rateKey, capacity⟩⟩

theorem keysOfTable_tableOfKeys (keys : SpongeKeys RateBits CapacityBits) :
    keysOfTable (tableOfKeys keys) = keys := by
  obtain ⟨_, _, _⟩ := keys
  rfl

theorem tableOfKeys_keysOfTable (table : PathTable SpongeKind.Cell SpongeKind.Val) :
    tableOfKeys (keysOfTable table) = table := by
  funext cell
  obtain ⟨kind, cell⟩ := cell
  cases kind <;> rfl

/-- The keys are the tables of the generic exchange. -/
def keysEquiv : SpongeKeys RateBits CapacityBits ≃ PathTable SpongeKind.Cell SpongeKind.Val where
  toFun := tableOfKeys
  invFun := keysOfTable
  left_inv := keysOfTable_tableOfKeys
  right_inv := tableOfKeys_keysOfTable

/-- The address fields as a tuple. -/
def TweakFields.equivProd :
    TweakFields ≃ BitVec 8 × BitVec 64 × BitVec 8 × BitVec 32 × BitVec 32 × BitVec 32 where
  toFun fields := (fields.layer, fields.tree, fields.type, fields.keypair, fields.word2,
    fields.word3)
  invFun tuple := ⟨tuple.1, tuple.2.1, tuple.2.2.1, tuple.2.2.2.1, tuple.2.2.2.2.1, tuple.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype TweakFields := Fintype.ofEquiv _ TweakFields.equivProd.symm

section coins

variable [Params]

/-- **The rounds a query may have**: more than any honest query has (the longest read, the FORS
secrets, squeezes `18 · 2^a ≤ 18 · 2^13` bytes, 1084 blocks). -/
def maxRounds : ℕ := 2 ^ 11

/-- **The visits a path may make**: three per round of the honest calls. -/
def maxVisits : ℕ := 3 * honestRoundBound + 1

/-- **The index of a coin**: the address fields of its query, the round within the query and the
occurrence number. -/
abbrev CoinSlot : Type := TweakFields × Fin maxRounds × Fin maxVisits

/-- The indices, the same at every kind. -/
abbrev CoinIndex (_ : SpongeKind) : Type := CoinSlot

/-- **The coins**: a value at every index of every kind. -/
abbrev Coins : Type := PathCoins CoinIndex SpongeKind.Val

/-- The proposals of the path of the honest calls. -/
abbrev CoinProposal : Type := Proposal CoinIndex SpongeKind.Cell SpongeKind.Val

/-- The histories of the path of the honest calls. -/
abbrev CoinHistory : Type := History CoinIndex SpongeKind.Cell SpongeKind.Val

/-- The address fields of a query's input: the 22 bytes after the parameter. -/
def slotFields (input : HashInput) : TweakFields := fieldsOfBytes (input.drop hashBytes)

/-! ## The replay -/

/-- The first occurrence number the history did not use at the fields, round and kind. -/
noncomputable def nextOccurrence (history : CoinHistory) (fields : TweakFields)
    (round : Fin maxRounds) (kind : SpongeKind) : Option (Fin maxVisits) :=
  if h : ∃ occurrence : Fin maxVisits,
      (⟨kind, (fields, round, occurrence)⟩ : Σ k, CoinIndex k) ∉ History.indices history then
    some (Fin.find _ h)
  else none

theorem nextOccurrence_spec {history : CoinHistory} {fields : TweakFields}
    {round : Fin maxRounds} {kind : SpongeKind} {occurrence : Fin maxVisits}
    (h : nextOccurrence history fields round kind = some occurrence) :
    (⟨kind, (fields, round, occurrence)⟩ : Σ k, CoinIndex k) ∉ History.indices history := by
  unfold nextOccurrence at h
  split_ifs at h with hexists
  obtain rfl := Option.some.inj h
  exact Fin.find_spec hexists

/-- **The proposal of a cell** at the fields, round and kind with the encoding of its coin, at
the first unused occurrence. -/
noncomputable def propose (history : CoinHistory) (fields : TweakFields) (round : Fin maxRounds)
    (kind : SpongeKind) (cell : kind.Cell) (encoding : kind.Val ≃ kind.Val) :
    Option CoinProposal :=
  (nextOccurrence history fields round kind).map fun occurrence ↦
    ⟨⟨kind, ((fields, round, occurrence), cell)⟩, encoding⟩

/-- **A proposal fit for a history**: its cell not yet visited, its index not yet used. -/
def Proposed (history : CoinHistory) (proposal : CoinProposal) : Prop :=
  proposal.1.cell ∉ History.cells history ∧ proposal.1.index ∉ History.indices history

theorem proposed_propose {history : CoinHistory} {fields : TweakFields} {round : Fin maxRounds}
    {kind : SpongeKind} {cell : kind.Cell} {encoding : kind.Val ≃ kind.Val}
    (hcell : History.lookup history ⟨kind, cell⟩ = none) {proposal : CoinProposal}
    (h : propose history fields round kind cell encoding = some proposal) :
    Proposed history proposal := by
  unfold propose at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨occurrence, hoccurrence, rfl⟩ := h
  exact ⟨(History.lookup_eq_none_iff _ _).1 hcell, nextOccurrence_spec hoccurrence⟩

/-- **One round of the replay** at a state and a block: the capacity key in at the rate, the
inner permutation, the capacity key out at its rate, the rate key at the capacity, each from
the history or proposed with the encoding of its coin (the coin minus the component of the
state the key is added to). -/
noncomputable def roundReplay (π : Equiv.Perm SpongeState) (history : CoinHistory)
    (fields : TweakFields) (round : ℕ) (state : SpongeState) (block : RateBits) :
    Except (Option CoinProposal) SpongeState :=
  if hround : round < maxRounds then
    match History.lookup history ⟨.capacityKeyIn, state.1 + block⟩ with
    | none =>
      .error (propose history fields ⟨round, hround⟩ .capacityKeyIn (state.1 + block)
        (Equiv.addRight (-state.2)))
    | some keyIn =>
      match History.lookup history ⟨.capacityKeyOut, (π (state.1 + block, state.2 + keyIn)).1⟩ with
      | none =>
        .error (propose history fields ⟨round, hround⟩ .capacityKeyOut
          (π (state.1 + block, state.2 + keyIn)).1
          (Equiv.addRight (-(π (state.1 + block, state.2 + keyIn)).2)))
      | some keyOut =>
        match History.lookup history
            ⟨.rateKey, (π (state.1 + block, state.2 + keyIn)).2 + keyOut⟩ with
        | none =>
          .error (propose history fields ⟨round, hround⟩ .rateKey
            ((π (state.1 + block, state.2 + keyIn)).2 + keyOut)
            (Equiv.addRight (-(π (state.1 + block, state.2 + keyIn)).1)))
        | some rateKey =>
          .ok ((π (state.1 + block, state.2 + keyIn)).1 + rateKey,
            (π (state.1 + block, state.2 + keyIn)).2 + keyOut)
  else .error none

/-- **The replay of an absorption**: the states after each round, from a state and a round
number. -/
noncomputable def absorbReplay (π : Equiv.Perm SpongeState) (history : CoinHistory)
    (fields : TweakFields) : SpongeState → ℕ → List RateBits →
      Except (Option CoinProposal) (List SpongeState)
  | _, _, [] => .ok []
  | state, round, block :: rest => do
    let next ← roundReplay π history fields round state block
    let states ← absorbReplay π history fields next (round + 1) rest
    return next :: states

/-- **The squeeze read off the states**: bit `t < 8 · bytes` is rate bit `t % 1088` of the
state after the `absorbed` blocks and `t / 1088` more rounds. -/
def squeezeStates (states : List SpongeState) (absorbed bytes : ℕ) : ShakeOutput :=
  (bitsEquiv shakeOutputBits).symm fun t ↦
    if t.val < 8 * bytes then
      (states.getD (absorbed - 1 + t.val / rateBits) 0).1
        ⟨t.val % rateBits, Nat.mod_lt _ (by decide)⟩
    else 0

/-- **The replay of a query**: its rounds from the zero state, Keccak-256 reading the first 256
rate bits of the last state, SHAKE256 squeezing from the states of its read. -/
noncomputable def queryReplay (π : Equiv.Perm SpongeState) (history : CoinHistory) :
    (t : SchemeHashSpec.Domain) → Except (Option CoinProposal) (SchemeHashSpec.Range t)
  | .inl input => do
    let states ← absorbReplay π history (slotFields input) 0 0 (blocks padFirst input)
    return rateOutput hashOutputBits (by decide) (states.getLastD 0).1
  | .inr (input, read) => do
    let states ← absorbReplay π history (slotFields input) 0 0
      (blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0)
    return squeezeStates states (blocks shakePadFirst input).length read.bytes

/-- **The replay of a computation**: every query replayed, the first proposal stopping it. -/
noncomputable def compReplay (π : Equiv.Perm SpongeState) (history : CoinHistory) {α : Type} :
    OracleComp SchemeHashSpec α → Except (Option CoinProposal) α
  | .pure value => .ok value
  | .liftBind t continuation =>
    queryReplay π history t >>= fun answer ↦ compReplay π history (continuation answer)

theorem compReplay_pure (π : Equiv.Perm SpongeState) (history : CoinHistory) {α : Type}
    (value : α) : compReplay π history (pure value : OracleComp SchemeHashSpec α) = .ok value :=
  rfl

theorem compReplay_query_bind (π : Equiv.Perm SpongeState) (history : CoinHistory) {α : Type}
    (t : SchemeHashSpec.Domain)
    (continuation : SchemeHashSpec.Range t → OracleComp SchemeHashSpec α) :
    compReplay π history (liftM (SchemeHashSpec.query t) >>= continuation) =
      queryReplay π history t >>= fun answer ↦ compReplay π history (continuation answer) :=
  rfl

/-! ## The proposals of the replay are fit -/

theorem Except.bind_eq_error_iff {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {e : ε} :
    (x >>= f) = .error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x <;> simp [Bind.bind, Except.bind]

theorem proposed_of_roundReplay {π : Equiv.Perm SpongeState} {history : CoinHistory}
    {fields : TweakFields} {round : ℕ} {state : SpongeState} {block : RateBits}
    {proposal : CoinProposal}
    (h : roundReplay π history fields round state block = .error (some proposal)) :
    Proposed history proposal := by
  unfold roundReplay at h
  split_ifs at h with hround
  · split at h
    · exact proposed_propose (by assumption) (Except.error.inj h)
    · split at h
      · exact proposed_propose (by assumption) (Except.error.inj h)
      · split at h
        · exact proposed_propose (by assumption) (Except.error.inj h)
        · exact absurd h (by simp)
  · exact absurd (Except.error.inj h) (by simp)

theorem proposed_of_absorbReplay {π : Equiv.Perm SpongeState} {history : CoinHistory}
    {fields : TweakFields} :
    ∀ {state : SpongeState} {round : ℕ} {blocks : List RateBits} {proposal : CoinProposal},
      absorbReplay π history fields state round blocks = .error (some proposal) →
      Proposed history proposal
  | _, _, [], _, h => absurd h (by simp [absorbReplay])
  | state, round, block :: rest, proposal, h => by
    simp only [absorbReplay] at h
    rcases Except.bind_eq_error_iff.1 h with h | ⟨next, -, h⟩
    · exact proposed_of_roundReplay h
    · rcases Except.bind_eq_error_iff.1 h with h | ⟨states, -, h⟩
      · exact proposed_of_absorbReplay h
      · exact absurd h (by simp [Pure.pure, Except.pure])

theorem proposed_of_queryReplay {π : Equiv.Perm SpongeState} {history : CoinHistory}
    {t : SchemeHashSpec.Domain} {proposal : CoinProposal}
    (h : queryReplay π history t = .error (some proposal)) : Proposed history proposal := by
  cases t with
  | inl input =>
    simp only [queryReplay] at h
    rcases Except.bind_eq_error_iff.1 h with h | ⟨states, -, h⟩
    · exact proposed_of_absorbReplay h
    · exact absurd h (by simp [Pure.pure, Except.pure])
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    simp only [queryReplay] at h
    rcases Except.bind_eq_error_iff.1 h with h | ⟨states, -, h⟩
    · exact proposed_of_absorbReplay h
    · exact absurd h (by simp [Pure.pure, Except.pure])

theorem proposed_of_compReplay {π : Equiv.Perm SpongeState} {history : CoinHistory} {α : Type}
    (computation : OracleComp SchemeHashSpec α) {proposal : CoinProposal}
    (h : compReplay π history computation = .error (some proposal)) :
    Proposed history proposal := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact absurd h (by simp [compReplay_pure])
  | query_bind t next ih =>
    rw [compReplay_query_bind] at h
    rcases Except.bind_eq_error_iff.1 h with h | ⟨answer, -, h⟩
    · exact proposed_of_queryReplay h
    · exact ih answer h

/-! ## The path of the honest calls -/

/-- **The next proposal of the path of the honest calls**: the first cell the replay of
`honestCallsOf seed` finds unvisited, `none` when the replay completes (or a round exceeds the
bound). -/
noncomputable def honestStep (π : Equiv.Perm SpongeState) (seed : MasterSeed)
    (history : CoinHistory) : Option CoinProposal :=
  match compReplay π history (honestCallsOf seed) with
  | .ok _ => none
  | .error stop => stop

theorem proposed_of_honestStep {π : Equiv.Perm SpongeState} {seed : MasterSeed}
    {history : CoinHistory} {proposal : CoinProposal}
    (h : honestStep π seed history = some proposal) : Proposed history proposal := by
  unfold honestStep at h
  split at h
  · exact absurd h (by simp)
  · exact proposed_of_compReplay _ (by rw [‹compReplay π history (honestCallsOf seed) = _›, h])

/-- **The path of the honest calls** at an inner permutation and a seed. -/
noncomputable def honestRule (π : Equiv.Perm SpongeState) (seed : MasterSeed) :
    PathRule CoinIndex SpongeKind.Cell SpongeKind.Val where
  step := honestStep π seed
  fresh _ _ h := (proposed_of_honestStep h).1
  nodup _ _ h := (proposed_of_honestStep h).2

/-! ## The exchange of a decomposed table with coins -/

/-- **The exchange of a decomposed table with coins** along the path of the honest calls at its
inner permutation and seed, `N` steps: the coins written at the keys' cells on the path, the
keys' values there at the coins' indices. -/
noncomputable def coinExchange (N : ℕ) : DecomposedTable × Coins ≃ DecomposedTable × Coins where
  toFun pair :=
    ((keysOfTable ((honestRule pair.1.2.1 pair.1.2.2).swap N (tableOfKeys pair.1.1, pair.2)).1,
        pair.1.2.1, pair.1.2.2),
      ((honestRule pair.1.2.1 pair.1.2.2).swap N (tableOfKeys pair.1.1, pair.2)).2)
  invFun pair :=
    ((keysOfTable ((honestRule pair.1.2.1 pair.1.2.2).unswap N (tableOfKeys pair.1.1, pair.2)).1,
        pair.1.2.1, pair.1.2.2),
      ((honestRule pair.1.2.1 pair.1.2.2).unswap N (tableOfKeys pair.1.1, pair.2)).2)
  left_inv pair := by
    obtain ⟨⟨keys, π, seed⟩, coins⟩ := pair
    simp only [tableOfKeys_keysOfTable, Prod.mk.eta, PathRule.unswap_swap,
      keysOfTable_tableOfKeys]
  right_inv pair := by
    obtain ⟨⟨keys, π, seed⟩, coins⟩ := pair
    simp only [tableOfKeys_keysOfTable, Prod.mk.eta, PathRule.swap_unswap,
      keysOfTable_tableOfKeys]

theorem coinExchange_apply (N : ℕ) (pair : DecomposedTable × Coins) :
    coinExchange N pair =
      ((keysOfTable ((honestRule pair.1.2.1 pair.1.2.2).swap N (tableOfKeys pair.1.1, pair.2)).1,
          pair.1.2.1, pair.1.2.2),
        ((honestRule pair.1.2.1 pair.1.2.2).swap N (tableOfKeys pair.1.1, pair.2)).2) :=
  rfl

theorem coinExchange_symm_apply (N : ℕ) (pair : DecomposedTable × Coins) :
    (coinExchange N).symm pair =
      ((keysOfTable
          ((honestRule pair.1.2.1 pair.1.2.2).unswap N (tableOfKeys pair.1.1, pair.2)).1,
          pair.1.2.1, pair.1.2.2),
        ((honestRule pair.1.2.1 pair.1.2.2).unswap N (tableOfKeys pair.1.1, pair.2)).2) :=
  rfl

end coins

end leanSphincs.Quantum
