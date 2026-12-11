module

public import Quantum.CoinReplay
public import Quantum.HardwiredRounds

@[expose] public section

/-!
# The replay under the table's own values is the honest computation

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. The path of the honest calls
(`honestRule`, `Quantum/CoinReplay.lean`) explored under the values of a decomposed table's keys
(`tableAnswer (tableOfKeys keys)`) replays the honest computation itself: every round it
completes is a round of the decomposed permutation, every answer it completes is the table's,
and after `maxVisits` steps it has visited every cell of every honest round and nothing else.

* **The states of an absorption** (`absorbStates`): the states after each round, read by the
  replay of a query (`getLastD_absorbStates`, `getD_absorbStates`,
  `squeezeStates_absorbStates`).
* **The cells of a round** (`kindCells`, `cellsOfRounds`, `honestCells`): the three cells of
  a round of the decomposed permutation; the cells of the honest rounds number at most
  `3 · honestRoundBound` (`length_honestCells_le`).
* **Consistent histories** (`Consistent`): the values found are the keys' values. Under a
  consistent history of fewer than `maxVisits` records, the replay of a round, an absorption, a
  query and a computation either completes with the honest result, every cell of its rounds
  visited, or proposes a cell of its rounds (`roundReplay_of_consistent`,
  `absorbReplay_of_consistent`, `queryReplay_of_consistent`, `compReplay_of_consistent`).
* **The exploration under the keys** (`honestExploration`): consistent
  (`consistent_honestExploration`), its cells among the honest cells
  (`cells_honestExploration_subset`), complete after `maxVisits` steps
  (`honestExploration_complete`): the replay of the honest calls at it returns, its cells are
  exactly the honest cells (`mem_cells_honestExploration_iff`), and the replay of any
  computation whose rounds' cells are honest cells returns the honest answer
  (`compReplay_honestExploration_of_subset`).

**Status.** Definitions and the correspondence; no security theorem is proved here.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

namespace leanSphincs.Quantum

/-! ## The states of an absorption -/

section states

variable {Rate Capacity : Type} [AddCommGroup Rate] [AddCommGroup Capacity]
  (φ : Equiv.Perm (Rate × Capacity))

/-- **The states after each round** of absorbing `blocks` from `state`. -/
def absorbStates : Rate × Capacity → List Rate → List (Rate × Capacity)
  | _, [] => []
  | state, block :: rest =>
    absorbStep φ state block :: absorbStates (absorbStep φ state block) rest

theorem absorbStates_nil (state : Rate × Capacity) : absorbStates φ state [] = [] :=
  rfl

theorem absorbStates_cons (state : Rate × Capacity) (block : Rate) (rest : List Rate) :
    absorbStates φ state (block :: rest) =
      absorbStep φ state block :: absorbStates φ (absorbStep φ state block) rest :=
  rfl

theorem length_absorbStates :
    ∀ (state : Rate × Capacity) (blocks : List Rate),
      (absorbStates φ state blocks).length = blocks.length
  | _, [] => rfl
  | state, block :: rest => by
    rw [absorbStates_cons, List.length_cons, length_absorbStates, List.length_cons]

/-- The last state is the state after the absorption, the start when there is no round. -/
theorem getLastD_absorbStates :
    ∀ (state : Rate × Capacity) (blocks : List Rate),
      (absorbStates φ state blocks).getLastD state = absorbFrom φ state blocks
  | _, [] => rfl
  | state, block :: rest => by
    rw [absorbStates_cons, List.getLastD_cons, getLastD_absorbStates, absorbFrom_cons]

/-- The `i`-th state is the state after the first `i + 1` blocks. -/
theorem getD_absorbStates (default : Rate × Capacity) :
    ∀ (state : Rate × Capacity) (blocks : List Rate) (i : ℕ), i < blocks.length →
      (absorbStates φ state blocks).getD i default = absorbFrom φ state (blocks.take (i + 1))
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | state, block :: rest, 0, _ => by
    rw [absorbStates_cons, List.getD_cons_zero, List.take_succ_cons, List.take_zero,
      absorbFrom_cons, absorbFrom_nil]
  | state, block :: rest, i + 1, h => by
    rw [absorbStates_cons, List.getD_cons_succ,
      getD_absorbStates default _ rest i (Nat.lt_of_succ_lt_succ h), List.take_succ_cons,
      absorbFrom_cons]

/-- The rounds of the two definitions of the absorption's inputs agree. -/
theorem absorbRoundsFrom_eq_absorbInputs :
    ∀ (state : Rate × Capacity) (blocks : List Rate),
      absorbRoundsFrom φ state blocks = absorbInputs φ state blocks
  | _, [] => rfl
  | state, block :: rest => by
    rw [roundsFrom_cons, absorbInputs_cons, absorbRoundsFrom_eq_absorbInputs]

end states

section scheme

variable [Params]

theorem getLsbD_squeezeStates (states : List SpongeState) (absorbed bytes t : ℕ)
    (ht : t < shakeOutputBits) :
    (squeezeStates states absorbed bytes).getLsbD t =
      decide (t < 8 * bytes ∧ (states.getD (absorbed - 1 + t / rateBits) 0).1
        ⟨t % rateBits, Nat.mod_lt _ (by decide)⟩ = 1) := by
  rw [squeezeStates, getLsbD_bitsEquiv_symm _ _ t ht]
  by_cases hlt : t < 8 * bytes
  · simp [hlt]
  · simp [hlt]

/-- **The squeeze read off the states of an absorption is the squeeze of the sponge**, when the
states cover every rate the read needs. -/
theorem squeezeStates_absorbStates (φ : Equiv.Perm SpongeState) (blocks : List RateBits)
    (hblocks : 0 < blocks.length) (more bytes : ℕ) (hmore : ∀ t < 8 * bytes, t / rateBits ≤ more) :
    squeezeStates (absorbStates φ 0 (blocks ++ List.replicate more 0)) blocks.length bytes =
      squeezeReading φ blocks bytes := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [getLsbD_squeezeStates _ _ _ t ht, getLsbD_squeezeReading _ _ _ t ht]
  by_cases hlt : t < 8 * bytes
  · have hle := hmore t hlt
    have hlen : blocks.length - 1 + t / rateBits < (blocks ++ List.replicate more 0).length := by
      rw [List.length_append, List.length_replicate]
      omega
    have hsplit : blocks ++ List.replicate more 0 =
        (blocks ++ List.replicate (t / rateBits) 0) ++ List.replicate (more - t / rateBits) 0 := by
      rw [List.append_assoc, List.replicate_append_replicate, Nat.add_sub_cancel' hle]
    rw [getD_absorbStates _ _ _ _ _ hlen, show blocks.length - 1 + t / rateBits + 1 =
      blocks.length + t / rateBits by omega, hsplit,
      List.take_left' (by rw [List.length_append, List.length_replicate])]
    rfl
  · simp [hlt]

/-! ## The cells of a round -/

variable (keys : SpongeKeys RateBits CapacityBits) (π : Equiv.Perm SpongeState)

/-- **The three cells of a round** of the decomposed permutation at the state entering it:
`capacityKeyIn` at its rate, `capacityKeyOut` at the rate `π` leaves, `rateKey` at the capacity
reached. -/
def kindCells (round : SpongeState) : List (Σ kind : SpongeKind, kind.Cell) :=
  [⟨.capacityKeyIn, round.1⟩, ⟨.capacityKeyOut, (roundPair keys π round.1 round.2).1⟩,
    ⟨.rateKey, roundCapacityOut keys π round⟩]

/-- The cells of a list of rounds. -/
def cellsOfRounds (rounds : List SpongeState) : List (Σ kind : SpongeKind, kind.Cell) :=
  rounds.flatMap (kindCells keys π)

theorem cellsOfRounds_nil : cellsOfRounds keys π [] = [] :=
  rfl

theorem cellsOfRounds_cons (round : SpongeState) (rounds : List SpongeState) :
    cellsOfRounds keys π (round :: rounds) =
      kindCells keys π round ++ cellsOfRounds keys π rounds :=
  List.flatMap_cons

theorem cellsOfRounds_append (rounds rounds' : List SpongeState) :
    cellsOfRounds keys π (rounds ++ rounds') =
      cellsOfRounds keys π rounds ++ cellsOfRounds keys π rounds' :=
  List.flatMap_append

/-- **The honest cells**: the cells of the rounds of the honest calls under the decomposed
permutation. -/
noncomputable def honestCells (seed : MasterSeed) : List (Σ kind : SpongeKind, kind.Cell) :=
  cellsOfRounds keys π (roundsList (spongePerm keys π) (honestCallsOf seed))

theorem length_cellsOfRounds (rounds : List SpongeState) :
    (cellsOfRounds keys π rounds).length = 3 * rounds.length := by
  induction rounds with
  | nil => rfl
  | cons round rounds ih =>
    rw [cellsOfRounds_cons, List.length_append, ih, List.length_cons]
    show 3 + 3 * rounds.length = 3 * (rounds.length + 1)
    ring

/-- The honest cells number at most three per round of the honest calls. -/
theorem length_honestCells_le (seed : MasterSeed) :
    (honestCells keys π seed).length ≤ 3 * honestRoundBound := by
  rw [honestCells, length_cellsOfRounds]
  exact Nat.mul_le_mul_left 3 (roundsLE_honestCallsOf (spongePerm keys π) (viewHashes _) seed)

/-- Every query of the honest calls has at most `maxRounds` rounds. -/
theorem length_roundsOf_le_maxRounds (seed : MasterSeed) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (viewHashes (spongePerm keys π)) (honestCallsOf seed)) :
    (roundsOf (spongePerm keys π) t).length ≤ maxRounds := by
  have hle : (roundsOf (spongePerm keys π) t).length ≤
      (roundsList (spongePerm keys π) (honestCallsOf seed)).length := by
    rw [roundsList, List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map_of_mem ht)
  exact hle.trans ((roundsLE_honestCallsOf (spongePerm keys π) (viewHashes _) seed).trans
    (Nat.le_succ _))

/-! ## Consistent histories -/

theorem Except.ok_bind' {ε α β : Type} (value : α) (f : α → Except ε β) :
    (Except.ok value >>= f) = f value :=
  rfl

theorem Except.error_bind' {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f : Except ε β) = Except.error e :=
  rfl

/-- **A history consistent with the keys**: every value it found is the keys' value at the
cell. -/
def Consistent (history : CoinHistory) : Prop :=
  ∀ (cell : Σ kind : SpongeKind, kind.Cell) (value : SpongeKind.Val cell.1),
    History.lookup history cell = some value → value = tableOfKeys keys cell

theorem mem_cells_of_lookup_eq_some {history : CoinHistory}
    {cell : Σ kind : SpongeKind, kind.Cell} {value : SpongeKind.Val cell.1}
    (h : History.lookup history cell = some value) : cell ∈ History.cells history := by
  by_contra hcell
  rw [History.lookup_of_not_mem _ hcell] at h
  cases h

/-- The cell a proposal proposes. -/
theorem cell_of_propose {history : CoinHistory} {fields : TweakFields} {round : Fin maxRounds}
    {kind : SpongeKind} {cell : kind.Cell} {encoding : kind.Val ≃ kind.Val}
    {proposal : CoinProposal}
    (h : propose history fields round kind cell encoding = some proposal) :
    proposal.1.cell = ⟨kind, cell⟩ := by
  unfold propose at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨occurrence, -, rfl⟩ := h
  rfl

/-- A history of fewer than `maxVisits` records leaves an occurrence unused. -/
theorem propose_isSome (history : CoinHistory) (hlen : history.length < maxVisits)
    (fields : TweakFields) (round : Fin maxRounds) (kind : SpongeKind) (cell : kind.Cell)
    (encoding : kind.Val ≃ kind.Val) :
    ∃ proposal, propose history fields round kind cell encoding = some proposal := by
  by_cases hexists : ∃ occurrence : Fin maxVisits,
      (⟨kind, (fields, round, occurrence)⟩ : Σ k, CoinIndex k) ∉ History.indices history
  · exact ⟨_, by rw [propose, nextOccurrence, dite_eq_left hexists]; rfl⟩
  · exfalso
    have hall : ∀ occurrence : Fin maxVisits,
        (⟨kind, (fields, round, occurrence)⟩ : Σ k, CoinIndex k) ∈ History.indices history :=
      fun occurrence ↦ not_not.1 (not_exists.1 hexists occurrence)
    have hinj : Function.Injective fun occurrence : Fin maxVisits ↦
        (⟨kind, (fields, round, occurrence)⟩ : Σ k, CoinIndex k) := by
      intro a b h
      have h' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      exact (Prod.mk.inj (Prod.mk.inj h').2).2
    have hnodup : ((List.finRange maxVisits).map fun occurrence ↦
        (⟨kind, (fields, round, occurrence)⟩ : Σ k, CoinIndex k)).Nodup :=
      (List.nodup_finRange _).map hinj
    have hsub : ((List.finRange maxVisits).map fun occurrence ↦
        (⟨kind, (fields, round, occurrence)⟩ : Σ k, CoinIndex k)) ⊆ History.indices history := by
      intro index hindex
      rw [List.mem_map] at hindex
      obtain ⟨occurrence, -, rfl⟩ := hindex
      exact hall occurrence
    have := (List.subperm_of_subset hnodup hsub).length_le
    rw [List.length_map, List.length_finRange, History.indices, List.length_map] at this
    omega

variable {keys}

/-- **The replay of a round under a consistent history** either completes the round of the
decomposed permutation, its three cells visited, or proposes one of its cells. -/
theorem roundReplay_of_consistent {history : CoinHistory} (hcons : Consistent keys history)
    (hlen : history.length < maxVisits) (fields : TweakFields) {round : ℕ}
    (hround : round < maxRounds) (state : SpongeState) (block : RateBits) :
    (roundReplay π history fields round state block =
        .ok (absorbStep (spongePerm keys π) state block) ∧
      ∀ cell ∈ kindCells keys π (state.1 + block, state.2), cell ∈ History.cells history) ∨
    ∃ proposal, roundReplay π history fields round state block = .error (some proposal) ∧
      proposal.1.cell ∈ kindCells keys π (state.1 + block, state.2) := by
  unfold roundReplay
  rw [dite_eq_left hround]
  split
  · rename_i heq
    right
    obtain ⟨proposal, hp⟩ := propose_isSome history hlen fields ⟨round, hround⟩ .capacityKeyIn
      (state.1 + block) (Equiv.addRight (-state.2))
    refine ⟨proposal, by rw [hp], ?_⟩
    rw [cell_of_propose hp]
    exact List.mem_cons_self
  · rename_i keyIn h1
    obtain rfl := hcons _ _ h1
    split
    · rename_i heq
      right
      obtain ⟨proposal, hp⟩ := propose_isSome history hlen fields ⟨round, hround⟩ .capacityKeyOut
        _ (Equiv.addRight _)
      refine ⟨proposal, by rw [hp], ?_⟩
      rw [cell_of_propose hp]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · rename_i keyOut h2
      obtain rfl := hcons _ _ h2
      split
      · rename_i heq
        right
        obtain ⟨proposal, hp⟩ := propose_isSome history hlen fields ⟨round, hround⟩ .rateKey
          _ (Equiv.addRight _)
        refine ⟨proposal, by rw [hp], ?_⟩
        rw [cell_of_propose hp]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rename_i rateKey h3
        obtain rfl := hcons _ _ h3
        left
        refine ⟨by rw [absorbStep_spongePerm]; rfl, ?_⟩
        intro cell hcell
        simp only [kindCells, List.mem_cons, List.not_mem_nil, or_false] at hcell
        rcases hcell with rfl | rfl | rfl
        · exact mem_cells_of_lookup_eq_some h1
        · exact mem_cells_of_lookup_eq_some h2
        · exact mem_cells_of_lookup_eq_some h3

/-- **The replay of an absorption under a consistent history** either completes with the states
of the absorption, every cell of its rounds visited, or proposes a cell of its rounds. -/
theorem absorbReplay_of_consistent {history : CoinHistory} (hcons : Consistent keys history)
    (hlen : history.length < maxVisits) (fields : TweakFields) :
    ∀ (state : SpongeState) (round : ℕ) (blocks : List RateBits),
      round + blocks.length ≤ maxRounds →
      (absorbReplay π history fields state round blocks =
          .ok (absorbStates (spongePerm keys π) state blocks) ∧
        ∀ cell ∈ cellsOfRounds keys π (absorbRoundsFrom (spongePerm keys π) state blocks),
          cell ∈ History.cells history) ∨
      ∃ proposal, absorbReplay π history fields state round blocks = .error (some proposal) ∧
        proposal.1.cell ∈ cellsOfRounds keys π (absorbRoundsFrom (spongePerm keys π) state blocks)
  | _, _, [], _ => Or.inl ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  | state, round, block :: rest, hle => by
    have hround : round < maxRounds := by
      rw [List.length_cons] at hle
      omega
    rcases roundReplay_of_consistent π hcons hlen fields hround state block with
      ⟨hok, hcells⟩ | ⟨proposal, herr, hcell⟩
    · rcases absorbReplay_of_consistent hcons hlen fields
        (absorbStep (spongePerm keys π) state block) (round + 1) rest
        (by rw [List.length_cons] at hle; omega) with
        ⟨hok', hcells'⟩ | ⟨proposal, herr', hcell'⟩
      · left
        refine ⟨?_, ?_⟩
        · simp only [absorbReplay, hok, hok', Except.ok_bind']
          rfl
        · intro cell hcell
          rw [roundsFrom_cons, cellsOfRounds_cons, List.mem_append] at hcell
          rcases hcell with hcell | hcell
          · exact hcells _ hcell
          · exact hcells' _ hcell
      · right
        refine ⟨proposal, ?_, ?_⟩
        · simp only [absorbReplay, hok, herr', Except.ok_bind', Except.error_bind']
        · rw [roundsFrom_cons, cellsOfRounds_cons]
          exact List.mem_append_right _ hcell'
    · right
      refine ⟨proposal, ?_, ?_⟩
      · simp only [absorbReplay, herr, Except.error_bind']
      · rw [roundsFrom_cons, cellsOfRounds_cons]
        exact List.mem_append_left _ hcell

/-- **The replay of a query under a consistent history** either completes with the table's
answer, every cell of its rounds visited, or proposes a cell of its rounds. -/
theorem queryReplay_of_consistent {history : CoinHistory} (hcons : Consistent keys history)
    (hlen : history.length < maxVisits) (t : SchemeHashSpec.Domain)
    (hrounds : (roundsOf (spongePerm keys π) t).length ≤ maxRounds) :
    (queryReplay π history t = .ok (viewHashes (spongePerm keys π) t).run ∧
      ∀ cell ∈ cellsOfRounds keys π (roundsOf (spongePerm keys π) t),
        cell ∈ History.cells history) ∨
    ∃ proposal, queryReplay π history t = .error (some proposal) ∧
      proposal.1.cell ∈ cellsOfRounds keys π (roundsOf (spongePerm keys π) t) := by
  cases t with
  | inl input =>
    rw [roundsOf_inl, length_absorbInputs] at hrounds
    rw [roundsOf_inl, ← absorbRoundsFrom_eq_absorbInputs]
    rcases absorbReplay_of_consistent π hcons hlen (slotFields input) 0 0 (blocks padFirst input)
      (by rw [Nat.zero_add]; exact hrounds) with ⟨hok, hcells⟩ | ⟨proposal, herr, hcell⟩
    · left
      refine ⟨?_, hcells⟩
      simp only [queryReplay, hok, Except.ok_bind']
      change Except.ok (rateOutput hashOutputBits (by decide)
        ((absorbStates (spongePerm keys π) 0 (blocks padFirst input)).getLastD 0).1) =
        Except.ok (rateOutput hashOutputBits (by decide)
          (spongeOutput (spongePerm keys π) (blocks padFirst input)))
      rw [getLastD_absorbStates]
      rfl
    · right
      refine ⟨proposal, ?_, hcell⟩
      simp only [queryReplay, herr, Except.error_bind']
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    rw [roundsOf_inr, length_absorbInputs] at hrounds
    rw [roundsOf_inr, ← absorbRoundsFrom_eq_absorbInputs]
    rcases absorbReplay_of_consistent π hcons hlen (slotFields input) 0 0
      (blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0)
      (by rw [Nat.zero_add]; exact hrounds) with ⟨hok, hcells⟩ | ⟨proposal, herr, hcell⟩
    · left
      refine ⟨?_, hcells⟩
      simp only [queryReplay, hok, Except.ok_bind']
      have hmore : ∀ t < 8 * read.bytes, t / rateBits ≤ read.blocks - 1 := by
        intro t ht
        have hblocks : read.blocks = (read.bytes - 1) / 136 + 1 := rfl
        rw [hblocks, show rateBits = 1088 from rfl]
        omega
      change Except.ok (squeezeStates (absorbStates (spongePerm keys π) 0
          (blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0))
          (blocks shakePadFirst input).length read.bytes) =
        Except.ok (squeezeReading (spongePerm keys π) (blocks shakePadFirst input) read.bytes)
      rw [squeezeStates_absorbStates _ _ (by rw [length_blocks]; omega) _ _ hmore]
    · right
      refine ⟨proposal, ?_, hcell⟩
      simp only [queryReplay, herr, Except.error_bind']

/-- **The replay of a computation under a consistent history** either completes with the honest
result, every cell of its rounds visited, or proposes a cell of its rounds. -/
theorem compReplay_of_consistent {history : CoinHistory} (hcons : Consistent keys history)
    (hlen : history.length < maxVisits) {α : Type} (computation : OracleComp SchemeHashSpec α)
    (hrounds : ∀ t ∈ queries (viewHashes (spongePerm keys π)) computation,
      (roundsOf (spongePerm keys π) t).length ≤ maxRounds) :
    (compReplay π history computation =
        .ok (simulateQ (viewHashes (spongePerm keys π)) computation).run ∧
      ∀ cell ∈ cellsOfRounds keys π (roundsList (spongePerm keys π) computation),
        cell ∈ History.cells history) ∨
    ∃ proposal, compReplay π history computation = .error (some proposal) ∧
      proposal.1.cell ∈ cellsOfRounds keys π (roundsList (spongePerm keys π) computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
    left
    refine ⟨?_, fun _ h ↦
      absurd h (by rw [roundsList_pure, cellsOfRounds_nil]; exact List.not_mem_nil)⟩
    rw [compReplay_pure, simulateQ_pure]
    rfl
  | query_bind t next ih =>
    rw [queries_query_bind] at hrounds
    rw [compReplay_query_bind, roundsList_query_bind, cellsOfRounds_append]
    rcases queryReplay_of_consistent π hcons hlen t (hrounds t List.mem_cons_self) with
      ⟨hok, hcells⟩ | ⟨proposal, herr, hcell⟩
    · rw [hok]
      rcases ih _ fun t' ht' ↦ hrounds t' (List.mem_cons_of_mem _ ht') with
        ⟨hok', hcells'⟩ | ⟨proposal, herr', hcell'⟩
      · left
        refine ⟨?_, ?_⟩
        · show compReplay π history (next _) = _
          rw [hok', simulateQ_bind, simulateQ_spec_query]
          rfl
        · intro cell hcell
          rw [List.mem_append] at hcell
          rcases hcell with hcell | hcell
          · exact hcells _ hcell
          · exact hcells' _ hcell
      · right
        exact ⟨proposal, herr', List.mem_append_right _ hcell'⟩
    · right
      exact ⟨proposal, by rw [herr]; rfl, List.mem_append_left _ hcell⟩

/-! ## The exploration under the keys -/

variable (keys) (seed : MasterSeed)

/-- **The exploration of the path of the honest calls under the keys' values**, `t` steps. -/
noncomputable def honestExploration (t : ℕ) : CoinHistory :=
  (honestRule π seed).explore (tableAnswer (tableOfKeys keys)) t

theorem honestExploration_zero : honestExploration keys π seed 0 = [] :=
  rfl

/-- A step of the path is a proposal of the replay. -/
theorem compReplay_of_honestStep {history : CoinHistory} {proposal : CoinProposal}
    (h : honestStep π seed history = some proposal) :
    compReplay π history (honestCallsOf seed) = .error (some proposal) := by
  unfold honestStep at h
  split at h
  · exact absurd h (by simp)
  · rename_i stop heq
    rw [heq, h]

/-- The exploration under the keys is consistent with them. -/
theorem consistent_honestExploration : ∀ t, Consistent keys (honestExploration keys π seed t)
  | 0 => fun _ _ h ↦
    absurd h (by rw [honestExploration_zero, History.lookup_nil]; simp [emptyLookup])
  | t + 1 => by
    intro cell value h
    rcases hstep : (honestRule π seed).step (honestExploration keys π seed t) with _ | proposal
    · rw [honestExploration, (honestRule π seed).explore_succ_of_none hstep] at h
      exact consistent_honestExploration t cell value h
    · rw [honestExploration, (honestRule π seed).explore_succ_of_some hstep,
        History.lookup_append_singleton,
        lookupStep] at h
      by_cases hc : cell = (proposal.record (tableAnswer (tableOfKeys keys) proposal)).1.cell
      · subst hc
        rw [Function.update_self] at h
        obtain rfl := Option.some.inj h
        rfl
      · rw [Function.update_of_ne hc] at h
        exact consistent_honestExploration t cell value h

/-- The records of the exploration under the keys hold the keys' values. -/
theorem value_honestExploration (t : ℕ) {record : Record CoinIndex SpongeKind.Cell SpongeKind.Val}
    (h : record ∈ honestExploration keys π seed t) :
    record.value = tableOfKeys keys record.1.cell :=
  consistent_honestExploration keys π seed t _ _
    (History.lookup_of_mem _ ((honestRule π seed).cells_nodup _ t) h)

/-- The cells of the exploration under the keys are honest cells, and so it has at most
`3 · honestRoundBound` records. -/
theorem cells_honestExploration_subset :
    ∀ t, ∀ cell ∈ History.cells (honestExploration keys π seed t), cell ∈ honestCells keys π seed
  | 0 => fun _ h ↦
    absurd h (by rw [honestExploration_zero, History.cells_nil]; exact List.not_mem_nil)
  | t + 1 => by
    intro cell h
    have hlen : (honestExploration keys π seed t).length < maxVisits := by
      have hsub := List.subperm_of_subset ((honestRule π seed).cells_nodup _ t)
        (cells_honestExploration_subset t)
      have := hsub.length_le.trans (length_honestCells_le keys π seed)
      rw [History.cells, List.length_map] at this
      show ((honestRule π seed).explore (tableAnswer (tableOfKeys keys)) t).length < maxVisits
      unfold maxVisits
      omega
    rcases hstep : (honestRule π seed).step (honestExploration keys π seed t) with _ | proposal
    · rw [honestExploration, (honestRule π seed).explore_succ_of_none hstep] at h
      exact cells_honestExploration_subset t cell h
    · rw [honestExploration, (honestRule π seed).explore_succ_of_some hstep, History.cells_append,
        History.cells_singleton, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact cells_honestExploration_subset t cell h
      · have herr := compReplay_of_honestStep π seed hstep
        rcases compReplay_of_consistent π (consistent_honestExploration keys π seed t) hlen
          (honestCallsOf seed) (fun t' ht' ↦ length_roundsOf_le_maxRounds keys π seed ht') with
          ⟨hok, -⟩ | ⟨proposal', herr', hcell⟩
        · rw [hok] at herr
          exact absurd herr (by simp)
        · rw [herr'] at herr
          obtain rfl := Option.some.inj (Except.error.inj herr)
          exact hcell

theorem length_honestExploration_lt (t : ℕ) :
    (honestExploration keys π seed t).length < maxVisits := by
  have hsub := List.subperm_of_subset ((honestRule π seed).cells_nodup _ t)
    (cells_honestExploration_subset keys π seed t)
  have := hsub.length_le.trans (length_honestCells_le keys π seed)
  rw [History.cells, List.length_map] at this
  show ((honestRule π seed).explore (tableAnswer (tableOfKeys keys)) t).length < maxVisits
  unfold maxVisits
  omega

/-- **The exploration under the keys is complete after `maxVisits` steps**: the replay of the
honest calls at it returns. -/
theorem honestExploration_complete :
    compReplay π (honestExploration keys π seed maxVisits) (honestCallsOf seed) = .ok () := by
  by_contra hne
  have hsteps : ∀ t < maxVisits,
      (honestRule π seed).step (honestExploration keys π seed t) ≠ none := by
    intro t ht hnone
    have hstat := (honestRule π seed).explore_of_step_none hnone maxVisits ht.le
    rcases compReplay_of_consistent π (consistent_honestExploration keys π seed t)
      (length_honestExploration_lt keys π seed t) (honestCallsOf seed)
      (fun t' ht' ↦ length_roundsOf_le_maxRounds keys π seed ht') with
      ⟨hok, -⟩ | ⟨proposal, herr, -⟩
    · refine hne ?_
      rw [honestExploration, hstat]
      exact hok
    · have hnone' : honestStep π seed (honestExploration keys π seed t) = none := hnone
      unfold honestStep at hnone'
      rw [herr] at hnone'
      exact absurd hnone' (by simp)
  have hlen := (honestRule π seed).length_explore_of_steps _ maxVisits hsteps
  have := length_honestExploration_lt keys π seed maxVisits
  rw [honestExploration] at this
  omega

/-- **The cells of the complete exploration are exactly the honest cells.** -/
theorem mem_cells_honestExploration_iff (cell : Σ kind : SpongeKind, kind.Cell) :
    cell ∈ History.cells (honestExploration keys π seed maxVisits) ↔
      cell ∈ honestCells keys π seed := by
  refine ⟨cells_honestExploration_subset keys π seed maxVisits cell, fun h ↦ ?_⟩
  rcases compReplay_of_consistent π (consistent_honestExploration keys π seed maxVisits)
    (length_honestExploration_lt keys π seed maxVisits) (honestCallsOf seed)
    (fun t' ht' ↦ length_roundsOf_le_maxRounds keys π seed ht') with
    ⟨-, hcells⟩ | ⟨proposal, herr, -⟩
  · exact hcells cell h
  · rw [honestExploration_complete] at herr
    exact absurd herr (by simp)

/-- **The replay at the complete exploration of a computation whose rounds' cells are honest
cells returns the honest answer.** -/
theorem compReplay_honestExploration_of_subset {α : Type}
    (computation : OracleComp SchemeHashSpec α)
    (hcells : ∀ cell ∈ cellsOfRounds keys π (roundsList (spongePerm keys π) computation),
      cell ∈ honestCells keys π seed)
    (hrounds : ∀ t ∈ queries (viewHashes (spongePerm keys π)) computation,
      (roundsOf (spongePerm keys π) t).length ≤ maxRounds) :
    compReplay π (honestExploration keys π seed maxVisits) computation =
      .ok (simulateQ (viewHashes (spongePerm keys π)) computation).run := by
  rcases compReplay_of_consistent π (consistent_honestExploration keys π seed maxVisits)
    (length_honestExploration_lt keys π seed maxVisits) computation hrounds with
    ⟨hok, -⟩ | ⟨proposal, herr, hcell⟩
  · exact hok
  · have hfresh := (proposed_of_compReplay _ herr).1
    exact absurd ((mem_cells_honestExploration_iff keys π seed _).2 (hcells _ hcell)) hfresh

end scheme

end leanSphincs.Quantum
