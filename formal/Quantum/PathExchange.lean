module

public import Quantum.AdaptiveView

@[expose] public section

/-!
# The exchange of a table's values along a path with coins

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. The lazy sampling of the
hardwired game needs the hidden values as coordinates of a product: the values of the honest
table at the cells of the honest rounds, one coordinate per structural round of every honest
call (its *coins*), against the rest of the table. The cells of the honest rounds are not fixed:
each round's cells depend on the values of the rounds before it. This file builds the exchange
generically, for any adaptive path.

* **Tables, coins, visits** over kinds of cells (`PathTable`, `PathCoins`, `Visit`, `Record`,
  `History`): a table holds a value at every cell of every kind, the coins a value at every
  index of every kind; a visit names a kind, an index and a cell; a history records the visits
  made with the values found.
* **A path** (`PathRule`): from a history, the next visit or the end, proposing a cell not yet
  visited and an index not yet used, with a bound on its length. `PathRule.explore answer t`:
  the history after `t` steps when the values found are those of the answer policy `answer`,
  the table's values at the cells (`tableAnswer`) or the coins at the indices (`coinAnswer`).
* **The exchange** (`PathRule.exchange`): the table with the coins written at the cells of its
  path, with the coins replaced by the values the path found (`swap`); its inverse explores the
  path under the coin policy (`unswap`). The explorations behind the two directions have the same
  records (`explore_coinAnswer_swap`, `explore_tableAnswer_unswap`): the path of the exchanged
  table under its own values is the path of the coins, which is what lets the later parts read
  the honest rounds of the exchanged table off the coins.

**Status.** A combinatorial bijection; no security theorem is proved here.
-/

namespace leanSphincs.Quantum

section exchange

variable {Kind : Type} [DecidableEq Kind] {Index Cell : Kind → Type} {Val : Kind → Type}
  [∀ k, DecidableEq (Index k)] [∀ k, DecidableEq (Cell k)]

/-- **A table**: a value at every cell of every kind. -/
abbrev PathTable (Cell Val : Kind → Type) : Type := (cell : Σ k, Cell k) → Val cell.1

/-- **The coins**: a value at every index of every kind. -/
abbrev PathCoins (Index Val : Kind → Type) : Type := (index : Σ k, Index k) → Val index.1

/-- **A visit**: a kind, an index of that kind and a cell of that kind. -/
abbrev Visit (Index Cell : Kind → Type) : Type := Σ k, Index k × Cell k

/-- The index of a visit. -/
abbrev Visit.index (visit : Visit Index Cell) : Σ k, Index k := ⟨visit.1, visit.2.1⟩

/-- The cell of a visit. -/
abbrev Visit.cell (visit : Visit Index Cell) : Σ k, Cell k := ⟨visit.1, visit.2.2⟩

/-- **A record**: a visit with the value found. -/
abbrev Record (Index Cell Val : Kind → Type) : Type := Σ visit : Visit Index Cell, Val visit.1

/-- **A history**: the records of the visits made, in order. -/
abbrev History (Index Cell Val : Kind → Type) : Type := List (Record Index Cell Val)

/-- The cells a history visited. -/
def History.cells (history : History Index Cell Val) : List (Σ k, Cell k) :=
  history.map fun record ↦ record.1.cell

/-- The indices a history used. -/
def History.indices (history : History Index Cell Val) : List (Σ k, Index k) :=
  history.map fun record ↦ record.1.index

theorem History.cells_nil : History.cells ([] : History Index Cell Val) = [] := rfl

theorem History.cells_append (history history' : History Index Cell Val) :
    History.cells (history ++ history') = History.cells history ++ History.cells history' :=
  List.map_append

theorem History.cells_cons (record : Record Index Cell Val) (history : History Index Cell Val) :
    History.cells (record :: history) = record.1.cell :: History.cells history := rfl

theorem History.cells_singleton (record : Record Index Cell Val) :
    History.cells [record] = [record.1.cell] := rfl

theorem History.indices_nil : History.indices ([] : History Index Cell Val) = [] := rfl

theorem History.indices_append (history history' : History Index Cell Val) :
    History.indices (history ++ history') = History.indices history ++ History.indices history' :=
  List.map_append

theorem History.indices_cons (record : Record Index Cell Val)
    (history : History Index Cell Val) :
    History.indices (record :: history) = record.1.index :: History.indices history := rfl

theorem History.indices_singleton (record : Record Index Cell Val) :
    History.indices [record] = [record.1.index] := rfl

theorem History.mem_cells_of_mem {history : History Index Cell Val}
    {record : Record Index Cell Val} (h : record ∈ history) :
    record.1.cell ∈ History.cells history :=
  List.mem_map.2 ⟨record, h, rfl⟩

theorem History.mem_indices_of_mem {history : History Index Cell Val}
    {record : Record Index Cell Val} (h : record ∈ history) :
    record.1.index ∈ History.indices history :=
  List.mem_map.2 ⟨record, h, rfl⟩

/-- **The answer policy of a table**: the value at the visit's cell. -/
def tableAnswer (table : PathTable Cell Val) (visit : Visit Index Cell) : Val visit.1 :=
  table visit.cell

/-- **The answer policy of the coins**: the coin at the visit's index. -/
def coinAnswer (coins : PathCoins Index Val) (visit : Visit Index Cell) : Val visit.1 :=
  coins visit.index

/-- **A path**: the next visit from a history, or its end; it proposes a cell not yet visited and
an index not yet used. -/
structure PathRule (Index Cell Val : Kind → Type) where
  /-- The next visit from the history, `none` at the end. -/
  step : History Index Cell Val → Option (Visit Index Cell)
  /-- The proposed cell is not yet visited. -/
  fresh : ∀ history visit, step history = some visit → visit.cell ∉ History.cells history
  /-- The proposed index is not yet used. -/
  nodup : ∀ history visit, step history = some visit → visit.index ∉ History.indices history

variable (rule : PathRule Index Cell Val)

/-- **The exploration of the path under an answer policy**: `t` steps, each recording the next
visit with the value the policy gives it. -/
def PathRule.explore (answer : (visit : Visit Index Cell) → Val visit.1) :
    ℕ → History Index Cell Val
  | 0 => []
  | t + 1 =>
    match rule.step (explore answer t) with
    | none => explore answer t
    | some visit => explore answer t ++ [⟨visit, answer visit⟩]

theorem PathRule.explore_zero (answer : (visit : Visit Index Cell) → Val visit.1) :
    rule.explore answer 0 = [] :=
  rfl

theorem PathRule.explore_succ_of_none {answer : (visit : Visit Index Cell) → Val visit.1} {t : ℕ}
    (h : rule.step (rule.explore answer t) = none) :
    rule.explore answer (t + 1) = rule.explore answer t := by
  rw [PathRule.explore, h]

theorem PathRule.explore_succ_of_some {answer : (visit : Visit Index Cell) → Val visit.1} {t : ℕ}
    {visit : Visit Index Cell} (h : rule.step (rule.explore answer t) = some visit) :
    rule.explore answer (t + 1) = rule.explore answer t ++ [⟨visit, answer visit⟩] := by
  rw [PathRule.explore, h]

/-- An exploration is a prefix of every longer one. -/
theorem PathRule.explore_prefix (answer : (visit : Visit Index Cell) → Val visit.1) (t : ℕ) :
    ∀ t', t ≤ t' → rule.explore answer t <+: rule.explore answer t'
  | 0, h => by
    rw [Nat.le_zero.mp h]
  | t' + 1, h => by
    rcases Nat.eq_or_lt_of_le h with h | h
    · rw [h]
    · refine (explore_prefix answer t t' (Nat.lt_succ_iff.mp h)).trans ?_
      rcases hstep : rule.step (rule.explore answer t') with _ | visit
      · rw [rule.explore_succ_of_none hstep]
      · rw [rule.explore_succ_of_some hstep]
        exact List.prefix_append _ _

/-- The record of a step lies in every longer exploration. -/
theorem PathRule.mem_explore_of_step {answer : (visit : Visit Index Cell) → Val visit.1} {t : ℕ}
    {visit : Visit Index Cell} (h : rule.step (rule.explore answer t) = some visit) {t' : ℕ}
    (ht : t < t') : (⟨visit, answer visit⟩ : Record Index Cell Val) ∈ rule.explore answer t' := by
  refine (rule.explore_prefix answer (t + 1) t' ht).subset ?_
  rw [rule.explore_succ_of_some h]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- The cells of an exploration are distinct. -/
theorem PathRule.cells_nodup (answer : (visit : Visit Index Cell) → Val visit.1) :
    ∀ t : ℕ, (rule.explore answer t).cells.Nodup
  | 0 => List.nodup_nil
  | t + 1 => by
    rcases hstep : rule.step (rule.explore answer t) with _ | visit
    · rw [rule.explore_succ_of_none hstep]
      exact cells_nodup answer t
    · rw [rule.explore_succ_of_some hstep, History.cells_append, History.cells_singleton]
      exact (cells_nodup answer t).append (List.nodup_singleton _)
        (List.disjoint_singleton.2 (rule.fresh _ _ hstep))

/-- The indices of an exploration are distinct. -/
theorem PathRule.indices_nodup (answer : (visit : Visit Index Cell) → Val visit.1) :
    ∀ t : ℕ, (rule.explore answer t).indices.Nodup
  | 0 => List.nodup_nil
  | t + 1 => by
    rcases hstep : rule.step (rule.explore answer t) with _ | visit
    · rw [rule.explore_succ_of_none hstep]
      exact indices_nodup answer t
    · rw [rule.explore_succ_of_some hstep, History.indices_append, History.indices_singleton]
      exact (indices_nodup answer t).append (List.nodup_singleton _)
        (List.disjoint_singleton.2 (rule.nodup _ _ hstep))

/-- **Two policies agreeing at the visits of the exploration explore alike.** -/
theorem PathRule.explore_eq_of_answer_eq {answer answer' : (visit : Visit Index Cell) → Val visit.1}
    {N : ℕ} (h : ∀ t < N, ∀ visit, rule.step (rule.explore answer t) = some visit →
      answer visit = answer' visit) :
    ∀ t ≤ N, rule.explore answer t = rule.explore answer' t
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := explore_eq_of_answer_eq h t (Nat.le_of_succ_le ht)
    rcases hstep : rule.step (rule.explore answer t) with _ | visit
    · rw [rule.explore_succ_of_none hstep, ih]
      rw [ih] at hstep
      rw [rule.explore_succ_of_none hstep]
    · rw [rule.explore_succ_of_some hstep, ih, h t ht visit hstep]
      rw [ih] at hstep
      rw [rule.explore_succ_of_some hstep]

/-! ## Writing the coins into a table and the table's values into the coins -/

/-- **The table with the coins at the cells of a history**: the coin at the record's index, at the
record's cell. -/
def writeTable (coins : PathCoins Index Val) (history : History Index Cell Val)
    (table : PathTable Cell Val) : PathTable Cell Val :=
  history.foldl (fun table record ↦ Function.update table record.1.cell (coins record.1.index))
    table

/-- **The coins with the table's values at the indices of a history**: the table's value at the
record's cell, at the record's index. -/
def writeCoins (table : PathTable Cell Val) (history : History Index Cell Val)
    (coins : PathCoins Index Val) : PathCoins Index Val :=
  history.foldl (fun coins record ↦ Function.update coins record.1.index (table record.1.cell))
    coins

theorem writeTable_nil (coins : PathCoins Index Val) (table : PathTable Cell Val) :
    writeTable coins [] table = table :=
  rfl

theorem writeTable_cons (coins : PathCoins Index Val) (record : Record Index Cell Val)
    (history : History Index Cell Val) (table : PathTable Cell Val) :
    writeTable coins (record :: history) table =
      writeTable coins history (Function.update table record.1.cell (coins record.1.index)) :=
  rfl

theorem writeCoins_nil (table : PathTable Cell Val) (coins : PathCoins Index Val) :
    writeCoins table [] coins = coins :=
  rfl

theorem writeCoins_cons (table : PathTable Cell Val) (record : Record Index Cell Val)
    (history : History Index Cell Val) (coins : PathCoins Index Val) :
    writeCoins table (record :: history) coins =
      writeCoins table history (Function.update coins record.1.index (table record.1.cell)) :=
  rfl

/-- A cell the history did not visit keeps the table's value. -/
theorem writeTable_apply_of_not_mem (coins : PathCoins Index Val) :
    ∀ (history : History Index Cell Val) (table : PathTable Cell Val) {cell : Σ k, Cell k},
      cell ∉ History.cells history → writeTable coins history table cell = table cell
  | [], _, _, _ => rfl
  | record :: history, table, cell, h => by
    rw [writeTable_cons, writeTable_apply_of_not_mem coins history _
      (fun h' ↦ h (List.mem_cons_of_mem _ h'))]
    exact Function.update_of_ne
      (fun h' ↦ h (by rw [h', History.cells_cons]; exact List.mem_cons_self)) _ _

/-- A cell the history visited holds the coin at the record's index, when the cells are
distinct. -/
theorem writeTable_apply_of_mem (coins : PathCoins Index Val) :
    ∀ (history : History Index Cell Val) (table : PathTable Cell Val),
      (History.cells history).Nodup →
      ∀ record ∈ history, writeTable coins history table record.1.cell = coins record.1.index
  | [], _, _, _, h => absurd h List.not_mem_nil
  | record' :: history, table, hnodup, record, h => by
    rw [writeTable_cons]
    rw [History.cells_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.1 h with rfl | h
    · rw [writeTable_apply_of_not_mem coins history _ hnodup.1, Function.update_self]
    · exact writeTable_apply_of_mem coins history _ hnodup.2 record h

/-- An index the history did not use keeps its coin. -/
theorem writeCoins_apply_of_not_mem (table : PathTable Cell Val) :
    ∀ (history : History Index Cell Val) (coins : PathCoins Index Val) {index : Σ k, Index k},
      index ∉ History.indices history → writeCoins table history coins index = coins index
  | [], _, _, _ => rfl
  | record :: history, coins, index, h => by
    rw [writeCoins_cons, writeCoins_apply_of_not_mem table history _
      (fun h' ↦ h (List.mem_cons_of_mem _ h'))]
    exact Function.update_of_ne
      (fun h' ↦ h (by rw [h', History.indices_cons]; exact List.mem_cons_self)) _ _

/-- An index the history used holds the table's value at the record's cell, when the indices are
distinct. -/
theorem writeCoins_apply_of_mem (table : PathTable Cell Val) :
    ∀ (history : History Index Cell Val) (coins : PathCoins Index Val),
      (History.indices history).Nodup →
      ∀ record ∈ history, writeCoins table history coins record.1.index = table record.1.cell
  | [], _, _, _, h => absurd h List.not_mem_nil
  | record' :: history, coins, hnodup, record, h => by
    rw [writeCoins_cons]
    rw [History.indices_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.1 h with rfl | h
    · rw [writeCoins_apply_of_not_mem table history _ hnodup.1, Function.update_self]
    · exact writeCoins_apply_of_mem table history _ hnodup.2 record h

/-! ## The exchange -/

variable (N : ℕ)

/-- **The exchange along the table's path**: the coins written at the cells the path visits under
the table's values, and those values at the coins' indices. -/
def PathRule.swap (pair : PathTable Cell Val × PathCoins Index Val) :
    PathTable Cell Val × PathCoins Index Val :=
  (writeTable pair.2 (rule.explore (tableAnswer pair.1) N) pair.1,
    writeCoins pair.1 (rule.explore (tableAnswer pair.1) N) pair.2)

/-- **The exchange along the coins' path**: the coins written at the cells the path visits under
the coins, and the table's values there at the coins' indices. -/
def PathRule.unswap (pair : PathTable Cell Val × PathCoins Index Val) :
    PathTable Cell Val × PathCoins Index Val :=
  (writeTable pair.2 (rule.explore (coinAnswer pair.2) N) pair.1,
    writeCoins pair.1 (rule.explore (coinAnswer pair.2) N) pair.2)

/-- **The coins of a swap explore the table's path**: the exchanged coins hold the values the
table's path found. -/
theorem PathRule.explore_coinAnswer_swap (pair : PathTable Cell Val × PathCoins Index Val) :
    rule.explore (coinAnswer (rule.swap N pair).2) N = rule.explore (tableAnswer pair.1) N := by
  symm
  refine rule.explore_eq_of_answer_eq (fun t ht visit hstep ↦ ?_) N le_rfl
  exact (writeCoins_apply_of_mem pair.1 _ pair.2 (rule.indices_nodup _ N)
    ⟨visit, tableAnswer pair.1 visit⟩ (rule.mem_explore_of_step hstep ht)).symm

/-- **The table of an unswap explores the coins' path**: the exchanged table holds the coins at
the cells the coins' path visits. -/
theorem PathRule.explore_tableAnswer_unswap (pair : PathTable Cell Val × PathCoins Index Val) :
    rule.explore (tableAnswer (rule.unswap N pair).1) N = rule.explore (coinAnswer pair.2) N := by
  symm
  refine rule.explore_eq_of_answer_eq (fun t ht visit hstep ↦ ?_) N le_rfl
  exact (writeTable_apply_of_mem pair.2 _ pair.1 (rule.cells_nodup _ N)
    ⟨visit, coinAnswer pair.2 visit⟩ (rule.mem_explore_of_step hstep ht)).symm

theorem PathRule.unswap_swap (pair : PathTable Cell Val × PathCoins Index Val) :
    rule.unswap N (rule.swap N pair) = pair := by
  obtain ⟨table, coins⟩ := pair
  have hpath := rule.explore_coinAnswer_swap N (table, coins)
  refine Prod.ext (funext fun cell ↦ ?_) (funext fun index ↦ ?_)
  · show writeTable (writeCoins table (rule.explore (tableAnswer table) N) coins)
      (rule.explore (coinAnswer (rule.swap N (table, coins)).2) N)
      (writeTable coins (rule.explore (tableAnswer table) N) table) cell = table cell
    rw [hpath]
    by_cases hcell : cell ∈ (rule.explore (tableAnswer table) N).cells
    · obtain ⟨record, hrecord, rfl⟩ := List.mem_map.1 hcell
      rw [writeTable_apply_of_mem _ _ _ (rule.cells_nodup _ N) record hrecord,
        writeCoins_apply_of_mem _ _ _ (rule.indices_nodup _ N) record hrecord]
    · rw [writeTable_apply_of_not_mem _ _ _ hcell, writeTable_apply_of_not_mem _ _ _ hcell]
  · show writeCoins (writeTable coins (rule.explore (tableAnswer table) N) table)
      (rule.explore (coinAnswer (rule.swap N (table, coins)).2) N)
      (writeCoins table (rule.explore (tableAnswer table) N) coins) index = coins index
    rw [hpath]
    by_cases hindex : index ∈ (rule.explore (tableAnswer table) N).indices
    · obtain ⟨record, hrecord, rfl⟩ := List.mem_map.1 hindex
      rw [writeCoins_apply_of_mem _ _ _ (rule.indices_nodup _ N) record hrecord,
        writeTable_apply_of_mem _ _ _ (rule.cells_nodup _ N) record hrecord]
    · rw [writeCoins_apply_of_not_mem _ _ _ hindex, writeCoins_apply_of_not_mem _ _ _ hindex]

theorem PathRule.swap_unswap (pair : PathTable Cell Val × PathCoins Index Val) :
    rule.swap N (rule.unswap N pair) = pair := by
  obtain ⟨table, coins⟩ := pair
  have hpath := rule.explore_tableAnswer_unswap N (table, coins)
  refine Prod.ext (funext fun cell ↦ ?_) (funext fun index ↦ ?_)
  · show writeTable (writeCoins table (rule.explore (coinAnswer coins) N) coins)
      (rule.explore (tableAnswer (rule.unswap N (table, coins)).1) N)
      (writeTable coins (rule.explore (coinAnswer coins) N) table) cell = table cell
    rw [hpath]
    by_cases hcell : cell ∈ (rule.explore (coinAnswer coins) N).cells
    · obtain ⟨record, hrecord, rfl⟩ := List.mem_map.1 hcell
      rw [writeTable_apply_of_mem _ _ _ (rule.cells_nodup _ N) record hrecord,
        writeCoins_apply_of_mem _ _ _ (rule.indices_nodup _ N) record hrecord]
    · rw [writeTable_apply_of_not_mem _ _ _ hcell, writeTable_apply_of_not_mem _ _ _ hcell]
  · show writeCoins (writeTable coins (rule.explore (coinAnswer coins) N) table)
      (rule.explore (tableAnswer (rule.unswap N (table, coins)).1) N)
      (writeCoins table (rule.explore (coinAnswer coins) N) coins) index = coins index
    rw [hpath]
    by_cases hindex : index ∈ (rule.explore (coinAnswer coins) N).indices
    · obtain ⟨record, hrecord, rfl⟩ := List.mem_map.1 hindex
      rw [writeCoins_apply_of_mem _ _ _ (rule.indices_nodup _ N) record hrecord,
        writeTable_apply_of_mem _ _ _ (rule.cells_nodup _ N) record hrecord]
    · rw [writeCoins_apply_of_not_mem _ _ _ hindex, writeCoins_apply_of_not_mem _ _ _ hindex]

/-- **The exchange**, as a bijection of the pairs of a table and coins. -/
def PathRule.exchange : PathTable Cell Val × PathCoins Index Val ≃
    PathTable Cell Val × PathCoins Index Val where
  toFun := rule.swap N
  invFun := rule.unswap N
  left_inv := rule.unswap_swap N
  right_inv := rule.swap_unswap N

theorem PathRule.exchange_apply (pair : PathTable Cell Val × PathCoins Index Val) :
    rule.exchange N pair = rule.swap N pair :=
  rfl

theorem PathRule.exchange_symm_apply (pair : PathTable Cell Val × PathCoins Index Val) :
    (rule.exchange N).symm pair = rule.unswap N pair :=
  rfl

end exchange

end leanSphincs.Quantum
