module

public import Quantum.SeedStageFraction
public import Quantum.PublicEvaluation

@[expose] public section

/-!
# The chains against the rounds of a computation

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 7. `Quantum/SeedStageFraction.lean`
counts the tables at which a hidden position of a seed derivation is the capacity a public
*one-block* cell's round reads `rateKey` at, for a list of cells fixed in advance. The honest
algorithms' Keccak-256 calls are neither one block (the leaf hashes absorb `v n` bytes of chain
ends) nor fixed in advance: every payload is a function of the answers to the earlier calls,
that is, of the permutation. This file counts the tables at which a hidden position is a
capacity some round of some Keccak-256 call *of a computation* reads `rateKey` at, by exploring
the permutation adaptively: the chains of the derivations first, then the rounds of the
computation, each the first round of the computation not yet explored.

* **The rounds.** `absorbInputs φ state blocks`, the states entering the permutation while
  absorbing `blocks` from `state` (`roundCapacities_eq_map_absorbInputs`: the capacities the
  rounds read `rateKey` at are the capacities of their outputs); `roundsOf φ t`, the rounds of
  a query (a SHAKE256 call's squeeze rounds absorb zero blocks); `viewHashes_eq_of_agree`: the
  answer to a query depends on the permutation at its rounds alone; `roundsList φ computation`,
  the rounds of a computation, in order.
* **The lazy replay.** `find?_roundsList_eq_of_agree`: two permutations agreeing off a
  predicate on the rounds find the same first round satisfying it, and make the same queries
  and rounds when none does (the rounds and the answers agree up to it); `firstFresh φ
  computation history`: the first round of the computation under `φ` that is no input of the
  history; **`firstFresh_eq_of_agree`**: two permutations agreeing on the history's inputs have
  the same first fresh round. So `computationNext computation history`, the first fresh round
  under some permutation extending the history (`extending`), is a function of the history alone
  and equals the first fresh round under the permutation explored (`computationNext_explore`).
* **The exploration.** `honestNext seed computation`: the `chainSteps = |KeygenDomain| ·
  derivationBlocks` chain steps first, then the computation's rounds. Every round of the
  computation is an input of the history after as many steps as there are rounds
  (`getElem_roundsList_mem_inputs`): a step's input is fresh by construction.
* **The first hit.** `BadCapacity φ seed capacity`: `0` or the capacity of a chain output.
  `hitsBefore_of_mem_roundsList`: a round whose output has a bad capacity and which is no chain
  input is a fresh hit at the step that explored it. `hitsBefore_of_bad_round`: for a
  Keccak-256 call of the computation whose first block is no staged cell at the chain parameter,
  a round whose output has a bad capacity gives a hit: a round equal to a chain input at round
  `0` is the call's first block (excluded) or carries a nonzero capacity read off the previous
  round, whose output then has a bad capacity (one round earlier); equal to a later chain
  input, it is a chain hit or again one round earlier.
* **The count.** `BadKeccakRound θ computation`: some Keccak-256 call of the computation has a
  round capacity at a hidden position; `card_filter_le_sum_card_hitsBefore`, bad tables counted
  through bad permutations at a seed, for any exploration;
  **`fraction_bad_keccak`**: for a family of computations (one per seed) with `N` rounds at most
  and first blocks no staged cells, the tables outside the good set of the seed stage or with a
  bad Keccak-256 round are at most an `n'² / 2^511` fraction, `n' = chainSteps + N ≤ 2^1599`.
  The computations of key generation, with the shapes of their queries
  (`Quantum/HonestQueries.lean`) and the number of their rounds, are to be supplied.

**Status.** This file states no security bound: it counts tables. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset OracleComp OracleSpec
open scoped ENNReal
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

namespace leanSphincs.Quantum

/-! ## The rounds of an absorption -/

section absorbInputs

variable {Rate Capacity : Type} [AddCommGroup Rate] [AddCommGroup Capacity]

/-- **The states entering the permutation** while absorbing `blocks` from `state`. -/
def absorbInputs (φ : Equiv.Perm (Rate × Capacity)) :
    Rate × Capacity → List Rate → List (Rate × Capacity)
  | _, [] => []
  | state, block :: rest =>
    (state.1 + block, state.2) :: absorbInputs φ (absorbStep φ state block) rest

variable (φ φ' : Equiv.Perm (Rate × Capacity))

theorem absorbInputs_nil (state : Rate × Capacity) : absorbInputs φ state [] = [] :=
  rfl

theorem absorbInputs_cons (state : Rate × Capacity) (block : Rate) (rest : List Rate) :
    absorbInputs φ state (block :: rest) =
      (state.1 + block, state.2) :: absorbInputs φ (absorbStep φ state block) rest :=
  rfl

theorem absorbInputs_append :
    ∀ (state : Rate × Capacity) (blocks blocks' : List Rate),
      absorbInputs φ state (blocks ++ blocks') =
        absorbInputs φ state blocks ++ absorbInputs φ (absorbFrom φ state blocks) blocks'
  | _, [], _ => rfl
  | state, block :: rest, blocks' => by
    rw [List.cons_append, absorbInputs_cons, absorbInputs_cons,
      absorbInputs_append _ rest blocks', absorbFrom_cons, List.cons_append]

/-- **Two permutations agreeing on the rounds absorb alike.** -/
theorem absorbInputs_eq_of_agree :
    ∀ (state : Rate × Capacity) (blocks : List Rate),
      (∀ x ∈ absorbInputs φ state blocks, φ' x = φ x) →
        absorbInputs φ' state blocks = absorbInputs φ state blocks ∧
          absorbFrom φ' state blocks = absorbFrom φ state blocks
  | _, [], _ => ⟨rfl, rfl⟩
  | state, block :: rest, h => by
    have hstep : absorbStep φ' state block = absorbStep φ state block :=
      h _ (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := absorbInputs_eq_of_agree (absorbStep φ state block) rest
      fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    refine ⟨?_, ?_⟩
    · rw [absorbInputs_cons, absorbInputs_cons, hstep, h1]
    · rw [absorbFrom_cons, absorbFrom_cons, hstep, h2]

/-- **Two permutations agreeing off the predicate find the same first round satisfying it.** -/
theorem find?_absorbInputs_eq (p : Rate × Capacity → Bool)
    (hp : ∀ x, p x = false → φ' x = φ x) :
    ∀ (state : Rate × Capacity) (blocks : List Rate),
      (absorbInputs φ' state blocks).find? p = (absorbInputs φ state blocks).find? p
  | _, [] => rfl
  | state, block :: rest => by
    rw [absorbInputs_cons, absorbInputs_cons]
    cases hx : p (state.1 + block, state.2) with
    | true => rw [List.find?_cons_of_pos hx, List.find?_cons_of_pos hx]
    | false =>
      rw [List.find?_cons_of_neg (by rw [hx]; exact Bool.false_ne_true),
        List.find?_cons_of_neg (by rw [hx]; exact Bool.false_ne_true),
        show absorbStep φ' state block = absorbStep φ state block from hp _ hx]
      exact find?_absorbInputs_eq p hp _ rest

end absorbInputs

section roundCapacities

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Capacity]

/-- **The capacities the rounds read `rateKey` at** are the capacities of the outputs at the
round inputs. -/
theorem roundCapacities_eq_map_absorbInputs (keys : SpongeKeys Rate Capacity)
    (inner : Equiv.Perm (Rate × Capacity)) :
    ∀ (state : Rate × Capacity) (blocks : List Rate),
      roundCapacities keys inner state blocks =
        (absorbInputs (spongePerm keys inner) state blocks).map fun x ↦
          (spongePerm keys inner x).2
  | _, [] => rfl
  | state, block :: rest => by
    rw [roundCapacities, absorbInputs_cons, List.map_cons,
      roundCapacities_eq_map_absorbInputs keys inner _ rest]
    congr 1

end roundCapacities

variable [Params]

/-! ## The rounds of a query and of a computation -/

/-- **The rounds of a query**: the states entering the permutation while absorbing its blocks,
and, for a SHAKE256 call, while squeezing the rates its read needs (zero blocks). -/
def roundsOf (φ : Equiv.Perm SpongeState) : SchemeHashSpec.Domain → List SpongeState
  | .inl input => absorbInputs φ 0 (blocks padFirst input)
  | .inr (input, read) =>
    absorbInputs φ 0 (blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0)

theorem roundsOf_inl (φ : Equiv.Perm SpongeState) (input : HashInput) :
    roundsOf φ (.inl input) = absorbInputs φ 0 (blocks padFirst input) :=
  rfl

theorem roundsOf_inr (φ : Equiv.Perm SpongeState) (input : HashInput) (read : ShakeRead) :
    roundsOf φ (.inr (input, read)) =
      absorbInputs φ 0 (blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0) :=
  rfl

/-- The squeeze of a read reads its rates from the rounds of the read. -/
theorem squeezeReading_eq_of_agree (φ φ' : Equiv.Perm SpongeState) (input : HashInput)
    (read : ShakeRead) (h : ∀ x ∈ roundsOf φ (.inr (input, read)), φ' x = φ x) :
    squeezeReading φ' (blocks shakePadFirst input) read.bytes =
      squeezeReading φ (blocks shakePadFirst input) read.bytes := by
  rw [squeezeReading, squeezeReading]
  congr 1
  funext t
  split_ifs with ht
  · have hblocks : read.blocks = (read.bytes - 1) / 136 + 1 := rfl
    have hle : t.val / rateBits ≤ read.blocks - 1 := by
      rw [hblocks, show rateBits = 1088 from rfl]
      omega
    have hsplit : blocks shakePadFirst input ++ List.replicate (read.blocks - 1) 0 =
        (blocks shakePadFirst input ++ List.replicate (t.val / rateBits) 0) ++
          List.replicate (read.blocks - 1 - t.val / rateBits) 0 := by
      rw [List.append_assoc, List.replicate_append_replicate, Nat.add_sub_cancel' hle]
    have hagree : ∀ x ∈ absorbInputs φ 0
        (blocks shakePadFirst input ++ List.replicate (t.val / rateBits) 0), φ' x = φ x := by
      intro x hx
      refine h x ?_
      rw [roundsOf_inr, hsplit, absorbInputs_append]
      exact List.mem_append_left _ hx
    obtain ⟨-, h2⟩ := absorbInputs_eq_of_agree φ φ' 0 _ hagree
    rw [spongeOutput, spongeOutput, absorbBlocks, absorbBlocks, h2]
  · rfl

/-- **The answer to a query depends on the permutation at its rounds alone.** -/
theorem viewHashes_eq_of_agree (φ φ' : Equiv.Perm SpongeState) (t : SchemeHashSpec.Domain)
    (h : ∀ x ∈ roundsOf φ t, φ' x = φ x) : viewHashes φ' t = viewHashes φ t := by
  cases t with
  | inl input =>
    obtain ⟨-, h2⟩ := absorbInputs_eq_of_agree φ φ' 0 (blocks padFirst input) h
    simp only [viewHashes]
    rw [spongeOutput, spongeOutput, absorbBlocks, absorbBlocks, h2]
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    simp only [viewHashes]
    rw [squeezeReading_eq_of_agree φ φ' input read h]

theorem roundsOf_eq_of_agree (φ φ' : Equiv.Perm SpongeState) (t : SchemeHashSpec.Domain)
    (h : ∀ x ∈ roundsOf φ t, φ' x = φ x) : roundsOf φ' t = roundsOf φ t := by
  cases t with
  | inl input => exact (absorbInputs_eq_of_agree φ φ' 0 _ h).1
  | inr pair =>
    obtain ⟨input, read⟩ := pair
    exact (absorbInputs_eq_of_agree φ φ' 0 _ h).1

/-- **The rounds of a computation** under a permutation, in the order made. -/
def roundsList (φ : Equiv.Perm SpongeState) {α : Type} (computation : OracleComp SchemeHashSpec α) :
    List SpongeState :=
  (queries (viewHashes φ) computation).flatMap (roundsOf φ)

theorem roundsList_pure (φ : Equiv.Perm SpongeState) {α : Type} (value : α) :
    roundsList φ (pure value : OracleComp SchemeHashSpec α) = [] :=
  rfl

theorem roundsList_query_bind (φ : Equiv.Perm SpongeState) {α : Type} (t : SchemeHashSpec.Domain)
    (continuation : SchemeHashSpec.Range t → OracleComp SchemeHashSpec α) :
    roundsList φ (liftM (SchemeHashSpec.query t) >>= continuation) =
      roundsOf φ t ++ roundsList φ (continuation (viewHashes φ t).run) := by
  rw [roundsList, queries_query_bind, List.flatMap_cons]
  rfl

theorem mem_roundsList_of_mem (φ : Equiv.Perm SpongeState) {α : Type}
    {computation : OracleComp SchemeHashSpec α} {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries (viewHashes φ) computation) {x : SpongeState} (hx : x ∈ roundsOf φ t) :
    x ∈ roundsList φ computation :=
  List.mem_flatMap.2 ⟨t, ht, hx⟩

/-! ## The lazy replay -/

open scoped Classical in
/-- A state is no input of the history (decided classically, so that no proof ever evaluates an
equality of sponge states). -/
noncomputable def notInputOf (history : List (SpongeState × SpongeState)) (x : SpongeState) :
    Bool :=
  decide (x ∉ inputs history)

theorem notInputOf_eq_true_iff (history : List (SpongeState × SpongeState)) (x : SpongeState) :
    notInputOf history x = true ↔ x ∉ inputs history := by
  rw [notInputOf]
  exact decide_eq_true_iff

theorem notInputOf_eq_false_iff (history : List (SpongeState × SpongeState)) (x : SpongeState) :
    notInputOf history x = false ↔ x ∈ inputs history := by
  rw [notInputOf, decide_eq_false_iff_not, not_not]

/-- **The first round of a computation that is no input of the history**, under a
permutation. -/
noncomputable def firstFresh (φ : Equiv.Perm SpongeState) {α : Type}
    (computation : OracleComp SchemeHashSpec α) (history : List (SpongeState × SpongeState)) :
    Option SpongeState :=
  (roundsList φ computation).find? (notInputOf history)

/-- **Two permutations agreeing off a predicate find the same first round satisfying it**, and
when none does, they make the same queries and the same rounds: the rounds and the answers of
the computation agree up to the first round satisfying the predicate. -/
theorem find?_roundsList_eq_of_agree (φ φ' : Equiv.Perm SpongeState) (p : SpongeState → Bool)
    (hp : ∀ x, p x = false → φ' x = φ x) {α : Type} (computation : OracleComp SchemeHashSpec α) :
    (roundsList φ' computation).find? p = (roundsList φ computation).find? p ∧
      ((roundsList φ computation).find? p = none →
        queries (viewHashes φ') computation = queries (viewHashes φ) computation ∧
          roundsList φ' computation = roundsList φ computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
    rw [roundsList_pure, roundsList_pure, queries_pure, queries_pure, List.find?_nil]
    exact ⟨rfl, fun _ ↦ ⟨rfl, rfl⟩⟩
  | query_bind t next ih =>
    rw [roundsList_query_bind, roundsList_query_bind, List.find?_append, List.find?_append]
    have hfind : (roundsOf φ' t).find? p = (roundsOf φ t).find? p := by
      cases t with
      | inl input => exact find?_absorbInputs_eq φ φ' _ hp _ _
      | inr pair =>
        obtain ⟨input, read⟩ := pair
        exact find?_absorbInputs_eq φ φ' _ hp _ _
    rw [hfind]
    cases hnone : (roundsOf φ t).find? p with
    | some x =>
      refine ⟨by rw [Option.some_or, Option.some_or], fun h ↦ ?_⟩
      rw [Option.some_or] at h
      exact absurd h (Option.some_ne_none x)
    | none =>
      have hall : ∀ x ∈ roundsOf φ t, φ' x = φ x := fun x hx ↦
        hp x (Bool.eq_false_iff.2 (List.find?_eq_none.1 hnone x hx))
      have hanswer := viewHashes_eq_of_agree φ φ' t hall
      rw [hanswer, Option.none_or, Option.none_or]
      refine ⟨(ih _).1, fun h ↦ ?_⟩
      obtain ⟨hqueries, hrounds⟩ := (ih _).2 h
      refine ⟨?_, ?_⟩
      · rw [queries_query_bind, queries_query_bind, hanswer, hqueries]
      · rw [hrounds, roundsOf_eq_of_agree φ φ' t hall]

/-- **Two permutations agreeing on the history's inputs have the same first fresh round.** -/
theorem firstFresh_eq_of_agree (φ φ' : Equiv.Perm SpongeState)
    (history : List (SpongeState × SpongeState)) (hagree : ∀ x ∈ inputs history, φ' x = φ x)
    {α : Type} (computation : OracleComp SchemeHashSpec α) :
    firstFresh φ' computation history = firstFresh φ computation history :=
  (find?_roundsList_eq_of_agree φ φ' (notInputOf history)
    (fun x hx ↦ hagree x ((notInputOf_eq_false_iff _ _).1 hx)) computation).1

open scoped Classical in
/-- **A permutation extending a history**, when some does. -/
noncomputable def extending (history : List (SpongeState × SpongeState)) :
    Equiv.Perm SpongeState :=
  if h : ∃ π : Equiv.Perm SpongeState, ∀ pair ∈ history, π pair.1 = pair.2 then Classical.choose h
  else 1

theorem extending_spec {history : List (SpongeState × SpongeState)}
    (h : ∃ π : Equiv.Perm SpongeState, ∀ pair ∈ history, π pair.1 = pair.2) :
    ∀ pair ∈ history, extending history pair.1 = pair.2 := by
  rw [extending, dite_eq_left h]
  exact Classical.choose_spec h

/-- **The next round from the history**: the first fresh round of the computation under a
permutation extending the history; `0` when the computation is explored. -/
noncomputable def computationNext {α : Type} (computation : OracleComp SchemeHashSpec α)
    (history : List (SpongeState × SpongeState)) : SpongeState :=
  (firstFresh (extending history) computation history).getD 0

section explore

variable {Point : Type} [Fintype Point] [DecidableEq Point]

/-- The outputs of an exploration are the images of its inputs. -/
theorem snd_eq_of_mem_explore (next : List (Point × Point) → Point) (π : Equiv.Perm Point) :
    ∀ (t : ℕ) (pair : Point × Point), pair ∈ explore next π t → pair.2 = π pair.1
  | 0, _, h => absurd h List.not_mem_nil
  | t + 1, pair, h => by
    rw [explore, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact snd_eq_of_mem_explore next π t pair h
    · rfl

theorem mem_explore_of_le (next : List (Point × Point) → Point) (π : Equiv.Perm Point)
    {pair : Point × Point} :
    ∀ {s t : ℕ}, s ≤ t → pair ∈ explore next π s → pair ∈ explore next π t
  | _, 0, h, hmem => by
    rw [Nat.le_zero.1 h] at hmem
    exact hmem
  | s, t + 1, h, hmem => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [explore]
      exact List.mem_append_left _ (mem_explore_of_le next π (Nat.le_of_lt_succ h) hmem)
    · exact hmem

theorem mem_inputs_explore_of_le (next : List (Point × Point) → Point) (π : Equiv.Perm Point)
    {x : Point} {s t : ℕ} (h : s ≤ t) (hmem : x ∈ inputs (explore next π s)) :
    x ∈ inputs (explore next π t) := by
  obtain ⟨pair, hpair, rfl⟩ := mem_inputs.1 hmem
  exact mem_inputs.2 ⟨pair, mem_explore_of_le next π h hpair, rfl⟩

end explore

/-- **The next round from an exploration is the first fresh round under the permutation
explored.** -/
theorem computationNext_explore (next : List (SpongeState × SpongeState) → SpongeState)
    (φ : Equiv.Perm SpongeState) (t : ℕ) {α : Type} (computation : OracleComp SchemeHashSpec α) :
    computationNext computation (explore next φ t) =
      (firstFresh φ computation (explore next φ t)).getD 0 := by
  have hex : ∃ π : Equiv.Perm SpongeState, ∀ pair ∈ explore next φ t, π pair.1 = pair.2 :=
    ⟨φ, fun pair h ↦ (snd_eq_of_mem_explore next φ t pair h).symm⟩
  rw [computationNext, firstFresh_eq_of_agree φ (extending _) _ fun x hx ↦ ?_]
  obtain ⟨pair, hpair, rfl⟩ := mem_inputs.1 hx
  rw [extending_spec hex pair hpair, snd_eq_of_mem_explore next φ t pair hpair]

/-! ## The exploration: the chains, then the computation -/

/-- The steps of the chains: every derivation at every squeeze round. -/
abbrev chainSteps : ℕ := domainCount * derivationBlocks

section honest

variable (seed : MasterSeed) {α : Type} (computation : OracleComp SchemeHashSpec α)

/-- **The next input**: the chains for the first `chainSteps` steps, then the first fresh round
of the computation. -/
noncomputable def honestNext (history : List (SpongeState × SpongeState)) : SpongeState :=
  if history.length < chainSteps then chainNext seed history
  else computationNext computation history

theorem explore_honestNext_le (φ : Equiv.Perm SpongeState) :
    ∀ i ≤ chainSteps,
      explore (honestNext seed computation) φ i = explore (chainNext seed) φ i
  | 0, _ => rfl
  | i + 1, h => by
    rw [explore, explore, explore_honestNext_le φ i (Nat.le_of_succ_le h), honestNext,
      length_explore, ite_eq_left (Nat.lt_of_succ_le h)]

theorem honestNext_explore_of_ge (φ : Equiv.Perm SpongeState) {i : ℕ} (hi : chainSteps ≤ i) :
    honestNext seed computation (explore (honestNext seed computation) φ i) =
      (firstFresh φ computation (explore (honestNext seed computation) φ i)).getD 0 := by
  rw [honestNext, length_explore, ite_eq_right (not_lt.2 hi), computationNext_explore]

/-- A chain hit is a hit of the exploration. -/
theorem hitsAt_honestNext_of_chain (φ : Equiv.Perm SpongeState) {t : ℕ} (ht : t < chainSteps)
    (h : HitsAt (chainNext seed) chainTarget t φ) :
    HitsAt (honestNext seed computation) chainTarget t φ := by
  rw [HitsAt, explore_honestNext_le seed computation φ t ht.le, honestNext, length_explore,
    ite_eq_left ht]
  exact h

theorem hitsBefore_honestNext_of_hit (φ : Equiv.Perm SpongeState) {n : ℕ} (hn : chainSteps ≤ n)
    (h : ∃ s < chainSteps, Hit φ seed s) :
    HitsBefore (honestNext seed computation) chainTarget n φ := by
  obtain ⟨t, ht, hhit⟩ := hitsBefore_of_exists_hit φ seed h
  exact ⟨t, by omega, hitsAt_honestNext_of_chain seed computation φ ht hhit⟩

/-- **Every round of the computation is explored** after as many steps as there are rounds. -/
theorem getElem_roundsList_mem_inputs (φ : Equiv.Perm SpongeState) :
    ∀ (j r : ℕ) (hr : r < (roundsList φ computation).length), r < j →
      (roundsList φ computation)[r] ∈
        inputs (explore (honestNext seed computation) φ (chainSteps + j))
  | 0, _, _, hrj => absurd hrj (Nat.not_lt_zero _)
  | j + 1, r, hr, hrj => by
    rw [Nat.add_succ, mem_inputs_explore_succ]
    by_cases hrj' : r < j
    · exact Or.inl (getElem_roundsList_mem_inputs φ j r hr hrj')
    · obtain rfl : r = j := by omega
      by_cases hmem : (roundsList φ computation)[r] ∈
          inputs (explore (honestNext seed computation) φ (chainSteps + r))
      · exact Or.inl hmem
      · right
        have hfresh : firstFresh φ computation
            (explore (honestNext seed computation) φ (chainSteps + r)) =
            some (roundsList φ computation)[r] := by
          rw [firstFresh]
          have hsplit : (roundsList φ computation).find?
              (notInputOf (explore (honestNext seed computation) φ (chainSteps + r))) =
              ((roundsList φ computation).take r ++ (roundsList φ computation).drop r).find?
                (notInputOf (explore (honestNext seed computation) φ (chainSteps + r))) := by
            rw [List.take_append_drop]
          rw [hsplit, List.find?_append, List.drop_eq_getElem_cons hr,
            List.find?_cons_of_pos ((notInputOf_eq_true_iff _ _).2 hmem),
            List.find?_eq_none.2 ?_, Option.none_or]
          intro x hx
          obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.1 hx
          rw [List.length_take] at hs
          rw [List.getElem_take]
          exact fun h ↦ (notInputOf_eq_true_iff _ _).1 h
            (getElem_roundsList_mem_inputs φ r s (by omega) (by omega))
        rw [honestNext_explore_of_ge seed computation φ (Nat.le_add_right _ _), hfresh]
        rfl

/-! ## The first hit -/

/-- **A bad capacity**: `0`, or the capacity of a chain output (a hidden position). -/
def BadCapacity (φ : Equiv.Perm SpongeState) (capacity : CapacityBits) : Prop :=
  capacity = 0 ∨ ∃ s < chainSteps, (φ (chainInput φ seed s)).2 = capacity

/-- **A round with a bad output that is no chain input is a fresh hit** at the step that explored
it. -/
theorem hitsBefore_of_mem_roundsList (φ : Equiv.Perm SpongeState) {x : SpongeState}
    (hx : x ∈ roundsList φ computation) (hbad : BadCapacity seed φ (φ x).2)
    (hnot : x ∉ inputs (explore (chainNext seed) φ chainSteps)) :
    HitsBefore (honestNext seed computation) chainTarget
      (chainSteps + (roundsList φ computation).length) φ := by
  classical
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hx
  have hex : ∃ j, (roundsList φ computation)[r] ∈
      inputs (explore (honestNext seed computation) φ (chainSteps + j)) :=
    ⟨r + 1, getElem_roundsList_mem_inputs seed computation φ (r + 1) r hr (Nat.lt_succ_self r)⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ r + 1 := Nat.find_le (getElem_roundsList_mem_inputs seed computation
    φ (r + 1) r hr (Nat.lt_succ_self r))
  cases hj : Nat.find hex with
  | zero =>
    rw [hj, Nat.add_zero, explore_honestNext_le seed computation φ _ le_rfl] at hspec
    exact absurd hspec hnot
  | succ j =>
    have hfresh : (roundsList φ computation)[r] ∉
        inputs (explore (honestNext seed computation) φ (chainSteps + j)) :=
      Nat.find_min hex (by omega)
    rw [hj, Nat.add_succ, mem_inputs_explore_succ] at hspec
    rcases hspec with hspec | hspec
    · exact absurd hspec hfresh
    · refine ⟨chainSteps + j, by omega, ?_⟩
      rw [HitsAt, ← hspec]
      refine ⟨hfresh, ?_⟩
      rw [chainTarget, mem_filter]
      simp only [mem_univ, true_and]
      rw [InTarget]
      rcases hbad with h0 | ⟨s, hs, hcap⟩
      · exact Or.inl h0
      · refine Or.inr ⟨(chainInput φ seed s, φ (chainInput φ seed s)), ?_, hcap⟩
        refine mem_explore_of_le _ φ (Nat.le_add_right _ _) ?_
        rw [explore_honestNext_le seed computation φ _ le_rfl]
        exact (mem_explore_chainNext φ seed chainSteps).2 ⟨s, hs, rfl⟩

/-- **A Keccak-256 call's round with a bad output gives a hit**, when the call's first block is
no staged cell at the chain parameter. -/
theorem hitsBefore_of_bad_round (φ : Equiv.Perm SpongeState) {input : HashInput}
    (hquery : .inl input ∈ queries (viewHashes φ) computation)
    (hfirst : ∀ domain, (blocks padFirst input).getD 0 0 ≠
      stagedCell (chainParameter φ seed) domain seed) :
    ∀ (rest : List RateBits) (state : SpongeState),
      ((state = 0 ∧ rest = blocks padFirst input) ∨
        ∃ y, state = φ y ∧ (BadCapacity seed φ (φ y).2 →
          HitsBefore (honestNext seed computation) chainTarget
            (chainSteps + (roundsList φ computation).length) φ)) →
      (∀ x ∈ absorbInputs φ state rest, x ∈ roundsList φ computation) →
      ∀ x ∈ absorbInputs φ state rest, BadCapacity seed φ (φ x).2 →
        HitsBefore (honestNext seed computation) chainTarget
          (chainSteps + (roundsList φ computation).length) φ
  | [], _, _, _, _, hx, _ => absurd hx List.not_mem_nil
  | block :: rest, state, hstate, hsub, x, hx, hbad => by
    have hpos := domainCount_pos
    have hhead : BadCapacity seed φ (φ (state.1 + block, state.2)).2 →
        HitsBefore (honestNext seed computation) chainTarget
          (chainSteps + (roundsList φ computation).length) φ := by
      intro hbad
      by_cases hchain : (state.1 + block, state.2) ∈ inputs (explore (chainNext seed) φ chainSteps)
      · obtain ⟨s, hs, heq⟩ := (mem_inputs_explore_chainNext φ seed chainSteps).1 hchain
        rcases hbad with h0 | ⟨s', hs', hcap⟩
        · refine hitsBefore_honestNext_of_hit seed computation φ (Nat.le_add_right _ _)
            ⟨s, hs, Or.inl ?_⟩
          rw [← heq]
          exact h0
        · by_cases hss : s' = s
          · subst hss
            by_cases hlt : s' < domainCount
            · rw [chainInput_of_lt φ seed hlt] at heq
              rcases hstate with ⟨rfl, hrest⟩ | ⟨y, rfl, hy⟩
              · rw [Prod.fst_zero, Prod.snd_zero, zero_add] at heq
                refine absurd ?_ (hfirst (stepDomain s'))
                rw [← hrest, List.getD_cons_zero]
                exact (Prod.mk.inj heq).1
              · exact hy (Or.inl (Prod.mk.inj heq).2)
            · have hge := not_lt.1 hlt
              rw [chainInput_of_ge φ seed hge] at heq
              have hsnd := congrArg Prod.snd heq
              rcases hstate with ⟨rfl, -⟩ | ⟨y, rfl, hy⟩
              · rw [Prod.snd_zero] at hsnd
                exact hitsBefore_honestNext_of_hit seed computation φ (Nat.le_add_right _ _)
                  ⟨s' - domainCount, by omega, Or.inl hsnd.symm⟩
              · exact hy (Or.inr ⟨s' - domainCount, by omega, hsnd.symm⟩)
          · rw [heq] at hcap
            rcases Nat.lt_or_gt_of_ne hss with hlt | hgt
            · exact hitsBefore_honestNext_of_hit seed computation φ (Nat.le_add_right _ _)
                ⟨s, hs, Or.inr ⟨s', hlt, hcap⟩⟩
            · exact hitsBefore_honestNext_of_hit seed computation φ (Nat.le_add_right _ _)
                ⟨s', hs', Or.inr ⟨s, hgt, hcap.symm⟩⟩
      · exact hitsBefore_of_mem_roundsList seed computation φ
          (hsub _ (List.mem_cons_self ..)) hbad hchain
    rw [absorbInputs_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hhead hbad
    · exact hitsBefore_of_bad_round φ hquery hfirst rest (absorbStep φ state block)
        (Or.inr ⟨_, rfl, hhead⟩) (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)) x hx hbad

end honest

/-! ## The bad tables -/

/-- **A bad Keccak-256 round of a computation at a table**: a Keccak-256 call of the computation
(under the table's permutation) has a round that reads `rateKey` at a hidden position. -/
def BadKeccakRound (θ : SlottedTable) {α : Type} (computation : OracleComp SchemeHashSpec α) :
    Prop :=
  ∃ input, .inl input ∈ queries (viewHashes (spongePerm θ.1.1 θ.1.2.1)) computation ∧
    ∃ capacity ∈ roundCapacities θ.1.1 θ.1.2.1 0 (blocks padFirst input), ¬ NotHidden θ capacity

/-- The first blocks of a computation's Keccak-256 calls are no staged cells at the table's
parameter and seed. -/
def NoStagedFirstBlockAt (θ : SlottedTable) {α : Type}
    (computation : OracleComp SchemeHashSpec α) : Prop :=
  ∀ input, .inl input ∈ queries (viewHashes (spongePerm θ.1.1 θ.1.2.1)) computation →
    ∀ domain, (blocks padFirst input).getD 0 0 ≠
      stagedCell (decomposedTable θ.1).parameter domain θ.1.2.2

/-- **A table outside the good set of the seed stage, or with a bad Keccak-256 round, hits.** -/
theorem hitsBefore_of_bad (θ : SlottedTable) {α : Type} (computation : OracleComp SchemeHashSpec α)
    (hfirst : NoStagedFirstBlockAt θ computation) {N : ℕ}
    (hN : (roundsList (spongePerm θ.1.1 θ.1.2.1) computation).length ≤ N)
    (h : ¬ GoodSeedStage θ ∨ BadKeccakRound θ computation) :
    HitsBefore (honestNext θ.1.2.2 computation) chainTarget (chainSteps + N)
      (spongePerm θ.1.1 θ.1.2.1) := by
  rcases h with h | ⟨input, hquery, capacity, hcapacity, hhidden⟩
  · exact hitsBefore_honestNext_of_hit _ _ _ (Nat.le_add_right _ _) (exists_hit_of_not_good θ h)
  · rw [NotHidden] at hhidden
    push Not at hhidden
    obtain ⟨domain, k, hk⟩ := hhidden
    rw [roundCapacities_eq_map_absorbInputs, List.mem_map] at hcapacity
    obtain ⟨x, hx, rfl⟩ := hcapacity
    have hbad : BadCapacity θ.1.2.2 (spongePerm θ.1.1 θ.1.2.1) (spongePerm θ.1.1 θ.1.2.1 x).2 :=
      Or.inr ⟨stepOf domain k.val, stepOf_lt domain k.isLt, by rw [← hiddenPosition_eq_chain, hk]⟩
    have hfirst' : ∀ domain, (blocks padFirst input).getD 0 0 ≠
        stagedCell (chainParameter (spongePerm θ.1.1 θ.1.2.1) θ.1.2.2) domain θ.1.2.2 := by
      rw [chainParameter_decomposedTable]
      exact hfirst input hquery
    obtain ⟨t, ht, hhit⟩ := hitsBefore_of_bad_round θ.1.2.2 computation _ hquery hfirst' _ 0
      (Or.inl ⟨rfl, rfl⟩) (fun x hx ↦ mem_roundsList_of_mem _ hquery hx) x hx hbad
    exact ⟨t, by omega, hhit⟩

/-! ## Counting the bad tables -/

open scoped Classical in
/-- **Bad tables are counted by bad permutations at a seed**, through the bijection
`inner ↦ spongePerm keys inner` at every key, seed and slots, for any exploration. -/
theorem card_filter_le_sum_card_hitsBefore (Bad : SlottedTable → Prop) [DecidablePred Bad]
    (next : MasterSeed → List (SpongeState × SpongeState) → SpongeState) (n : ℕ)
    (h : ∀ θ, Bad θ → HitsBefore (next θ.1.2.2) chainTarget n (spongePerm θ.1.1 θ.1.2.1)) :
    #(univ.filter Bad) ≤
      Fintype.card DerivationSlots *
        (Fintype.card (SpongeKeys RateBits CapacityBits) *
          ∑ seed, #(univ.filter fun φ : Equiv.Perm SpongeState ↦
            HitsBefore (next seed) chainTarget n φ)) := by
  have hsub : #(univ.filter Bad) ≤
      #(univ.filter fun θ : SlottedTable ↦
        HitsBefore (next θ.1.2.2) chainTarget n (spongePerm θ.1.1 θ.1.2.1)) :=
    card_filter_le_card_filter_of_imp _ _ h
  have hprod : (univ.filter fun θ : SlottedTable ↦
      HitsBefore (next θ.1.2.2) chainTarget n (spongePerm θ.1.1 θ.1.2.1)) =
      (univ.filter fun table : DecomposedTable ↦
        HitsBefore (next table.2.2) chainTarget n (spongePerm table.1 table.2.1)) ×ˢ
        (univ : Finset DerivationSlots) := by
    rw [← univ_product_univ]
    exact filter_product_left (s := univ) (t := univ) fun table : DecomposedTable ↦
      HitsBefore (next table.2.2) chainTarget n (spongePerm table.1 table.2.1)
  refine hsub.trans (le_of_eq ?_)
  rw [hprod]
  have hinner : ∀ keys : SpongeKeys RateBits CapacityBits,
      (∑ pair : Equiv.Perm SpongeState × MasterSeed,
        if HitsBefore (next pair.2) chainTarget n (spongePerm keys pair.1) then 1 else 0) =
      ∑ seed, #(univ.filter fun φ : Equiv.Perm SpongeState ↦
        HitsBefore (next seed) chainTarget n φ) := by
    intro keys
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun seed _ ↦ ?_
    rw [Fintype.sum_equiv (spongePermEquivOfKeys keys)
      (fun inner ↦ if HitsBefore (next seed) chainTarget n (spongePerm keys inner) then 1 else 0)
      (fun φ ↦ if HitsBefore (next seed) chainTarget n φ then 1 else 0) (fun _ ↦ rfl),
      card_filter]
  rw [card_product, card_univ, card_filter, Fintype.sum_prod_type,
    sum_congr rfl fun keys _ ↦ hinner keys, sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_comm _ _

open scoped Classical in
/-- **The bad permutations at a seed** against a family of computations, one per seed: those
hitting at some step of the exploration of `chainSteps + N` steps. -/
noncomputable def badPermutationsOf {α : Type}
    (computation : MasterSeed → OracleComp SchemeHashSpec α) (N : ℕ) (seed : MasterSeed) :
    Finset (Equiv.Perm SpongeState) :=
  univ.filter fun φ ↦
    HitsBefore (honestNext seed (computation seed)) chainTarget (chainSteps + N) φ

/-- **The bad permutations at a seed** number at most `n' · |Perm| · n' |RateBits| / (N' - n')`,
`n' = chainSteps + N` and `N' = |SpongeState|`. -/
theorem card_badPermutationsOf_mul_le {α : Type}
    (computation : MasterSeed → OracleComp SchemeHashSpec α) (N : ℕ) (seed : MasterSeed) :
    #(badPermutationsOf computation N seed) * (Fintype.card SpongeState - (chainSteps + N)) ≤
      (chainSteps + N) * (Fintype.card (Equiv.Perm SpongeState) *
        ((chainSteps + N) * Fintype.card RateBits)) :=
  card_hitsBefore_mul_le (honestNext seed (computation seed)) chainTarget _ _
    fun t ht history hlength ↦
      (card_chainTarget_le history).trans (Nat.mul_le_mul_right _ (by omega))

/-- **The bad tables**: outside the good set of the seed stage, or with a bad Keccak-256 round of
the seed's computation. -/
def BadTable {α : Type} (computation : MasterSeed → OracleComp SchemeHashSpec α)
    (θ : SlottedTable) : Prop :=
  ¬ GoodSeedStage θ ∨ BadKeccakRound θ (computation θ.1.2.2)

noncomputable instance {α : Type} (computation : MasterSeed → OracleComp SchemeHashSpec α)
    (θ : SlottedTable) : Decidable (BadTable computation θ) :=
  open scoped Classical in inferInstance

/-- The hypotheses on a family of computations: at every table, the first blocks of its
Keccak-256 calls are no staged cells, and it has at most `N` rounds. -/
structure BoundedComputations {α : Type} (computation : MasterSeed → OracleComp SchemeHashSpec α)
    (N : ℕ) : Prop where
  /-- The first blocks are no staged cells at the table's parameter and seed. -/
  firstBlocks : ∀ θ : SlottedTable, NoStagedFirstBlockAt θ (computation θ.1.2.2)
  /-- At most `N` rounds at every table. -/
  rounds : ∀ θ : SlottedTable,
    (roundsList (spongePerm θ.1.1 θ.1.2.1) (computation θ.1.2.2)).length ≤ N

theorem card_badTable_le {α : Type} (computation : MasterSeed → OracleComp SchemeHashSpec α)
    {N : ℕ} (hbounded : BoundedComputations computation N) :
    #(univ.filter (BadTable computation)) ≤
      Fintype.card DerivationSlots *
        (Fintype.card (SpongeKeys RateBits CapacityBits) *
          ∑ seed, #(badPermutationsOf computation N seed)) :=
  card_filter_le_sum_card_hitsBefore _ (fun seed ↦ honestNext seed (computation seed)) _
    fun θ h ↦ hitsBefore_of_bad θ _ (hbounded.firstBlocks θ) (hbounded.rounds θ) h

/-- **The bad fraction, as a count**: `#bad · (N' - n') ≤ |SlottedTable| · n'² |RateBits|`,
`n' = chainSteps + N` and `N' = |SpongeState|`. -/
theorem card_badTable_mul_le {α : Type} (computation : MasterSeed → OracleComp SchemeHashSpec α)
    {N : ℕ} (hbounded : BoundedComputations computation N) :
    #(univ.filter (BadTable computation)) * (Fintype.card SpongeState - (chainSteps + N)) ≤
      Fintype.card SlottedTable *
        ((chainSteps + N) * ((chainSteps + N) * Fintype.card RateBits)) := by
  have htotal : (∑ seed, #(badPermutationsOf computation N seed)) *
      (Fintype.card SpongeState - (chainSteps + N)) ≤
      Fintype.card MasterSeed * ((chainSteps + N) *
        (Fintype.card (Equiv.Perm SpongeState) * ((chainSteps + N) * Fintype.card RateBits))) := by
    rw [sum_mul]
    refine (sum_le_sum fun seed _ ↦ card_badPermutationsOf_mul_le computation N seed).trans
      (le_of_eq ?_)
    rw [sum_const, card_univ, smul_eq_mul]
  rw [show Fintype.card SlottedTable = Fintype.card (SpongeKeys RateBits CapacityBits) *
      (Fintype.card (Equiv.Perm SpongeState) * Fintype.card MasterSeed) *
        Fintype.card DerivationSlots by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]]
  exact seedStage_count_arith _ _ _ _ _ _ _ _ _ (card_badTable_le computation hbounded) htotal

/-- **The bad fraction**: at most `n'² |RateBits| / (|SpongeState| - n')`, `n' = chainSteps +
N`. -/
theorem fraction_badTable_le {α : Type} (computation : MasterSeed → OracleComp SchemeHashSpec α)
    {N : ℕ} (hbounded : BoundedComputations computation N)
    (hn : chainSteps + N < Fintype.card SpongeState) :
    (#(univ.filter (BadTable computation)) : ℝ≥0∞) / Fintype.card SlottedTable ≤
      ((chainSteps + N) * ((chainSteps + N) * Fintype.card RateBits) : ℕ) /
        ((Fintype.card SpongeState - (chainSteps + N) : ℕ) : ℝ≥0∞) :=
  natCast_div_le_natCast_div (Nat.sub_ne_zero_of_lt hn) (card_badTable_mul_le computation hbounded)

/-- **The bad fraction at Keccak's sizes**: at most `n'² / 2^511` for
`n' = chainSteps + N ≤ 2^1599`. -/
theorem fraction_badTable_keccak {α : Type} (computation : MasterSeed → OracleComp SchemeHashSpec α)
    {N : ℕ} (hbounded : BoundedComputations computation N) (hn : chainSteps + N ≤ 2 ^ 1599) :
    (#(univ.filter (BadTable computation)) : ℝ≥0∞) / Fintype.card SlottedTable ≤
      ((chainSteps + N) * (chainSteps + N) : ℕ) / 2 ^ 511 := by
  have hsucc : (1600 : ℕ) = 1599 + 1 := rfl
  have hpow : ∀ k : ℕ, (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := fun k ↦ pow_succ 2 k
  have hadd : (1599 : ℕ) = rateBits + 511 := rfl
  have hsplit : (2 : ℕ) ^ rateBits * 2 ^ 511 = 2 ^ 1599 := by rw [hadd, pow_add]
  have hlt : chainSteps + N < Fintype.card SpongeState := by
    rw [card_spongeState, hsucc, hpow]
    have := Nat.one_le_two_pow (n := 1599)
    omega
  have hgap : Fintype.card RateBits * 2 ^ 511 ≤ Fintype.card SpongeState - (chainSteps + N) := by
    rw [card_rateBits, hsplit, card_spongeState, hsucc, hpow]
    omega
  refine (fraction_badTable_le computation hbounded hlt).trans ?_
  have h := fraction_arith ((chainSteps + N) * (chainSteps + N)) (Fintype.card RateBits) _ hgap
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.mul_assoc] at h
  exact h

end leanSphincs.Quantum
