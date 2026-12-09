module

public import Quantum.OneOracle

@[expose] public section

/-!
# The union view of the databases as a total answer function

Slice S4 of `quantum-security/qrpm-design.md` (§3.5), part 2. The classification of an accepted
signature (`accepted_full_classification`) is stated against a total Keccak-256 answer function
`f : QueryImpl HashSpec Id`. In the hybrid the challenger holds the three databases of the key
tables (`SpongeDatabases`, slice T2), the hardwired cells of the honest party over the measured
cells of the adversary's calls (`hardwiredUnion`, slice T3). This file reads a total answer
function off such databases and the public permutation `π`:

* `databaseStep π databases state block`: one round of the decomposed permutation read off the
  databases, `none` when one of its three cells (`capacityKeyIn` at the rate entering `π`,
  `capacityKeyOut` at the rate leaving it, `rateKey` at the capacity reached) is not recorded.
* `databaseAbsorb π databases blocks`: the state after absorbing `blocks` from the zero state,
  round by round, `none` once a round is undetermined; `databaseOutput` is its rate;
  `databaseTail` the Msponge tail of the rounds, the rates entering `π`.
* `HoldsFullRounds keys π databases blocks`: the databases record every cell of every round of
  absorbing `blocks` under the keys `keys` (`HoldsRounds` of `Quantum/SpongeAbsorb.lean` with
  the `rateKey` cells added). Then the evaluation off the databases is the honest one
  (`databaseAbsorb_eq_of_holdsFullRounds`).
* `tailReaches_databaseTail`: whenever the databases determine the output of a nonempty block
  list, its tail reaches that output in the sense of `TailReaches` (slice T3), so the capacity
  events of `Quantum/SpongeOutputs.lean` apply to every value the answer function determines.
* `unionKeccak π databases : QueryImpl HashSpec Id`: the total answer function, the first `256`
  rate bits of `databaseOutput` at the padded blocks of the input, `0` where undetermined. It
  agrees with the honest table whose view is `spongePerm keys π` on every input whose rounds
  the databases hold (`unionKeccak_eq_keccakValue`), so the classification's root and verifier
  at the honest key are the honest ones once the databases hold the rounds of the inputs they
  query (`evalWithAnswerFn_treeRoot_union`, `evalWithAnswerFn_verify_union`), and every value
  it determines is reached by a tail (`tailReaches_unionKeccak`).

* `ConsistentKeys keys databases`: every recorded cell holds the keys' value; then every
  determined value is the honest one (`databaseOutput_eq_of_consistentKeys`,
  `unionKeccak_eq_keccakValue_of_consistentKeys`), whether or not its rounds are all held.

The default value `0` is never looked at by the classification: its conclusion names `f` only at
inputs of the verifier's trace, which are recorded, and at honest cells, which are hardwired. The
hypotheses `HoldsFullRounds` at the honest inputs are what the hardwired cells will supply.

**Status.** This file states no security bound: it defines the answer function of the union view
and its agreement with the honest table. No theorem concludes `QuantumStronglyUnforgeableRpm` at
this stage.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum

section generic

variable {Rate Capacity : Type} [AddCommGroup Rate] [AddCommGroup Capacity]
  (π : Equiv.Perm (Rate × Capacity)) (databases : SpongeDatabases Rate Capacity)

/-! ## The evaluation off the databases -/

/-- **One round read off the databases**: from `state` on the block `block`, through the
`capacityKeyIn` cell of the rate entering `π`, the `capacityKeyOut` cell of the rate leaving it
and the `rateKey` cell of the capacity reached; `none` when one of them is not recorded. -/
def databaseStep (state : Rate × Capacity) (block : Rate) : Option (Rate × Capacity) :=
  (databases.capacityKeyIn (state.1 + block)).bind fun keyIn ↦
    (databases.capacityKeyOut (π (state.1 + block, state.2 + keyIn)).1).bind fun keyOut ↦
      (databases.rateKey ((π (state.1 + block, state.2 + keyIn)).2 + keyOut)).map fun keyRate ↦
        ((π (state.1 + block, state.2 + keyIn)).1 + keyRate,
          (π (state.1 + block, state.2 + keyIn)).2 + keyOut)

/-- The state after absorbing `blocks` from `state`, round by round off the databases; `none`
once a round is undetermined. -/
def databaseAbsorbFrom : Rate × Capacity → List Rate → Option (Rate × Capacity)
  | state, [] => some state
  | state, block :: rest =>
    (databaseStep π databases state block).bind fun state' ↦ databaseAbsorbFrom state' rest

/-- **The state after absorbing `blocks` from the zero state**, off the databases. -/
def databaseAbsorb (blocks : List Rate) : Option (Rate × Capacity) :=
  databaseAbsorbFrom π databases 0 blocks

/-- **The output of the sponge off the databases**: the rate of the state reached. -/
def databaseOutput (blocks : List Rate) : Option Rate :=
  (databaseAbsorb π databases blocks).map Prod.fst

/-- The Msponge tail of the rounds from `state`: the rates entering `π`, cut at the first
undetermined round. -/
def databaseTailFrom : Rate × Capacity → List Rate → List Rate
  | _, [] => []
  | state, block :: rest =>
    (state.1 + block) ::
      (databaseStep π databases state block).elim [] fun state' ↦ databaseTailFrom state' rest

/-- **The Msponge tail of `blocks` off the databases**, from the zero state. -/
def databaseTail (blocks : List Rate) : List Rate :=
  databaseTailFrom π databases 0 blocks

variable {π databases}

theorem databaseStep_eq_some_iff {state state' : Rate × Capacity} {block : Rate} :
    databaseStep π databases state block = some state' ↔
      ∃ keyIn keyOut keyRate, databases.capacityKeyIn (state.1 + block) = some keyIn ∧
        databases.capacityKeyOut (π (state.1 + block, state.2 + keyIn)).1 = some keyOut ∧
        databases.rateKey ((π (state.1 + block, state.2 + keyIn)).2 + keyOut) = some keyRate ∧
        state' = ((π (state.1 + block, state.2 + keyIn)).1 + keyRate,
          (π (state.1 + block, state.2 + keyIn)).2 + keyOut) := by
  simp only [databaseStep, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨keyIn, hkeyIn, keyOut, hkeyOut, keyRate, hkeyRate, rfl⟩
    exact ⟨keyIn, keyOut, keyRate, hkeyIn, hkeyOut, hkeyRate, rfl⟩
  · rintro ⟨keyIn, keyOut, keyRate, hkeyIn, hkeyOut, hkeyRate, rfl⟩
    exact ⟨keyIn, hkeyIn, keyOut, hkeyOut, keyRate, hkeyRate, rfl⟩

@[simp]
theorem databaseAbsorbFrom_nil (state : Rate × Capacity) :
    databaseAbsorbFrom π databases state [] = some state :=
  rfl

theorem databaseAbsorbFrom_cons (state : Rate × Capacity) (block : Rate) (rest : List Rate) :
    databaseAbsorbFrom π databases state (block :: rest) =
      (databaseStep π databases state block).bind fun state' ↦
        databaseAbsorbFrom π databases state' rest :=
  rfl

theorem databaseAbsorbFrom_append (state : Rate × Capacity) (blocks blocks' : List Rate) :
    databaseAbsorbFrom π databases state (blocks ++ blocks') =
      (databaseAbsorbFrom π databases state blocks).bind fun state' ↦
        databaseAbsorbFrom π databases state' blocks' := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih =>
    simp only [List.cons_append, databaseAbsorbFrom_cons, Option.bind_assoc]
    cases databaseStep π databases state block with
    | none => rfl
    | some state' => exact ih state'

@[simp]
theorem databaseTailFrom_nil (state : Rate × Capacity) :
    databaseTailFrom π databases state [] = [] :=
  rfl

theorem databaseTailFrom_cons (state : Rate × Capacity) (block : Rate) (rest : List Rate) :
    databaseTailFrom π databases state (block :: rest) =
      (state.1 + block) ::
        (databaseStep π databases state block).elim [] fun state' ↦
          databaseTailFrom π databases state' rest :=
  rfl

/-- The tail of an appended list, when the first part is determined. -/
theorem databaseTailFrom_append {state state' : Rate × Capacity} {blocks : List Rate}
    (h : databaseAbsorbFrom π databases state blocks = some state') (blocks' : List Rate) :
    databaseTailFrom π databases state (blocks ++ blocks') =
      databaseTailFrom π databases state blocks ++ databaseTailFrom π databases state' blocks' := by
  induction blocks generalizing state with
  | nil =>
    simp only [databaseAbsorbFrom_nil, Option.some.injEq] at h
    subst h
    rfl
  | cons block rest ih =>
    rw [databaseAbsorbFrom_cons] at h
    simp only [List.cons_append, databaseTailFrom_cons]
    cases hstep : databaseStep π databases state block with
    | none => simp [hstep] at h
    | some state'' =>
      rw [hstep] at h
      simp only [Option.elim, List.cons.injEq, true_and]
      exact ih h

theorem length_databaseTailFrom_of_eq_some {state state' : Rate × Capacity}
    {blocks : List Rate} (h : databaseAbsorbFrom π databases state blocks = some state') :
    (databaseTailFrom π databases state blocks).length = blocks.length := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih =>
    rw [databaseAbsorbFrom_cons] at h
    rw [databaseTailFrom_cons]
    cases hstep : databaseStep π databases state block with
    | none => simp [hstep] at h
    | some state'' =>
      rw [hstep] at h
      simp only [Option.elim, List.length_cons, ih h]

/-! ## Determined evaluations are tails -/

/-- **A determined evaluation extends a tail**: from a state whose capacity has the tail
`blocks₀`, the rounds of `blocks` off the databases reach a capacity with the tail `blocks₀`
followed by the Msponge tail of the rounds. -/
theorem isTail_databaseTailFrom {blocks₀ : List Rate} {state state' : Rate × Capacity}
    (htail : IsTail π databases blocks₀ state.2) {blocks : List Rate}
    (h : databaseAbsorbFrom π databases state blocks = some state') :
    IsTail π databases (blocks₀ ++ databaseTailFrom π databases state blocks) state'.2 := by
  induction blocks generalizing blocks₀ state with
  | nil =>
    simp only [databaseAbsorbFrom_nil, Option.some.injEq] at h
    subst h
    simpa using htail
  | cons block rest ih =>
    rw [databaseAbsorbFrom_cons] at h
    rw [databaseTailFrom_cons]
    cases hstep : databaseStep π databases state block with
    | none => simp [hstep] at h
    | some state'' =>
      rw [hstep] at h
      simp only [Option.elim]
      obtain ⟨keyIn, keyOut, keyRate, hkeyIn, hkeyOut, hkeyRate, rfl⟩ :=
        databaseStep_eq_some_iff.1 hstep
      have hstep' : IsTail π databases (blocks₀ ++ [state.1 + block])
          ((π (state.1 + block, state.2 + keyIn)).2 + keyOut) :=
        IsTail.snoc htail hkeyIn rfl hkeyOut
      have := ih hstep' h
      simpa [List.append_assoc] using this

/-- **A determined evaluation from the zero state is a tail.** -/
theorem isTail_databaseTail {blocks : List Rate} {state : Rate × Capacity}
    (h : databaseAbsorb π databases blocks = some state) :
    IsTail π databases (databaseTail π databases blocks) state.2 := by
  have := isTail_databaseTailFrom (blocks₀ := []) (state := 0) IsTail.nil h
  simpa [databaseTail] using this

/-- **A determined output is reached by its tail**: once the databases determine the state after
a nonempty block list, the Msponge tail of its rounds reaches `truncate` of the rate reached in
the sense of `TailReaches`. -/
theorem tailReaches_databaseTail {Output : Type} (truncate : Rate → Output) {blocks : List Rate}
    {block : Rate} {state : Rate × Capacity}
    (h : databaseAbsorb π databases (blocks ++ [block]) = some state) :
    TailReaches π databases truncate (databaseTail π databases (blocks ++ [block]))
      (truncate state.1) := by
  rw [databaseAbsorb, databaseAbsorbFrom_append, Option.bind_eq_some_iff] at h
  obtain ⟨state₀, h₀, hlast⟩ := h
  rw [databaseAbsorbFrom_cons, Option.bind_eq_some_iff] at hlast
  obtain ⟨state₁, hstep, hnil⟩ := hlast
  simp only [databaseAbsorbFrom_nil, Option.some.injEq] at hnil
  subst hnil
  obtain ⟨keyIn, keyOut, keyRate, hkeyIn, hkeyOut, hkeyRate, rfl⟩ :=
    databaseStep_eq_some_iff.1 hstep
  have htail : IsTail π databases (databaseTail π databases blocks) state₀.2 :=
    isTail_databaseTail h₀
  rw [databaseTail, databaseTailFrom_append h₀, databaseTailFrom_cons, hstep]
  simp only [Option.elim, databaseTailFrom_nil]
  exact ⟨_, _, _, ⟨_, _, _, _, _, _, rfl, htail, hkeyIn, rfl, hkeyOut, rfl⟩, hkeyRate, rfl⟩

/-! ## Extensions -/

/-- A round determined by `databases'` is determined, with the same result, by any `databases`
extending it on all three tables. -/
theorem databaseStep_mono {databases' : SpongeDatabases Rate Capacity}
    (hext : ExtendsAll databases databases') {state state' : Rate × Capacity} {block : Rate}
    (h : databaseStep π databases' state block = some state') :
    databaseStep π databases state block = some state' := by
  obtain ⟨keyIn, keyOut, keyRate, hkeyIn, hkeyOut, hkeyRate, rfl⟩ :=
    databaseStep_eq_some_iff.1 h
  exact databaseStep_eq_some_iff.2 ⟨keyIn, keyOut, keyRate, hext.1.1 _ _ hkeyIn,
    hext.1.2 _ _ hkeyOut, hext.2 _ _ hkeyRate, rfl⟩

theorem databaseAbsorbFrom_mono {databases' : SpongeDatabases Rate Capacity}
    (hext : ExtendsAll databases databases') {state state' : Rate × Capacity}
    {blocks : List Rate} (h : databaseAbsorbFrom π databases' state blocks = some state') :
    databaseAbsorbFrom π databases state blocks = some state' := by
  induction blocks generalizing state with
  | nil => exact h
  | cons block rest ih =>
    rw [databaseAbsorbFrom_cons, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨state'', hstep, hrest⟩ := h
    exact ⟨state'', databaseStep_mono hext hstep, ih hrest⟩

/-- **A determined evaluation stays determined on an extension**, with the same result. -/
theorem databaseAbsorb_mono {databases' : SpongeDatabases Rate Capacity}
    (hext : ExtendsAll databases databases') {state : Rate × Capacity} {blocks : List Rate}
    (h : databaseAbsorb π databases' blocks = some state) :
    databaseAbsorb π databases blocks = some state :=
  databaseAbsorbFrom_mono hext h

/-! ## The link to the keys -/

section decomposition

variable [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity]
  (keys : SpongeKeys Rate Capacity) (π : Equiv.Perm (Rate × Capacity))
  (databases : SpongeDatabases Rate Capacity)

/-- The databases record all three cells of one round of the decomposed permutation at the
Msponge rate `rate` from the capacity `capacity`: the two capacity-key cells (`HoldsRound`) and
the `rateKey` cell of the capacity reached, with the keys' values. -/
def HoldsFullRound (rate : Rate) (capacity : Capacity) : Prop :=
  HoldsRound keys π databases rate capacity ∧
    databases.rateKey ((roundPair keys π rate capacity).2 +
        keys.capacityKeyOut (roundPair keys π rate capacity).1) =
      some (keys.rateKey ((roundPair keys π rate capacity).2 +
        keys.capacityKeyOut (roundPair keys π rate capacity).1))

/-- The databases record all three cells of every round of absorbing `blocks` from `state`. -/
def HoldsFullRoundsFrom : Rate × Capacity → List Rate → Prop
  | _, [] => True
  | state, block :: rest =>
    HoldsFullRound keys π databases (state.1 + block) state.2 ∧
      HoldsFullRoundsFrom (absorbStep (spongePerm keys π) state block) rest

/-- **The databases hold the full rounds of `blocks`**: every cell of the three key tables that
absorbing `blocks` from the zero state touches is recorded with the keys' value. -/
def HoldsFullRounds (blocks : List Rate) : Prop :=
  HoldsFullRoundsFrom keys π databases 0 blocks

variable {keys π databases}

theorem holdsFullRoundsFrom_append {state : Rate × Capacity} {blocks blocks' : List Rate} :
    HoldsFullRoundsFrom keys π databases state (blocks ++ blocks') ↔
      HoldsFullRoundsFrom keys π databases state blocks ∧
        HoldsFullRoundsFrom keys π databases (absorbFrom (spongePerm keys π) state blocks)
          blocks' := by
  induction blocks generalizing state with
  | nil => simp [HoldsFullRoundsFrom]
  | cons block rest ih => simp [HoldsFullRoundsFrom, absorbFrom_cons, ih, and_assoc]

theorem HoldsFullRoundsFrom.holdsRoundsFrom {state : Rate × Capacity} {blocks : List Rate}
    (h : HoldsFullRoundsFrom keys π databases state blocks) :
    HoldsRoundsFrom keys π databases state blocks := by
  induction blocks generalizing state with
  | nil => trivial
  | cons block rest ih => exact ⟨h.1.1, ih h.2⟩

/-- Full rounds are rounds. -/
theorem HoldsFullRounds.holdsRounds {blocks : List Rate}
    (h : HoldsFullRounds keys π databases blocks) : HoldsRounds keys π databases blocks :=
  h.holdsRoundsFrom

/-- **A round whose cells are held is the honest round.** -/
theorem databaseStep_eq_of_holdsFullRound {state : Rate × Capacity} {block : Rate}
    (h : HoldsFullRound keys π databases (state.1 + block) state.2) :
    databaseStep π databases state block = some (absorbStep (spongePerm keys π) state block) := by
  obtain ⟨⟨hkeyIn, hkeyOut⟩, hkeyRate⟩ := h
  rw [absorbStep_spongePerm]
  exact databaseStep_eq_some_iff.2 ⟨_, _, _, hkeyIn, hkeyOut, hkeyRate, rfl⟩

theorem databaseAbsorbFrom_eq_of_holdsFullRoundsFrom {state : Rate × Capacity}
    {blocks : List Rate} (h : HoldsFullRoundsFrom keys π databases state blocks) :
    databaseAbsorbFrom π databases state blocks =
      some (absorbFrom (spongePerm keys π) state blocks) := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih =>
    rw [databaseAbsorbFrom_cons, databaseStep_eq_of_holdsFullRound h.1, Option.bind_some,
      absorbFrom_cons]
    exact ih h.2

/-- **The evaluation off the databases is the honest one** on blocks whose full rounds the
databases hold. -/
theorem databaseAbsorb_eq_of_holdsFullRounds {blocks : List Rate}
    (h : HoldsFullRounds keys π databases blocks) :
    databaseAbsorb π databases blocks = some (absorbBlocks (spongePerm keys π) blocks) :=
  databaseAbsorbFrom_eq_of_holdsFullRoundsFrom h

/-- **The output off the databases is the honest sponge output** on blocks whose full rounds the
databases hold. -/
theorem databaseOutput_eq_of_holdsFullRounds {blocks : List Rate}
    (h : HoldsFullRounds keys π databases blocks) :
    databaseOutput π databases blocks = some (spongeOutput (spongePerm keys π) blocks) := by
  rw [databaseOutput, databaseAbsorb_eq_of_holdsFullRounds h, Option.map_some]
  rfl

theorem databaseTailFrom_eq_of_holdsFullRoundsFrom {state : Rate × Capacity}
    {blocks : List Rate} (h : HoldsFullRoundsFrom keys π databases state blocks) :
    databaseTailFrom π databases state blocks =
      spongeTailFrom (spongePerm keys π) state blocks := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih =>
    rw [databaseTailFrom_cons, databaseStep_eq_of_holdsFullRound h.1, spongeTailFrom_cons]
    simp only [Option.elim, List.cons.injEq, true_and]
    exact ih h.2

/-- **The tail off the databases is the honest Msponge tail** on blocks whose full rounds the
databases hold. -/
theorem databaseTail_eq_of_holdsFullRounds {blocks : List Rate}
    (h : HoldsFullRounds keys π databases blocks) :
    databaseTail π databases blocks = spongeTail (spongePerm keys π) blocks :=
  databaseTailFrom_eq_of_holdsFullRoundsFrom h

/-! ### Consistent databases -/

/-- **The databases are consistent with the keys**: every recorded cell holds the keys'
value. The databases of the world in which the adversary's calls are answered by the honest
table have this property; those of the final game do only at the hardwired cells. -/
def ConsistentKeys (keys : SpongeKeys Rate Capacity) (databases : SpongeDatabases Rate Capacity) :
    Prop :=
  (∀ block keyIn, databases.capacityKeyIn block = some keyIn → keyIn = keys.capacityKeyIn block) ∧
    (∀ rateMid keyOut, databases.capacityKeyOut rateMid = some keyOut →
      keyOut = keys.capacityKeyOut rateMid) ∧
    ∀ capacity keyRate, databases.rateKey capacity = some keyRate →
      keyRate = keys.rateKey capacity

/-- A round determined by consistent databases is the honest round. -/
theorem databaseStep_eq_of_consistentKeys (hcons : ConsistentKeys keys databases)
    {state state' : Rate × Capacity} {block : Rate}
    (h : databaseStep π databases state block = some state') :
    state' = absorbStep (spongePerm keys π) state block := by
  obtain ⟨keyIn, keyOut, keyRate, hkeyIn, hkeyOut, hkeyRate, rfl⟩ :=
    databaseStep_eq_some_iff.1 h
  obtain rfl := hcons.1 _ _ hkeyIn
  obtain rfl := hcons.2.1 _ _ hkeyOut
  obtain rfl := hcons.2.2 _ _ hkeyRate
  rw [absorbStep_spongePerm]
  rfl

theorem databaseAbsorbFrom_eq_of_consistentKeys (hcons : ConsistentKeys keys databases)
    {state state' : Rate × Capacity} {blocks : List Rate}
    (h : databaseAbsorbFrom π databases state blocks = some state') :
    state' = absorbFrom (spongePerm keys π) state blocks := by
  induction blocks generalizing state with
  | nil =>
    simp only [databaseAbsorbFrom_nil, Option.some.injEq] at h
    exact h.symm
  | cons block rest ih =>
    rw [databaseAbsorbFrom_cons, Option.bind_eq_some_iff] at h
    obtain ⟨state'', hstep, hrest⟩ := h
    rw [absorbFrom_cons, ← databaseStep_eq_of_consistentKeys hcons hstep]
    exact ih hrest

/-- **A determined evaluation of consistent databases is the honest one.** -/
theorem databaseAbsorb_eq_of_consistentKeys (hcons : ConsistentKeys keys databases)
    {state : Rate × Capacity} {blocks : List Rate}
    (h : databaseAbsorb π databases blocks = some state) :
    state = absorbBlocks (spongePerm keys π) blocks :=
  databaseAbsorbFrom_eq_of_consistentKeys hcons h

/-- **A determined output of consistent databases is the honest sponge output.** -/
theorem databaseOutput_eq_of_consistentKeys (hcons : ConsistentKeys keys databases)
    {rate : Rate} {blocks : List Rate} (h : databaseOutput π databases blocks = some rate) :
    rate = spongeOutput (spongePerm keys π) blocks := by
  rw [databaseOutput, Option.map_eq_some_iff] at h
  obtain ⟨state, hstate, rfl⟩ := h
  rw [databaseAbsorb_eq_of_consistentKeys hcons hstate]
  rfl

end decomposition

end generic

/-! ## The answer function of the scheme -/

section scheme

variable [Params]

/-- **The union view's Keccak-256**: the first `hashOutputBits = 256` rate bits of the sponge off
the databases at the padded blocks of the input, `0` where the databases do not determine
them. -/
def unionKeccak (π : Equiv.Perm SpongeState) (databases : SpongeDatabases RateBits CapacityBits) :
    QueryImpl HashSpec Id :=
  fun input ↦
    pure ((databaseOutput π databases (blocks padFirst input)).elim 0
      (rateOutput hashOutputBits (by decide)))

variable {π : Equiv.Perm SpongeState} {databases : SpongeDatabases RateBits CapacityBits}

theorem unionKeccak_apply (input : HashInput) :
    (unionKeccak π databases input).run =
      (databaseOutput π databases (blocks padFirst input)).elim 0
        (rateOutput hashOutputBits (by decide)) :=
  rfl

/-- A determined value of the union view's Keccak-256 is the first `256` bits of the rate off
the databases. -/
theorem unionKeccak_of_eq_some {input : HashInput} {rate : RateBits}
    (h : databaseOutput π databases (blocks padFirst input) = some rate) :
    (unionKeccak π databases input).run = rateOutput hashOutputBits (by decide) rate := by
  rw [unionKeccak_apply, h]
  rfl

/-- **A determined value of the union view's Keccak-256 is reached by its tail**: the Msponge
tail of the input's rounds reaches the value, read as a rate's first `256` bits, in the sense of
`TailReaches`. -/
theorem tailReaches_unionKeccak {input : HashInput} {rate : RateBits}
    (h : databaseOutput π databases (blocks padFirst input) = some rate) :
    TailReaches π databases (rateOutput hashOutputBits (by decide))
      (databaseTail π databases (blocks padFirst input)) (unionKeccak π databases input).run := by
  rw [unionKeccak_of_eq_some h]
  rw [databaseOutput, Option.map_eq_some_iff] at h
  obtain ⟨state, hstate, rfl⟩ := h
  rcases List.eq_nil_or_concat (blocks padFirst input) with hnil | ⟨front, last, hconcat⟩
  · have := length_blocks padFirst input
    rw [hnil] at this
    simp at this
  · rw [List.concat_eq_append] at hconcat
    rw [hconcat] at hstate ⊢
    exact tailReaches_databaseTail _ hstate

/-- **The hash value of a determined value is reached by its tail**: `truncateHash` of the
value, in the sense of `TailReaches` at the hash value `rateDigest` of a rate. -/
theorem tailReaches_truncateHash_unionKeccak {input : HashInput} {rate : RateBits}
    (h : databaseOutput π databases (blocks padFirst input) = some rate) :
    TailReaches π databases rateDigest (databaseTail π databases (blocks padFirst input))
      (truncateHash (unionKeccak π databases input).run) := by
  rw [unionKeccak_of_eq_some h, truncateHash_rateOutput]
  rw [databaseOutput, Option.map_eq_some_iff] at h
  obtain ⟨state, hstate, rfl⟩ := h
  rcases List.eq_nil_or_concat (blocks padFirst input) with hnil | ⟨front, last, hconcat⟩
  · have := length_blocks padFirst input
    rw [hnil] at this
    simp at this
  · rw [List.concat_eq_append] at hconcat
    rw [hconcat] at hstate ⊢
    exact tailReaches_databaseTail _ hstate

/-! ## Agreement with the honest table -/

namespace HonestTable

variable (L : HonestTable) {keys : SpongeKeys RateBits CapacityBits}
  (hview : L.view = spongePerm keys π)

include hview

/-- **The union view agrees with the honest table** on an input whose full rounds the databases
hold, for the table whose view is `spongePerm keys π`. -/
theorem unionKeccak_eq_keccakValue {input : HashInput}
    (h : HoldsFullRounds keys π databases (blocks padFirst input)) :
    (unionKeccak π databases input).run = L.keccakValue input := by
  rw [unionKeccak_of_eq_some (databaseOutput_eq_of_holdsFullRounds h), L.keccakValue_eq, hview]

/-- **The union view of consistent databases agrees with the honest table on every input it
determines.** -/
theorem unionKeccak_eq_keccakValue_of_consistentKeys (hcons : ConsistentKeys keys databases)
    {input : HashInput} {rate : RateBits}
    (h : databaseOutput π databases (blocks padFirst input) = some rate) :
    (unionKeccak π databases input).run = L.keccakValue input := by
  rw [unionKeccak_of_eq_some h, databaseOutput_eq_of_consistentKeys hcons h, L.keccakValue_eq,
    hview]

/-- **The root of the classification at the union view is the honest root**, once the databases
hold the full rounds of every Keccak-256 input the top tree's root queries. -/
theorem evalWithAnswerFn_treeRoot_union
    (hholds : ∀ input, .inl input ∈ queries L.hashes (Seeded.treeRoot L.parameter topLayer
      Concrete.rootTree L.seed : OracleComp SchemeHashSpec Digest) →
      HoldsFullRounds keys π databases (blocks padFirst input)) :
    evalWithAnswerFn (unionKeccak π databases) (@Seeded.treeRoot _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ L.shakeTable) L.parameter topLayer Concrete.rootTree L.seed) = L.root :=
  L.evalWithAnswerFn_treeRoot _ fun input hmem ↦
    L.unionKeccak_eq_keccakValue hview (hholds input hmem)

/-- **The verifier of the classification at the union view is the honest table's verifier**,
once the databases hold the full rounds of every Keccak-256 input the verification queries. -/
theorem evalWithAnswerFn_verify_union (publicKey : PublicKey) (message : Message)
    (signature : Signature)
    (hholds : ∀ input, .inl input ∈ queries L.hashes (Concrete.verify publicKey message signature :
      OracleComp SchemeHashSpec Bool) → HoldsFullRounds keys π databases (blocks padFirst input)) :
    evalWithAnswerFn (unionKeccak π databases)
      (@Concrete.verify _ (OracleComp HashSpec) _ _ publicKey message signature) =
      L.run (Concrete.verify publicKey message signature : OracleComp SchemeHashSpec Bool) :=
  L.evalWithAnswerFn_verify _ publicKey message signature fun input hmem ↦
    L.unionKeccak_eq_keccakValue hview (hholds input hmem)

end HonestTable

end scheme

end leanSphincs.Quantum

end
