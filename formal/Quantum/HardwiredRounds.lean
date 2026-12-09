module

public import Quantum.TraceEvents

@[expose] public section

/-!
# The hardwired cells of the honest inputs

Slice S4 of `quantum-security/qrpm-design.md` (§3.3, §3.5), part 4. The hardwired runtime of
T3 carries, next to the databases of the adversary's calls, a classical triple of partial tables
(`HardwiredCells`) that the challenger fills with the cells of the honest party's calls; the
union view (`hardwiredUnion`) reads a hardwired cell before a measured one. This file builds
the hardwired cells of a set of honest Keccak-256 inputs under the keys of the decomposition:

* `absorbRoundsFrom φ state blocks`: the rounds of absorbing `blocks` from `state` under `φ`,
  each as the Msponge rate entering `π` and the capacity before the round; `absorbRounds φ blocks`
  from the zero state. The cells of a round are `capacityKeyIn` at its rate, `capacityKeyOut` at
  the rate `π` leaves and `rateKey` at the capacity reached.
* `cellsOf keys π rounds : HardwiredCells`: the cells of a set of rounds, with the keys' values,
  `none` elsewhere. The full rounds of `blocks` are held by `cellsOf` of any set containing its
  rounds (`holdsFullRounds_cellsOf`).
* `hardwiredOfInputs keys π inputs`: the cells of the rounds of the padded blocks of every input
  of the set `inputs`; the full rounds of every such input are held (`holdsFullRounds_of_mem`),
  so the union view over any register determines the inputs and agrees with the honest table on
  them (`unionKeccak_hardwiredUnion_of_mem`); the classification's root at the union view is the
  honest root once the inputs of the top tree's root are hardwired (`treeRoot_union_of_subset`).

The *choice* of the hardwired inputs, the disclosure schedule of §3.4 (the hidden cells are
hardwired only once a signature discloses them), is not made here: `hardwiredOfInputs` takes any
set of inputs.

**Status.** This file states no security bound. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum

section generic

variable {Rate Capacity : Type} [AddCommGroup Rate] [AddCommGroup Capacity]

/-! ## The rounds of an evaluation -/

/-- The rounds of absorbing `blocks` from `state` under `φ`: the Msponge rate entering `φ` and
the capacity before the round, one pair per block. -/
def absorbRoundsFrom (φ : Equiv.Perm (Rate × Capacity)) : Rate × Capacity → List Rate →
    List (Rate × Capacity)
  | _, [] => []
  | state, block :: rest =>
    (state.1 + block, state.2) :: absorbRoundsFrom φ (absorbStep φ state block) rest

/-- **The rounds of absorbing `blocks` from the zero state.** -/
def absorbRounds (φ : Equiv.Perm (Rate × Capacity)) (blocks : List Rate) : List (Rate × Capacity) :=
  absorbRoundsFrom φ 0 blocks

variable {φ : Equiv.Perm (Rate × Capacity)}

@[simp]
theorem roundsFrom_nil (state : Rate × Capacity) : absorbRoundsFrom φ state [] = [] :=
  rfl

theorem roundsFrom_cons (state : Rate × Capacity) (block : Rate) (rest : List Rate) :
    absorbRoundsFrom φ state (block :: rest) =
      (state.1 + block, state.2) :: absorbRoundsFrom φ (absorbStep φ state block) rest :=
  rfl

theorem roundsFrom_append (state : Rate × Capacity) (blocks blocks' : List Rate) :
    absorbRoundsFrom φ state (blocks ++ blocks') =
      absorbRoundsFrom φ state blocks ++
        absorbRoundsFrom φ (absorbFrom φ state blocks) blocks' := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih => simp [roundsFrom_cons, absorbFrom_cons, ih]

/-- The rounds are the Msponge tail paired with the capacities. -/
theorem map_fst_roundsFrom (state : Rate × Capacity) (blocks : List Rate) :
    (absorbRoundsFrom φ state blocks).map Prod.fst = spongeTailFrom φ state blocks := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih => simp [roundsFrom_cons, spongeTailFrom_cons, ih]

theorem length_roundsFrom (state : Rate × Capacity) (blocks : List Rate) :
    (absorbRoundsFrom φ state blocks).length = blocks.length := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih => simp [roundsFrom_cons, ih]

/-! ## The cells of a set of rounds -/

section decomposition

variable [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity]
  (keys : SpongeKeys Rate Capacity) (π : Equiv.Perm (Rate × Capacity))

/-- The capacity a round reaches: the capacity `π` leaves plus `capacityKeyOut` at the rate it
leaves. -/
def roundCapacityOut (round : Rate × Capacity) : Capacity :=
  (roundPair keys π round.1 round.2).2 + keys.capacityKeyOut (roundPair keys π round.1 round.2).1

open Classical in
/-- **The hardwired cells of a set of rounds**, with the keys' values: `capacityKeyIn` at the
rates of the rounds, `capacityKeyOut` at the rates `π` leaves, `rateKey` at the capacities
reached; `none` elsewhere. -/
noncomputable def cellsOf (rounds : Set (Rate × Capacity)) : HardwiredCells Rate Capacity :=
  (fun rate ↦ if ∃ round ∈ rounds, round.1 = rate then some (keys.capacityKeyIn rate) else none,
    fun rateMid ↦
      if ∃ round ∈ rounds, (roundPair keys π round.1 round.2).1 = rateMid then
        some (keys.capacityKeyOut rateMid) else none,
    fun capacity ↦
      if ∃ round ∈ rounds, roundCapacityOut keys π round = capacity then
        some (keys.rateKey capacity) else none)

variable {keys π}

open Classical in
/-- A round of the set has all three cells. -/
theorem holdsFullRound_cellsOf {rounds : Set (Rate × Capacity)} {round : Rate × Capacity}
    (h : round ∈ rounds) :
    HoldsFullRound keys π (cellsOf keys π rounds).toSpongeDatabases round.1 round.2 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show (if ∃ round' ∈ rounds, round'.1 = round.1 then some (keys.capacityKeyIn round.1)
      else none) = _
    rw [ite_eq_left ⟨round, h, rfl⟩]
  · show (if ∃ round' ∈ rounds, (roundPair keys π round'.1 round'.2).1 =
      (roundPair keys π round.1 round.2).1 then some _ else none) = _
    rw [ite_eq_left ⟨round, h, rfl⟩]
  · show (if ∃ round' ∈ rounds, roundCapacityOut keys π round' =
      (roundPair keys π round.1 round.2).2 +
        keys.capacityKeyOut (roundPair keys π round.1 round.2).1 then some _ else none) = _
    rw [ite_eq_left ⟨round, h, rfl⟩]

theorem holdsFullRoundsFrom_cellsOf {rounds : Set (Rate × Capacity)} {state : Rate × Capacity}
    {blocks : List Rate}
    (h : ∀ round ∈ absorbRoundsFrom (spongePerm keys π) state blocks, round ∈ rounds) :
    HoldsFullRoundsFrom keys π (cellsOf keys π rounds).toSpongeDatabases state blocks := by
  induction blocks generalizing state with
  | nil => trivial
  | cons block rest ih =>
    rw [roundsFrom_cons] at h
    exact ⟨holdsFullRound_cellsOf (h _ List.mem_cons_self),
      ih fun round hround ↦ h round (List.mem_cons_of_mem _ hround)⟩

/-- **The cells of a set of rounds hold the full rounds of every block list whose rounds lie in
the set.** -/
theorem holdsFullRounds_cellsOf {rounds : Set (Rate × Capacity)} {blocks : List Rate}
    (h : ∀ round ∈ absorbRounds (spongePerm keys π) blocks, round ∈ rounds) :
    HoldsFullRounds keys π (cellsOf keys π rounds).toSpongeDatabases blocks :=
  holdsFullRoundsFrom_cellsOf h

end decomposition

end generic

/-! ## The hardwired cells of a set of inputs -/

section scheme

variable [Params] (keys : SpongeKeys RateBits CapacityBits) (π : Equiv.Perm SpongeState)

/-- The rounds of the Keccak-256 evaluation of every input of `inputs` under the decomposed
permutation. -/
def roundsOfInputs (inputs : Set HashInput) : Set SpongeState :=
  {round | ∃ input ∈ inputs, round ∈ absorbRounds (spongePerm keys π) (blocks padFirst input)}

/-- **The hardwired cells of a set of inputs**: the cells of all their rounds, with the keys'
values. -/
noncomputable def hardwiredOfInputs (inputs : Set HashInput) :
    HardwiredCells RateBits CapacityBits :=
  cellsOf keys π (roundsOfInputs keys π inputs)

variable {keys π}

/-- **The hardwired cells of a set of inputs hold the full rounds of each of them.** -/
theorem holdsFullRounds_of_mem {inputs : Set HashInput} {input : HashInput} (h : input ∈ inputs) :
    HoldsFullRounds keys π (hardwiredOfInputs keys π inputs).toSpongeDatabases
      (blocks padFirst input) :=
  holdsFullRounds_cellsOf fun _ hround ↦ ⟨input, h, hround⟩

/-- The union over any register holds the full rounds of every hardwired input. -/
theorem holdsFullRounds_hardwiredUnion_of_mem {inputs : Set HashInput} {input : HashInput}
    (h : input ∈ inputs) (register : SpongeDatabaseRegister RateBits CapacityBits) :
    HoldsFullRounds keys π (hardwiredUnion (hardwiredOfInputs keys π inputs) register)
      (blocks padFirst input) :=
  holdsFullRounds_hardwiredUnion _ register (holdsFullRounds_of_mem h)

/-- The union over any register determines every hardwired input. -/
theorem determines_hardwiredUnion_of_mem {inputs : Set HashInput} {input : HashInput}
    (h : input ∈ inputs) (register : SpongeDatabaseRegister RateBits CapacityBits) :
    Determines π (hardwiredUnion (hardwiredOfInputs keys π inputs) register) input :=
  determines_of_holdsFullRounds (holdsFullRounds_hardwiredUnion_of_mem h register)

namespace HonestTable

variable (L : HonestTable) (hview : L.view = spongePerm keys π)

include hview

/-- **The union view over any register agrees with the honest table on every hardwired
input.** -/
theorem unionKeccak_hardwiredUnion_of_mem {inputs : Set HashInput} {input : HashInput}
    (h : input ∈ inputs) (register : SpongeDatabaseRegister RateBits CapacityBits) :
    (unionKeccak π (hardwiredUnion (hardwiredOfInputs keys π inputs) register) input).run =
      L.keccakValue input :=
  L.unionKeccak_eq_keccakValue hview (holdsFullRounds_hardwiredUnion_of_mem h register)

/-- **The root of the classification at the union view is the honest root**, over any register,
once the Keccak-256 inputs of the top tree's root are among the hardwired inputs. -/
theorem treeRoot_union_of_subset {inputs : Set HashInput}
    (hsub : ∀ input, .inl input ∈ queries L.hashes (Seeded.treeRoot L.parameter topLayer
      Concrete.rootTree L.seed : OracleComp SchemeHashSpec Digest) → input ∈ inputs)
    (register : SpongeDatabaseRegister RateBits CapacityBits) :
    evalWithAnswerFn (unionKeccak π (hardwiredUnion (hardwiredOfInputs keys π inputs) register))
      (@Seeded.treeRoot _ (OracleComp HashSpec) _ _ (@shakeTableCall _ L.shakeTable) L.parameter
        topLayer Concrete.rootTree L.seed) = L.root :=
  L.evalWithAnswerFn_treeRoot_union hview fun input hmem ↦
    holdsFullRounds_hardwiredUnion_of_mem (hsub input hmem) register

end HonestTable

end scheme

end leanSphincs.Quantum

end
