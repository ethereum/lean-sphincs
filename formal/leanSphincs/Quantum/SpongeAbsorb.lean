module

public import leanSphincs.Quantum.SpongeOutputs

@[expose] public section

/-!
# The honest sponge: absorbing blocks, the output, the Msponge tail

Slice S1 of `quantum-security/qrpm-design.md` (§3.2, the honest side of the decomposition). A
hash of the scheme absorbs its padded blocks into the sponge state `Rate × Capacity`, one
permutation call per block, and reads the output from the rate:

* `absorbStep φ state block`: add `block` into the rate of `state`, then apply `φ` (the paper's
  name of the permutation the adversary calls, `spongePerm keys π` after the decomposition);
* `absorbBlocks φ blocks`: absorb `blocks`, in order, from the zero state;
* `spongeOutput φ blocks`: the rate of the final state, the output of the sponge before
  truncation;
* `spongeTail φ blocks`: the *Msponge tail* of `blocks` under `φ`, the rates that enter `φ`
  round by round: the first block, then every later block plus the rate the previous round
  left. Distinct block lists have distinct tails (`spongeTail_injective`), the tail starts with
  the first block (`head?_spongeTail`), and has one entry per block (`length_spongeTail`).

**The link to the decomposition.** When `φ = spongePerm keys π` is the decomposed permutation
of `Quantum/Decomposition.lean` and the databases of `Quantum/SpongeDatabase.lean` record the
cells of `capacityKeyIn` and `capacityKeyOut` that absorbing `blocks` touches
(`HoldsRounds keys π databases blocks`), the Msponge tail is a tail of the databases in the sense
of T2 (`isTail_spongeTail`), ending at the final capacity; if the databases also record the
`rateKey` cell of the final capacity, the tail reaches the sponge's output in the sense of T3
(`tailReaches_spongeTail`). This is how an honest hash evaluation becomes a path through the
recorded cells, which the capacity events of §3.5 are stated on. Nothing in this file depends on
the scheme.
-/

namespace leanSphincs.Quantum

open _root_.Quantum

variable {Rate Capacity : Type} [AddCommGroup Rate] [AddCommGroup Capacity]

/-! ## Absorbing -/

/-- One round of the sponge: add `block` into the rate of `state`, then apply `φ`. -/
def absorbStep (φ : Equiv.Perm (Rate × Capacity)) (state : Rate × Capacity) (block : Rate) :
    Rate × Capacity :=
  φ (state.1 + block, state.2)

/-- The state after absorbing `blocks`, in order, from the state `state`. -/
def absorbFrom (φ : Equiv.Perm (Rate × Capacity)) (state : Rate × Capacity) (blocks : List Rate) :
    Rate × Capacity :=
  blocks.foldl (absorbStep φ) state

/-- **Absorbing from the zero state.** -/
def absorbBlocks (φ : Equiv.Perm (Rate × Capacity)) (blocks : List Rate) : Rate × Capacity :=
  absorbFrom φ 0 blocks

/-- **The output of the sponge**: the rate of the state after absorbing `blocks`. A hash reads a
prefix of it. -/
def spongeOutput (φ : Equiv.Perm (Rate × Capacity)) (blocks : List Rate) : Rate :=
  (absorbBlocks φ blocks).1

/-- The Msponge tail from the state `state`: the rate entering `φ` at each round. -/
def spongeTailFrom (φ : Equiv.Perm (Rate × Capacity)) :
    Rate × Capacity → List Rate → List Rate
  | _, [] => []
  | state, block :: rest => (state.1 + block) :: spongeTailFrom φ (absorbStep φ state block) rest

/-- **The Msponge tail** of `blocks` under `φ`: the rates that enter `φ`, round by round, when
`blocks` are absorbed from the zero state. In the Msponge of the paper every block *replaces* the
rate, so this list is the message the Msponge absorbs to reach the same final state. -/
def spongeTail (φ : Equiv.Perm (Rate × Capacity)) (blocks : List Rate) : List Rate :=
  spongeTailFrom φ 0 blocks

variable {φ : Equiv.Perm (Rate × Capacity)}

@[simp]
theorem absorbFrom_nil (state : Rate × Capacity) : absorbFrom φ state [] = state :=
  rfl

theorem absorbFrom_cons (state : Rate × Capacity) (block : Rate) (rest : List Rate) :
    absorbFrom φ state (block :: rest) = absorbFrom φ (absorbStep φ state block) rest :=
  rfl

theorem absorbFrom_append (state : Rate × Capacity) (blocks blocks' : List Rate) :
    absorbFrom φ state (blocks ++ blocks') = absorbFrom φ (absorbFrom φ state blocks) blocks' :=
  List.foldl_append

theorem absorbBlocks_append_singleton (blocks : List Rate) (block : Rate) :
    absorbBlocks φ (blocks ++ [block]) = absorbStep φ (absorbBlocks φ blocks) block := by
  simp [absorbBlocks, absorbFrom_append, absorbFrom_cons]

@[simp]
theorem absorbBlocks_nil : absorbBlocks φ [] = 0 :=
  rfl

@[simp]
theorem spongeTailFrom_nil (state : Rate × Capacity) : spongeTailFrom φ state [] = [] :=
  rfl

theorem spongeTailFrom_cons (state : Rate × Capacity) (block : Rate) (rest : List Rate) :
    spongeTailFrom φ state (block :: rest) =
      (state.1 + block) :: spongeTailFrom φ (absorbStep φ state block) rest :=
  rfl

theorem spongeTailFrom_append (state : Rate × Capacity) (blocks blocks' : List Rate) :
    spongeTailFrom φ state (blocks ++ blocks') =
      spongeTailFrom φ state blocks ++ spongeTailFrom φ (absorbFrom φ state blocks) blocks' := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih => simp [spongeTailFrom_cons, absorbFrom_cons, ih]

theorem spongeTail_append_singleton (blocks : List Rate) (block : Rate) :
    spongeTail φ (blocks ++ [block]) = spongeTail φ blocks ++ [(absorbBlocks φ blocks).1 + block] :=
  spongeTailFrom_append 0 blocks [block]

@[simp]
theorem spongeTail_nil : spongeTail φ [] = [] :=
  rfl

theorem length_spongeTailFrom (state : Rate × Capacity) (blocks : List Rate) :
    (spongeTailFrom φ state blocks).length = blocks.length := by
  induction blocks generalizing state with
  | nil => rfl
  | cons block rest ih => simp [spongeTailFrom_cons, ih]

/-- The tail has one entry per block. -/
theorem length_spongeTail (blocks : List Rate) : (spongeTail φ blocks).length = blocks.length :=
  length_spongeTailFrom 0 blocks

/-- The tail starts with the first block: the initial rate is zero. -/
theorem head?_spongeTail (blocks : List Rate) : (spongeTail φ blocks).head? = blocks.head? := by
  cases blocks with
  | nil => rfl
  | cons block rest => simp [spongeTail, spongeTailFrom_cons]

/-- The tail of a nonempty block list starts with its first block. -/
theorem spongeTail_cons (block : Rate) (rest : List Rate) :
    spongeTail φ (block :: rest) = block :: spongeTailFrom φ (absorbStep φ 0 block) rest := by
  simp [spongeTail, spongeTailFrom_cons]

theorem spongeTailFrom_injective (state : Rate × Capacity) :
    Function.Injective (spongeTailFrom φ state) := by
  intro blocks
  induction blocks generalizing state with
  | nil =>
    intro blocks' h
    cases blocks' with
    | nil => rfl
    | cons _ _ => simp [spongeTailFrom_cons] at h
  | cons block rest ih =>
    intro blocks' h
    cases blocks' with
    | nil => simp [spongeTailFrom_cons] at h
    | cons block' rest' =>
      simp only [spongeTailFrom_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain rfl := add_left_cancel h1
      rw [ih _ h2]

/-- **Distinct block lists have distinct Msponge tails.** -/
theorem spongeTail_injective :
    Function.Injective (spongeTail (Rate := Rate) (Capacity := Capacity) φ) :=
  spongeTailFrom_injective 0

/-! ## The link to the decomposition -/

section decomposition

variable [Fintype Rate] [DecidableEq Rate] [Fintype Capacity] [DecidableEq Capacity]
  (keys : SpongeKeys Rate Capacity) (π : Equiv.Perm (Rate × Capacity))
  (databases : SpongeDatabases Rate Capacity)

/-- The intermediate pair of one round of the decomposed permutation at the Msponge rate `rate`
from the capacity `capacity`: `π (rate, capacity + capacityKeyIn rate)`. -/
def roundPair (rate : Rate) (capacity : Capacity) : Rate × Capacity :=
  π (rate, capacity + keys.capacityKeyIn rate)

/-- The databases record the `capacityKeyIn` cell of the rate entering the round and the
`capacityKeyOut` cell of the rate leaving `π`, with the keys' values, for one round of the
decomposed permutation at `(rate, capacity)`. -/
def HoldsRound (rate : Rate) (capacity : Capacity) : Prop :=
  databases.capacityKeyIn rate = some (keys.capacityKeyIn rate) ∧
    databases.capacityKeyOut (roundPair keys π rate capacity).1 =
      some (keys.capacityKeyOut (roundPair keys π rate capacity).1)

/-- The databases record the cells of every round of absorbing `blocks` from `state` under the
decomposed permutation. -/
def HoldsRoundsFrom : Rate × Capacity → List Rate → Prop
  | _, [] => True
  | state, block :: rest =>
    HoldsRound keys π databases (state.1 + block) state.2 ∧
      HoldsRoundsFrom (absorbStep (spongePerm keys π) state block) rest

/-- **The databases hold the rounds of `blocks`**: every `capacityKeyIn` and `capacityKeyOut`
cell that absorbing `blocks` from the zero state touches is recorded with the keys' value. -/
def HoldsRounds (blocks : List Rate) : Prop :=
  HoldsRoundsFrom keys π databases 0 blocks

variable {keys π databases}

/-- One round of the decomposed permutation, from the state `state` on the block `block`: through
the intermediate pair of the Msponge rate `state.1 + block`. -/
theorem absorbStep_spongePerm (state : Rate × Capacity) (block : Rate) :
    absorbStep (spongePerm keys π) state block =
      ((roundPair keys π (state.1 + block) state.2).1 +
          keys.rateKey ((roundPair keys π (state.1 + block) state.2).2 +
            keys.capacityKeyOut (roundPair keys π (state.1 + block) state.2).1),
        (roundPair keys π (state.1 + block) state.2).2 +
          keys.capacityKeyOut (roundPair keys π (state.1 + block) state.2).1) := by
  rw [absorbStep, spongePerm_apply]
  rfl

theorem holdsRoundsFrom_append {state : Rate × Capacity} {blocks blocks' : List Rate} :
    HoldsRoundsFrom keys π databases state (blocks ++ blocks') ↔
      HoldsRoundsFrom keys π databases state blocks ∧
        HoldsRoundsFrom keys π databases (absorbFrom (spongePerm keys π) state blocks) blocks' := by
  induction blocks generalizing state with
  | nil => simp [HoldsRoundsFrom]
  | cons block rest ih => simp [HoldsRoundsFrom, absorbFrom_cons, ih, and_assoc]

/-- Absorbing from a state reached by a tail extends the tail: the Msponge tail from `state`
appended to a tail of `state.2` is a tail of the final capacity. -/
theorem isTail_spongeTailFrom {blocks₀ : List Rate} {state : Rate × Capacity}
    (htail : IsTail π databases blocks₀ state.2) (blocks : List Rate)
    (hholds : HoldsRoundsFrom keys π databases state blocks) :
    IsTail π databases (blocks₀ ++ spongeTailFrom (spongePerm keys π) state blocks)
      (absorbFrom (spongePerm keys π) state blocks).2 := by
  induction blocks generalizing blocks₀ state with
  | nil => simpa using htail
  | cons block rest ih =>
    obtain ⟨⟨hkeyIn, hkeyOut⟩, hrest⟩ := hholds
    rw [spongeTailFrom_cons, absorbFrom_cons]
    have hstep : IsTail π databases (blocks₀ ++ [state.1 + block])
        (absorbStep (spongePerm keys π) state block).2 := by
      rw [absorbStep_spongePerm]
      exact IsTail.snoc htail hkeyIn rfl hkeyOut
    have := ih hstep hrest
    simpa [List.append_assoc] using this

/-- **The Msponge tail of an honest evaluation is a tail of the databases**, ending at the final
capacity, once the databases hold its rounds. -/
theorem isTail_spongeTail {blocks : List Rate} (hholds : HoldsRounds keys π databases blocks) :
    IsTail π databases (spongeTail (spongePerm keys π) blocks)
      (absorbBlocks (spongePerm keys π) blocks).2 := by
  have := isTail_spongeTailFrom (blocks₀ := []) (state := 0) IsTail.nil blocks hholds
  simpa [spongeTail, absorbBlocks] using this

/-- The Msponge tail of a nonempty evaluation is a head-tail (`IsHeadTail`) whose head is the
rate `π` leaves in the last round, once the databases hold its rounds. -/
theorem isHeadTail_spongeTail {blocks : List Rate} (block : Rate)
    (hholds : HoldsRounds keys π databases (blocks ++ [block])) :
    IsHeadTail π databases (spongeTail (spongePerm keys π) (blocks ++ [block]))
      (absorbBlocks (spongePerm keys π) (blocks ++ [block])).2
      (roundPair keys π ((absorbBlocks (spongePerm keys π) blocks).1 + block)
        (absorbBlocks (spongePerm keys π) blocks).2).1 := by
  obtain ⟨hblocks, ⟨hkeyIn, hkeyOut⟩, -⟩ := holdsRoundsFrom_append.1 hholds
  rw [spongeTail_append_singleton, absorbBlocks_append_singleton, absorbStep_spongePerm]
  exact ⟨_, _, _, _, _, _, rfl, isTail_spongeTail hblocks, hkeyIn, rfl, hkeyOut, rfl⟩

/-- **An honest evaluation reaches its output**: once the databases hold the rounds of a nonempty
`blocks` and the `rateKey` cell of its final capacity, the Msponge tail reaches
`truncate (spongeOutput φ blocks)` in the sense of `TailReaches`. -/
theorem tailReaches_spongeTail {Output : Type} (truncate : Rate → Output) {blocks : List Rate}
    (block : Rate) (hholds : HoldsRounds keys π databases (blocks ++ [block]))
    (hrate : databases.rateKey (absorbBlocks (spongePerm keys π) (blocks ++ [block])).2 =
      some (keys.rateKey (absorbBlocks (spongePerm keys π) (blocks ++ [block])).2)) :
    TailReaches π databases truncate (spongeTail (spongePerm keys π) (blocks ++ [block]))
      (truncate (spongeOutput (spongePerm keys π) (blocks ++ [block]))) :=
  ⟨_, _, _, isHeadTail_spongeTail block hholds, hrate, by
    rw [spongeOutput, absorbBlocks_append_singleton, absorbStep_spongePerm]⟩

end decomposition

end leanSphincs.Quantum

end
