module

public import Quantum.TailTargets

@[expose] public section

/-!
# A hit on a whole honest tail leaves the ideal path

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e); the per-tail target of
`quantum-security/OPEN-DECISIONS.md` §2, exempting the whole ideal tails of the pool inputs). A log
hit whose tail is not honest is in `TargetBad`; one whose tail is a whole honest tail, at databases
that step along the ideal path, is impossible (`Quantum/TailTargets.lean`). This file treats a hit
whose tail is the ideal tail of a pool input while the databases leave that path:

* `idealEnd`: the ideal state after a prefix of an input's blocks.
* `offPath_of_tailFrom_eq`: two block lists, one determined, whose tails agree (the databases' and
  the ideal one) but which differ, split at the first round where the databases leave the ideal
  path. That round is not the last: if the databases' step from the ideal state at a block
  differs from the ideal state, the next tail entries agree only if the databases hold a capacity
  key in at the next ideal rate plus the next block.
* `OffPath`: a pool input, a split of its blocks `pre ++ block :: next :: rest` with the
  databases stepping along the ideal path on `pre`, leaving it at `block` (a step to another
  state, so the databases hold the round's three cells, one of them off the coins' value), and
  holding a capacity key in at the ideal rate after `block` plus `next`, a sum that is an entry
  of the hit's tail (`mem_idealTailFrom`). That ideal rate is the rate coin of a round before the
  last, which no honest answer reads.
* `mem_targetBad_or_offPath_of_logHit`: **a log hit puts every database the read log extends into
  `TargetBad`, or the read log is `OffPath`** (no hypothesis on the ideal path).

**Status.** Deterministic. Bounding `OffPath` at the final states (the read log names an unread
rate coin of a pool input whose round it does not hold with the coins' values) is a later part;
see `OPEN-DECISIONS.md` §2. No security bound is proved here.
-/

open leanSphincs.Keccak (padFirst)

namespace leanSphincs.Quantum

open _root_.Quantum
open Security Security.TargetAssignment
open SufCma

variable [Params]

/-! ## The first round off the ideal path -/

section split

variable (coins : Coins) (input : HashInput)

/-- **The ideal state after a prefix** of the blocks of `input`, from `state` at round `round`. -/
def idealEnd : SpongeState → ℕ → List RateBits → SpongeState
  | state, _, [] => state
  | _, round, _ :: rest => idealEnd (idealState coins input round) (round + 1) rest

variable {coins input} {π : Equiv.Perm SpongeState}
  {databases : SpongeDatabases RateBits CapacityBits}

/-- **Agreeing tails of different block lists leave the ideal path before the last round**: if a
determined tail from `state` is the ideal tail of other blocks, the other blocks split as
`pre ++ block :: next :: rest`, the databases step along the ideal path on `pre`, their step at
`block` reaches a state other than the ideal one, and they hold a capacity key in at the ideal
rate after `block` plus `next`. -/
theorem offPath_of_tailFrom_eq {state state' : SpongeState} {round : ℕ}
    {blocks blocks' : List RateBits}
    (h : databaseAbsorbFrom π databases state blocks = some state')
    (htail : databaseTailFrom π databases state blocks =
      idealTailFrom coins input state round blocks')
    (hne : blocks ≠ blocks') :
    ∃ pre block next rest, blocks' = pre ++ block :: next :: rest ∧
      StepsIdeal coins input π databases state round pre ∧
      (∃ state₁, databaseStep π databases (idealEnd coins input state round pre) block =
        some state₁ ∧ state₁ ≠ idealState coins input (round + pre.length)) ∧
      databases.capacityKeyIn ((idealState coins input (round + pre.length)).1 + next) ≠ none := by
  induction blocks generalizing state round blocks' with
  | nil =>
    cases blocks' with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [idealTailFrom] at htail
  | cons block rest ih =>
    cases blocks' with
    | nil => simp [databaseTailFrom_cons, idealTailFrom] at htail
    | cons block' rest' =>
      rw [databaseTailFrom_cons, idealTailFrom, List.cons.injEq] at htail
      obtain ⟨hblock, hrest⟩ := htail
      obtain rfl := add_left_cancel hblock
      rw [databaseAbsorbFrom_cons, Option.bind_eq_some_iff] at h
      obtain ⟨state₁, hstep, h⟩ := h
      rw [hstep, Option.elim_some] at hrest
      by_cases hideal : state₁ = idealState coins input round
      · subst hideal
        obtain ⟨pre, b, next, tail, rfl, hsteps, hoff, hkey⟩ :=
          ih h hrest fun heq ↦ hne (by rw [heq])
        refine ⟨block :: pre, b, next, tail, rfl, ⟨hstep, hsteps⟩, ?_, ?_⟩
        · rw [List.length_cons, Nat.add_comm pre.length 1, ← Nat.add_assoc]
          exact hoff
        · rw [List.length_cons, Nat.add_comm pre.length 1, ← Nat.add_assoc]
          exact hkey
      · cases rest with
        | nil =>
          cases rest' with
          | nil => exact absurd rfl hne
          | cons _ _ => simp [databaseTailFrom_nil, idealTailFrom] at hrest
        | cons c rest₀ =>
          cases rest' with
          | nil => simp [databaseTailFrom_cons, idealTailFrom] at hrest
          | cons next tail =>
            rw [databaseTailFrom_cons, idealTailFrom, List.cons.injEq] at hrest
            refine ⟨[], block, next, tail, rfl, trivial, ?_, ?_⟩
            · rw [List.length_nil, Nat.add_zero]
              exact ⟨state₁, hstep, hideal⟩
            · rw [List.length_nil, Nat.add_zero, ← hrest.1]
              rw [databaseAbsorbFrom_cons, Option.bind_eq_some_iff] at h
              obtain ⟨_, hstep₁, -⟩ := h
              rw [databaseStep_eq_some_iff] at hstep₁
              obtain ⟨keyIn, -, -, hkeyIn, -⟩ := hstep₁
              rw [hkeyIn]
              exact Option.some_ne_none _

end split

/-- **The ideal tail names the next ideal rate**: after a prefix `pre` and a block, the ideal tail
holds the ideal rate after that block plus the next block. -/
theorem mem_idealTailFrom (coins : Coins) (input : HashInput) (block next : RateBits)
    (rest : List RateBits) :
    ∀ (pre : List RateBits) (state : SpongeState) (round : ℕ),
      (idealState coins input (round + pre.length)).1 + next ∈
        idealTailFrom coins input state round (pre ++ block :: next :: rest)
  | [], state, round => by
    rw [List.nil_append, List.length_nil, Nat.add_zero, idealTailFrom, idealTailFrom]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  | b :: pre, state, round => by
    rw [List.cons_append, idealTailFrom, List.length_cons, ← Nat.add_assoc,
      Nat.add_right_comm]
    exact List.mem_cons_of_mem _ (mem_idealTailFrom coins input block next rest pre _ _)

/-! ## The off-path event -/

section event

variable (π : Equiv.Perm SpongeState) (coins : Coins)

/-- **The databases leave the ideal path of a pool input and name its next ideal rate**: some
pool input's blocks split as `pre ++ block :: next :: rest`, the databases step along its ideal
path on `pre`, their step at `block` misses the ideal state, and they hold a capacity key in at
the ideal rate after `block` plus `next`; that sum is an entry of the Msponge tail of `hit` off
the databases (the hit's tail is the pool input's ideal tail). -/
def OffPath (databases : SpongeDatabases RateBits CapacityBits) (hit : HashInput) : Prop :=
  ∃ input' ∈ honestPool (coinSeeded 0 coins), ∃ pre block next rest,
    blocks padFirst input' = pre ++ block :: next :: rest ∧
    StepsIdeal coins input' π databases 0 0 pre ∧
    (∃ state₁, databaseStep π databases (idealEnd coins input' 0 0 pre) block = some state₁ ∧
      state₁ ≠ idealState coins input' pre.length) ∧
    databases.capacityKeyIn ((idealState coins input' pre.length).1 + next) ≠ none ∧
    (idealState coins input' pre.length).1 + next ∈ databaseTail π databases (blocks padFirst hit)

variable {π coins} {seed : MasterSeed}

/-- **A hit whose tail is the ideal tail of a pool input leaves that ideal path.** -/
theorem offPath_of_mem_honestTails {databases : SpongeDatabases RateBits CapacityBits}
    {input : HashInput} (hdet : Determines π databases input)
    (htarget : truncateHash (unionKeccak π databases input).run ∈
      targets (coinData π seed coins).publicKey.parameter (coinPoolTable π seed coins) input)
    (hhonest : databaseTail π databases (blocks padFirst input) ∈ honestTails coins) :
    OffPath π coins databases input := by
  obtain ⟨input', hin', htail⟩ := hhonest
  obtain ⟨rate, hrate⟩ := hdet
  rw [databaseOutput, Option.map_eq_some_iff] at hrate
  obtain ⟨state, hstate, -⟩ := hrate
  have hne : blocks padFirst input ≠ blocks padFirst input' := fun h ↦
    not_mem_honestPool_of_mem_targets htarget
      ((blocks_injective padFirst_ne_zero padFirst_ne_zero h).2 ▸ hin')
  obtain ⟨pre, block, next, rest, hsplit, hsteps, hoff, hkey⟩ :=
    offPath_of_tailFrom_eq hstate htail hne
  simp only [Nat.zero_add] at hoff hkey
  refine ⟨input', hin', pre, block, next, rest, hsplit, hsteps, hoff, hkey, ?_⟩
  rw [htail, idealTail, hsplit]
  simpa only [Nat.zero_add] using mem_idealTailFrom coins input' block next rest pre 0 0

/-- **A log hit puts every database the read log extends into `TargetBad`, or the read log
leaves the ideal path of a pool input and names its next ideal rate.** -/
theorem mem_targetBad_or_offPath_of_logHit {o : OutcomeValue} {input : HashInput}
    {databases : SpongeDatabases RateBits CapacityBits}
    (hext : ExtendsAll databases o.2.2.1.toSpongeDatabases)
    (hdet : Determines π o.2.2.1.toSpongeDatabases input)
    (htarget :
      letI : ShakeTable := coinShakeTable coins
      truncateHash (unionKeccak π o.2.2.1.toSpongeDatabases input).run ∈
        poolTargets (coinSeeded seed coins).keccakAnswer seed (coinData π seed coins).publicKey
          input) :
    databases ∈ TargetBad π rateDigest (coinTailTarget π seed coins) ∨
      OffPath π coins o.2.2.1.toSpongeDatabases input := by
  by_cases hhonest : databaseTail π o.2.2.1.toSpongeDatabases (blocks padFirst input) ∈
      honestTails coins
  · exact Or.inr (offPath_of_mem_honestTails hdet htarget hhonest)
  · exact Or.inl (mem_targetBad_of_logHit_of_extendsAll hext hdet htarget hhonest)

end event

end leanSphincs.Quantum
