module

public import Quantum.SeedStageFraction
public import Quantum.PublicEvaluation

@[expose] public section

/-!
# The chains against a public program

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 7. `Quantum/SeedStageFraction.lean`
counts the tables at which a hidden position of a seed derivation is the capacity a public
*one-block* cell's round reads `rateKey` at. The honest Keccak-256 calls are not all one block
(the leaf hashes absorb `v n` bytes of chain ends, `T_k` absorbs `k n` bytes of roots), and a
later round of a call enters the permutation at a state computed from the previous round's
output. This file generalizes the count to a **public program**: a list of calls, each a list of
blocks, absorbed from the zero state as the honest sponge does.

* **The rounds of a call.** `roundInputFrom φ state blocks j`, the state entering round `j` of a
  call absorbed from `state`; `roundCapacities_eq_map`: the capacities a call's rounds read
  `rateKey` at (`roundCapacities`, `Quantum/SeedStage.lean`, the quantity the good queries of
  `Quantum/PublicEvaluation.lean` are stated on) are the capacities of the outputs at the round
  inputs.
* **The steps of a program.** `programSteps program`: the blocks of the calls in order, each
  tagged as a first block or a later one; `programInput steps φ i`, the state entering step `i`
  (a first block at capacity `0`, a later block added into the previous output's rate);
  `programInput_eq_roundInputFrom`: the inputs of a call's steps are its round inputs.
* **The exploration.** `programNext steps seed`: the program's steps first, the chains of the
  derivations after (`explore_programNext_add`); `HitProgram`: a hit of the chains, or a chain
  output whose capacity a program step's output has.
* **The first hit is fresh.** A program step whose output has capacity `0` is a fresh hit at the
  first such step (`hitsBefore_programNext_of_zero`: a repeated input would have the same output
  earlier). When no program output has capacity `0`, the chains' first hit against the program is
  fresh (`hitsAt_of_hitProgram`): a chain's input at round `0` is a staged cell, which no first
  block is; a later block's input carries a nonzero capacity; a repeated input at a later chain
  round is a hit one round earlier. No condition on the program beyond its first blocks is
  needed: repeated calls repeat outputs, which the capacity-`0` case absorbs.
* **The count.** `GoodSeedStageAgainstProgram θ program`: the good set of the seed stage, and no
  hidden position is a capacity a round of a call reads `rateKey` at;
  `card_filter_le_sum_card_hitsBefore`, the count of bad tables through bad permutations at a
  seed, for any exploration; **`fraction_not_goodAgainstProgram_keccak`**: the bad fraction is at
  most `n'² / 2^511` for `n' = programRounds program + |KeygenDomain| · derivationBlocks ≤ 2^1599`,
  `programRounds` the total number of blocks. The program and the fact that its first blocks are
  no staged cells are to be supplied by the characterization of the honest queries
  (`Quantum/HonestQueries.lean`).

**Status.** This file states no security bound: it counts tables. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.Quantum

/-! ## The rounds of a call -/

section rounds

variable {Rate Capacity : Type} [Fintype Rate] [DecidableEq Rate] [AddCommGroup Rate]
  [Fintype Capacity] [DecidableEq Capacity] [AddCommGroup Capacity]

/-- **The state entering round `j` of a call** absorbed from `state`: the block added into the
rate of the previous round's output. -/
def roundInputFrom (φ : Equiv.Perm (Rate × Capacity)) :
    Rate × Capacity → List Rate → ℕ → Rate × Capacity
  | _, [], _ => 0
  | state, block :: _, 0 => (state.1 + block, state.2)
  | state, block :: rest, j + 1 => roundInputFrom φ (absorbStep φ state block) rest j

theorem roundInputFrom_zero (φ : Equiv.Perm (Rate × Capacity)) (state : Rate × Capacity)
    {blocks : List Rate} (h : blocks ≠ []) :
    roundInputFrom φ state blocks 0 = (state.1 + blocks.getD 0 0, state.2) := by
  cases blocks with
  | nil => exact absurd rfl h
  | cons block rest => rfl

theorem roundInputFrom_succ (φ : Equiv.Perm (Rate × Capacity)) :
    ∀ (state : Rate × Capacity) (blocks : List Rate) (j : ℕ), j + 1 < blocks.length →
      roundInputFrom φ state blocks (j + 1) =
        ((φ (roundInputFrom φ state blocks j)).1 + blocks.getD (j + 1) 0,
          (φ (roundInputFrom φ state blocks j)).2)
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | state, block :: rest, 0, h => by
    have hrest : rest ≠ [] := by
      intro hrest
      subst hrest
      exact absurd h (Nat.lt_irrefl _)
    show roundInputFrom φ (absorbStep φ state block) rest 0 = _
    rw [roundInputFrom_zero φ _ hrest]
    rfl
  | state, block :: rest, j + 1, h => by
    rw [List.length_cons] at h
    show roundInputFrom φ (absorbStep φ state block) rest (j + 1) = _
    rw [roundInputFrom_succ φ _ rest j (Nat.lt_of_succ_lt_succ h)]
    rfl

/-- **The capacities a call's rounds read `rateKey` at** are the capacities of the outputs at
the round inputs. -/
theorem roundCapacities_eq_map (keys : SpongeKeys Rate Capacity)
    (inner : Equiv.Perm (Rate × Capacity)) :
    ∀ (state : Rate × Capacity) (blocks : List Rate),
      roundCapacities keys inner state blocks =
        (List.range blocks.length).map fun j ↦
          (spongePerm keys inner (roundInputFrom (spongePerm keys inner) state blocks j)).2
  | _, [] => rfl
  | state, block :: rest => by
    rw [roundCapacities, roundCapacities_eq_map keys inner _ rest, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1

end rounds

variable [Params]

/-! ## The steps of a program -/

/-- The steps of a call: its blocks, the first tagged `true`. -/
def tagCall : List RateBits → List (Bool × RateBits)
  | [] => []
  | block :: rest => (true, block) :: rest.map fun block ↦ (false, block)

theorem length_tagCall : ∀ call : List RateBits, (tagCall call).length = call.length
  | [] => rfl
  | _ :: rest => by rw [tagCall, List.length_cons, List.length_map, List.length_cons]

/-- **The steps of a program**: the steps of its calls, in order. -/
def programSteps (program : List (List RateBits)) : List (Bool × RateBits) :=
  program.flatMap tagCall

theorem programSteps_append (program program' : List (List RateBits)) :
    programSteps (program ++ program') = programSteps program ++ programSteps program' :=
  List.flatMap_append

theorem programSteps_cons (call : List RateBits) (program : List (List RateBits)) :
    programSteps (call :: program) = tagCall call ++ programSteps program :=
  List.flatMap_cons

/-- The number of rounds of a program: its blocks. -/
def programRounds (program : List (List RateBits)) : ℕ := (programSteps program).length

theorem programRounds_eq (program : List (List RateBits)) :
    programRounds program = (program.map List.length).sum := by
  rw [programRounds, programSteps, List.length_flatMap]
  congr 1
  exact List.map_congr_left fun call _ ↦ length_tagCall call

/-- The default step of a lookup beyond the steps: a first block. -/
def zeroStep : Bool × RateBits := (true, 0)

theorem getD_tagCall_zero {call : List RateBits} (h : call ≠ []) :
    (tagCall call).getD 0 zeroStep = (true, call.getD 0 0) := by
  cases call with
  | nil => exact absurd rfl h
  | cons block rest => rfl

theorem getD_tagCall_succ (call : List RateBits) {j : ℕ} (h : j + 1 < call.length) :
    (tagCall call).getD (j + 1) zeroStep = (false, call.getD (j + 1) 0) := by
  cases call with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons block rest =>
    rw [List.length_cons] at h
    have hj : j < rest.length := Nat.lt_of_succ_lt_succ h
    rw [tagCall, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]

/-- A lookup in the middle part of an append. -/
theorem getD_append_middle {α : Type} (l₁ l₂ l₃ : List α) (d : α) {j : ℕ} (hj : j < l₂.length) :
    (l₁ ++ l₂ ++ l₃).getD (l₁.length + j) d = l₂.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

/-- The first step of a program is a first block. -/
theorem fst_getD_programSteps_zero :
    ∀ program : List (List RateBits), ((programSteps program).getD 0 zeroStep).1 = true
  | [] => rfl
  | [] :: program => by
    rw [programSteps_cons, tagCall, List.nil_append]
    exact fst_getD_programSteps_zero program
  | (block :: rest) :: program => by
    rw [programSteps_cons, tagCall, List.cons_append, List.getD_cons_zero]

/-- A step tagged as a first block holds the first block of a call of the program. -/
theorem exists_call_of_first :
    ∀ (program : List (List RateBits)) (i : ℕ), i < (programSteps program).length →
      ((programSteps program).getD i zeroStep).1 = true →
        ∃ call ∈ program, call ≠ [] ∧ ((programSteps program).getD i zeroStep).2 = call.getD 0 0
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | call :: program, i, hi, hfirst => by
    rw [programSteps_cons] at hi hfirst ⊢
    by_cases hlt : i < (tagCall call).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        ← List.getD_eq_getElem?_getD] at hfirst ⊢
      rw [length_tagCall] at hlt
      have hcall : call ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
      cases i with
      | zero => exact ⟨call, List.mem_cons_self .., hcall, by rw [getD_tagCall_zero hcall]⟩
      | succ j =>
        rw [getD_tagCall_succ call hlt] at hfirst
        exact absurd hfirst Bool.false_ne_true
    · have hge := Nat.le_of_not_lt hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
        ← List.getD_eq_getElem?_getD] at hfirst ⊢
      rw [List.length_append] at hi
      obtain ⟨call', hcall', hne, heq⟩ :=
        exists_call_of_first program (i - (tagCall call).length) (by omega) hfirst
      exact ⟨call', List.mem_cons_of_mem _ hcall', hne, heq⟩

/-! ## The inputs of the steps -/

/-- **The state entering step `i`**: a first block at capacity `0`; a later block added into the
rate of the previous step's output, at its capacity. -/
def programInput (steps : List (Bool × RateBits)) (φ : Equiv.Perm SpongeState) : ℕ → SpongeState
  | 0 => ((steps.getD 0 zeroStep).2, 0)
  | i + 1 =>
    if (steps.getD (i + 1) zeroStep).1 then ((steps.getD (i + 1) zeroStep).2, 0)
    else ((φ (programInput steps φ i)).1 + (steps.getD (i + 1) zeroStep).2,
      (φ (programInput steps φ i)).2)

section steps

variable (steps : List (Bool × RateBits)) (φ : Equiv.Perm SpongeState)

theorem programInput_zero : programInput steps φ 0 = ((steps.getD 0 zeroStep).2, 0) :=
  rfl

theorem programInput_succ_of_first {i : ℕ} (h : (steps.getD (i + 1) zeroStep).1 = true) :
    programInput steps φ (i + 1) = ((steps.getD (i + 1) zeroStep).2, 0) := by
  rw [programInput, ite_eq_left h]

theorem programInput_succ_of_not_first {i : ℕ} (h : (steps.getD (i + 1) zeroStep).1 = false) :
    programInput steps φ (i + 1) =
      ((φ (programInput steps φ i)).1 + (steps.getD (i + 1) zeroStep).2,
        (φ (programInput steps φ i)).2) := by
  rw [programInput, ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

end steps

/-- **The inputs of a call's steps are its round inputs**, absorbed from the zero state. -/
theorem programInput_eq_roundInputFrom (pre : List (List RateBits)) (call : List RateBits)
    (post : List (List RateBits)) (φ : Equiv.Perm SpongeState) :
    ∀ j < call.length,
      programInput (programSteps (pre ++ call :: post)) φ ((programSteps pre).length + j) =
        roundInputFrom φ 0 call j
  | 0, hj => by
    have hcall : call ≠ [] := List.ne_nil_of_length_pos hj
    have hstep : (programSteps (pre ++ call :: post)).getD ((programSteps pre).length + 0)
        zeroStep = (true, call.getD 0 0) := by
      rw [programSteps_append, programSteps_cons, ← List.append_assoc,
        getD_append_middle _ _ _ _ (by rw [length_tagCall]; exact hj), getD_tagCall_zero hcall]
    rw [roundInputFrom_zero φ 0 hcall, Prod.fst_zero, Prod.snd_zero, zero_add]
    rw [Nat.add_zero] at hstep ⊢
    generalize (programSteps pre).length = offset at hstep ⊢
    cases offset with
    | zero => rw [programInput_zero, hstep]
    | succ k =>
      rw [programInput_succ_of_first _ _ (by rw [hstep]), hstep]
  | j + 1, hj => by
    have hstep : (programSteps (pre ++ call :: post)).getD ((programSteps pre).length + (j + 1))
        zeroStep = (false, call.getD (j + 1) 0) := by
      rw [programSteps_append, programSteps_cons, ← List.append_assoc,
        getD_append_middle _ _ _ _ (by rw [length_tagCall]; exact hj),
        getD_tagCall_succ call hj]
    rw [← Nat.add_assoc] at hstep ⊢
    rw [programInput_succ_of_not_first _ _ (by rw [hstep]), hstep,
      programInput_eq_roundInputFrom pre call post φ j (Nat.lt_of_succ_lt hj),
      roundInputFrom_succ φ 0 call j hj]

/-! ## The exploration with the program first -/

section explore

variable (steps : List (Bool × RateBits)) (seed : MasterSeed)

/-- **The next input with the program first**: step `i < |steps|` enters the program's `i`-th
input, read off the step and the previous output; the later steps follow the chains. -/
noncomputable def programNext (history : List (SpongeState × SpongeState)) : SpongeState :=
  if history.length < steps.length then
    if (steps.getD history.length zeroStep).1 then ((steps.getD history.length zeroStep).2, 0)
    else ((history.getD (history.length - 1) zeroPair).2.1 + (steps.getD history.length zeroStep).2,
      (history.getD (history.length - 1) zeroPair).2.2)
  else chainNext seed (history.drop steps.length)

/-- The exploration of the program: each input with its image. -/
def programExplore (φ : Equiv.Perm SpongeState) : List (SpongeState × SpongeState) :=
  (List.range steps.length).map fun i ↦ (programInput steps φ i, φ (programInput steps φ i))

theorem length_programExplore (φ : Equiv.Perm SpongeState) :
    (programExplore steps φ).length = steps.length := by
  rw [programExplore, List.length_map, List.length_range]

theorem programNext_map_range (φ : Equiv.Perm SpongeState) {i : ℕ} (hi : i < steps.length) :
    programNext steps seed ((List.range i).map fun j ↦
      (programInput steps φ j, φ (programInput steps φ j))) = programInput steps φ i := by
  rw [programNext, List.length_map, List.length_range, ite_eq_left hi]
  cases i with
  | zero =>
    rw [List.range_zero, List.map_nil, List.getD_nil, programInput_zero]
    split_ifs with hfirst
    · rfl
    · rw [show zeroPair.2.1 = 0 from rfl, show zeroPair.2.2 = 0 from rfl, zero_add]
  | succ k =>
    rw [Nat.add_sub_cancel, getD_map_range_of_lt _ _ (Nat.lt_succ_self k), programInput]

theorem explore_programNext_le (φ : Equiv.Perm SpongeState) :
    ∀ i ≤ steps.length, explore (programNext steps seed) φ i =
      (List.range i).map fun j ↦ (programInput steps φ j, φ (programInput steps φ j))
  | 0, _ => rfl
  | i + 1, h => by
    have hih := explore_programNext_le φ i (Nat.le_of_succ_le h)
    rw [explore, hih, programNext_map_range steps seed φ (Nat.lt_of_succ_le h), List.range_succ,
      List.map_append, List.map_singleton]

theorem programNext_explore (φ : Equiv.Perm SpongeState) {i : ℕ} (hi : i < steps.length) :
    programNext steps seed (explore (programNext steps seed) φ i) = programInput steps φ i := by
  rw [explore_programNext_le steps seed φ i hi.le]
  exact programNext_map_range steps seed φ hi

theorem programNext_append_explore (φ : Equiv.Perm SpongeState) (t : ℕ) :
    programNext steps seed (programExplore steps φ ++ explore (chainNext seed) φ t) =
      chainInput φ seed t := by
  rw [programNext, ite_eq_right (by rw [List.length_append, length_programExplore]; omega),
    List.drop_left' (length_programExplore steps φ), chainNext_explore]

/-- The exploration with the program first is the program, then the chains. -/
theorem explore_programNext_add (φ : Equiv.Perm SpongeState) :
    ∀ t : ℕ, explore (programNext steps seed) φ (steps.length + t) =
      programExplore steps φ ++ explore (chainNext seed) φ t
  | 0 => by
    rw [Nat.add_zero, explore_programNext_le steps seed φ _ le_rfl]
    show _ = programExplore steps φ ++ []
    rw [List.append_nil, programExplore]
  | t + 1 => by
    rw [Nat.add_succ, explore, explore_programNext_add φ t, programNext_append_explore, explore,
      chainNext_explore, List.append_assoc]

/-- **A hit against the program at chain step `t`**: a hit of the chains, or the output's
capacity is one a program step's output has. -/
def HitProgram (φ : Equiv.Perm SpongeState) (t : ℕ) : Prop :=
  Hit φ seed t ∨ ∃ i < steps.length, (φ (programInput steps φ i)).2 = (φ (chainInput φ seed t)).2

theorem mem_programExplore_of_lt (φ : Equiv.Perm SpongeState) {i : ℕ} (hi : i < steps.length) :
    (programInput steps φ i, φ (programInput steps φ i)) ∈ programExplore steps φ :=
  List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

open scoped Classical in
theorem mem_chainTarget_iff_hitProgram (φ : Equiv.Perm SpongeState) (t : ℕ) :
    φ (chainInput φ seed t) ∈
        chainTarget (programExplore steps φ ++ explore (chainNext seed) φ t) ↔
      HitProgram steps seed φ t := by
  rw [chainTarget, mem_filter]
  simp only [mem_univ, true_and]
  rw [InTarget, HitProgram, Hit]
  constructor
  · rintro (h | ⟨pair, hpair, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_append.1 hpair with hpub | hchain
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hpub
        exact Or.inr ⟨i, List.mem_range.1 hi, h⟩
      · obtain ⟨s, hs, rfl⟩ := (mem_explore_chainNext φ seed t).1 hchain
        exact Or.inl (Or.inr ⟨s, hs, h⟩)
  · rintro ((h | ⟨s, hs, h⟩) | ⟨i, hi, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, List.mem_append_right _ ((mem_explore_chainNext φ seed t).2 ⟨s, hs, rfl⟩),
        h⟩
    · exact Or.inr ⟨_, List.mem_append_left _ (mem_programExplore_of_lt steps φ hi), h⟩

/-! ## The first hit is fresh -/

/-- **A program step whose output has capacity `0` is a fresh hit at the first such step**: a
repeated input would have the same output earlier. -/
theorem hitsBefore_programNext_of_zero (φ : Equiv.Perm SpongeState) {i : ℕ}
    (hi : i < steps.length) (hzero : (φ (programInput steps φ i)).2 = 0) :
    HitsBefore (programNext steps seed) chainTarget steps.length φ := by
  classical
  have hex : ∃ i, i < steps.length ∧ (φ (programInput steps φ i)).2 = 0 := ⟨i, hi, hzero⟩
  have hlt : Nat.find hex < steps.length := (Nat.find_spec hex).1
  refine ⟨Nat.find hex, hlt, ?_⟩
  rw [HitsAt, programNext_explore steps seed φ hlt, explore_programNext_le steps seed φ _ hlt.le]
  refine ⟨?_, ?_⟩
  · intro hmem
    obtain ⟨pair, hpair, heq⟩ := mem_inputs.1 hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hpair
    have hj' := List.mem_range.1 hj
    have heq' : programInput steps φ j = programInput steps φ (Nat.find hex) := heq
    have hzero' : (φ (programInput steps φ j)).2 = 0 := by
      rw [heq']
      exact (Nat.find_spec hex).2
    exact Nat.find_min hex hj' ⟨hj'.trans hlt, hzero'⟩
  · rw [chainTarget, mem_filter]
    simp only [mem_univ, true_and]
    exact Or.inl (Nat.find_spec hex).2

/-- **The first hit against the program is at a fresh input**, when no program output has
capacity `0`. A chain's input at round `0` is a staged cell, which no first block is; a later
block's input carries a nonzero capacity; a repeated input at a later chain round is a hit one
round earlier; a repeated chain input is as for the chains alone. -/
theorem hitsAt_of_hitProgram
    (hcells : ∀ i < steps.length, (steps.getD i zeroStep).1 = true →
      ∀ parameter domain, (steps.getD i zeroStep).2 ≠ stagedCell parameter domain seed)
    (hhead : (steps.getD 0 zeroStep).1 = true) (φ : Equiv.Perm SpongeState)
    (hzero : ∀ i < steps.length, (φ (programInput steps φ i)).2 ≠ 0) {t : ℕ}
    (hhit : HitProgram steps seed φ t) (hfirst : ∀ s < t, ¬ HitProgram steps seed φ s) :
    HitsAt (programNext steps seed) chainTarget (steps.length + t) φ := by
  rw [HitsAt, explore_programNext_add, programNext_append_explore,
    mem_chainTarget_iff_hitProgram]
  refine ⟨?_, hhit⟩
  intro hmem
  obtain ⟨pair, hpair, heq⟩ := mem_inputs.1 hmem
  rcases List.mem_append.1 hpair with hpub | hchain
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hpub
    have hi' := List.mem_range.1 hi
    have heq' : programInput steps φ i = chainInput φ seed t := heq
    by_cases ht : t < domainCount
    · rw [chainInput_of_lt φ seed ht] at heq'
      cases i with
      | zero =>
        rw [programInput_zero] at heq'
        exact hcells 0 hi' hhead _ _ (Prod.mk.inj heq').1
      | succ k =>
        cases hfirstk : (steps.getD (k + 1) zeroStep).1 with
        | true =>
          rw [programInput_succ_of_first _ _ hfirstk] at heq'
          exact hcells _ hi' hfirstk _ _ (Prod.mk.inj heq').1
        | false =>
          rw [programInput_succ_of_not_first _ _ hfirstk] at heq'
          exact hzero k (Nat.lt_of_succ_lt hi') (Prod.mk.inj heq').2
    · have ht' := not_lt.1 ht
      have hpos := domainCount_pos
      have h0 := snd_chainInput_of_ge φ seed ht'
      rw [← heq'] at h0
      cases i with
      | zero =>
        rw [programInput_zero] at h0
        exact hfirst (t - domainCount) (by omega) (Or.inl (Or.inl h0.symm))
      | succ k =>
        cases hfirstk : (steps.getD (k + 1) zeroStep).1 with
        | true =>
          rw [programInput_succ_of_first _ _ hfirstk] at h0
          exact hfirst (t - domainCount) (by omega) (Or.inl (Or.inl h0.symm))
        | false =>
          rw [programInput_succ_of_not_first _ _ hfirstk] at h0
          exact hfirst (t - domainCount) (by omega) (Or.inr ⟨k, Nat.lt_of_succ_lt hi', h0⟩)
  · exact chainInput_notMem_of_first φ seed (fun s hs h ↦ hfirst s hs (Or.inl h))
      (mem_inputs.2 ⟨pair, hchain, heq⟩)

theorem hitsBefore_of_exists_hitProgram
    (hcells : ∀ i < steps.length, (steps.getD i zeroStep).1 = true →
      ∀ parameter domain, (steps.getD i zeroStep).2 ≠ stagedCell parameter domain seed)
    (hhead : (steps.getD 0 zeroStep).1 = true) (φ : Equiv.Perm SpongeState) {n : ℕ}
    (h : ∃ t < n, HitProgram steps seed φ t) :
    HitsBefore (programNext steps seed) chainTarget (steps.length + n) φ := by
  classical
  by_cases hzero : ∃ i < steps.length, (φ (programInput steps φ i)).2 = 0
  · obtain ⟨i, hi, hzero⟩ := hzero
    obtain ⟨t, ht, hhit⟩ := hitsBefore_programNext_of_zero steps seed φ hi hzero
    exact ⟨t, by omega, hhit⟩
  · push Not at hzero
    obtain ⟨t, ht, hhit⟩ := h
    have hex : ∃ t, HitProgram steps seed φ t := ⟨t, hhit⟩
    have hle : Nat.find hex ≤ t := Nat.find_le hhit
    refine ⟨steps.length + Nat.find hex, by omega, ?_⟩
    exact hitsAt_of_hitProgram steps seed hcells hhead φ hzero (Nat.find_spec hex)
      fun s hs ↦ Nat.find_min hex hs

end explore

/-! ## The good set against a program -/

/-- **The good set against a public program**: the good set of the seed stage, and no hidden
position is a capacity a round of a call of the program reads `rateKey` at. -/
def GoodSeedStageAgainstProgram (θ : SlottedTable) (program : List (List RateBits)) : Prop :=
  GoodSeedStage θ ∧
    ∀ call ∈ program, ∀ capacity ∈ roundCapacities θ.1.1 θ.1.2.1 0 call, NotHidden θ capacity

noncomputable instance (θ : SlottedTable) (program : List (List RateBits)) :
    Decidable (GoodSeedStageAgainstProgram θ program) :=
  open scoped Classical in inferInstance

/-- **A table outside the good set against a program hits** at some step. -/
theorem exists_hitProgram_of_not_goodAgainstProgram (θ : SlottedTable)
    (program : List (List RateBits)) (h : ¬ GoodSeedStageAgainstProgram θ program) :
    ∃ t < domainCount * derivationBlocks,
      HitProgram (programSteps program) θ.1.2.2 (spongePerm θ.1.1 θ.1.2.1) t := by
  rw [GoodSeedStageAgainstProgram, not_and_or] at h
  rcases h with h | h
  · obtain ⟨t, ht, hhit⟩ := exists_hit_of_not_good θ h
    exact ⟨t, ht, Or.inl hhit⟩
  · push Not at h
    obtain ⟨call, hcall, capacity, hcapacity, hhidden⟩ := h
    rw [NotHidden] at hhidden
    push Not at hhidden
    obtain ⟨domain, k, hk⟩ := hhidden
    obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.1 hcall
    rw [roundCapacities_eq_map, List.mem_map] at hcapacity
    obtain ⟨j, hj, rfl⟩ := hcapacity
    have hj' := List.mem_range.1 hj
    refine ⟨stepOf domain k.val, stepOf_lt domain k.isLt,
      Or.inr ⟨(programSteps pre).length + j, ?_, ?_⟩⟩
    · rw [programSteps_append, programSteps_cons, List.length_append, List.length_append,
        length_tagCall]
      omega
    · rw [programInput_eq_roundInputFrom pre call post _ j hj', ← hiddenPosition_eq_chain]
      exact hk.symm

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
/-- **The bad permutations at a seed, against a program**: those hitting at some step. -/
noncomputable def badPermutationsProgram (steps : List (Bool × RateBits)) (seed : MasterSeed) :
    Finset (Equiv.Perm SpongeState) :=
  univ.filter fun φ ↦
    HitsBefore (programNext steps seed) chainTarget
      (steps.length + domainCount * derivationBlocks) φ

/-- The condition on a program: no first block of a call is a staged cell. -/
def NoStagedFirstBlock (program : List (List RateBits)) : Prop :=
  ∀ call ∈ program, ∀ parameter domain seed, call.getD 0 0 ≠ stagedCell parameter domain seed

/-- A bad table's permutation hits before step `programRounds + |KeygenDomain| ·
derivationBlocks`. -/
theorem hitsBefore_of_not_goodAgainstProgram (θ : SlottedTable) (program : List (List RateBits))
    (hcells : NoStagedFirstBlock program) (h : ¬ GoodSeedStageAgainstProgram θ program) :
    HitsBefore (programNext (programSteps program) θ.1.2.2) chainTarget
      ((programSteps program).length + domainCount * derivationBlocks)
      (spongePerm θ.1.1 θ.1.2.1) :=
  hitsBefore_of_exists_hitProgram _ _
    (fun i hi hfirst parameter domain ↦ by
      obtain ⟨call, hcall, -, heq⟩ := exists_call_of_first program i hi hfirst
      rw [heq]
      exact hcells call hcall parameter domain θ.1.2.2)
    (fst_getD_programSteps_zero program) _ (exists_hitProgram_of_not_goodAgainstProgram θ program h)

/-- **The bad permutations at a seed, against a program**, number at most
`n' · |Perm| · n' |RateBits| / (N - n')`, `n' = programRounds + |KeygenDomain| ·
derivationBlocks`. -/
theorem card_badPermutationsProgram_mul_le (steps : List (Bool × RateBits)) (seed : MasterSeed) :
    #(badPermutationsProgram steps seed) *
        (Fintype.card SpongeState - (steps.length + domainCount * derivationBlocks)) ≤
      (steps.length + domainCount * derivationBlocks) * (Fintype.card (Equiv.Perm SpongeState) *
        ((steps.length + domainCount * derivationBlocks) * Fintype.card RateBits)) :=
  card_hitsBefore_mul_le (programNext steps seed) chainTarget _ _ fun t ht history hlength ↦
    (card_chainTarget_le history).trans (Nat.mul_le_mul_right _ (by omega))

open scoped Classical in
theorem card_not_goodAgainstProgram_le (program : List (List RateBits))
    (hcells : NoStagedFirstBlock program) :
    #(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStageAgainstProgram θ program) ≤
      Fintype.card DerivationSlots *
        (Fintype.card (SpongeKeys RateBits CapacityBits) *
          ∑ seed, #(badPermutationsProgram (programSteps program) seed)) :=
  card_filter_le_sum_card_hitsBefore _ (programNext (programSteps program)) _ fun θ h ↦
    hitsBefore_of_not_goodAgainstProgram θ program hcells h

/-- **The bad fraction against a program, as a count**:
`#bad · (N - n') ≤ |SlottedTable| · n'² |RateBits|`, `n' = programRounds + |KeygenDomain| ·
derivationBlocks` and `N = |SpongeState|`. -/
theorem card_not_goodAgainstProgram_mul_le (program : List (List RateBits))
    (hcells : NoStagedFirstBlock program) :
    #(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStageAgainstProgram θ program) *
        (Fintype.card SpongeState - (programRounds program + domainCount * derivationBlocks)) ≤
      Fintype.card SlottedTable * ((programRounds program + domainCount * derivationBlocks) *
        ((programRounds program + domainCount * derivationBlocks) * Fintype.card RateBits)) := by
  have htotal : (∑ seed, #(badPermutationsProgram (programSteps program) seed)) *
      (Fintype.card SpongeState - (programRounds program + domainCount * derivationBlocks)) ≤
      Fintype.card MasterSeed * ((programRounds program + domainCount * derivationBlocks) *
        (Fintype.card (Equiv.Perm SpongeState) *
          ((programRounds program + domainCount * derivationBlocks) * Fintype.card RateBits))) := by
    rw [sum_mul]
    refine (sum_le_sum fun seed _ ↦ card_badPermutationsProgram_mul_le _ seed).trans
      (le_of_eq ?_)
    rw [sum_const, card_univ, smul_eq_mul]
    rfl
  rw [show Fintype.card SlottedTable = Fintype.card (SpongeKeys RateBits CapacityBits) *
      (Fintype.card (Equiv.Perm SpongeState) * Fintype.card MasterSeed) *
        Fintype.card DerivationSlots by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]]
  exact seedStage_count_arith _ _ _ _ _ _ _ _ _ (card_not_goodAgainstProgram_le program hcells)
    htotal

/-- **The bad fraction against a program**: at most `n'² |RateBits| / (|SpongeState| - n')`,
`n' = programRounds + |KeygenDomain| · derivationBlocks`. -/
theorem fraction_not_goodAgainstProgram_le (program : List (List RateBits))
    (hcells : NoStagedFirstBlock program)
    (hn : programRounds program + domainCount * derivationBlocks < Fintype.card SpongeState) :
    (#(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStageAgainstProgram θ program) : ℝ≥0∞) /
        Fintype.card SlottedTable ≤
      ((programRounds program + domainCount * derivationBlocks) *
          ((programRounds program + domainCount * derivationBlocks) * Fintype.card RateBits) : ℕ) /
        ((Fintype.card SpongeState - (programRounds program + domainCount * derivationBlocks) :
          ℕ) : ℝ≥0∞) :=
  natCast_div_le_natCast_div (Nat.sub_ne_zero_of_lt hn)
    (card_not_goodAgainstProgram_mul_le program hcells)

/-- **The bad fraction against a program at Keccak's sizes**: at most `n'² / 2^511` for
`n' = programRounds + |KeygenDomain| · derivationBlocks ≤ 2^1599`. -/
theorem fraction_not_goodAgainstProgram_keccak (program : List (List RateBits))
    (hcells : NoStagedFirstBlock program)
    (hn : programRounds program + domainCount * derivationBlocks ≤ 2 ^ 1599) :
    (#(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStageAgainstProgram θ program) : ℝ≥0∞) /
        Fintype.card SlottedTable ≤
      ((programRounds program + domainCount * derivationBlocks) *
        (programRounds program + domainCount * derivationBlocks) : ℕ) / 2 ^ 511 := by
  have hsucc : (1600 : ℕ) = 1599 + 1 := rfl
  have hpow : ∀ k : ℕ, (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := fun k ↦ pow_succ 2 k
  have hadd : (1599 : ℕ) = rateBits + 511 := rfl
  have hsplit : (2 : ℕ) ^ rateBits * 2 ^ 511 = 2 ^ 1599 := by rw [hadd, pow_add]
  have hlt : programRounds program + domainCount * derivationBlocks < Fintype.card SpongeState := by
    rw [card_spongeState, hsucc, hpow]
    have := Nat.one_le_two_pow (n := 1599)
    omega
  have hgap : Fintype.card RateBits * 2 ^ 511 ≤
      Fintype.card SpongeState - (programRounds program + domainCount * derivationBlocks) := by
    rw [card_rateBits, hsplit, card_spongeState, hsucc, hpow]
    omega
  refine (fraction_not_goodAgainstProgram_le program hcells hlt).trans ?_
  have h := fraction_arith ((programRounds program + domainCount * derivationBlocks) *
    (programRounds program + domainCount * derivationBlocks)) (Fintype.card RateBits) _ hgap
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.mul_assoc] at h
  exact h

end leanSphincs.Quantum
