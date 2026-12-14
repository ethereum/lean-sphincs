module

public import Quantum.LogHits
public import Quantum.KeygenRounds

@[expose] public section

/-!
# The per-tail target of a log hit

Slice S4 of `quantum-security/qrpm-design.md` (§3.5, §7.7 (e); the per-tail target accepted in
`quantum-security/OPEN-DECISIONS.md` §2). The event `TargetBad π rateDigest target` (T3) takes one
target per Msponge tail, fixed in advance. A tail's head is the first block of its input, which
carries the address, so the target is read off the head; the tails the honest calls take with the
coins' values (the ideal tails of the pool inputs) have no target, since the signing batches
program their cells during the run. Only whole ideal tails are exempt (revised 2026-12-14,
`OPEN-DECISIONS.md` §2): an honest path the signer programs reaches its target at a proper prefix
only on an intermediate collision of the coins (`Quantum/IntermediateHits.lean`), and exempting
the prefixes would exempt the attacker's own evaluations of them too:

* `idealTail`: the Msponge tail of an input along the coins' ideal states (`idealState`); a
  database that steps along them has that tail (`databaseTailFrom_eq_idealTailFrom`).
* `headTarget`, `addressTarget`: the target of a tail is the value of the table at the address its
  head names, unless the tail is exempt.
* `honestTails`, `coinPoolTable`, `coinTailTarget`: the exempt tails are the ideal tails of the
  pool inputs; the table is the coins' restricted table (`poolTable` of the
  coin hash).
* `mem_targetBad_of_mem_targets`: a determined input whose hash value is a target of the table at
  it, and whose tail is not exempt, puts the databases into `TargetBad`; for the coins' targets
  `mem_targetBad_of_logHit` reads it off a log hit, and `mem_targetBad_of_logHit_of_extendsAll`
  carries it to any databases the read log extends.
* `blocks_prefix_of_idealTail_prefix`, `idealPrefix_cases`: a determined input whose tail is a
  prefix of the ideal tail of an input, at databases that step along the ideal states of that
  input over its rounds, is that input, or its output is an intermediate ideal rate of it (the
  rate after a round before the last).
* `not_mem_honestPool_of_mem_targets`: a hit on the coins' restricted targets is no pool input
  (a pool input is the canonical input of its address, or an encoding trial at an address
  without a position; no boundary position is a structural slot). So a hit whose tail is an
  honest tail is impossible at databases that step along the ideal path of its pool input
  (`not_mem_honestTails_of_stepsIdeal`, `mem_targetBad_of_logHit_of_stepsIdeal`: equal tails of
  equal length come from equal blocks). A hit whose tail is a proper prefix of an ideal tail,
  along the ideal path, is an `IntermediateHit` of the coins (`intermediateHit_of_honestTail`),
  the condition the program cost needs.

**Status.** Deterministic. The case that the databases leave the ideal path over an honest tail,
the read error to the final hardwired union and the program cost are later parts. No security
bound is proved here.
-/

open leanSphincs.Keccak (padFirst padBlock rate)

namespace leanSphincs.Quantum

open _root_.Quantum
open Security Security.Graph Security.PrunedGraph Security.TargetAssignment
open SufCma

variable [Params]

/-! ## The ideal tail -/

section ideal

variable (coins : Coins) (input : HashInput)

/-- The Msponge tail along the coins' ideal states of `input`, from `state` at round `round`: the
rates entering the inner permutation. -/
def idealTailFrom : SpongeState → ℕ → List RateBits → List RateBits
  | _, _, [] => []
  | state, round, block :: rest =>
    (state.1 + block) :: idealTailFrom (idealState coins input round) (round + 1) rest

/-- **The ideal tail of an input**: its Msponge tail along the coins' ideal states. -/
def idealTail : List RateBits :=
  idealTailFrom coins input 0 0 (blocks padFirst input)

theorem length_idealTailFrom (state : SpongeState) (round : ℕ) (blocks : List RateBits) :
    (idealTailFrom coins input state round blocks).length = blocks.length := by
  induction blocks generalizing state round with
  | nil => rfl
  | cons block rest ih => simp [idealTailFrom, ih]

variable (π : Equiv.Perm SpongeState) (databases : SpongeDatabases RateBits CapacityBits)

/-- **The databases step along the coins' ideal states** of `input` on `blocks`, from `state` at
round `round`. -/
def StepsIdeal : SpongeState → ℕ → List RateBits → Prop
  | _, _, [] => True
  | state, round, block :: rest =>
    databaseStep π databases state block = some (idealState coins input round) ∧
      StepsIdeal (idealState coins input round) (round + 1) rest

variable {coins input π databases}

/-- Databases that step along the ideal states have the ideal tail. -/
theorem databaseTailFrom_eq_idealTailFrom {state : SpongeState} {round : ℕ}
    {blocks : List RateBits} (h : StepsIdeal coins input π databases state round blocks) :
    databaseTailFrom π databases state blocks = idealTailFrom coins input state round blocks := by
  induction blocks generalizing state round with
  | nil => rfl
  | cons block rest ih =>
    rw [databaseTailFrom_cons, h.1, Option.elim_some, ih h.2]
    rfl

end ideal

/-! ## The target of a tail -/

section target

variable (table : Table)

/-- **The target of a head**: the value of the table at the address the head's bytes name. -/
noncomputable def headTarget (block : RateBits) : Option Digest :=
  (table (fieldsOfBytes ((blockBytes block).drop hashBytes))).map Entry.value

open scoped Classical in
/-- **The target of a tail**: none on an exempt tail, else the target of its head. -/
noncomputable def addressTarget (exempt : Set (List RateBits)) (tail : List RateBits) :
    Option Digest :=
  if tail ∈ exempt then none else tail.head?.bind (headTarget table)

/-- The address read off the first block of an input at an address. -/
theorem fieldsOfBytes_firstBlock_atFields {parameter : PublicParameter} {input : HashInput}
    {fields : TweakFields} (h : atFields parameter input fields) :
    fieldsOfBytes ((firstBlock padFirst input).drop hashBytes) = fields := by
  obtain ⟨payload, -, rfl⟩ := h
  have hbytes := hashBytes_eq
  have hrate : rate = 136 := rfl
  rw [firstBlock]
  split_ifs with h
  · rw [padBlock_eq_append _ _ h]
    simp only [List.append_assoc]
    rw [List.drop_left' (length_bytesLE_parameter parameter), fieldsOfBytes_fieldBytes]
  · rw [List.drop_take]
    simp only [List.append_assoc]
    rw [List.drop_left' (length_bytesLE_parameter parameter), List.take_append,
      List.take_of_length_le (by rw [fieldBytes_length]; omega), fieldsOfBytes_fieldBytes]

/-- The head of the tail of an input is its first block. -/
theorem head?_databaseTail_blocks (π : Equiv.Perm SpongeState)
    (databases : SpongeDatabases RateBits CapacityBits) (input : HashInput) :
    (databaseTail π databases (blocks padFirst input)).head? =
      some (blockBits (firstBlock padFirst input)) := by
  obtain ⟨rest, hrest⟩ := blocks_eq_headBlock_cons input
  have h0 := getD_blocks_zero padFirst input
  rw [hrest, List.getD_cons_zero] at h0
  rw [hrest, databaseTail, databaseTailFrom_cons, List.head?_cons, h0]
  simp

/-- **A target of the table at an input is the target of its first block.** -/
theorem headTarget_firstBlock {parameter : PublicParameter} {input : HashInput} {target : Digest}
    (htarget : target ∈ targets parameter table input) :
    headTarget table (blockBits (firstBlock padFirst input)) = some target := by
  rw [headTarget, blockBytes_blockBits _ (length_firstBlock _ _)]
  unfold targets at htarget
  split at htarget
  · simp at htarget
  · rename_i fields hfields
    rw [fieldsOfBytes_firstBlock_atFields ((parseFields_some_iff _ _ _).1 hfields)]
    split at htarget
    · simp at htarget
    · rename_i entry hentry
      rw [hentry, Option.map_some]
      split_ifs at htarget
      · simp at htarget
      · rw [Finset.mem_singleton.1 htarget]

/-- **A target of the table at an input is the target of the input's tail**, when the tail is
not exempt. -/
theorem addressTarget_databaseTail {π : Equiv.Perm SpongeState}
    {databases : SpongeDatabases RateBits CapacityBits} {parameter : PublicParameter}
    {exempt : Set (List RateBits)} {input : HashInput} {target : Digest}
    (htarget : target ∈ targets parameter table input)
    (hexempt : databaseTail π databases (blocks padFirst input) ∉ exempt) :
    addressTarget table exempt (databaseTail π databases (blocks padFirst input)) =
      some target := by
  simp only [addressTarget, hexempt, ↓reduceIte]
  rw [head?_databaseTail_blocks, Option.bind_some, headTarget_firstBlock table htarget]

/-- **A determined input whose hash value is a target of the table at it**, with a tail that is
not exempt, puts the databases into `TargetBad`. -/
theorem mem_targetBad_of_mem_targets {π : Equiv.Perm SpongeState}
    {databases : SpongeDatabases RateBits CapacityBits} {parameter : PublicParameter}
    {exempt : Set (List RateBits)} {input : HashInput} (h : Determines π databases input)
    (htarget : truncateHash (unionKeccak π databases input).run ∈ targets parameter table input)
    (hexempt : databaseTail π databases (blocks padFirst input) ∉ exempt) :
    databases ∈ TargetBad π rateDigest (addressTarget table exempt) :=
  mem_targetBad_of_truncateHash_eq _ h (addressTarget_databaseTail table htarget hexempt)

end target

/-! ## Honest tails along the ideal path -/

section honest

variable {π : Equiv.Perm SpongeState} {databases : SpongeDatabases RateBits CapacityBits}

omit [Params] in
/-- **Determined tails that are prefixes come from prefixes.** -/
theorem blocks_prefix_of_tail_prefix {state state' : SpongeState} {blocks blocks' : List RateBits}
    (h : databaseAbsorbFrom π databases state blocks = some state')
    (htail : databaseTailFrom π databases state blocks <+:
      databaseTailFrom π databases state blocks') :
    blocks <+: blocks' := by
  induction blocks generalizing state blocks' with
  | nil => exact List.nil_prefix
  | cons block rest ih =>
    cases blocks' with
    | nil => simp [databaseTailFrom_cons] at htail
    | cons block' rest' =>
      rw [databaseTailFrom_cons, databaseTailFrom_cons, List.cons_prefix_cons] at htail
      obtain ⟨hblock, hrest⟩ := htail
      obtain rfl := add_left_cancel hblock
      rw [databaseAbsorbFrom_cons, Option.bind_eq_some_iff] at h
      obtain ⟨state₁, hstep, h⟩ := h
      rw [hstep] at hrest
      exact List.cons_prefix_cons.2 ⟨rfl, ih h hrest⟩

variable {coins : Coins} {input : HashInput}

theorem StepsIdeal.of_append {state : SpongeState} {round : ℕ} {blocks rest : List RateBits}
    (h : StepsIdeal coins input π databases state round (blocks ++ rest)) :
    StepsIdeal coins input π databases state round blocks := by
  induction blocks generalizing state round with
  | nil => trivial
  | cons block blocks ih => exact ⟨h.1, ih h.2⟩

/-- Databases that step along the ideal states reach the ideal state of the last round. -/
theorem databaseAbsorbFrom_of_stepsIdeal {state : SpongeState} {round : ℕ} {block : RateBits}
    {blocks : List RateBits}
    (h : StepsIdeal coins input π databases state round (block :: blocks)) :
    databaseAbsorbFrom π databases state (block :: blocks) =
      some (idealState coins input (round + blocks.length)) := by
  induction blocks generalizing state round block with
  | nil => rw [databaseAbsorbFrom_cons, h.1, Option.bind_some]; rfl
  | cons block' blocks ih =>
    rw [databaseAbsorbFrom_cons, h.1, Option.bind_some, ih h.2, List.length_cons,
      Nat.add_comm blocks.length 1, Nat.add_assoc]

/-- **A determined tail that is a prefix of an ideal tail** comes from a prefix of its blocks,
when the databases step along the ideal states over the rounds of the tail. -/
theorem blocks_prefix_of_idealTail_prefix {state state' : SpongeState} {round : ℕ}
    {blocks blocks' : List RateBits}
    (h : databaseAbsorbFrom π databases state blocks = some state')
    (hsteps : StepsIdeal coins input π databases state round (blocks'.take blocks.length))
    (htail : databaseTailFrom π databases state blocks <+:
      idealTailFrom coins input state round blocks') :
    blocks <+: blocks' := by
  induction blocks generalizing state round blocks' with
  | nil => exact List.nil_prefix
  | cons block rest ih =>
    cases blocks' with
    | nil => simp [databaseTailFrom_cons, idealTailFrom] at htail
    | cons block' rest' =>
      rw [List.length_cons, List.take_succ_cons] at hsteps
      rw [databaseTailFrom_cons, idealTailFrom, List.cons_prefix_cons] at htail
      obtain ⟨hblock, hrest⟩ := htail
      obtain rfl := add_left_cancel hblock
      rw [hsteps.1, Option.elim_some] at hrest
      rw [databaseAbsorbFrom_cons, hsteps.1, Option.bind_some] at h
      exact List.cons_prefix_cons.2 ⟨rfl, ih h hsteps.2 hrest⟩

/-- **A determined input with an honest tail along the ideal path**: if the tail of a determined
`input` is a prefix of the ideal tail of `input'`, and the databases step along the coins' ideal
states of `input'` over the rounds of `input`, then `input` is `input'` or its output is the rate
of an ideal state of `input'` after a round before the last. -/
theorem idealPrefix_cases {input input' : HashInput} (hdet : Determines π databases input)
    (hsteps : StepsIdeal coins input' π databases 0 0
      ((blocks padFirst input').take (blocks padFirst input).length))
    (hprefix : databaseTail π databases (blocks padFirst input) <+: idealTail coins input') :
    input = input' ∨ ∃ round, round + 1 < (blocks padFirst input').length ∧
      databaseOutput π databases (blocks padFirst input) =
        some (idealState coins input' round).1 := by
  obtain ⟨rate, hrate⟩ := hdet
  rw [databaseOutput, Option.map_eq_some_iff] at hrate
  obtain ⟨state, hstate, -⟩ := hrate
  obtain ⟨rest, hrest⟩ := blocks_prefix_of_idealTail_prefix hstate hsteps hprefix
  rcases eq_or_ne rest [] with rfl | hne
  · rw [List.append_nil] at hrest
    exact Or.inl (blocks_injective padFirst_ne_zero padFirst_ne_zero hrest).2
  · right
    rw [← hrest, List.take_left] at hsteps
    obtain ⟨blocks₀, hblocks⟩ := blocks_eq_headBlock_cons input
    rw [hblocks] at hrest hsteps ⊢
    refine ⟨blocks₀.length, ?_, ?_⟩
    · rw [← hrest, List.length_append, List.length_cons]
      have := List.length_pos_of_ne_nil hne
      omega
    · rw [databaseOutput, databaseAbsorb, databaseAbsorbFrom_of_stepsIdeal hsteps,
        Nat.zero_add, Option.map_some]

/-- **A determined input whose tail is the ideal tail of `input'`**, at databases that step
along the ideal states of `input'` over its rounds, is `input'`. -/
theorem eq_of_databaseTail_eq_idealTail {input input' : HashInput}
    (hdet : Determines π databases input)
    (hsteps : StepsIdeal coins input' π databases 0 0
      ((blocks padFirst input').take (blocks padFirst input).length))
    (htail : databaseTail π databases (blocks padFirst input) = idealTail coins input') :
    input = input' := by
  obtain ⟨rate, hrate⟩ := hdet
  rw [databaseOutput, Option.map_eq_some_iff] at hrate
  obtain ⟨state, hstate, -⟩ := hrate
  have hp : databaseTail π databases (blocks padFirst input) <+: idealTail coins input' := by
    rw [htail]
  have hprefix := blocks_prefix_of_idealTail_prefix hstate hsteps hp
  have hlen := congrArg List.length htail
  rw [databaseTail, length_databaseTailFrom_of_eq_some hstate, idealTail,
    length_idealTailFrom] at hlen
  exact (blocks_injective padFirst_ne_zero padFirst_ne_zero
    (hprefix.eq_of_length hlen)).2

end honest

/-! ## The coins' target -/

section coins

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- **The honest tails**: the coins' ideal tails of the pool inputs. -/
def honestTails : Set (List RateBits) :=
  {tail | ∃ input ∈ honestPool (coinSeeded 0 coins), tail = idealTail coins input}

/-- **The coins' restricted table**: the table of `poolTargets` of the coin hash. -/
noncomputable def coinPoolTable : Table :=
  letI : ShakeTable := coinShakeTable coins
  poolTable (coinSeeded seed coins).keccakAnswer (coinData π seed coins).publicKey.parameter seed
    (graphLabels (coinSeeded seed coins).keccakAnswer
      (coinData π seed coins).publicKey.parameter seed)

/-- **The coins' per-tail target**: none on an honest tail, else the coins' restricted target at
the address of the head. -/
noncomputable def coinTailTarget : List RateBits → Option Digest :=
  addressTarget (coinPoolTable π seed coins) (honestTails coins)

/-- **An intermediate ideal hit** (a condition on the coins): some pool input has an ideal state
after a round before its last whose rate truncates to the coins' target at its first block. -/
def IntermediateHit : Prop :=
  ∃ input ∈ honestPool (coinSeeded 0 coins), ∃ round, round + 1 < (blocks padFirst input).length ∧
    headTarget (coinPoolTable π seed coins) (blockBits (firstBlock padFirst input)) =
      some (rateDigest (idealState coins input round).1)

variable {π seed coins}

/-- **A log hit whose tail is not honest puts the read log into `TargetBad`** of the coins'
per-tail target. -/
theorem mem_targetBad_of_logHit {o : OutcomeValue} {input : HashInput}
    (hdet : Determines π o.2.2.1.toSpongeDatabases input)
    (htarget :
      letI : ShakeTable := coinShakeTable coins
      truncateHash (unionKeccak π o.2.2.1.toSpongeDatabases input).run ∈
        poolTargets (coinSeeded seed coins).keccakAnswer seed (coinData π seed coins).publicKey
          input)
    (hexempt : databaseTail π o.2.2.1.toSpongeDatabases (blocks padFirst input) ∉
      honestTails coins) :
    o.2.2.1.toSpongeDatabases ∈ TargetBad π rateDigest (coinTailTarget π seed coins) :=
  mem_targetBad_of_mem_targets _ hdet htarget hexempt

/-- **The event carries to the databases the read log extends.** -/
theorem mem_targetBad_of_logHit_of_extendsAll {o : OutcomeValue} {input : HashInput}
    {databases : SpongeDatabases RateBits CapacityBits}
    (hext : ExtendsAll databases o.2.2.1.toSpongeDatabases)
    (hdet : Determines π o.2.2.1.toSpongeDatabases input)
    (htarget :
      letI : ShakeTable := coinShakeTable coins
      truncateHash (unionKeccak π o.2.2.1.toSpongeDatabases input).run ∈
        poolTargets (coinSeeded seed coins).keccakAnswer seed (coinData π seed coins).publicKey
          input)
    (hexempt : databaseTail π o.2.2.1.toSpongeDatabases (blocks padFirst input) ∉
      honestTails coins) :
    databases ∈ TargetBad π rateDigest (coinTailTarget π seed coins) :=
  TargetBad.mono hext (mem_targetBad_of_logHit hdet htarget hexempt)

/-! ### A hit is no pool input -/

/-- No boundary position is a structural slot. -/
theorem boundary_eq_none_of_inTable (surrogates : Fin maxLayerHeight → Digest)
    {position : Position} (h : InTable (.hash position.domain)) :
    boundary surrogates position = none := by
  cases position with
  | leaf lay tree leaf =>
    have hb : boundaryIndex 0 = 1 := by
      simp only [boundaryIndex, spineIndex, Nat.zero_div]
      rfl
    obtain ⟨-, hkept⟩ := h
    simp only [boundary]
    rw [ite_eq_right_iff]
    rintro ⟨rfl, -, h0, hleaf⟩
    exfalso
    unfold Kept at hkept
    rw [h0, pow_zero, Nat.div_one] at hkept
    omega
  | node lay tree level index =>
    obtain ⟨-, -, -, hle, hlt⟩ := h
    have hb : boundaryIndex (level.val + 1) = 1 := by
      simp only [boundaryIndex, spineIndex, Nat.zero_div]
      rfl
    simp only [boundary]
    split_ifs with hmax hcond
    · obtain ⟨rfl, -, hk, hidx⟩ := hcond
      rcases hk.lt_or_eq with hk | hk
      · have := hlt hk
        omega
      · have := hle hk.symm.le
        rw [← hk, Nat.sub_self, pow_zero] at this
        omega
    · rfl
    · rfl
  | chain | fleaf | fnode | froots => rfl

/-- No position is at an encoding address. -/
theorem domain_ne_encoding (position : Position) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) : position.domain ≠ .encoding lay tree leaf := by
  cases position <;> simp [Position.domain]

/-- **A hit on the coins' restricted targets is no pool input**: a pool input is the slot input
of its address, the canonical input of a pool-active position there (no target), or an encoding
trial, at an address without a position. -/
theorem not_mem_honestPool_of_mem_targets {input : HashInput} {target : Digest}
    (htarget : target ∈ targets (coinData π seed coins).publicKey.parameter
      (coinPoolTable π seed coins) input) :
    input ∉ honestPool (coinSeeded 0 coins) := by
  let _ : ShakeTable := coinShakeTable coins
  intro hin
  rw [honestPool_coinSeeded_seed coins 0 seed] at hin
  unfold targets at htarget
  split at htarget
  · simp at htarget
  rename_i fields hfields
  obtain ⟨payload, -, hinput⟩ := (parseFields_some_iff _ _ _).1 hfields
  split at htarget
  · simp at htarget
  rename_i entry hentry
  unfold coinPoolTable poolTable referenceTable at hentry
  split at hentry
  · simp at hentry
  rename_i position hposition
  have hfields' := (positionAt_some_iff _ _).1 hposition
  rcases SeededHashes.poolInput_of_mem_honestPool (coinSeeded seed coins) hin with
    ⟨domain, hs, rfl⟩ | ⟨lay, tree, leaf, counter, -, -, -, rfl⟩
  · rw [slotInput, tweakableHashInput, tweakBytes] at hinput
    obtain ⟨hf, -, -⟩ := fieldInput_injective hinput
    subst hf
    obtain rfl := hashFields_injective position.domain_inRange
      (SeededHashes.inRange_of_inTable hs) hfields'
    split_ifs at hentry with hpool
    · obtain rfl := Option.some.inj hentry
      have hc := (coinSeeded seed coins).answerInput_eq_slotInput
        (shakePrefix_coinShakeTable seed coins) position hpool
      split_ifs at htarget with hcanonical
      · simp at htarget
      · exact hcanonical (congrArg some hc)
    · rw [boundary_eq_none_of_inTable _ hs] at hentry
      simp at hentry
  · rw [SeededHashes.trialInput, tweakableHashInput, tweakBytes] at hinput
    obtain ⟨hf, -, -⟩ := fieldInput_injective hinput
    rw [← hf] at hfields'
    exact type_hashDomainFields_ne_seven (domain_ne_encoding position)
      (congrArg TweakFields.type hfields')

/-- **An honest tail of a log hit along the ideal path is an intermediate ideal hit**: the hit is
no pool input, so its output is an intermediate ideal rate of the pool input whose ideal tail its
tail begins (`idealPrefix_cases`), at the address of that pool input's first block. -/
theorem intermediateHit_of_honestTail {databases : SpongeDatabases RateBits CapacityBits}
    {input input' : HashInput} (hdet : Determines π databases input)
    (htarget : truncateHash (unionKeccak π databases input).run ∈
      targets (coinData π seed coins).publicKey.parameter (coinPoolTable π seed coins) input)
    (hin' : input' ∈ honestPool (coinSeeded 0 coins))
    (hsteps : StepsIdeal coins input' π databases 0 0
      ((blocks padFirst input').take (blocks padFirst input).length))
    (hprefix : databaseTail π databases (blocks padFirst input) <+: idealTail coins input') :
    IntermediateHit π seed coins := by
  rcases idealPrefix_cases hdet hsteps hprefix with rfl | ⟨round, hround, hout⟩
  · exact absurd hin' (not_mem_honestPool_of_mem_targets htarget)
  refine ⟨input', hin', round, hround, ?_⟩
  have hhead := headTarget_firstBlock _ htarget
  rw [unionKeccak_of_eq_some hout, truncateHash_rateOutput] at hhead
  obtain ⟨rest, hrest⟩ := hprefix
  have h := congrArg List.head? hrest
  rw [List.head?_append, head?_databaseTail_blocks, Option.some_or] at h
  obtain ⟨blocks₀, hblocks⟩ := blocks_eq_headBlock_cons input'
  have h0 := getD_blocks_zero padFirst input'
  rw [hblocks, List.getD_cons_zero] at h0
  rw [idealTail, hblocks, idealTailFrom, List.head?_cons, h0] at h
  simp only [Prod.fst_zero, zero_add, Option.some.injEq] at h
  rw [← h]
  exact hhead

/-- **The tail of a hit is no honest tail** where the databases step along the ideal path of the
pool input whose ideal tail it would be: equal tails come from equal inputs, and a hit is no
pool input. -/
theorem not_mem_honestTails_of_stepsIdeal {databases : SpongeDatabases RateBits CapacityBits}
    {input : HashInput} (hdet : Determines π databases input)
    (htarget : truncateHash (unionKeccak π databases input).run ∈
      targets (coinData π seed coins).publicKey.parameter (coinPoolTable π seed coins) input)
    (hsteps : ∀ input' ∈ honestPool (coinSeeded 0 coins),
      databaseTail π databases (blocks padFirst input) = idealTail coins input' →
        StepsIdeal coins input' π databases 0 0
          ((blocks padFirst input').take (blocks padFirst input).length)) :
    databaseTail π databases (blocks padFirst input) ∉ honestTails coins := by
  rintro ⟨input', hin', htail⟩
  obtain rfl := eq_of_databaseTail_eq_idealTail hdet (hsteps input' hin' htail) htail
  exact not_mem_honestPool_of_mem_targets htarget hin'

/-- **A log hit puts every database the read log extends into `TargetBad`**, where the read log
steps along the ideal path of a pool input whose ideal tail is the hit's tail. -/
theorem mem_targetBad_of_logHit_of_stepsIdeal {o : OutcomeValue} {input : HashInput}
    {databases : SpongeDatabases RateBits CapacityBits}
    (hext : ExtendsAll databases o.2.2.1.toSpongeDatabases)
    (hdet : Determines π o.2.2.1.toSpongeDatabases input)
    (htarget :
      letI : ShakeTable := coinShakeTable coins
      truncateHash (unionKeccak π o.2.2.1.toSpongeDatabases input).run ∈
        poolTargets (coinSeeded seed coins).keccakAnswer seed (coinData π seed coins).publicKey
          input)
    (hsteps : ∀ input' ∈ honestPool (coinSeeded 0 coins),
      databaseTail π o.2.2.1.toSpongeDatabases (blocks padFirst input) = idealTail coins input' →
        StepsIdeal coins input' π o.2.2.1.toSpongeDatabases 0 0
          ((blocks padFirst input').take (blocks padFirst input).length)) :
    databases ∈ TargetBad π rateDigest (coinTailTarget π seed coins) :=
  mem_targetBad_of_logHit_of_extendsAll hext hdet htarget
    (not_mem_honestTails_of_stepsIdeal hdet htarget hsteps)

end coins

end leanSphincs.Quantum
